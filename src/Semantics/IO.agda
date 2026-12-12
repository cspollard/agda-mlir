{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Meta-level I/O: a signature container, its free monad (stdlib
-- Data.Container.FreeMonad), and the reference handler into a
-- world-state monad.
--
-- Programs (Syntax.Prog) denote trees `IO X = IOC ⋆ X`.  A tree is
-- data, so several handlers can run it; the reference handler `run`
-- writes into a model World (stdout, stderr, file contents).
--
-- Without funext, equality of trees is `_≋_`: the same commands, with
-- continuations equal at every response.  The monad laws hold up to
-- ≋, and `run` is a monad morphism, natural in the result type, that
-- respects ≋ — all pointwise in the world.
------------------------------------------------------------------------

module Semantics.IO where

open import Level using (Level; 0ℓ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
import Data.Char.Base as Char
open import Agda.Builtin.Char using (primCharEquality)
open import Data.Maybe.Base as M using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Container.Core using (Container; _▷_)
open import Data.Container.FreeMonad public using (_⋆_; pure; impure; _>>=_)
open import Data.Empty using (⊥)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_; wordsByᵇ)
open import Data.String.Properties using (_==_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)

private
  variable
    x y z : Level
    X : Set x
    Y : Set y
    Z : Set z

------------------------------------------------------------------------
-- Commands and responses

-- Where output goes.
data Target : Set where
  stdout stderr : Target
  file          : String → Target

-- How a file is opened: `write` truncates, `append` keeps the
-- contents, `read` starts reading at the beginning.
data Mode : Set where
  write append read : Mode

data Cmd : Set where
  put     : Target → String → Cmd   -- write a string
  openF   : String → Mode → Cmd     -- open a file
  get     : String → ℕ → Cmd        -- read the next n tokens of a file
  diverge : Cmd                     -- no result (a loop ran out of fuel)

Resp : Cmd → Set
Resp (put _ _)   = ⊤
Resp (openF _ _) = ⊤
Resp (get _ n)   = Vec String n
Resp diverge     = ⊥

IOC : Container 0ℓ 0ℓ
IOC = Cmd ▷ Resp

IO : Set x → Set x
IO X = IOC ⋆ X

-- Each command as a tree.
putᴹ : Target → String → IO ⊤
putᴹ t s = impure (put t s , pure)

------------------------------------------------------------------------
-- Equality of trees

infix 4 _≋_
data _≋_ {X : Set x} : IO X → IO X → Set x where
  pure   : ∀ {a b} → a ≡ b → pure a ≋ pure b
  impure : ∀ {c k k′} → (∀ r → k r ≋ k′ r) → impure (c , k) ≋ impure (c , k′)

≋-refl : (m : IO X) → m ≋ m
≋-refl (pure a)         = pure refl
≋-refl (impure (c , k)) = impure (λ r → ≋-refl (k r))

≋-sym : {m n : IO X} → m ≋ n → n ≋ m
≋-sym (pure e)   = pure (sym e)
≋-sym (impure e) = impure (λ r → ≋-sym (e r))

≋-trans : {m n o : IO X} → m ≋ n → n ≋ o → m ≋ o
≋-trans (pure e)   (pure e′)   = pure (trans e e′)
≋-trans (impure e) (impure e′) = impure (λ r → ≋-trans (e r) (e′ r))

------------------------------------------------------------------------
-- Monad laws, up to ≋

>>=-cong : {m m′ : IO X} {f g : X → IO Y} →
           m ≋ m′ → (∀ a → f a ≋ g a) → (m >>= f) ≋ (m′ >>= g)
>>=-cong {g = g} (pure {b = b} refl) e = e b
>>=-cong (impure e) e′ = impure (λ r → >>=-cong (e r) e′)

>>=-identityˡ : (a : X) (f : X → IO Y) → (pure a >>= f) ≋ f a
>>=-identityˡ a f = ≋-refl (f a)

>>=-identityʳ : (m : IO X) → (m >>= pure) ≋ m
>>=-identityʳ (pure a)         = pure refl
>>=-identityʳ (impure (c , k)) = impure (λ r → >>=-identityʳ (k r))

>>=-assoc : (m : IO X) (f : X → IO Y) (g : Y → IO Z) →
            ((m >>= f) >>= g) ≋ (m >>= λ a → f a >>= g)
>>=-assoc (pure a)         f g = ≋-refl (f a >>= g)
>>=-assoc (impure (c , k)) f g = impure (λ r → >>=-assoc (k r) f g)

-- Functorial action.
infixl 4 _<$>ᴹ_
_<$>ᴹ_ : (X → Y) → IO X → IO Y
f <$>ᴹ m = m >>= λ a → pure (f a)

------------------------------------------------------------------------
-- The world

-- Files in order of first opening, with their contents, and the read
-- position (in tokens) of each file opened for reading.
record World : Set where
  constructor world
  field
    out err : String
    files   : List (String ∧ String)
    cursors : List (String ∧ ℕ)

open World public

empty : World
empty = world "" "" [] []

-- Tokens: maximal runs of characters other than commas and whitespace.
tokens : String → List String
tokens = wordsByᵇ (λ c → primCharEquality c ',' ∨ Char.isSpace c)

private
  find : ∀ {a} {A : Set a} → String → List (String ∧ A) → Maybe A
  find p []              = nothing
  find p ((q , a) ∷ xs) = if p == q then just a else find p xs

  set : ∀ {a} {A : Set a} → String → A → List (String ∧ A) → List (String ∧ A)
  set p a []              = (p , a) ∷ []
  set p a ((q , b) ∷ xs) = if p == q then (q , a) ∷ xs else (q , b) ∷ set p a xs

  -- Append to (`true`) or truncate and set (`false`) a file's contents;
  -- a missing file is created at the end.
  update : Bool → String → String → List (String ∧ String) → List (String ∧ String)
  update app p s fs = set p (if app then fromMaybe (find p fs) ++ s else s) fs
    where
      fromMaybe : Maybe String → String
      fromMaybe (just t) = t
      fromMaybe nothing  = ""

  takeVec : ∀ {a} {A : Set a} (n : ℕ) → List A → Maybe (Vec A n)
  takeVec zero    _        = just []
  takeVec (suc n) []       = nothing
  takeVec (suc n) (x ∷ xs) = M.map (x ∷_) (takeVec n xs)

-- The effect of a write.
emitTo : Target → String → World → World
emitTo stdout   s (world o e fs cs) = world (o ++ s) e fs cs
emitTo stderr   s (world o e fs cs) = world o (e ++ s) fs cs
emitTo (file p) s (world o e fs cs) = world o e (update true p s fs) cs

-- The effect of opening a file; a file opened for reading must exist.
opened : String → Mode → World → Maybe World
opened p write  (world o e fs cs) = just (world o e (update false p "" fs) cs)
opened p append (world o e fs cs) = just (world o e (update true p "" fs) cs)
opened p read   (world o e fs cs) = M.map (λ _ → world o e fs (set p 0 cs)) (find p fs)

-- The next n tokens of a file opened for reading.
fetch : String → (n : ℕ) → World → Maybe (Vec String n ∧ World)
fetch p n (world o e fs cs) =
  find p cs M.>>= λ k → find p fs M.>>= λ t →
  M.map (λ ts → ts , world o e fs (set p (k + n) cs)) (takeVec n (List.drop k (tokens t)))

-- One command: its response and the next world, or no response.
step : (c : Cmd) → World → Maybe (Resp c ∧ World)
step (put t s)   w = just (tt , emitTo t s w)
step (openF p m) w = M.map (tt ,_) (opened p m w)
step (get p n)   w = fetch p n w
step diverge     w = nothing

------------------------------------------------------------------------
-- The reference handler: a state monad over World, with failure
-- (`stuck`: a loop ran out of fuel, a file to read is missing, or a
-- read ran past the end of a file).

data Result (X : Set x) : Set x where
  done  : World → X → Result X
  stuck : World → Result X

-- Bind and map of the target monad (World → Result _).
bindR : Result X → (World → X → Result Y) → Result Y
bindR (done w a) f = f w a
bindR (stuck w)  f = stuck w

mapR : (X → Y) → Result X → Result Y
mapR f (done w a) = done w (f a)
mapR f (stuck w)  = stuck w

-- Continue with a command's response, if there is one.
resume : ∀ {R : Set} → Maybe (R ∧ World) → (R → World → Result X) → World → Result X
resume (just (r , w′)) f w = f r w′
resume nothing          f w = stuck w

run : IO X → World → Result X
run (pure a)         w = done w a
run (impure (c , k)) w = resume (step c w) (λ r w′ → run (k r) w′) w

private
  -- resume commutes with any map of results that keeps stuck worlds.
  resume-nat : ∀ {R : Set} (φ : Result X → Result Y) → (∀ w → φ (stuck w) ≡ stuck w) →
               (mr : Maybe (R ∧ World)) {f : R → World → Result Y} {g : R → World → Result X} →
               (∀ r w′ → f r w′ ≡ φ (g r w′)) → ∀ w → resume mr f w ≡ φ (resume mr g w)
  resume-nat φ φ-stuck (just (r , w′)) e w = e r w′
  resume-nat φ φ-stuck nothing          e w = sym (φ-stuck w)

-- run is a monad morphism ...
run-pure : (a : X) (w : World) → run (pure a) w ≡ done w a
run-pure a w = refl

run->>= : (m : IO X) (f : X → IO Y) (w : World) →
          run (m >>= f) w ≡ bindR (run m w) (λ w′ a → run (f a) w′)
run->>= (pure a)         f w = refl
run->>= (impure (c , k)) f w =
  resume-nat (λ r → bindR r (λ w′ a → run (f a) w′)) (λ _ → refl) (step c w)
             (λ r w′ → run->>= (k r) f w′) w

-- ... natural in the result type ...
run-natural : (g : X → Y) (m : IO X) (w : World) → run (g <$>ᴹ m) w ≡ mapR g (run m w)
run-natural g (pure a)         w = refl
run-natural g (impure (c , k)) w =
  resume-nat (mapR g) (λ _ → refl) (step c w) (λ r w′ → run-natural g (k r) w′) w

-- ... and invariant under ≋.
run-cong : {m n : IO X} → m ≋ n → (w : World) → run m w ≡ run n w
run-cong (pure refl) w = refl
run-cong (impure {c = c} e) w =
  resume-nat (λ r → r) (λ _ → refl) (step c w) (λ r w′ → run-cong (e r) w′) w
