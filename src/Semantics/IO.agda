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
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Container.Core using (Container; _▷_)
open import Data.Container.FreeMonad public using (_⋆_; pure; impure; _>>=_)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_)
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

-- How a file is opened: `write` truncates, `append` keeps the contents.
data Mode : Set where
  write append : Mode

data Cmd : Set where
  put     : Target → String → Cmd   -- write a string
  openF   : String → Mode → Cmd     -- open a file
  diverge : Cmd                     -- no result (a loop ran out of fuel)

Resp : Cmd → Set
Resp (put _ _)   = ⊤
Resp (openF _ _) = ⊤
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

-- Files in order of first opening, with their contents.
record World : Set where
  constructor world
  field
    out err : String
    files   : List (String ∧ String)

open World public

empty : World
empty = world "" "" []

private
  -- Append to (`true`) or truncate and set (`false`) a file's contents;
  -- a missing file is created at the end.
  update : Bool → String → String → List (String ∧ String) → List (String ∧ String)
  update app p s []              = (p , s) ∷ []
  update app p s ((q , t) ∷ fs) =
    if p == q then (q , (if app then t ++ s else s)) ∷ fs
    else (q , t) ∷ update app p s fs

-- The effect of a write.
emitTo : Target → String → World → World
emitTo stdout   s (world o e fs) = world (o ++ s) e fs
emitTo stderr   s (world o e fs) = world o (e ++ s) fs
emitTo (file p) s (world o e fs) = world o e (update true p s fs)

-- The effect of opening a file.
opened : String → Mode → World → World
opened p write  (world o e fs) = world o e (update false p "" fs)
opened p append (world o e fs) = world o e (update true p "" fs)

------------------------------------------------------------------------
-- The reference handler: a state monad over World, with failure
-- (`stuck`: the program did not finish within its fuel).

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

run : IO X → World → Result X
run (pure a)                  w = done w a
run (impure (put t s   , k)) w = run (k tt) (emitTo t s w)
run (impure (openF p m , k)) w = run (k tt) (opened p m w)
run (impure (diverge   , k)) w = stuck w

-- run is a monad morphism ...
run-pure : (a : X) (w : World) → run (pure a) w ≡ done w a
run-pure a w = refl

run->>= : (m : IO X) (f : X → IO Y) (w : World) →
          run (m >>= f) w ≡ bindR (run m w) (λ w′ a → run (f a) w′)
run->>= (pure a)                  f w = refl
run->>= (impure (put t s   , k)) f w = run->>= (k tt) f (emitTo t s w)
run->>= (impure (openF p m , k)) f w = run->>= (k tt) f (opened p m w)
run->>= (impure (diverge   , k)) f w = refl

-- ... natural in the result type ...
run-natural : (g : X → Y) (m : IO X) (w : World) → run (g <$>ᴹ m) w ≡ mapR g (run m w)
run-natural g (pure a)                  w = refl
run-natural g (impure (put t s   , k)) w = run-natural g (k tt) (emitTo t s w)
run-natural g (impure (openF p m , k)) w = run-natural g (k tt) (opened p m w)
run-natural g (impure (diverge   , k)) w = refl

-- ... and invariant under ≋.
run-cong : {m n : IO X} → m ≋ n → (w : World) → run m w ≡ run n w
run-cong (pure refl) w = refl
run-cong (impure {c = put t s}   e) w = run-cong (e tt) (emitTo t s w)
run-cong (impure {c = openF p m} e) w = run-cong (e tt) (opened p m w)
run-cong (impure {c = diverge}   e) w = refl
