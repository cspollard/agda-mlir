{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Rewriting that sees through shared values.
--
-- Syntax.Free.Rewrite matches a composite f ∘ g as written.  Generated
-- code (derivatives above all) binds each intermediate value once and
-- reads it through projections, so a producer is rarely written next to
-- its consumer.  Here a program is first flattened into a list of
-- bindings
--
--   yᵢ = σᵢ (wires)          σᵢ a generator, wires projections of the
--                            input and of the earlier y's
--
-- using the cartesian laws only.  Identical bindings are merged as they
-- are added (a derivative writes many values twice, which code
-- generation would merge later anyway).  Who reads each binding is then
-- counted, not counting dead bindings, and the list is rebuilt: as each binding is added, the rules of
-- Syntax.Free.Rewrite are offered  σ ∘ g,  where g is the arguments with
-- one of them replaced by its definition, if that binding has only one
-- reader (inlining a shared one would compute it again); each argument is
-- tried in turn.  A rule that takes one value is also offered  σ ∘ τ
-- alone, where τ made that value, and the inputs of τ are put back
-- after the right hand side.  So one rule
-- serves both engines.  The producer's binding stays, as dead code.
--
--   share fuel r f   : flatten f, merging duplicates and rewriting with r
--   share-≈          : share fuel r f ≈ f in the quotient by Th
--
-- fuel bounds how often a rewritten term is rewritten again.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
import Syntax.Free.Core as Core
open import Syntax.DecEq using (Dec₂; Same; agreed; unpack; uip-T; strip)

-- eqᴳ decides (soundly) when two generators are the same
module Syntax.Free.Share (S : Sig) (Th : Core.Theory S) (eqᴳ : Dec₂ S) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_) renaming (map to mapᴸ)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′; _<∣>_)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _≤ᵇ_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; cong₂; subst)

open import Syntax.Ty
open import Syntax.Free.Core S
open import Syntax.Free.Rewrite S Th using (Rule)
import Syntax.Free.Quotient

private
  module Q = Syntax.Free.Quotient S Th
  open Q using (_≈_; ≈-refl; ≈-sym; ≈-trans; ∘-resp-≈; assoc; identityˡ; identityʳ;
                project₁; project₂; unique; !-unique)
  variable
    A B C Γ Γ′ Γ″ Γ₀ : Obj
    t : Ty

------------------------------------------------------------------------
-- Equational reasoning

private
  infixr 5 _⨾_
  _⨾_ : {f g h : A ⇒ B} → f ≈ g → g ≈ h → f ≈ h
  _⨾_ = ≈-trans

  -- precomposition, and reassociation on the left of a composite
  ▸ : {f g : B ⇒ C} {h : A ⇒ B} → f ≈ g → f ∘ h ≈ g ∘ h
  ▸ p = ∘-resp-≈ p ≈-refl

  ◂ : {f : B ⇒ C} {g h : A ⇒ B} → g ≈ h → f ∘ g ≈ f ∘ h
  ◂ p = ∘-resp-≈ ≈-refl p

  pair : {f f′ : C ⇒ A} {g g′ : C ⇒ B} → f ≈ f′ → g ≈ g′ → ⟨ f , g ⟩ ≈ ⟨ f′ , g′ ⟩
  pair p q = unique (project₁ ⨾ ≈-sym p) (project₂ ⨾ ≈-sym q)

  pair-∘ : {f : B ⇒ C} {g : B ⇒ Γ} {h : A ⇒ B} → ⟨ f , g ⟩ ∘ h ≈ ⟨ f ∘ h , g ∘ h ⟩
  pair-∘ = ≈-sym (unique (≈-sym assoc ⨾ ▸ project₁) (≈-sym assoc ⨾ ▸ project₂))

------------------------------------------------------------------------
-- Wires: values of the context, one per leaf

wire : Leaf Γ t → Γ ⇒ ‵ t
wire here      = id
wire (left l)  = wire l ∘ π₁
wire (right l) = wire l ∘ π₂

Wires : Obj → Obj → Set
Wires Γ A = All (Leaf Γ) A

tup : Wires Γ A → Γ ⇒ A
tup ⟨⟩      = !
tup (‵ l)   = wire l
tup (a , b) = ⟨ tup a , tup b ⟩

Ren : Obj → Obj → Set
Ren Γ Γ′ = ∀ {t} → Leaf Γ t → Leaf Γ′ t

-- A tabulated renaming is the morphism it renames along.
tup-tab : ∀ A (ρ : Ren A Γ) (k : Γ ⇒ A) → (∀ {t} (l : Leaf A t) → wire (ρ l) ≈ wire l ∘ k) →
          tup (tabulate ρ) ≈ k
tup-tab 𝟙       ρ k e = !-unique k
tup-tab (‵ t)   ρ k e = e here ⨾ identityˡ
tup-tab (A × B) ρ k e =
  unique (≈-sym (tup-tab A (λ l → ρ (left l)) (π₁ ∘ k) (λ l → e (left l) ⨾ assoc)))
         (≈-sym (tup-tab B (λ l → ρ (right l)) (π₂ ∘ k) (λ l → e (right l) ⨾ assoc)))

------------------------------------------------------------------------
-- Binding lists

data Lets (Γ₀ : Obj) : Obj → Set where
  ε    : Lets Γ₀ Γ₀
  bind : Lets Γ₀ Γ → S A B → Wires Γ A → Lets Γ₀ (Γ × B)

⟦_⟧ : Lets Γ₀ Γ → Γ₀ ⇒ Γ
⟦ ε ⟧          = id
⟦ bind ls σ w ⟧ = ⟨ id , gen σ ∘ tup w ⟩ ∘ ⟦ ls ⟧

private
  -- reading the old context, and the new value, after a binding
  old : (f : Γ ⇒ A) (ls : Lets Γ₀ Γ) (σ : S B C) (w : Wires Γ B) →
        (f ∘ π₁) ∘ ⟦ bind ls σ w ⟧ ≈ f ∘ ⟦ ls ⟧
  old f ls σ w =
    assoc ⨾ ◂ (≈-sym assoc ⨾ ▸ project₁ ⨾ identityˡ)

  new : (ls : Lets Γ₀ Γ) (σ : S A B) (w : Wires Γ A) →
        π₂ ∘ ⟦ bind ls σ w ⟧ ≈ (gen σ ∘ tup w) ∘ ⟦ ls ⟧
  new ls σ w = ≈-sym assoc ⨾ ▸ project₂

-- The definition of a wire, when a single-output generator bound it
-- (kept as generator and argument, the shape the rules match).
data Def (ls : Lets Γ₀ Γ) (l : Leaf Γ t) : Set where
  opaque-wire : Def ls l
  defined     : (σ : S C (‵ t)) (h : Γ ⇒ C) →
                (gen σ ∘ h) ∘ ⟦ ls ⟧ ≈ wire l ∘ ⟦ ls ⟧ → Def ls l

private
  weaken : (ls : Lets Γ₀ Γ) (σ : S B C) (w : Wires Γ B) (l : Leaf Γ t) →
           Def ls l → Def (bind ls σ w) (left l)
  weaken ls σ w l opaque-wire     = opaque-wire
  weaken ls σ w l (defined τ h p) =
    defined τ (h ∘ π₁)
      (▸ (≈-sym assoc) ⨾ old (gen τ ∘ h) ls σ w ⨾ p ⨾ ≈-sym (old (wire l) ls σ w))

def : (ls : Lets Γ₀ Γ) (l : Leaf Γ t) → Def ls l
def ε             l          = opaque-wire
def (bind ls σ w) (left l)   = weaken ls σ w l (def ls l)
def (bind ls σ w) (right here) =
  defined σ (tup w ∘ π₁)
    (▸ (≈-sym assoc) ⨾ old (gen σ ∘ tup w) ls σ w ⨾ ≈-sym (new ls σ w) ⨾ ▸ (≈-sym identityˡ))
def (bind ls σ w) (right (left _))  = opaque-wire
def (bind ls σ w) (right (right _)) = opaque-wire

-- The arguments with the first one unfolded.
record Unfolded (ls : Lets Γ₀ Γ) (w : Wires Γ A) : Set where
  constructor unfolded
  field
    term   : Γ ⇒ A
    term-≈ : term ∘ ⟦ ls ⟧ ≈ tup w ∘ ⟦ ls ⟧

open Unfolded

------------------------------------------------------------------------
-- Who reads what.  Bindings are numbered in order; a rewrite replaces
-- one binding by one, so the numbers of the first pass still apply.

size : Lets Γ₀ Γ → ℕ
size ε             = 0
size (bind ls _ _) = suc (size ls)

-- the binding that bound a wire; nothing for an input
binding : Lets Γ₀ Γ → Leaf Γ t → Maybe ℕ
binding ε             l         = nothing
binding (bind ls _ _) (left l)  = binding ls l
binding (bind ls _ _) (right _) = just (size ls)

private
  reads : Lets Γ₀ Γ → Wires Γ A → List ℕ → List ℕ
  reads ls ⟨⟩      = λ ns → ns
  reads ls (‵ l)   = λ ns → maybe′ (_∷ ns) ns (binding ls l)
  reads ls (a , b) = λ ns → reads ls a (reads ls b ns)

  occurrences : ℕ → List ℕ → ℕ
  occurrences n []       = 0
  occurrences n (m ∷ ms) = if m ≡ᵇ n then suc (occurrences n ms) else occurrences n ms

  readsˡ : Lets Γ₀ Γ → List ℕ → List ℕ
  readsˡ ε             ns = ns
  readsˡ (bind ls _ w) ns =
    readsˡ ls (if occurrences (size ls) ns ≡ᵇ 0 then ns else reads ls w ns)

  once : List ℕ → ℕ → Bool
  once ns n = occurrences n ns ≤ᵇ 1

private
  left₁ : {ls : Lets Γ₀ Γ} {a : Wires Γ A} (b : Wires Γ B) → Unfolded ls a → Unfolded ls (a , b)
  left₁ b (unfolded g p) =
    unfolded ⟨ g , tup b ⟩ (pair-∘ ⨾ pair p ≈-refl ⨾ ≈-sym pair-∘)

private
  single : (ls : Lets Γ₀ Γ) (l : Leaf Γ t) → Bool → Def ls l → List (Unfolded ls (‵ l))
  single ls l true  (defined σ h p) = unfolded (gen σ ∘ h) p ∷ []
  single ls l _     _               = []

  right₁ : {ls : Lets Γ₀ Γ} (a : Wires Γ A) {b : Wires Γ B} → Unfolded ls b → Unfolded ls (a , b)
  right₁ a (unfolded g p) =
    unfolded ⟨ tup a , g ⟩ (pair-∘ ⨾ pair ≈-refl p ⨾ ≈-sym pair-∘)

-- The arguments with one of them unfolded, for each that may be: the
-- rules are offered these in turn.  allowed: which bindings may be
-- inlined.
unfoldings : (ℕ → Bool) → (ls : Lets Γ₀ Γ) (w : Wires Γ A) → List (Unfolded ls w)
unfoldings allowed ls ⟨⟩      = []
unfoldings allowed ls (‵ l)   = single ls l (maybe′ allowed false (binding ls l)) (def ls l)
unfoldings allowed ls (a , b) =
  mapᴸ (left₁ b) (unfoldings allowed ls a) ++ mapᴸ (right₁ a) (unfoldings allowed ls b)

------------------------------------------------------------------------
-- Extending a binding list

-- How a context grew: by the bindings added after it.  Data, not a
-- function on leaves, so that doing nothing costs nothing: composed
-- functions would keep a step for every projection flattened, and every
-- lookup would walk them all.
data Grown (Γ : Obj) : Obj → Set where
  same-ctx : Grown Γ Γ
  grow     : ∀ {Γ′ B} → Grown Γ Γ′ → Grown Γ (Γ′ × B)

moved : Grown Γ Γ′ → Ren Γ Γ′
moved same-ctx l = l
moved (grow g) l = left (moved g l)

_then′_ : Grown Γ Γ′ → Grown Γ′ Γ″ → Grown Γ Γ″
g then′ same-ctx = g
g then′ grow h   = grow (g then′ h)

moved-then : (g : Grown Γ Γ′) (h : Grown Γ′ Γ″) (l : Leaf Γ t) →
             moved (g then′ h) l ≡ moved h (moved g l)
moved-then g same-ctx l = refl
moved-then g (grow h) l = cong left (moved-then g h l)

-- ls extended so that the wires `out` compute `spec`.
record Out (ls : Lets Γ₀ Γ) (B : Obj) (spec : Γ₀ ⇒ B) : Set where
  constructor out
  field
    {ctx} : Obj
    lets  : Lets Γ₀ ctx
    wires : Wires ctx B
    ren   : Grown Γ ctx
    wires-≈ : tup wires ∘ ⟦ lets ⟧ ≈ spec
    ren-≈   : ∀ {t} (l : Leaf Γ t) → wire (moved ren l) ∘ ⟦ lets ⟧ ≈ wire l ∘ ⟦ ls ⟧

open Out

tup-ren : {ls : Lets Γ₀ Γ} {ls′ : Lets Γ₀ Γ′} (ρ : Ren Γ Γ′) →
          (∀ {t} (l : Leaf Γ t) → wire (ρ l) ∘ ⟦ ls′ ⟧ ≈ wire l ∘ ⟦ ls ⟧) →
          (w : Wires Γ A) → tup (mapAll ρ w) ∘ ⟦ ls′ ⟧ ≈ tup w ∘ ⟦ ls ⟧
tup-ren ρ e ⟨⟩      = ≈-trans (≈-sym (!-unique _)) (!-unique _)
tup-ren ρ e (‵ l)   = e l
tup-ren ρ e (a , b) = pair-∘ ⨾ pair (tup-ren ρ e a) (tup-ren ρ e b) ⨾ ≈-sym pair-∘

------------------------------------------------------------------------
-- Flattening

-- The result of running f on the wires w.  (A record, so that f, ls
-- and w can be read off the type.)
record Eval {Γ₀ Γ A B} (f : A ⇒ B) (ls : Lets Γ₀ Γ) (w : Wires Γ A) : Set where
  constructor evaluated
  field
    get : Out ls B (f ∘ (tup w ∘ ⟦ ls ⟧))

open Eval

-- A way to add the binding of one generator.
Emit : Set
Emit = ∀ {Γ₀ Γ A B} (ls : Lets Γ₀ Γ) (σ : S A B) (w : Wires Γ A) → Eval (gen σ) ls w

-- Add it as it is.
push : Emit
push ls σ w =
  evaluated (out (bind ls σ w) (tabulate right) (grow same-ctx)
                 (▸ (tup-tab _ right π₂ (λ l → ≈-refl)) ⨾ new ls σ w ⨾ assoc)
                 (λ l → old (wire l) ls σ w))

------------------------------------------------------------------------
-- Merging identical bindings

private
  -- the same wire (packed with its type: without K, two leaves of one
  -- type cannot be matched against each other)
  leaf≟ : ∀ {Γ s t} (l : Leaf Γ s) (m : Leaf Γ t) →
          Maybe (_≡_ {A = Data.Product.Base.Σ Ty (Leaf Γ)} (s , l) (t , m))
  leaf≟ here      here      = just refl
  leaf≟ (left l)  (left m)  = maybe′ (λ e → just (cong (λ (t , x) → t , left x) e)) nothing (leaf≟ l m)
  leaf≟ (right l) (right m) = maybe′ (λ e → just (cong (λ (t , x) → t , right x) e)) nothing (leaf≟ l m)
  leaf≟ _         _         = nothing

  wires≟ : (v w : Wires Γ A) → Maybe (v ≡ w)
  wires≟ ⟨⟩      ⟨⟩      = just refl
  wires≟ (‵ l)   (‵ m)   = maybe′ (λ e → just (cong ‵_ (strip uip-T e))) nothing (leaf≟ l m)
  wires≟ (a , b) (c , d) = both (wires≟ a c) (wires≟ b d)
    where
    both : Maybe (a ≡ c) → Maybe (b ≡ d) → Maybe ((a , b) ≡ (c , d))
    both (just p) (just q) = just (cong₂ _,_ p q)
    both _        _        = nothing

  -- wires that do not read the last binding
  Older : Wires (Γ × B) A → Set
  Older {Γ = Γ} {A = A} v = ∃ λ (u : Wires Γ A) → v ≡ mapAll left u

  older : (v : Wires (Γ × B) A) → Maybe (Older v)
  older ⟨⟩            = just (⟨⟩ , refl)
  older (‵ left l)    = just (‵ l , refl)
  older (‵ right l)   = nothing
  older (a , b)       = both (older a) (older b)
    where
    both : Maybe (Older a) → Maybe (Older b) → Maybe (Older (a , b))
    both (just (u , p)) (just (u′ , q)) = just ((u , u′) , cong₂ _,_ p q)
    both _              _               = nothing

  -- outputs of an earlier binding of σ to the same wires
  Hit : Lets Γ₀ Γ → S A B → Wires Γ A → Set
  Hit {Γ = Γ} {B = B} ls σ v =
    ∃ λ (o : Wires Γ B) → tup o ∘ ⟦ ls ⟧ ≈ gen σ ∘ (tup v ∘ ⟦ ls ⟧)

  -- older wires read the same values after a binding
  tup-old : (ls : Lets Γ₀ Γ) (τ : S B C) (u : Wires Γ B) (v : Wires Γ A) →
            tup (mapAll left v) ∘ ⟦ bind ls τ u ⟧ ≈ tup v ∘ ⟦ ls ⟧
  tup-old ls τ u ⟨⟩      = ≈-sym (!-unique _) ⨾ !-unique _
  tup-old ls τ u (‵ l)   = old (wire l) ls τ u
  tup-old ls τ u (a , b) =
    pair-∘ ⨾ pair (tup-old ls τ u a) (tup-old ls τ u b) ⨾ ≈-sym pair-∘

  -- the binding just added
  here′ : (ls : Lets Γ₀ Γ) (τ : S A B) (u : Wires Γ A) (v : Wires (Γ × B) A) →
          v ≡ mapAll left u → Hit (bind ls τ u) τ v
  here′ ls τ u v refl =
    tabulate right ,
    (▸ (tup-tab _ right π₂ (λ l → ≈-refl)) ⨾ new ls τ u ⨾ assoc ⨾
     ◂ (≈-sym (tup-old ls τ u u)))

  later : (ls : Lets Γ₀ Γ) (τ : S C B) (u : Wires Γ C) (σ : S A Γ′) (v′ : Wires Γ A)
          (v : Wires (Γ × B) A) → v ≡ mapAll left v′ → Hit ls σ v′ → Hit (bind ls τ u) σ v
  later ls τ u σ v′ v refl (o , p) =
    mapAll left o ,
    (tup-old ls τ u o ⨾ p ⨾ ◂ (≈-sym (tup-old ls τ u v′)))

  match : (ls : Lets Γ₀ Γ) (τ : S C B) (u : Wires Γ C) (σ : S A Γ′) (v : Wires (Γ × B) A) →
          Maybe (Same S σ τ) → Maybe (Hit (bind ls τ u) σ v)
  match ls τ u σ v nothing     = nothing
  match ls τ u σ v (just (agreed refl refl p)) =
    maybe′ (λ e → just (lift′ (here′ ls τ u v e))) nothing (wires≟ v (mapAll left u))
    where
    lift′ : Hit (bind ls τ u) τ v → Hit (bind ls τ u) σ v
    lift′ (o , h) = o , at (unpack p) h
      where
      at : σ ≡ τ → tup o ∘ ⟦ bind ls τ u ⟧ ≈ gen τ ∘ (tup v ∘ ⟦ bind ls τ u ⟧) →
           tup o ∘ ⟦ bind ls τ u ⟧ ≈ gen σ ∘ (tup v ∘ ⟦ bind ls τ u ⟧)
      at refl h′ = h′

  find : (ls : Lets Γ₀ Γ) (σ : S A B) (v : Wires Γ A) → Maybe (Hit ls σ v)
  find ε             σ v = nothing
  find (bind ls τ u) σ v = match ls τ u σ v (eqᴳ σ τ) <∣> earlier (older v)
    where
    found : (v′ : Wires _ _) → v ≡ mapAll left v′ → Maybe (Hit ls σ v′) →
            Maybe (Hit (bind ls τ u) σ v)
    found v′ e = maybe′ (λ h → just (later ls τ u σ v′ v e h)) nothing

    earlier : Maybe (Older v) → Maybe (Hit (bind ls τ u) σ v)
    earlier nothing         = nothing
    earlier (just (v′ , e)) = found v′ e (find ls σ v′)

private
  reuse : (ls : Lets Γ₀ Γ) (σ : S A B) (w : Wires Γ A) → Maybe (Hit ls σ w) → Eval (gen σ) ls w
  reuse ls σ w nothing        = push ls σ w
  reuse ls σ w (just (o , p)) = evaluated (out ls o same-ctx p (λ l → ≈-refl))

-- Add it unless it is there already.
merge : Emit
merge ls σ w = reuse ls σ w (find ls σ w)

module Flatten (emit : Emit) where

  private
    -- the two extensions, one after the other
    after-≈ : {ls : Lets Γ₀ Γ} {ls′ : Lets Γ₀ Γ′} {ls″ : Lets Γ₀ Γ″}
              (g : Grown Γ Γ′) (h : Grown Γ′ Γ″) →
              (∀ {t} (l : Leaf Γ t) → wire (moved g l) ∘ ⟦ ls′ ⟧ ≈ wire l ∘ ⟦ ls ⟧) →
              (∀ {t} (l : Leaf Γ′ t) → wire (moved h l) ∘ ⟦ ls″ ⟧ ≈ wire l ∘ ⟦ ls′ ⟧) →
              ∀ {t} (l : Leaf Γ t) → wire (moved (g then′ h) l) ∘ ⟦ ls″ ⟧ ≈ wire l ∘ ⟦ ls ⟧
    after-≈ {ls″ = ls″} g h p q l =
      subst (λ m → wire m ∘ ⟦ ls″ ⟧ ≈ _) (sym (moved-then g h l)) (q (moved g l) ⨾ p l)

    -- after f, then g
    seq₂ : {f : A ⇒ B} {g : B ⇒ C} {ls : Lets Γ₀ Γ} {w : Wires Γ A}
           (r : Eval f ls w) → Eval g (lets (get r)) (wires (get r)) → Eval (g ∘ f) ls w
    seq₂ (evaluated r) (evaluated s) =
      evaluated (out (lets s) (wires s) (ren r then′ ren s)
                     (wires-≈ s ⨾ ◂ (wires-≈ r) ⨾ ≈-sym assoc)
                     (after-≈ (ren r) (ren s) (ren-≈ r) (ren-≈ s)))

    -- after f, then g on the same input
    par₂ : {f : C ⇒ A} {g : C ⇒ B} {ls : Lets Γ₀ Γ} {w : Wires Γ C}
           (r : Eval f ls w) → Eval g (lets (get r)) (mapAll (moved (ren (get r))) w) →
           Eval ⟨ f , g ⟩ ls w
    par₂ {w = w} (evaluated r) (evaluated s) =
      evaluated (out (lets s) (mapAll (moved (ren s)) (wires r) , wires s) (ren r then′ ren s)
                     (pair-∘ ⨾
                      pair (tup-ren (moved (ren s)) (ren-≈ s) (wires r) ⨾ wires-≈ r)
                           (wires-≈ s ⨾ ◂ (tup-ren (moved (ren r)) (ren-≈ r) w)) ⨾
                      ≈-sym pair-∘)
                     (after-≈ (ren r) (ren s) (ren-≈ r) (ren-≈ s)))

    same : {f : A ⇒ B} {ls : Lets Γ₀ Γ} {w : Wires Γ A} (v : Wires Γ B) →
           tup v ∘ ⟦ ls ⟧ ≈ f ∘ (tup w ∘ ⟦ ls ⟧) → Eval f ls w
    same {ls = ls} v p = evaluated (out ls v same-ctx p (λ l → ≈-refl))

    -- what is left to do, for any binding list (so that the result so
    -- far is bound once)
    Rest : B ⇒ C → Set
    Rest {B = B} g = ∀ {Γ₀ Γ} (ls : Lets Γ₀ Γ) (w : Wires Γ B) → Eval g ls w

    then : {f : A ⇒ B} {g : B ⇒ C} {ls : Lets Γ₀ Γ} {w : Wires Γ A} →
           Eval f ls w → Rest g → Eval (g ∘ f) ls w
    then r k = seq₂ r (k (lets (get r)) (wires (get r)))

    also : {f : C ⇒ A} {g : C ⇒ B} {ls : Lets Γ₀ Γ} {w : Wires Γ C} →
           Eval f ls w → Rest g → Eval ⟨ f , g ⟩ ls w
    also {w = w} r k = par₂ r (k (lets (get r)) (mapAll (moved (ren (get r))) w))

  eval : (f : A ⇒ B) (ls : Lets Γ₀ Γ) (w : Wires Γ A) → Eval f ls w
  eval id        ls w       = same w (≈-sym identityˡ)
  eval (g ∘ f)   ls w       = then (eval f ls w) (eval g)
  eval (gen σ)   ls w       = emit ls σ w
  eval !         ls w       = same ⟨⟩ (≈-sym (!-unique _) ⨾ !-unique _)
  eval π₁        ls (a , b) = same a (≈-sym (≈-sym assoc ⨾ ▸ project₁))
  eval π₂        ls (a , b) = same b (≈-sym (≈-sym assoc ⨾ ▸ project₂))
  eval ⟨ f , g ⟩ ls w       = also (eval f ls w) (eval g)

------------------------------------------------------------------------
-- The rewriting emit

module _ (r : Rule) where

  private
    finish : {ls : Lets Γ₀ Γ} {σ : S A B} {w : Wires Γ A} (h : Γ ⇒ B) →
             h ∘ ⟦ ls ⟧ ≈ gen σ ∘ (tup w ∘ ⟦ ls ⟧) →
             Eval h ls (tabulate (λ l → l)) → Eval (gen σ) ls w
    finish {Γ = Γ} h p (evaluated s) =
      evaluated (out (lets s) (wires s) (ren s)
                     (wires-≈ s ⨾ ◂ (▸ (tup-tab Γ (λ l → l) id (λ l → ≈-sym identityʳ)) ⨾ identityˡ) ⨾ p)
                     (ren-≈ s))

    -- the right hand side of a rule that matches f ∘ g
    Found : ∀ {A B C} (f : B ⇒ C) (g : A ⇒ B) → Set
    Found {A} {B} {C} f g = Maybe (∃ λ (h : A ⇒ C) → f ∘ g ≈ h)

    offer : (f : B ⇒ C) (g : A ⇒ B) → Found f g
    offer f g = maybe′ (λ (h , ax) → just (h , Q.axiom ax)) nothing (r f g)

    -- A consumer of one value is written next to its producer alone, not
    -- next to the producer applied to its arguments; offer that too.
    beneath : (f : B ⇒ C) (g : A ⇒ B) → Found f g
    beneath f (gen τ ∘ h) =
      maybe′ (λ (k , p) → just (k ∘ h , (≈-sym assoc ⨾ ▸ p))) nothing (offer f (gen τ))
    beneath f _           = nothing

    -- on a match, flatten the right hand side with `next`; without
    -- one, do `other`
    matched : (next : Emit) (ls : Lets Γ₀ Γ) (σ : S A B) (w : Wires Γ A) (g : Unfolded ls w) →
              Eval (gen σ) ls w → Found (gen σ) (term g) → Eval (gen σ) ls w
    matched next ls σ w g              other nothing        = other
    matched next ls σ w (unfolded g p) other (just (h , q)) =
      finish h (▸ (≈-sym q) ⨾ assoc ⨾ ◂ p)
             (Flatten.eval next h ls (tabulate (λ l → l)))

    attempt : (next : Emit) (ls : Lets Γ₀ Γ) (σ : S A B) (w : Wires Γ A) → List (Unfolded ls w) →
              Eval (gen σ) ls w
    attempt next ls σ w []       = push ls σ w
    attempt next ls σ w (g ∷ gs) =
      matched next ls σ w g (attempt next ls σ w gs)
              (offer (gen σ) (term g) <∣> beneath (gen σ) (term g))

    rewriting : (ℕ → Bool) → ℕ → Emit
    rewriting allowed zero       ls σ w = push ls σ w
    rewriting allowed (suc fuel) ls σ w =
      attempt (rewriting allowed fuel) ls σ w (unfoldings allowed ls w)

    -- A binding list rebuilt binding by binding with another emit, and
    -- where its wires went.  (Walking the list costs what it holds;
    -- flattening the program it denotes would walk every projection.)
    record Replayed (ls : Lets Γ₀ Γ) : Set where
      constructor replayed
      field
        {ctx′} : Obj
        list  : Lets Γ₀ ctx′
        env   : Wires ctx′ Γ
        env-≈ : tup env ∘ ⟦ list ⟧ ≈ ⟦ ls ⟧

    open Replayed

    wire-sub : (env : Wires Γ′ Γ) (l : Leaf Γ t) → wire (lookup env l) ≈ wire l ∘ tup env
    wire-sub (‵ x)   here      = ≈-sym identityˡ
    wire-sub (a , b) (left l)  = wire-sub a l ⨾ ≈-sym (assoc ⨾ ◂ project₁)
    wire-sub (a , b) (right l) = wire-sub b l ⨾ ≈-sym (assoc ⨾ ◂ project₂)

    tup-sub : (env : Wires Γ′ Γ) (w : Wires Γ A) → tup (mapAll (lookup env) w) ≈ tup w ∘ tup env
    tup-sub env ⟨⟩      = ≈-trans (≈-sym (!-unique _)) (!-unique _)
    tup-sub env (‵ l)   = wire-sub env l
    tup-sub env (a , b) = pair (tup-sub env a) (tup-sub env b) ⨾ ≈-sym pair-∘

    -- the old wires w, read in the new list
    sub-≈ : {ls : Lets Γ₀ Γ} (r : Replayed ls) (w : Wires Γ A) →
            tup (mapAll (lookup (env r)) w) ∘ ⟦ list r ⟧ ≈ tup w ∘ ⟦ ls ⟧
    sub-≈ r w = ▸ (tup-sub (env r) w) ⨾ assoc ⨾ ◂ (env-≈ r)

    step : {ls : Lets Γ₀ Γ} (σ : S A B) (w : Wires Γ A) (r : Replayed ls) →
           Eval (gen σ) (list r) (mapAll (lookup (env r)) w) → Replayed (bind ls σ w)
    step {ls = ls} σ w r (evaluated e) =
      replayed (lets e) (mapAll (moved (ren e)) (env r) , wires e)
        (pair-∘ ⨾
         pair (tup-ren (moved (ren e)) (ren-≈ e) (env r) ⨾ env-≈ r ⨾ ≈-sym identityˡ)
              (wires-≈ e ⨾ ◂ (sub-≈ r w) ⨾ ≈-sym assoc) ⨾
         ≈-sym pair-∘)

    replay : Emit → (ls : Lets Γ₀ Γ) → Replayed ls
    replay next ε = replayed ε (tabulate (λ l → l))
                      (identityʳ ⨾ tup-tab _ (λ l → l) id (λ l → ≈-sym identityʳ))
    replay next (bind ls σ w) = after (replay next ls)
      where
      after : Replayed ls → Replayed (bind ls σ w)
      after r = step σ w r (next (list r) σ (mapAll (lookup (env r)) w))

    close : (f : A ⇒ B) (m : Out (ε {A}) B (f ∘ (tup (tabulate (λ l → l)) ∘ id))) →
            Replayed (lets m) → ∃ λ h → h ≈ f
    close {A = A} f m r =
      tup (mapAll (lookup (env r)) (wires m)) ∘ ⟦ list r ⟧ ,
      (sub-≈ r (wires m) ⨾ wires-≈ m ⨾
       ◂ (identityʳ ⨾ tup-tab A (λ l → l) id (λ l → ≈-sym identityʳ)) ⨾ identityʳ)

    -- who reads what in a flattened program
    readers : {spec : Γ₀ ⇒ B} → Out (ε {Γ₀}) B spec → List ℕ
    readers m = readsˡ (lets m) (reads (lets m) (wires m) [])

    rewritten : ℕ → (f : A ⇒ B) → Eval f (ε {A}) (tabulate (λ l → l)) → ∃ λ h → h ≈ f
    rewritten fuel f (evaluated m) =
      close f m (replay (rewriting (once (readers m)) fuel) (lets m))

    run : ℕ → (f : A ⇒ B) → ∃ λ h → h ≈ f
    run fuel f = rewritten fuel f (Flatten.eval merge f ε (tabulate (λ l → l)))

  share : ℕ → A ⇒ B → A ⇒ B
  share fuel f = proj₁ (run fuel f)

  share-≈ : ∀ fuel (f : A ⇒ B) → share fuel f ≈ f
  share-≈ fuel f = proj₂ (run fuel f)
