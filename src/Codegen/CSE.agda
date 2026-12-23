{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Common-subexpression elimination on SSA blocks.
--
-- Walk the block keeping a table of the ops emitted so far (generator,
-- arguments, results).  An op whose generator and arguments match a
-- table entry is dropped, and its results are renamed to the entry's.
-- Generators are compared by a sound decision procedure for the
-- signature (Syntax.DecEq.Dec₂), arguments by variable.  The pass
-- matches only the equality of the generators' types; their equality
-- is used in the proof alone, so running the pass never evaluates it.
--
-- Soundness: cse c ≈ c, i.e. both unfold to the same dataflow terms,
-- so (Codegen.Correct.Sem-resp-≈) they agree in every model.  The
-- proof is syntactic: a dropped op would have unfolded to exactly the
-- terms its table entry unfolds to.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; Same; agreed; unpack; uip-T; strip)

module Codegen.CSE (Σ : Sig) (eqᴳ : Dec₂ Σ) where

open import Data.List.Base using (List; []; _∷_)
import Data.List.Base as List
open import Data.List.Relation.Unary.All as AllL using () renaming (All to Every; [] to []ᵉ; _∷_ to _∷ᵉ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ-syntax; _,_)
import Data.Product.Base as Prod
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)

open import Syntax.Ty
open import Codegen.Block Σ
open import Codegen.Unfold Σ
open import Codegen.Category Σ using (_≈_)

private
  variable
    X : Ty → Set
    Γ Δ : Ctx
    A B C : Obj

------------------------------------------------------------------------
-- Equality of variables and argument tuples

eqLeaf : ∀ {A t t′} (l : Leaf A t) (l′ : Leaf A t′) →
         Maybe (_≡_ {A = Prod.Σ Ty (Leaf A)} (t , l) (t′ , l′))
eqLeaf here      here       = just refl
eqLeaf (left l)  (left l′)  = eqLeaf l l′ >>= λ { refl → just refl }
eqLeaf (right l) (right l′) = eqLeaf l l′ >>= λ { refl → just refl }
eqLeaf _         _          = nothing

eqVar : ∀ {Γ t t′} (x : Var Γ t) (y : Var Γ t′) →
        Maybe (_≡_ {A = Prod.Σ Ty (Var Γ)} (t , x) (t′ , y))
eqVar (here l)  (here l′) = eqLeaf l l′ >>= λ { refl → just refl }
eqVar (there x) (there y) = eqVar x y >>= λ { refl → just refl }
eqVar _         _         = nothing

eqVals : ∀ {Γ A} (v w : Vals Γ A) → Maybe (v ≡ w)
eqVals ⟨⟩      ⟨⟩      = just refl
eqVals (‵ x)   (‵ y)   = eqVar x y >>= λ e → just (cong ‵_ (strip uip-T e))
eqVals (a , b) (c , d) = eqVals a c >>= λ { refl → eqVals b d >>= λ { refl → just refl } }

------------------------------------------------------------------------
-- The table of emitted ops

record Entry (Δ : Ctx) : Set where
  constructor entry
  field
    {dom cod} : Obj
    gen  : Σ dom cod
    args : Vals Δ dom
    res  : Vals Δ cod

Table : Ctx → Set
Table Δ = List (Entry Δ)

wkE : Entry Δ → Entry (Δ ▷ C)
wkE (entry {A} {B} s x r) = entry s (mapAll there {A} x) (mapAll there {B} r)

private
  -- The first of two answers.
  orElse : ∀ {P : Set} → Maybe P → Maybe P → Maybe P
  orElse (just a) _ = just a
  orElse nothing  m = m

  hit₂ : {x x′ : Vals Δ A} → Maybe (x ≡ x′) → Vals Δ B → Maybe (Vals Δ B)
  hit₂ (just _) r = just r
  hit₂ nothing  _ = nothing

  hit₁ : ∀ {D} {s : Σ A B} {s′ : Σ C D} → Maybe (Same Σ s s′) → Vals Δ A → Vals Δ C → Vals Δ D → Maybe (Vals Δ B)
  hit₁ (just (agreed refl refl _)) x x′ r′ = hit₂ (eqVals x x′) r′
  hit₁ nothing     _ _  _  = nothing

-- The results of an earlier op with this generator and arguments.
hit : Σ A B → Vals Δ A → Entry Δ → Maybe (Vals Δ B)
hit s x (entry s′ x′ r′) = hit₁ (eqᴳ s s′) x x′ r′

find : Σ A B → Vals Δ A → Table Δ → Maybe (Vals Δ B)
find s x []      = nothing
find s x (e ∷ T) = orElse (hit s x e) (find s x T)

------------------------------------------------------------------------
-- The pass

mutual
  cse : Ren Γ Δ → Table Δ → Block Γ C → Block Δ C
  cse {C = C} ρ T (ret v)    = ret (mapAll ρ {C} v)
  cse ρ T (op {A} s x k)     = step ρ T s (mapAll ρ {A} x) k (find s (mapAll ρ {A} x) T)

  step : Ren Γ Δ → Table Δ → Σ A B → Vals Δ A → Block (Γ ▷ B) C → Maybe (Vals Δ B) → Block Δ C
  step ρ T s x k (just r)          = cse (ext ρ r) T k
  step {A = A} {B = B} ρ T s x k nothing =
    op s x (cse (ext (λ v → there (ρ v)) (top B))
                (entry s (mapAll there {A} x) (top B) ∷ List.map wkE T) k)

cseC : Code A B → Code A B
cseC c = cse (λ v → v) [] c

------------------------------------------------------------------------
-- Soundness

-- A table entry is good for τ when its results unfold to its op.
Good : Δ ⇛ Tm X → Entry Δ → Set
Good τ (entry {A} {B} s x r) = mapAll τ {B} r ≡ results B s (mapAll τ {A} x)

private
  orElse-sound : ∀ {P : Set} {Q : P → Set} (m n : Maybe P) {r} →
                 (∀ {r} → m ≡ just r → Q r) → (∀ {r} → n ≡ just r → Q r) → orElse m n ≡ just r → Q r
  orElse-sound (just a) n h₁ h₂ e = h₁ e
  orElse-sound nothing  n h₁ h₂ e = h₂ e

  hit₂-sound : ∀ {τ : Δ ⇛ Tm X} {s : Σ A B} {x x′ : Vals Δ A} {r r′ : Vals Δ B} (m : Maybe (x ≡ x′)) →
               mapAll τ {B} r′ ≡ results B s (mapAll τ {A} x′) →
               hit₂ m r′ ≡ just r → mapAll τ {B} r ≡ results B s (mapAll τ {A} x)
  hit₂-sound (just refl) g refl = g
  hit₂-sound nothing     g ()

  hit₁-sound : ∀ {τ : Δ ⇛ Tm X} {C D} {s : Σ A B} {s′ : Σ C D} {x : Vals Δ A} {x′ r′ r}
               (m : Maybe (Same Σ s s′)) →
               mapAll τ {D} r′ ≡ results D s′ (mapAll τ {C} x′) →
               hit₁ m x x′ r′ ≡ just r → mapAll τ {B} r ≡ results B s (mapAll τ {A} x)
  hit₁-sound {τ = τ} {s = s} {s′} {x} {x′} {r′} {r} (just (agreed refl refl p)) g h = go (unpack p) g h
    where
    go : ∀ {s″} → s ≡ s″ → mapAll τ {_} r′ ≡ results _ s″ (mapAll τ {_} x′) →
         hit₂ (eqVals x x′) r′ ≡ just r → mapAll τ {_} r ≡ results _ s (mapAll τ {_} x)
    go refl = hit₂-sound (eqVals x x′)
  hit₁-sound nothing g ()

hit-sound : ∀ {τ : Δ ⇛ Tm X} (s : Σ A B) (x : Vals Δ A) (e : Entry Δ) {r} → Good τ e →
            hit s x e ≡ just r → mapAll τ {B} r ≡ results B s (mapAll τ {A} x)
hit-sound s x (entry s′ x′ r′) g = hit₁-sound (eqᴳ s s′) g

find-sound : ∀ {τ : Δ ⇛ Tm X} (s : Σ A B) (x : Vals Δ A) (T : Table Δ) {r} → Every (Good τ) T →
             find s x T ≡ just r → mapAll τ {B} r ≡ results B s (mapAll τ {A} x)
find-sound s x []      []ᵉ        ()
find-sound s x (e ∷ T) (g ∷ᵉ gs) eq =
  orElse-sound (hit s x e) (find s x T) (hit-sound s x e g) (find-sound s x T gs) eq

private
  -- Weakening keeps entries good under an extended environment.
  mapAll-there : ∀ (τ : Δ ⇛ Tm X) (R : All (Tm X) B) A (v : Vals Δ A) →
                 mapAll (ext τ R) {A} (mapAll there {A} v) ≡ mapAll τ {A} v
  mapAll-there τ R A v = mapAll-∘ (ext τ R) there A v

  good-wk : ∀ (τ : Δ ⇛ Tm X) (R : All (Tm X) B) (e : Entry Δ) → Good τ e → Good (ext τ R) (wkE e)
  good-wk τ R (entry {A} {C} s x r) g =
    trans (mapAll-there τ R C r) (trans g (cong (results C s) (sym (mapAll-there τ R A x))))

  good-wkAll : ∀ (τ : Δ ⇛ Tm X) (R : All (Tm X) B) (T : Table Δ) →
               Every (Good τ) T → Every (Good (ext τ R)) (List.map wkE T)
  good-wkAll τ R []      []ᵉ       = []ᵉ
  good-wkAll τ R (e ∷ T) (g ∷ᵉ gs) = good-wk τ R e g ∷ᵉ good-wkAll τ R T gs

mutual
  cse-sound : ∀ (ρ : Ren Γ Δ) (T : Table Δ) (τ : Δ ⇛ Tm X) → Every (Good τ) T →
              (b : Block Γ C) → unfold (cse ρ T b) τ ≡ unfold b (λ v → τ (ρ v))
  cse-sound {C = C} ρ T τ gs (ret v) = mapAll-∘ τ ρ C v
  cse-sound ρ T τ gs (op {A} s x k) =
    step-sound ρ T τ gs s x k (find s (mapAll ρ {A} x) T) refl

  step-sound : ∀ (ρ : Ren Γ Δ) (T : Table Δ) (τ : Δ ⇛ Tm X) → Every (Good τ) T →
               (s : Σ A B) (x : Vals Γ A) (k : Block (Γ ▷ B) C) (m : Maybe (Vals Δ B)) →
               find s (mapAll ρ {A} x) T ≡ m →
               unfold (step ρ T s (mapAll ρ {A} x) k m) τ
                 ≡ unfold k (ext (λ v → τ (ρ v)) (results B s (mapAll (λ v → τ (ρ v)) {A} x)))
  step-sound {A = A} {B = B} ρ T τ gs s x k (just r) eq =
    trans (cse-sound (ext ρ r) T τ gs k) (unfold-cong k pointwise)
    where
    good : mapAll τ {B} r ≡ results B s (mapAll τ {A} (mapAll ρ {A} x))
    good = find-sound s (mapAll ρ {A} x) T gs eq

    pointwise : (λ v → τ (ext ρ r v)) ≗ ext (λ v → τ (ρ v)) (results B s (mapAll (λ v → τ (ρ v)) {A} x))
    pointwise (here l)  =
      trans (sym (lookup-mapAll τ B r l))
     (trans (cong (λ R → lookup R l) good)
            (cong (λ a → lookup (results B s a) l) (mapAll-∘ τ ρ A x)))
    pointwise (there v) = refl
  step-sound {A = A} {B = B} ρ T τ gs s x k nothing eq =
    trans (cse-sound ρ′ T′ τ′ gs′ k) (unfold-cong k pointwise)
    where
    x′ = mapAll ρ {A} x
    R  = results B s (mapAll τ {A} x′)
    τ′ = ext τ R
    ρ′ : Ren (_ ▷ B) (_ ▷ B)
    ρ′ = ext (λ v → there (ρ v)) (top B)
    T′ = entry s (mapAll there {A} x′) (top B) ∷ List.map wkE T

    gs′ : Every (Good τ′) T′
    gs′ = trans (ext-top B τ R) (cong (results B s) (sym (mapAll-there τ R A x′)))
          ∷ᵉ good-wkAll τ R T gs

    pointwise : (λ v → τ′ (ρ′ v)) ≗ ext (λ v → τ (ρ v)) (results B s (mapAll (λ v → τ (ρ v)) {A} x))
    pointwise (here l)  =
      trans (cong τ′ (lookup-tabulate B here l))
            (cong (λ a → lookup (results B s a) l) (mapAll-∘ τ ρ A x))
    pointwise (there v) = refl

-- The theorem: CSE preserves the code, up to ≈.
cseC-sound : (c : Code A B) → cseC c ≈ c
cseC-sound {A} c = cse-sound (λ v → v) [] (inp {A = A} (generic A)) []ᵉ c

------------------------------------------------------------------------
-- In terms of the reference semantics: emitting, then CSE, computes
-- the interpretation of the source morphism, in every Sets model.

module Correct {c} (V : Ty → Set c) where
  import Codegen.Correct Σ V as C
  open import Syntax.Free Σ as F using ()
  open import Codegen.Functor Σ using (emit)
  open import Syntax.Free.Universal Σ C.SetsCC V using (Gens; module Interpret)

  module _ (⟦_⟧ᴳ : Gens) where
    open C.Correct ⟦_⟧ᴳ using (Sem; Sem-resp-≈; correct)
    open Interpret ⟦_⟧ᴳ using (⟦_⟧)

    cse-correct : (f : A F.⇒ B) (w : All V A) → C.toS (Sem (cseC (emit f)) w) ≡ ⟦ f ⟧ (C.toS w)
    cse-correct f w =
      trans (cong C.toS (Sem-resp-≈ {f = cseC (emit f)} {g = emit f} (cseC-sound (emit f)) w)) (correct f w)
