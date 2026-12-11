{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Unfolding blocks into terms (op-trees).
--
-- unfold forgets the order, sharing and naming of SSA ops and keeps
-- only the dataflow: each result becomes a tree of generator
-- applications over the inputs.  Two blocks are "the same code" when
-- they unfold equally; this validates α-renaming, dead-code removal,
-- reordering of independent ops and common-subexpression elimination.
--
-- unfold is used only in proofs; it is never run (trees can be
-- exponentially larger than the blocks they come from).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Codegen.Unfold (Σ : Sig) where

open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Syntax.Ty
open import Codegen.Block Σ

------------------------------------------------------------------------
-- Terms over a family X of free variables

data Tm (X : Ty → Set) : Ty → Set where
  var : ∀ {t} → X t → Tm X t
  app : ∀ {A B t} → Σ A B → All (Tm X) A → Leaf B t → Tm X t

private
  variable
    X : Ty → Set
    Γ Δ : Ctx
    A B C : Obj

-- The results of one generator application, as terms.
results : ∀ {A} B → Σ A B → All (Tm X) A → All (Tm X) B
results B s args = tabulate {A = B} (λ l → app s args l)

unfold : Block Γ C → Γ ⇛ Tm X → All (Tm X) C
unfold {C = C} (ret v)    ρ = mapAll ρ {C} v
unfold (op {A} {B} s x k) ρ = unfold k (ext ρ (results B s (mapAll ρ {A} x)))

------------------------------------------------------------------------
-- Pointwise equality of maps out of a context

infix 4 _≗_
_≗_ : ∀ {p} {P : Ty → Set p} → (ρ σ : Γ ⇛ P) → Set p
ρ ≗ σ = ∀ {t} (x : Var _ t) → ρ x ≡ σ x

------------------------------------------------------------------------
-- Lemmas about All

module _ {p q} {P : Ty → Set p} {Q : Ty → Set q} where

  mapAll-cong : {f g : ∀ {t} → P t → Q t} → (∀ {t} (x : P t) → f x ≡ g x) →
                ∀ A (v : All P A) → mapAll f {A} v ≡ mapAll g {A} v
  mapAll-cong e _ ⟨⟩      = refl
  mapAll-cong e _ (‵ x)   = cong ‵_ (e x)
  mapAll-cong e _ (a , b) = cong₂ _,_ (mapAll-cong e _ a) (mapAll-cong e _ b)

  mapAll-∘ : ∀ {r} {R : Ty → Set r} (f : ∀ {t} → Q t → R t) (g : ∀ {t} → P t → Q t) →
             ∀ A (v : All P A) → mapAll f {A} (mapAll g {A} v) ≡ mapAll (λ x → f (g x)) {A} v
  mapAll-∘ f g _ ⟨⟩      = refl
  mapAll-∘ f g _ (‵ x)   = refl
  mapAll-∘ f g _ (a , b) = cong₂ _,_ (mapAll-∘ f g _ a) (mapAll-∘ f g _ b)

  mapAll-tabulate : (f : ∀ {t} → P t → Q t) → ∀ A (g : ∀ {t} → Leaf A t → P t) →
                    mapAll f {A} (tabulate g) ≡ tabulate (λ l → f (g l))
  mapAll-tabulate f 𝟙       g = refl
  mapAll-tabulate f (‵ t)   g = refl
  mapAll-tabulate f (A × B) g =
    cong₂ _,_ (mapAll-tabulate f A (λ l → g (left l))) (mapAll-tabulate f B (λ l → g (right l)))

module _ {p} {P : Ty → Set p} where

  tabulate-lookup : ∀ A (v : All P A) → tabulate {A = A} (lookup v) ≡ v
  tabulate-lookup _ ⟨⟩      = refl
  tabulate-lookup _ (‵ x)   = refl
  tabulate-lookup _ (a , b) = cong₂ _,_ (tabulate-lookup _ a) (tabulate-lookup _ b)

  -- ext ρ v on the top binding gives back v.
  ext-top : ∀ A (ρ : Γ ⇛ P) (v : All P A) → mapAll (ext ρ v) {A} (top A) ≡ v
  ext-top A ρ v = trans (mapAll-tabulate (ext ρ v) A here) (tabulate-lookup A v)

  ext-cong : ∀ {B} {ρ σ : Γ ⇛ P} {v w : All P B} → ρ ≗ σ → v ≡ w → ext ρ v ≗ ext σ w
  ext-cong e refl (here l)  = refl
  ext-cong e refl (there x) = e x

lookup-mapAll : ∀ {p q} {P : Ty → Set p} {Q : Ty → Set q} (f : ∀ {t} → P t → Q t) →
                ∀ A (v : All P A) {t} (l : Leaf A t) → lookup (mapAll f {A} v) l ≡ f (lookup v l)
lookup-mapAll f _ (‵ x)   here      = refl
lookup-mapAll f _ (a , b) (left l)  = lookup-mapAll f _ a l
lookup-mapAll f _ (a , b) (right l) = lookup-mapAll f _ b l

------------------------------------------------------------------------
-- Lemmas about unfold

unfold-cong : (b : Block Γ C) {ρ σ : Γ ⇛ Tm X} → ρ ≗ σ → unfold b ρ ≡ unfold b σ
unfold-cong {C = C} (ret v) e = mapAll-cong e C v
unfold-cong (op {A} {B} s x k) e =
  unfold-cong k (ext-cong e (cong (results B s) (mapAll-cong e A x)))

unfold-ren : (r : Ren Γ Δ) (b : Block Γ C) (ρ : Δ ⇛ Tm X) →
             unfold (ren r b) ρ ≡ unfold b (λ x → ρ (r x))
unfold-ren {C = C} r (ret v) ρ = mapAll-∘ ρ r C v
unfold-ren r (op {A} {B} s x k) ρ =
  trans (unfold-ren (lift r) k _)
        (unfold-cong k λ where
          (here l)  → cong (λ a → lookup (results B s a) l) (mapAll-∘ ρ r A x)
          (there y) → refl)

unfold-seq : (f : Block Γ B) (g : Code B C) (ρ : Γ ⇛ Tm X) →
             unfold (seq f g) ρ ≡ unfold g (ext {B = B} (ε {P = Tm X}) (unfold f ρ))
unfold-seq {Γ = Γ} {B = B} (ret v) g ρ =
  trans (unfold-ren (ext (ε {P = Var Γ}) v) g ρ)
        (unfold-cong g λ where
          (here l) → sym (lookup-mapAll ρ B v l)
          (there ()))
unfold-seq (op s x k) g ρ = unfold-seq k g _

unfold-after : (a : Vals Γ A) (g : Block Γ B) (ρ : Γ ⇛ Tm X) →
               unfold (after {A = A} a g) ρ ≡ (mapAll ρ {A} a , unfold g ρ)
unfold-after a (ret b) ρ = refl
unfold-after {A = A} a (op {A = Y′} {B = Y} s x k) ρ =
  trans (unfold-after {A = A} (mapAll there {A} a) k ρ′)
        (cong (_, unfold k ρ′) (mapAll-∘ ρ′ there A a))
  where ρ′ = ext ρ (results Y s (mapAll ρ {Y′} x))

unfold-pair : (f : Block Γ A) (g : Block Γ B) (ρ : Γ ⇛ Tm X) →
              unfold (pair f g) ρ ≡ (unfold f ρ , unfold g ρ)
unfold-pair (ret a) g ρ = unfold-after a g ρ
unfold-pair (op {A = Y′} {B = Y} s x f) g ρ =
  trans (unfold-pair f (ren there g) ρ′)
        (cong (unfold f ρ′ ,_) (unfold-ren there g ρ′))
  where ρ′ = ext ρ (results Y s (mapAll ρ {Y′} x))

------------------------------------------------------------------------
-- The dataflow meaning of a code morphism

-- Environment binding the inputs of a code morphism.
inp : All (Tm X) A → (∙ ▷ A) ⇛ Tm X
inp {X = X} t = ext (ε {P = Tm X}) t

run : Code A B → All (Tm X) A → All (Tm X) B
run {A = A} f t = unfold f (inp {A = A} t)

run-id : ∀ A (t : All (Tm X) A) → run (idC {A}) t ≡ t
run-id A t = ext-top A ε t

run-seq : (f : Code A B) (g : Code B C) (t : All (Tm X) A) →
          run (seq f g) t ≡ run {A = B} g (run f t)
run-seq {A = A} f g t = unfold-seq f g (inp {A = A} t)

run-pair : (f : Code C A) (g : Code C B) (t : All (Tm X) C) →
           run (pair f g) t ≡ (run f t , run g t)
run-pair {C = C} f g t = unfold-pair f g (inp {A = C} t)

run-π₁ : ∀ A B (t : All (Tm X) (A × B)) → run (π₁C {A} {B}) t ≡ fst t
run-π₁ A B t = cong fst (ext-top (A × B) ε t)

run-π₂ : ∀ A B (t : All (Tm X) (A × B)) → run (π₂C {A} {B}) t ≡ snd t
run-π₂ A B t = cong snd (ext-top (A × B) ε t)

run-gen : ∀ A B (s : Σ A B) (t : All (Tm X) A) → run (genC s) t ≡ results B s t
run-gen A B s t =
  trans (ext-top B (inp {A = A} t) _) (cong (results B s) (ext-top A ε t))

------------------------------------------------------------------------
-- Substitution: Tm is the free monad over Σ, and run is natural in
-- the variables (it commutes with substitution).

module _ {X Y : Ty → Set} (σ : ∀ {t} → X t → Tm Y t) where

  mutual
    bind : ∀ {t} → Tm X t → Tm Y t
    bind (var x)        = σ x
    bind (app s args l) = app s (bindAll args) l

    bindAll : ∀ {A} → All (Tm X) A → All (Tm Y) A
    bindAll ⟨⟩      = ⟨⟩
    bindAll (‵ x)   = ‵ bind x
    bindAll (a , b) = bindAll a , bindAll b

  bindAll-mapAll : ∀ A (v : All (Tm X) A) → bindAll v ≡ mapAll bind {A} v
  bindAll-mapAll _ ⟨⟩      = refl
  bindAll-mapAll _ (‵ x)   = refl
  bindAll-mapAll _ (a , b) = cong₂ _,_ (bindAll-mapAll _ a) (bindAll-mapAll _ b)

lookup-tabulate : ∀ {p} {P : Ty → Set p} A (f : ∀ {t} → Leaf A t → P t) {t} (l : Leaf A t) →
                  lookup (tabulate {A = A} f) l ≡ f l
lookup-tabulate (‵ _)   f here      = refl
lookup-tabulate (A × B) f (left l)  = lookup-tabulate A (λ l → f (left l)) l
lookup-tabulate (A × B) f (right l) = lookup-tabulate B (λ l → f (right l)) l

unfold-bind : ∀ {Y} (b : Block Γ C) (ρ : Γ ⇛ Tm X) (σ : ∀ {t} → X t → Tm Y t) →
              unfold b (λ x → bind σ (ρ x)) ≡ mapAll (bind σ) {C} (unfold b ρ)
unfold-bind {C = C} (ret v) ρ σ = sym (mapAll-∘ (bind σ) ρ C v)
unfold-bind (op {A} {B} s x k) ρ σ =
  trans (unfold-cong k λ where
           (here l)  → trans (lookup-tabulate B _ l)
                       (trans (cong (λ a → app s a l)
                                (trans (sym (mapAll-∘ (bind σ) ρ A x))
                                       (sym (bindAll-mapAll σ A (mapAll ρ x)))))
                              (sym (cong (bind σ) (lookup-tabulate B _ l))))
           (there y) → refl)
        (unfold-bind k (ext ρ (results B s (mapAll ρ x))) σ)

-- The generic input: one variable per leaf.
generic : ∀ A → All (Tm (Leaf A)) A
generic A = tabulate {A = A} var

-- Running on any input is substituting into the run on the generic input.
run-generic : (f : Code A B) (t : All (Tm X) A) →
              run f t ≡ mapAll (bind (lookup t)) {B} (run f (generic A))
run-generic {A = A} f t =
  trans (unfold-cong f λ where
           (here l)  → sym (cong (bind (lookup t)) (lookup-tabulate A var l))
           (there ()))
        (unfold-bind f (inp (generic A)) (lookup t))
