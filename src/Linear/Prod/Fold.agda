{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Folds over product shapes in a monoid (M, ∙, ε): the laws a reduction
-- with a unit needs, e.g. max with −∞.
--
--   fold-ε    : folding ε everywhere gives ε
--   fold-pick : folding f masked to the single position t gives f t
--   fold-π₁   : folding over S ⊗ U, masked to the fibre of t under the
--               first projection, is folding over U at (t , –)
--
-- Only the monoid laws are used (no commutativity or idempotence), so
-- these hold for max with −∞ and for any other monoidal reduction.
------------------------------------------------------------------------

open import Algebra.Bundles using (Monoid)

module Linear.Prod.Fold {c ℓ} (M : Monoid c ℓ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Linear.Prod
open import Linear.Index as I using (π₁ⁱ; ⟦⟧-π₁)

open Monoid M renaming (Carrier to C)

private
  finF : ∀ n → (Fin n → C) → C
  finF = foldFin ε _∙_

  fold : ∀ S → (P S → C) → C
  fold = foldᴾ ε _∙_

  mask : Bool → C → C
  mask b x = if b then x else ε

------------------------------------------------------------------------
-- Congruence and ε

foldFin-cong≈ : ∀ n {f g : Fin n → C} → (∀ i → f i ≈ g i) → finF n f ≈ finF n g
foldFin-cong≈ zero    q = refl
foldFin-cong≈ (suc n) q = ∙-cong (q zero) (foldFin-cong≈ n (λ i → q (suc i)))

foldᴾ-cong≈ : ∀ S {f g : P S → C} → (∀ p → f p ≈ g p) → fold S f ≈ fold S g
foldᴾ-cong≈ 𝟏       q = q tt
foldᴾ-cong≈ (ι n)   q = foldFin-cong≈ n q
foldᴾ-cong≈ (S ⊗ T) q = foldᴾ-cong≈ S (λ s → foldᴾ-cong≈ T (λ t → q (s , t)))

fold-ε : ∀ S {f : P S → C} → (∀ p → f p ≈ ε) → fold S f ≈ ε
fold-ε 𝟏       q = q tt
fold-ε (ι n)   q = finε n q
  where
  finε : ∀ n {f : Fin n → C} → (∀ i → f i ≈ ε) → finF n f ≈ ε
  finε zero    q = refl
  finε (suc n) q = trans (∙-cong (q zero) (finε n (λ i → q (suc i)))) (identityˡ ε)
fold-ε (S ⊗ T) q = fold-ε S (λ s → fold-ε T (λ t → q (s , t)))

-- A fold masked by a constant test.
fold-mask : ∀ S b (f : P S → C) → fold S (λ p → mask b (f p)) ≈ mask b (fold S f)
fold-mask S true  f = refl
fold-mask S false f = fold-ε S (λ _ → refl)

------------------------------------------------------------------------
-- Picking out one position

fold-pick : ∀ S (t : P S) (f : P S → C) → fold S (λ p → mask (eqᴾ S t p) (f p)) ≈ f t
fold-pick 𝟏       tt      f = refl
fold-pick (ι n)   i       f = finPick n i f
  where
  finPick : ∀ n (i : Fin n) (f : Fin n → C) → finF n (λ j → mask (eqᴾ (ι n) i j) (f j)) ≈ f i
  finPick (suc n) zero    f =
    trans (∙-cong refl (fold-ε (ι n) (λ _ → refl))) (identityʳ (f zero))
  finPick (suc n) (suc i) f =
    trans (identityˡ _) (finPick n i (λ j → f (suc j)))
fold-pick (S ⊗ T) (a , b) f = begin
  fold S (λ s → fold T (λ t → mask (eqᴾ S a s ∧ eqᴾ T b t) (f (s , t))))
    ≈⟨ foldᴾ-cong≈ S (λ s → inner s (eqᴾ S a s)) ⟩
  fold S (λ s → mask (eqᴾ S a s) (f (s , b)))
    ≈⟨ fold-pick S a (λ s → f (s , b)) ⟩
  f (a , b)  ∎
  where
  open import Relation.Binary.Reasoning.Setoid setoid
  inner : ∀ s c → fold T (λ t → mask (c ∧ eqᴾ T b t) (f (s , t))) ≈ mask c (f (s , b))
  inner s true  = fold-pick T b (λ t → f (s , t))
  inner s false = fold-ε T (λ _ → refl)

------------------------------------------------------------------------
-- The fibre of the first projection

fold-π₁ : ∀ S U (t : P S) (v : P (S ⊗ U) → C) →
          fold (S ⊗ U) (λ z → mask (eqᴾ S t (I.⟦ π₁ⁱ {S} {U} ⟧ z)) (v z)) ≈ fold U (λ u → v (t , u))
fold-π₁ S U t v = begin
  fold S (λ s → fold U (λ u → mask (eqᴾ S t (I.⟦ π₁ⁱ {S} {U} ⟧ (s , u))) (v (s , u))))
    ≈⟨ reflexive (foldᴾ-cong ε _∙_ S (λ s → foldᴾ-cong ε _∙_ U (λ u →
         ≡.cong (λ q → mask (eqᴾ S t q) (v (s , u))) (⟦⟧-π₁ {S} {U} s u)))) ⟩
  fold S (λ s → fold U (λ u → mask (eqᴾ S t s) (v (s , u))))
    ≈⟨ foldᴾ-cong≈ S (λ s → fold-mask U (eqᴾ S t s) (λ u → v (s , u))) ⟩
  fold S (λ s → mask (eqᴾ S t s) (fold U (λ u → v (s , u))))
    ≈⟨ fold-pick S t (λ s → fold U (λ u → v (s , u))) ⟩
  fold U (λ u → v (t , u))  ∎
  where
  open import Relation.Binary.Reasoning.Setoid setoid
