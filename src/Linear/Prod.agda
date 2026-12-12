{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Product shapes: the ⊕-free shapes, which are the shapes of MLIR
-- tensors.  Object-language tensor types are indexed by them
-- (Syntax.Ty), and MLIR sees only `dimsᴾ S : List ℕ`.
------------------------------------------------------------------------

module Linear.Prod where

open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map; allFin)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)

open import Linear.Shape as Sh using (Shape; Pos)

infixr 7 _⊗_

data Prod : Set where
  𝟏   : Prod
  ι   : ℕ → Prod
  _⊗_ : Prod → Prod → Prod

⌜_⌝ : Prod → Shape
⌜ 𝟏 ⌝     = Sh.𝟏
⌜ ι n ⌝   = Sh.ι n
⌜ S ⊗ T ⌝ = ⌜ S ⌝ Sh.⊗ ⌜ T ⌝

P : Prod → Set
P S = Pos ⌜ S ⌝

-- The dimensions MLIR sees (agrees with Linear.Shape.Flat.dims ⌜ S ⌝).
dimsᴾ : Prod → List ℕ
dimsᴾ 𝟏       = []
dimsᴾ (ι n)   = n ∷ []
dimsᴾ (S ⊗ T) = dimsᴾ S ++ dimsᴾ T

-- All positions, in row-major order.
positions : ∀ S → List (P S)
positions 𝟏       = tt ∷ []
positions (ι n)   = allFin n
positions (S ⊗ T) = concatMap (λ p → map (p ,_) (positions T)) (positions S)

-- Decidable equality of positions.
eqᴾ : ∀ S → P S → P S → Bool
eqᴾ 𝟏       _       _       = true
eqᴾ (ι n)   i       j       = toℕ i ≡ᵇ toℕ j
eqᴾ (S ⊗ T) (a , b) (c , d) = eqᴾ S a c ∧ eqᴾ T b d

-- Fold over all positions in row-major order, with unit e (used by
-- reductions that are not sums, e.g. max).
module _ {a} {C : Set a} (e : C) (_⊙_ : C → C → C) where
  foldFin : ∀ n → (Fin n → C) → C
  foldFin zero    f = e
  foldFin (suc n) f = f zero ⊙ foldFin n (λ i → f (suc i))

  foldᴾ : ∀ S → (P S → C) → C
  foldᴾ 𝟏       f = f tt
  foldᴾ (ι n)   f = foldFin n f
  foldᴾ (S ⊗ T) f = foldᴾ S (λ s → foldᴾ T (λ t → f (s , t)))

-- Folds of pointwise-equal functions are equal.
module _ {a} {C : Set a} (e : C) (_⊙_ : C → C → C) where
  open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)

  foldFin-cong : ∀ n {f g : Fin n → C} → (∀ i → f i ≡ g i) → foldFin e _⊙_ n f ≡ foldFin e _⊙_ n g
  foldFin-cong zero    q = refl
  foldFin-cong (suc n) q = cong₂ _⊙_ (q zero) (foldFin-cong n (λ i → q (suc i)))

  foldᴾ-cong : ∀ S {f g : P S → C} → (∀ p → f p ≡ g p) → foldᴾ e _⊙_ S f ≡ foldᴾ e _⊙_ S g
  foldᴾ-cong 𝟏       q = q tt
  foldᴾ-cong (ι n)   q = foldFin-cong n q
  foldᴾ-cong (S ⊗ T) q = foldᴾ-cong S (λ s → foldᴾ-cong T (λ t → q (s , t)))
