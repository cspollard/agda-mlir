{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Gated activations σ x = x · g x (UAT.md, phase 7, step 9): SiLU, GELU,
-- Mish.  They are within a constant of relu when the gate g is near 0 on
-- the negatives and near 1 on the positives, at the rate x · g x = O(1):
--
--   Gated C g        ∣ x g x ∣ ≤ C for x ≤ 0, ∣ x (1 − g x) ∣ ≤ C for x ≥ 0
--   gated-like       Gated C g → ReLULike C (λ x → x * g x)
--                    (a ¬¬ split on the sign of x inside a ≤ goal)
--
--   SymGate C g      the gate of a distribution function: g respects ≈,
--                    0 ≤ g x, g x + g (− x) ≈ 1, and the tail bound
--                    u g (− u) ≤ C for u ≥ 0
--   symGate-gated    SymGate C g → Gated C g
--   gated-uat, gelu-uat
--                    GELU x = x Φ x, for any Φ with SymGate C Φ:
--                    IsArchimedean → SymGate C Φ → ∀ d l u →
--                    Shallow-UAT (λ x → x * Φ x) d l u
--
-- agda-reals has no erf, so Φ (the standard normal distribution function,
-- for which u Φ(− u) ≤ φ(u) ≤ 0.4) is a parameter with its hypotheses
-- (SymGate); no property of the Gaussian is used beyond them.  SiLU is the
-- instance Φ = logistic (UAT.Act.SiLU), with C = 1.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Gated
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong)
open import Data.Real.Abstract.Field.Properties F using (-‿involutive)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-nonneg; ∣∣≤-resp-≈; ∣-x∣≈∣x∣; ≤⇒0≤-; 0≤*0≤)

open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)

open import UAT.Net.Shallow F L using (relu)
open import UAT.Act.Base F L using (Cong; Shallow-UAT)
open import UAT.Act.ReLULike F L using (ReLULike)
open import UAT.Act.Shallow F L using (relu-like-shallow)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The gated lemma

Gated : A → Op₁ A → Set _
Gated C g = (∀ x → x ≤ 0# → ∣ x * g x ∣ ≤ C) × (∀ x → 0# ≤ x → ∣ x * (1# - g x) ∣ ≤ C)

gated-like : ∀ {C g} → Gated C g → ReLULike C (λ x → x * g x)
gated-like {C} {g} (lo , hi) x =
  ¬¬-≤ (≤⊎>-¬¬ x 0#) split
  where
  split : (x ≤ 0# ⊎ 0# < x) → ∣ (x * g x) - relu x ∣ ≤ C
  split (inj₁ x≤0) = ∣∣≤-resp-≈ e (lo x x≤0)
    where
    e : (x * g x) ≈ ((x * g x) - relu x)
    e = sym (trans (+-cong refl (-‿cong (x≤y⇒x⊔y≈y x≤0)))
           (trans (+-cong refl (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))) (+-identityʳ _)))
  split (inj₂ 0<x) = ∣∣≤-resp-≈ (sym e) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (hi x (<⇒≤ 0<x)))
    where
    e : ((x * g x) - relu x) ≈ (- (x * (1# - g x)))
    e = trans (+-cong refl (-‿cong (y≤x⇒x⊔y≈x (<⇒≤ 0<x))))
              (solve 2 (λ x g → x :* g :- x := :- (x :* (con (+ 1) :- g))) refl x (g x))

------------------------------------------------------------------------
-- Gates that are distribution functions

record SymGate (C : A) (g : Op₁ A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    g-cong    : Cong g
    g-nonneg  : ∀ x → 0# ≤ g x
    g-sym     : ∀ x → (g x + g (- x)) ≈ 1#
    g-tail    : ∀ u → 0# ≤ u → (u * g (- u)) ≤ C

symGate-gated : ∀ {C g} → SymGate C g → Gated C g
symGate-gated {C} {g} G = lo , hi
  where
  open SymGate G

  -- a nonnegative number below C has absolute value below C
  abs≤ : ∀ {p} → 0# ≤ p → p ≤ C → ∣ p ∣ ≤ C
  abs≤ 0≤p p≤C = ≤-trans (∣∣≤-nonneg 0≤p) p≤C

  -- 1 − g x = g (− x)
  1-g : ∀ x → (1# - g x) ≈ g (- x)
  1-g x = trans (+-cong (sym (g-sym x)) refl)
                (solve 2 (λ p q → (p :+ q) :- p := q) refl (g x) (g (- x)))

  hi : ∀ x → 0# ≤ x → ∣ x * (1# - g x) ∣ ≤ C
  hi x 0≤x = ∣∣≤-resp-≈ (*-cong refl (sym (1-g x)))
                        (abs≤ (0≤*0≤ 0≤x (g-nonneg (- x))) (g-tail x 0≤x))

  lo : ∀ x → x ≤ 0# → ∣ x * g x ∣ ≤ C
  lo x x≤0 = ∣∣≤-resp-≈ (sym e) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ p)) (abs≤ 0≤p (g-tail (- x) 0≤u)))
    where
    0≤u : 0# ≤ (- x)
    0≤u = ≤-respʳ-≈ (+-identityˡ (- x)) (≤⇒0≤- x≤0)

    p : A
    p = (- x) * g (- (- x))

    0≤p : 0# ≤ p
    0≤p = 0≤*0≤ 0≤u (g-nonneg _)

    e : (x * g x) ≈ (- p)
    e = sym (trans (-‿cong (*-cong refl (g-cong (-‿involutive x))))
                   (solve 2 (λ x y → :- ((:- x) :* y) := x :* y) refl x (g x)))

gated-uat : IsArchimedean → ∀ {C g} → SymGate C g → ∀ d l u → Shallow-UAT (λ x → x * g x) d l u
gated-uat arch {C} {g} G =
  relu-like-shallow arch (λ x → x * g x) (λ e → *-cong e (SymGate.g-cong G e))
                    (gated-like (symGate-gated G))

-- GELU, for any Φ with the properties of a distribution function.
gelu-uat : IsArchimedean → ∀ {C Φ} → SymGate C Φ → ∀ d l u → Shallow-UAT (λ x → x * Φ x) d l u
gelu-uat = gated-uat
