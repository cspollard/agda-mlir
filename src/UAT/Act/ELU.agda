{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ELU (UAT.md, phase 7, step 9), for a natural exponential:
--
--   elu α x = relu x + α (exp (x ⊓ 0) − 1)       (0 ≤ α)
--   elu-relu-like   0 ≤ α → ReLULike α (elu α): the difference to relu is
--                   α (exp (x ⊓ 0) − 1), and 0 < exp (x ⊓ 0) ≤ exp 0 = 1
--   elu-uat         IsArchimedean → 0 ≤ α → ∀ d l u → Shallow-UAT (elu α) d l u
--
-- (no piecewise definition: x ⊓ 0 is x below 0 and 0 above)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Act.ELU
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)

open IsOrderedHeytingField F
open IsNaturalExp N
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; x⊓y≤y)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; *-mono-≤ˡ)
open import Upstream.Field.Properties F using (≤⇒-≤0)

open import UAT.Net.Shallow F L using (relu)
open import UAT.Act.Base F L using (Cong; Shallow-UAT)
open import UAT.Act.ReLULike F L using (ReLULike)
open import UAT.Act.Shallow F L using (relu-like-shallow)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

elu : A → Op₁ A
elu α x = relu x + (α * (exp (x ⊓ 0#) - 1#))

elu-cong : ∀ α → Cong (elu α)
elu-cong α e = +-cong (⊔-cong e refl) (*-cong refl (+-cong (exp-cong (⊓-cong e refl)) refl))

elu-relu-like : ∀ {α} → 0# ≤ α → ReLULike α (elu α)
elu-relu-like {α} 0≤α x = bound
  where
  e : A
  e = exp (x ⊓ 0#)

  e≤1 : e ≤ 1#
  e≤1 = ≤-respʳ-≈ exp-0 (exp-mono-≤ (x⊓y≤y x 0#))

  0≤e : 0# ≤ e
  0≤e = <⇒≤ (exp-pos _)

  -- (relu x + α (e − 1)) − relu x = α (e − 1)
  d : ((elu α x) - relu x) ≈ (α * (e - 1#))
  d = solve 2 (λ r t → (r :+ t) :- r := t) refl (relu x) (α * (e - 1#))

  up : (α * (e - 1#)) ≤ α
  up = ≤-trans (≤-respʳ-≈ (zeroʳ α) (*-mono-≤ˡ 0≤α (≤⇒-≤0 e≤1))) 0≤α

  1-e≤1 : (1# - e) ≤ 1#
  1-e≤1 = ≤-respʳ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (≤-respˡ-≈ (+-identityˡ (- e)) (≤⇒-≤0 0≤e)))

  down : (- (α * (e - 1#))) ≤ α
  down = ≤-respˡ-≈ (solve 2 (λ α e → α :* (con (+ 1) :- e) := :- (α :* (e :- con (+ 1)))) refl α e)
           (≤-respʳ-≈ (*-identityʳ α) (*-mono-≤ˡ 0≤α 1-e≤1))

  bound : ∣ (elu α x) - relu x ∣ ≤ α
  bound = ∣∣≤-resp-≈ (sym d) (∣∣≤-intro up down)

elu-uat : IsArchimedean → ∀ {α} → 0# ≤ α → ∀ d l u → Shallow-UAT (elu α) d l u
elu-uat arch {α} 0≤α = relu-like-shallow arch (elu α) (elu-cong α) (elu-relu-like 0≤α)
