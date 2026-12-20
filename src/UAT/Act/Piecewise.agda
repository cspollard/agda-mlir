{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Piecewise-linear activations (UAT.md, phase 7, step 9), from the
-- lattice alone.
--
--   hardSigmoid x = (x ⊔ 0) ⊓ 1     the clamp to [0, 1] (no ½ needed; the
--                                   slope-¼ variants are affine images)
--   hardSigmoid-sigmoidal           Sigmoidal hardSigmoid (B = 1, Y n = 1)
--   hardSigmoid-uat                 IsArchimedean → ∀ d l u →
--                                   Shallow-UAT hardSigmoid d l u
--
--   leakyReLU α x = (α x) ⊔ x       0 ≤ α < 1
--   leakyReLU-leaky                 Leaky α (leakyReLU α): leakyReLU α x ≈
--                                   α x + (1 − α) relu x, with no case split:
--                                   a ⊔ b = a + ((b − a) ⊔ 0), and
--                                   ((1 − α) x) ⊔ 0 = (1 − α)(x ⊔ 0)
--   leakyReLU-uat                   IsArchimedean → 0 ≤ α → α < 1 →
--                                   ∀ d l u → Shallow-UAT (leakyReLU α) d l u
--                                   (1 − α² # 0 from α < 1: UAT.Act.ReLULike)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Piecewise
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; y≤x⊔y; x⊓y≤y)
open import Data.Real.Abstract.Field.Properties F
  using (0<⇒#0; -‿anti-≤; x<y⇔0<y-x; *-mono-≤-nonneg; +-mono-≤)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-nonneg; ∣∣≤-resp-≈; *-mono-≤ˡ)

open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Upstream.Field.Lattice F L using (x+[y-x]⊔0; [c*x]⊔0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x; x≤y⇒x⊓y≈x; y≤x⇒x⊓y≈y)

open import UAT.Net.Shallow F L using (relu)
open import UAT.Act.Base F L using (Cong; Shallow-UAT)
open import UAT.Act.ReLULike F L using (Leaky)
open import UAT.Act.Sigmoidal F L using (Sigmoidal)
open import UAT.Act.Shallow F L using (sigmoidal-shallow; leaky-shallow)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The hard sigmoid

hardSigmoid : Op₁ A
hardSigmoid x = (x ⊔ 0#) ⊓ 1#

hardSigmoid-cong : Cong hardSigmoid
hardSigmoid-cong e = ⊓-cong (⊔-cong e refl) refl

private
  0≤hs : ∀ x → 0# ≤ hardSigmoid x
  0≤hs x = ⊓-glb (y≤x⊔y x 0#) (<⇒≤ 0<1)

  hs≤1 : ∀ x → hardSigmoid x ≤ 1#
  hs≤1 x = x⊓y≤y (x ⊔ 0#) 1#

  -- hardSigmoid is 0 below 0 and 1 above 1
  hs-low : ∀ {x} → x ≤ 0# → hardSigmoid x ≈ 0#
  hs-low x≤0 = trans (⊓-cong (x≤y⇒x⊔y≈y x≤0) refl) (x≤y⇒x⊓y≈x (<⇒≤ 0<1))

  hs-high : ∀ {x} → 1# ≤ x → hardSigmoid x ≈ 1#
  hs-high {x} 1≤x = trans (⊓-cong (y≤x⇒x⊔y≈x (≤-trans (<⇒≤ 0<1) 1≤x)) refl) (y≤x⇒x⊓y≈y 1≤x)

hardSigmoid-sigmoidal : Sigmoidal hardSigmoid
hardSigmoid-sigmoidal = record
  { B   = 1#
  ; bdd = λ x → ≤-trans (∣∣≤-nonneg (0≤hs x)) (hs≤1 x)
  ; Y   = λ _ → 1#
  ; lo  = λ n x x≤-1 → ≈0⇒∣∣≤ (hs-low (≤-trans x≤-1 (≤-trans (-‿anti-≤ (<⇒≤ 0<1)) (≤-respʳ-≈ -0≈0 ≤-refl))))
                              (0≤1/[1+] n)
  ; hi  = λ n x 1≤x → ≈0⇒∣∣≤ (trans (+-cong (hs-high 1≤x) refl) (-‿inverseʳ 1#)) (0≤1/[1+] n)
  }
  where
  -0≈0 : (- 0#) ≈ 0#
  -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

hardSigmoid-uat : IsArchimedean → ∀ d l u → Shallow-UAT hardSigmoid d l u
hardSigmoid-uat arch = sigmoidal-shallow arch hardSigmoid hardSigmoid-cong hardSigmoid-sigmoidal

------------------------------------------------------------------------
-- Leaky ReLU

leakyReLU : A → Op₁ A
leakyReLU α x = (α * x) ⊔ x

leakyReLU-cong : ∀ α → Cong (leakyReLU α)
leakyReLU-cong α e = ⊔-cong (*-cong refl e) e

-- for α ≤ 1
leakyReLU-leaky : ∀ {α} → α ≤ 1# → Leaky α (leakyReLU α)
leakyReLU-leaky {α} α≤1 x =
  trans (sym (x+[y-x]⊔0 (α * x) x))
  (+-cong refl
    (trans (⊔-cong (solve 2 (λ α x → x :- α :* x := (con (+ 1) :- α) :* x) refl α x) refl)
           ([c*x]⊔0 0≤1-α x)))
  where
  0≤1-α : 0# ≤ (1# - α)
  0≤1-α = ≤-respˡ-≈ (-‿inverseʳ α) (+-mono-≤ (- α) α≤1)

-- 0 ≤ α < 1 gives 1 − α² # 0
1-α²#0 : ∀ {α} → 0# ≤ α → α < 1# → (1# - (α * α)) # 0#
1-α²#0 {α} 0≤α α<1 = 0<⇒#0 (Equivalence.to x<y⇔0<y-x α²<1)
  where
  α²≤α : (α * α) ≤ α
  α²≤α = ≤-respʳ-≈ (*-identityʳ α) (≤-respˡ-≈ (*-comm _ _) (*-mono-≤ˡ 0≤α (<⇒≤ α<1)))

  α²<1 : (α * α) < 1#
  α²<1 = ≤-<-trans α²≤α α<1

leakyReLU-uat : IsArchimedean → ∀ {α} → 0# ≤ α → α < 1# →
                ∀ d l u → Shallow-UAT (leakyReLU α) d l u
leakyReLU-uat arch {α} 0≤α α<1 =
  leaky-shallow arch (leakyReLU α) (leakyReLU-cong α) (1-α²#0 0≤α α<1) (leakyReLU-leaky (<⇒≤ α<1))
