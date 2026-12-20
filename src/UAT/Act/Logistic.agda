{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The logistic function and tanh (UAT.md, phase 7, step 9).  For a
-- natural exponential (agda-reals' IsNaturalExp: 1 + x ≤ exp x):
--
--   logistic x = (1 + exp (− x))⁻¹
--   logistic-sym         logistic x + logistic (− x) ≈ 1
--   logistic-tail        logistic x ≤ 1/[1+ n ] for x ≤ − n
--   logistic-gate        u · logistic (− u) ≤ 1 (for UAT.Act.SiLU)
--   logistic-sigmoidal   Sigmoidal logistic (B = 1, Y n = n)
--   logistic-uat         IsArchimedean → ∀ d l u → Shallow-UAT logistic d l u
--
--   tanh x = 2 logistic (2 x) − 1
--   tanh-uat             IsArchimedean → ∀ d l u → Shallow-UAT tanh d l u,
--                        by UAT.Act.Rescale (a = 2, c = 2, e = −1)
--
-- The tails come from 1 + y ≤ exp y: for x ≤ − n, exp (− x) ≥ 1 + n, so the
-- denominator is at least 1 + n and the inverse at most 1/[1+ n ]
-- (Upstream.Field.Properties.⁻¹-anti-≤).  The upper tail is the lower tail
-- of − x, by the symmetry.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Act.Logistic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)

open IsOrderedHeytingField F
open IsNaturalExp N
open import Data.Real.Abstract.Field.Properties F
  using (0<⇒#0; -‿involutive; 0<⇒0<⁻¹; ⁻¹-inverse; ⁻¹-cong; _⁻¹[_]; 0<+0<; -‿anti-≤; *-mono-≤-nonneg; +-mono-≤ˡ; +-mono-≤)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-neg-inverse)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-suc; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-nonneg; ∣∣≤-resp-≈; ∣-x∣≈∣x∣; *-mono-≤ˡ)

open import Upstream.Field.Properties F using (⁻¹-anti-≤)

open import UAT.Act.Base F L using (Cong; Shallow-UAT)
open import UAT.Act.Sigmoidal F L using (Sigmoidal)
open import UAT.Act.Shallow F L using (sigmoidal-shallow)
open import UAT.Act.Rescale F L using (AffineImage; rescale-uat)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The logistic function

private
  D : A → A
  D x = 1# + exp (- x)

  0<D : ∀ x → 0# < D x
  0<D x = 0<+0< 0<1 (exp-pos (- x))

logistic : Op₁ A
logistic x = D x ⁻¹[ 0<⇒#0 (0<D x) ]

logistic-cong : Cong logistic
logistic-cong {x} {y} e = ⁻¹-cong (+-cong refl (exp-cong (-‿cong e))) _ _

0<logistic : ∀ x → 0# < logistic x
0<logistic x = 0<⇒0<⁻¹ (0<D x) _

logistic-D : ∀ x → (D x * logistic x) ≈ 1#
logistic-D x = ⁻¹-inverse (0<⇒#0 (0<D x))

-- the lower tail: logistic x ≤ 1/[1+ n ] for x ≤ − n
logistic-tail : ∀ n x → x ≤ (- fromℕ n) → logistic x ≤ 1/[1+ n ]
logistic-tail n x x≤ = ⁻¹-anti-≤ (0<⇒#0 (0<fromℕ-suc n)) (0<⇒#0 (0<D x)) (0<fromℕ-suc n) bound
  where
  n≤-x : fromℕ n ≤ (- x)
  n≤-x = ≤-respˡ-≈ (-‿involutive (fromℕ n)) (-‿anti-≤ x≤)

  bound : fromℕ (suc n) ≤ D x
  bound = ≤-trans (+-mono-≤ˡ 1# n≤-x)
          (≤-trans (1+≤exp (- x))
                   (≤-respʳ-≈ (+-comm (exp (- x)) 1#)
                     (≤-respˡ-≈ (+-identityʳ (exp (- x))) (+-mono-≤ˡ (exp (- x)) (<⇒≤ 0<1)))))

-- logistic x + logistic (− x) ≈ 1
logistic-sym : ∀ x → (logistic x + logistic (- x)) ≈ 1#
logistic-sym x =
  trans (+-cong (trans (sym (*-identityʳ s)) (*-cong refl (sym ty)))
                (trans (sym (*-identityʳ r)) (*-cong refl (sym sx))))
  (trans (solve 4 (λ s r E t → s :* (r :* (con (+ 1) :+ t)) :+ r :* (s :* (con (+ 1) :+ E))
                   := (s :* (con (+ 1) :+ E)) :* (r :* (con (+ 1) :+ t)) :+ (s :* r) :* (con (+ 1) :- E :* t))
                 refl s r E t)
         (trans (+-cong (trans (*-cong sx ty) (*-identityˡ 1#))
                        (trans (*-cong refl (trans (+-cong refl (-‿cong et)) (-‿inverseʳ 1#))) (zeroʳ _)))
                (+-identityʳ 1#)))
  where
  s r E t : A
  s = logistic x
  r = logistic (- x)
  E = exp (- x)
  t = exp x

  sx : (s * (1# + E)) ≈ 1#
  sx = trans (*-comm s _) (logistic-D x)

  -- D (− x) = 1 + exp (− − x)
  Dr : D (- x) ≈ (1# + t)
  Dr = +-cong refl (exp-cong (-‿involutive x))

  ty : (r * (1# + t)) ≈ 1#
  ty = trans (*-cong refl (sym Dr)) (trans (*-comm r _) (logistic-D (- x)))

  et : (E * t) ≈ 1#
  et = trans (*-comm E t) (exp-neg-inverse x)

logistic≤1 : ∀ x → logistic x ≤ 1#
logistic≤1 x =
  ≤-trans (≤-respˡ-≈ (*-identityʳ (logistic x)) (*-mono-≤ˡ (<⇒≤ (0<logistic x)) 1≤D))
          (≤-respʳ-≈ (trans (*-comm _ _) (logistic-D x)) ≤-refl)
  where
  1≤D : 1# ≤ D x
  1≤D = ≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (<⇒≤ (exp-pos (- x))))

lo-tail : ∀ n x → x ≤ (- fromℕ n) → ∣ logistic x ∣ ≤ 1/[1+ n ]
lo-tail n x x≤ = ≤-trans (∣∣≤-nonneg (<⇒≤ (0<logistic x))) (logistic-tail n x x≤)

hi-tail : ∀ n x → fromℕ n ≤ x → ∣ logistic x - 1# ∣ ≤ 1/[1+ n ]
hi-tail n x n≤x =
  ∣∣≤-resp-≈ (sym e) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ r)) (lo-tail n (- x) (-‿anti-≤ n≤x)))
  where
  s r : A
  s = logistic x
  r = logistic (- x)

  e : (s - 1#) ≈ (- r)
  e = trans (solve 3 (λ s r o → s :- o := (s :+ r :- o) :+ (:- r)) refl s r 1#)
            (trans (+-cong (trans (+-cong (logistic-sym x) refl) (-‿inverseʳ 1#)) refl) (+-identityˡ (- r)))

logistic-sigmoidal : Sigmoidal logistic
logistic-sigmoidal = record
  { B   = 1#
  ; bdd = λ x → ≤-trans (∣∣≤-nonneg (<⇒≤ (0<logistic x))) (logistic≤1 x)
  ; Y   = fromℕ
  ; lo  = lo-tail
  ; hi  = hi-tail
  }

-- Universality in every dimension.
logistic-uat : IsArchimedean → ∀ d l u → Shallow-UAT logistic d l u
logistic-uat arch = sigmoidal-shallow arch logistic logistic-cong logistic-sigmoidal

-- the tail of the gate: u · logistic (− u) ≤ 1 for u ≥ 0 (D (− u) ≥ u)
logistic-gate : ∀ u → u * logistic (- u) ≤ 1#
logistic-gate u =
  ≤-trans (*-mono-≤-nonneg (<⇒≤ (0<logistic (- u))) u≤D) (≤-respʳ-≈ (logistic-D (- u)) ≤-refl)
  where
  w : A
  w = - (- u)

  u≤D : u ≤ D (- u)
  u≤D = ≤-respˡ-≈ (-‿involutive u)
          (≤-trans (≤-respʳ-≈ (+-comm w 1#) (≤-respˡ-≈ (+-identityʳ w) (+-mono-≤ˡ w (<⇒≤ 0<1))))
          (≤-trans (1+≤exp w)
                   (≤-respʳ-≈ (+-comm (exp w) 1#)
                     (≤-respˡ-≈ (+-identityʳ (exp w)) (+-mono-≤ˡ (exp w) (<⇒≤ 0<1))))))

------------------------------------------------------------------------
-- tanh x = 2 logistic (2 x) − 1

private
  two : A
  two = 1# + 1#

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  half : A
  half = two ⁻¹[ 0<⇒#0 0<two ]

  two-half : (two * half) ≈ 1#
  two-half = ⁻¹-inverse (0<⇒#0 0<two)

tanh : Op₁ A
tanh x = (two * logistic (two * x)) + (- 1#)

tanh-uat : IsArchimedean → ∀ d l u → Shallow-UAT tanh d l u
tanh-uat arch d l u =
  rescale-uat logistic tanh logistic-cong two two (- 1#) half half (λ _ → refl) two-half two-half d
              (logistic-uat arch d l u)
