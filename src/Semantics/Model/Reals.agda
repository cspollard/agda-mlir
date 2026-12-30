{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A lawful model of the scalars (Semantics.Lawful) on any reals that
-- have exp, log, √, sin and cos (agda-reals' abstract structures), so
-- that LawfulReal, LawfulDeriv and LawfulTies hold together.
--
-- One thing is assumed beyond the structures: that < is decidable
-- (`_<?_`).  The laws for [x ≥ y] and select ask for functions that
-- jump at a tie, and no constructive function on the reals does;
-- classically < is decidable.  It is a module parameter, not a
-- postulate.
--
-- Every scalar type is interpreted by the reals.  The operations no law
-- mentions (integer bit operations, casts, the unit of max) are
-- arbitrary.  Unlawful cases of ÷ and log are 0.
--
-- The reals are variables here: Bishop's (Semantics.Model.Bishop) are
-- put in by a module application, so that the type checker never
-- compares concrete real numbers.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Decidable)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Archimedean using (IsArchimedean)
open import Data.Real.Abstract.Exp.Structures using (IsLog)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Semantics.Model.Reals
  {c ℓ ℓ₂} {ℝ : Set c} {_≃_ : Rel ℝ ℓ} {_#_ _<_ : Rel ℝ ℓ₂}
  {_+_ _*_ : Op₂ ℝ} { -_ : Op₁ ℝ} {0ℝ 1ℝ : ℝ} {_⊔_ _⊓_ : Op₂ ℝ}
  (isOrderedHeytingField : IsOrderedHeytingField _≃_ _#_ _+_ _*_ -_ 0ℝ 1ℝ _<_)
  (isPseudoOrderedLattice : IsPseudoOrderedLattice _≃_ _<_ _⊔_ _⊓_)
  (isArchimedean : IsArchimedean isOrderedHeytingField)
  {exp : Op₁ ℝ} (isNaturalExp : IsNaturalExp isOrderedHeytingField exp)
  {log : (x : ℝ) → 0ℝ < x → ℝ} (isLog : IsLog isOrderedHeytingField exp log)
  {√_ : Op₁ ℝ} (isSqrt : IsSqrt isOrderedHeytingField isPseudoOrderedLattice √_)
  {sin cos : Op₁ ℝ} (isTrig : IsTrig isOrderedHeytingField isPseudoOrderedLattice sin cos)
  (_<?_ : Decidable _<_) where

open import Algebra.Bundles using (Semiring)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Bool.Base using (Bool; true; false) renaming (T to True)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (zero)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; isYes)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Lattice.Properties isPseudoOrderedLattice
  using (⊔-lub; ⊔-lub-<)

open import Syntax.Ty using (Scalar; f32)
open import Signature.Arith using (isFloat)
open import Signature.Real using (RealOps; BitOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)
import AD.Full.EndToEnd
import NN.CNN.Deriv
import NN.MLP.Deriv

private
  module F = IsOrderedHeytingField isOrderedHeytingField
  module L = IsPseudoOrderedLattice isPseudoOrderedLattice
  module N = IsNaturalExp isNaturalExp
  module Lg = IsLog isLog
  module Q = IsSqrt isSqrt

Rs : Scalar → Semiring c ℓ
Rs _ = record { isSemiring = IsCommutativeRing.isSemiring F.isCommutativeRing }

private
  -- each operation that branches, with its decision as an argument
  ite : ∀ {p} {P : Set p} → Dec P → ℝ → ℝ → ℝ
  ite (yes _) a b = a
  ite (no _)  a b = b

  ite-yes : ∀ {p} {P : Set p} (d : Dec P) {a b} → P → ite d a b ≃ a
  ite-yes (yes _) p = F.refl
  ite-yes (no ¬p) p = ⊥-elim (¬p p)

  ite-no : ∀ {p} {P : Set p} (d : Dec P) {a b} → ¬ P → ite d a b ≃ b
  ite-no (yes p) ¬p = ⊥-elim (¬p p)
  ite-no (no _)  ¬p = F.refl

  #? : ∀ y → Dec (y # 0ℝ)
  #? y = below (y <? 0ℝ)
    where
    from# = Equivalence.from (F.#⇔<⊎> {y} {0ℝ})
    above : ¬ (y < 0ℝ) → Dec (0ℝ < y) → Dec (y # 0ℝ)
    above _  (yes p) = yes (from# (inj₂ p))
    above ¬n (no ¬p) = no (λ a → sides (Equivalence.to (F.#⇔<⊎> {y} {0ℝ}) a))
      where
      sides : (y < 0ℝ) ⊎ (0ℝ < y) → ⊥
      sides (inj₁ n) = ¬n n
      sides (inj₂ p) = ¬p p
    below : Dec (y < 0ℝ) → Dec (y # 0ℝ)
    below (yes n) = yes (from# (inj₁ n))
    below (no ¬n) = above ¬n (0ℝ <? y)

  quot : ∀ x y → Dec (y # 0ℝ) → ℝ
  quot x y (yes p) = x * proj₁ (F.#⇒invertible p)
  quot x y (no _)  = 0ℝ

  quot-* : ∀ x y (d : Dec (y # 0ℝ)) → y # 0ℝ → (quot x y d * y) ≃ x
  quot-* x y (yes p) _ =
    F.trans (F.*-assoc x i y)
      (F.trans (F.*-cong F.refl (F.trans (F.*-comm i y) (proj₂ (F.#⇒invertible p))))
               (F.*-identityʳ x))
    where i = proj₁ (F.#⇒invertible p)
  quot-* x y (no ¬p) p = ⊥-elim (¬p p)

  ln′ : ∀ x → Dec (0ℝ < x) → ℝ
  ln′ x (yes p) = log x p
  ln′ x (no _)  = 0ℝ

  ln≃log : ∀ x (d : Dec (0ℝ < x)) (p : 0ℝ < x) → ln′ x d ≃ log x p
  ln≃log x (yes q) p = Lg.log-cong F.refl q p
  ln≃log x (no ¬p) p = ⊥-elim (¬p p)

  bitOps : BitOps (λ s → Semiring.rawSemiring (Rs s))
  bitOps = record
    { xorᵇ = λ _ x _ → x ; shrᵇ = λ _ x _ → x ; shlᵇ = λ _ x _ → x ; remᵇ = λ _ x _ → x
    ; uitofpᵇ = λ _ _ x → x
    ; clampᵇ = λ _ _ _ → zero
    }

ops : RealOps (λ s → Semiring.rawSemiring (Rs s))
ops = record
  { _−_     = λ _ x y → x + (- y)
  ; _÷_     = λ _ x y → quot x y (#? y)
  ; _⊔_     = λ _ → _⊔_
  ; _≥ᶜ_    = λ _ x y → ite (x <? y) 0ℝ 1ℝ
  ; selectᶜ = λ _ c x y → ite (c <? 0ℝ) x (ite (0ℝ <? c) x y)
  ; e^      = λ _ → exp
  ; ln      = λ _ x → ln′ x (0ℝ <? x)
  ; -∞      = λ _ → 0ℝ
  ; √       = λ _ → √_
  ; sine    = λ _ → sin
  ; cosine  = λ _ → cos
  ; tanhᶜ   = λ _ x → quot (exp (x + x) + (- 1ℝ)) (exp (x + x) + 1ℝ) (#? (exp (x + x) + 1ℝ))
  ; log1pᶜ  = λ _ x → ln′ (1ℝ + x) (0ℝ <? (1ℝ + x))
  ; expm1ᶜ  = λ _ x → exp x + (- 1ℝ)
  ; absᶜ    = λ _ x → x ⊔ (- x)
  ; erfᶜ    = λ _ _ → 0ℝ
  ; floorᶜ  = λ _ _ → 0ℝ
  ; ceilᶜ   = λ _ _ → 0ℝ
  ; powᶜ    = λ _ x y → exp (y * ln′ x (0ℝ <? x))
  ; atan2ᶜ  = λ _ _ _ → 0ℝ
  ; bits    = bitOps
  }

cops : CmpOps (λ s → Semiring.rawSemiring (Rs s))
cops = record
  { _<ᶜ_   = λ _ x y → ite (x <? y) 1ℝ 0ℝ
  ; castᶜ  = λ _ _ x → x
  ; isTrue = λ c → isYes (0ℝ <? c)
  }

private
  asym : ∀ {x y} → x < y → ¬ (y < x)
  asym p q = F.irrefl F.refl (F.<-trans p q)

-- Every scalar type is the reals, so either float type can be s₀.
law : ∀ s₀ → True (isFloat s₀) → LawfulReal Rs ops s₀ ℓ₂
law s₀ fl₀ = record
  { isFloatˢ = fl₀
  ; _#_ = _#_
  ; _<_ = _<_
  ; -_  = -_
  ; isOrderedHeytingField = isOrderedHeytingField
  ; isLog = record
    { isExp    = Lg.isExp
    ; log-cong = λ {x} {y} e p q →
        F.trans (ln≃log x (0ℝ <? x) p) (F.trans (Lg.log-cong e p q) (F.sym (ln≃log y (0ℝ <? y) q)))
    ; exp-log  = λ {x} p → F.trans (Lg.exp-cong (ln≃log x (0ℝ <? x) p)) (Lg.exp-log p)
    ; log-exp  = λ x p → F.trans (ln≃log (exp x) (0ℝ <? exp x) p) (Lg.log-exp x p)
    }
  ; −-def    = λ x y → F.refl
  ; ÷-def    = λ x {y} p → quot-* x y (#? y) p
  ; exp-≥1+  = N.1+≤exp
  ; ⊔-<      = λ {x} {y} p → F.≤-antisym′ (⊔-lub (F.<⇒≤ p) F.≤-refl) (L.y≤x⊔y x y)
  ; ⊔->      = λ {x} {y} p → F.≤-antisym′ (⊔-lub F.≤-refl (F.<⇒≤ p)) (L.x≤x⊔y x y)
  ; ≥ᶜ-<     = λ {x} {y} p → ite-yes (x <? y) p
  ; ≥ᶜ->     = λ {x} {y} p → ite-no (x <? y) (asym p)
  ; select-< = λ {c} p → ite-yes (c <? 0ℝ) p
  ; select-> = λ {c} {x} p → F.trans (ite-no (c <? 0ℝ) (asym p)) (ite-yes (0ℝ <? c) p)
  ; select-0 = λ {c} e →
      F.trans (ite-no (c <? 0ℝ) (F.irrefl e))
              (ite-no (0ℝ <? c) (F.irrefl (F.sym e)))
  ; √-nonneg = Q.√-nonneg
  ; √-square = Q.√-square
  }

dlaw : ∀ s₀ fl₀ → LawfulDeriv (law s₀ fl₀)
dlaw _ _ = record
  { _∨_ = _⊔_
  ; _∧_ = _⊓_
  ; isLattice     = isPseudoOrderedLattice
  ; isArchimedean = isArchimedean
  ; isTrig        = isTrig
  ; √-cong        = Q.√-cong
  }

ties : ∀ s₀ fl₀ → LawfulTies (law s₀ fl₀)
ties _ _ = record
  { ⊔-lub = ⊔-lub-<
  ; ≥ᶜ-≈  = λ {x} {y} e → ite-no (x <? y) (F.irrefl e)
  ; ⊔-ubˡ = L.x≤x⊔y
  ; ⊔-ubʳ = L.y≤x⊔y
  }

------------------------------------------------------------------------
-- The end-to-end gradient theorem, in this model, at either float type;
-- and the theorem about the MLP training loss (NN.MLP.Deriv).

module Gradient (s₀ : Scalar) (fl₀ : True (isFloat s₀)) (l u : ℝ) (l<u : l < u) =
  AD.Full.EndToEnd Rs ops cops s₀ (law s₀ fl₀) (dlaw s₀ fl₀) (ties s₀ fl₀) fl₀ l u l<u

module MLP (l u : ℝ) (l<u : l < u) =
  NN.MLP.Deriv Rs ops cops f32 (law f32 tt) (dlaw f32 tt) (ties f32 tt) tt l u l<u

module CNN (l u : ℝ) (l<u : l < u) =
  NN.CNN.Deriv Rs ops cops f32 (law f32 tt) (dlaw f32 tt) (ties f32 tt) tt l u l<u
