{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Softplus log (1 + exp x) (UAT.md, phase 7, steps 9 and 10).  For a
-- natural exponential and any logarithm for it (agda-reals' IsLog: a
-- two-sided inverse on the positives, which the compiler's ln is in a
-- lawful model, Semantics.Lawful.LawfulReal.isLog):
--
--   softplus x = log (1 + exp x)
--   softplus-relu-like   ReLULike 1 softplus
--   softplus-uat         IsArchimedean → ∀ d l u → Shallow-UAT softplus d l u
--
-- (Step 9 used agda-reals' constructed logarithm, Exp.Log.Logs, which
-- needs a Cauchy-complete field; only exp (log y) = y and the congruence
-- are used, so step 10 takes any IsLog and no completeness.)
--
-- With t = softplus x, exp t = 1 + exp x, and the bound ∣ t − relu x ∣ ≤ 1
-- is read off the exponential, not the logarithm's inequalities (so log 2
-- ≤ 1 is not used; the sharp constant is log 2):
--   x ≤ 0:  1 ≤ exp t ≤ 2 ≤ exp 1, so 0 ≤ t ≤ 1;
--   0 ≤ x:  exp x ≤ exp t, so x ≤ t; and exp (t − x) = exp t · exp (− x) =
--           exp (− x) + 1 ≤ 2 ≤ exp 1, so t − x ≤ 1.
-- The split on the sign of x is inside a ≤ goal.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Exp.Structures using (IsLog)

module UAT.Act.Softplus
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp)
  {log : (x : A) → 0# < x → A} (isL : IsLog F exp log) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open IsOrderedHeytingField F
open IsNaturalExp N
open IsPseudoOrderedLattice L using (⊔-cong)
open import Data.Real.Abstract.Field.Properties F
  using (0<+0<; -‿anti-≤; +-mono-≤; +-mono-≤ˡ; 0<⇒#0)
open import Data.Real.Abstract.Exp.Properties isExp
  using (exp-pos; exp-mono-≤; exp-reflects-≤; exp-minus; exp-neg-inverse)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-resp-≈; ≤⇒0≤-)
import Data.Real.Abstract.Exp.Log F L N as Log

open import Upstream.Field.Properties F using (≤⇒-≤0)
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

open IsLog isL using (log-cong; exp-log)

private
  0<1+exp : ∀ x → 0# < (1# + exp x)
  0<1+exp x = 0<+0< 0<1 (exp-pos x)

softplus : Op₁ A
softplus x = log (1# + exp x) (0<1+exp x)

softplus-cong : Cong softplus
softplus-cong e = log-cong (+-cong refl (exp-cong e)) _ _

private
  2≤exp1 : (1# + 1#) ≤ exp 1#
  2≤exp1 = 1+≤exp 1#

  -- exp (softplus x) = 1 + exp x
  E : ∀ x → exp (softplus x) ≈ (1# + exp x)
  E x = exp-log (0<1+exp x)

  -- the bounds on t = softplus x
  0≤t : ∀ x → x ≤ 0# → 0# ≤ softplus x
  0≤t x x≤0 = exp-reflects-≤ (≤-respˡ-≈ (sym exp-0)
    (≤-respʳ-≈ (sym (E x)) (≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (<⇒≤ (exp-pos x))))))

  t≤1 : ∀ x → x ≤ 0# → softplus x ≤ 1#
  t≤1 x x≤0 = exp-reflects-≤ (≤-respˡ-≈ (sym (E x))
    (≤-trans (+-mono-≤ˡ 1# (≤-respʳ-≈ exp-0 (exp-mono-≤ x≤0))) 2≤exp1))

  x≤t : ∀ x → x ≤ softplus x
  x≤t x = exp-reflects-≤ (≤-respʳ-≈ (sym (E x))
    (≤-respˡ-≈ (+-identityˡ (exp x)) (+-mono-≤ (exp x) (<⇒≤ 0<1))))

  t-x≤1 : ∀ x → 0# ≤ x → (softplus x - x) ≤ 1#
  t-x≤1 x 0≤x = exp-reflects-≤ (≤-respˡ-≈ (sym ex) (≤-trans bnd 2≤exp1))
    where
    t : A
    t = softplus x

    -- exp (t − x) = exp (− x) + 1
    ex : exp (t - x) ≈ (exp (- x) + 1#)
    ex = trans (exp-minus t x)
         (trans (*-cong (E x) refl)
         (trans (solve 2 (λ e f → (con (+ 1) :+ e) :* f := f :+ e :* f) refl (exp x) (exp (- x)))
                (+-cong refl (exp-neg-inverse x))))

    -x≤0 : (- x) ≤ 0#
    -x≤0 = ≤-respˡ-≈ (+-identityˡ (- x)) (≤⇒-≤0 0≤x)

    bnd : (exp (- x) + 1#) ≤ (1# + 1#)
    bnd = +-mono-≤ 1# (≤-respʳ-≈ exp-0 (exp-mono-≤ -x≤0))

softplus-relu-like : ReLULike 1# softplus
softplus-relu-like x = ¬¬-≤ (≤⊎>-¬¬ x 0#) split
  where
  t : A
  t = softplus x

  neg0 : (- 0#) ≈ 0#
  neg0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

  split : (x ≤ 0# ⊎ 0# < x) → ∣ t - relu x ∣ ≤ 1#
  split (inj₁ x≤0) = ∣∣≤-resp-≈ (sym e) (∣∣≤-intro (t≤1 x x≤0) (≤-trans -t≤0 (<⇒≤ 0<1)))
    where
    e : (t - relu x) ≈ t
    e = trans (+-cong refl (-‿cong (x≤y⇒x⊔y≈y x≤0))) (trans (+-cong refl neg0) (+-identityʳ t))

    -t≤0 : (- t) ≤ 0#
    -t≤0 = ≤-respˡ-≈ (+-identityˡ (- t)) (≤⇒-≤0 (0≤t x x≤0))
  split (inj₂ 0<x) = ∣∣≤-resp-≈ (sym e) (∣∣≤-intro (t-x≤1 x 0≤x) (≤-trans -[t-x]≤0 (<⇒≤ 0<1)))
    where
    0≤x : 0# ≤ x
    0≤x = <⇒≤ 0<x

    e : (t - relu x) ≈ (t - x)
    e = +-cong refl (-‿cong (y≤x⇒x⊔y≈x 0≤x))

    -[t-x]≤0 : (- (t - x)) ≤ 0#
    -[t-x]≤0 = ≤-respˡ-≈ (solve 2 (λ t x → x :- t := :- (t :- x)) refl t x) (≤⇒-≤0 (x≤t x))

softplus-uat : IsArchimedean → ∀ d l u → Shallow-UAT softplus d l u
softplus-uat arch = relu-like-shallow arch softplus softplus-cong softplus-relu-like
