{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Concrete activations in the compiler (UAT.md, phase 7, step 10).
--
-- For each activation of UAT.Act.* that the compiler can express (e^, ln,
-- ÷, −, max, sin, cos, literals), the program (Surface.Derived) is a
-- Body₁ s, and its reference semantics in a lawful model is ≈ the
-- abstract activation:
--
--   logistic-sem, tanh-sem, silu-sem, exp-sem, sin-sem, cos-sem,
--   ...                  sem : v ≈ x → ⟦ f ⟧ (v , tt) ≈ σ x
--
-- (UAT.Link.ActMLP.Act's hypothesis), and by UAT.Link.ActMLP and the
-- universality of step 9, `<name>-uat-mlp`: NN.Layer's two-layer
-- networks  dense ⊳ actᵗ f ▹ dense  are universal on every box, in
-- every dimension.
--
-- The program's ÷ divides only away from 0 (÷-def), − is + − (−-def),
-- and its literals are 0, 1, 1 + 1 up to ≈ (fromℕ).  Where the program
-- is not the abstract formula (tanh, softplus) the equality is proved
-- from the field and exp/ln laws.  Model: LawfulReal and LawfulDeriv, and
-- LawfulTies for the activations that use max.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies; ⊔≈∨)

module UAT.Link.Activations
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation.Core using (DoubleNegation)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Level using (lift)
open import Algebra.Bundles using (CommutativeRing)

open import Signature.Linalg using (module Reference)
open import Surface.Linalg using (Body₁; body₁; exp; sin; cos)
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)
import Surface.Derived as D
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField; _#_; _<_; -_; isNaturalExp; isLog; −-def; ÷-def)
open LawfulDeriv dlaw using (_∨_; _∧_; isLattice; isArchimedean; isTrig)
open Semiring (Rs s) using (Carrier; 0#; 1#; _≈_; _+_; _*_)
private module O = RealOps ops

F = isOrderedHeytingField
L = isLattice
NE = isNaturalExp

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (0<⇒#0; 0<+0<; _⁻¹[_]; ⁻¹-inverse; ⁻¹-cong; inverse-unique; -‿involutive)
open IsNaturalExp NE using (isExp; exp-cong; exp-0; exp-+)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-neg-inverse; exp-injective)
open import Data.Real.Abstract.Exp.Structures using (IsLog)
open import Data.Real.Abstract.Field.Abs F L using (≤⇒0≤-)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)
open IsTrig isTrig using (sin-cong; cos-cong)
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong)
open import Data.Real.Abstract.Field.Lattice F L using (-‿⊔)

open import UAT.Base F L using (Universal; IsUniformlyContinuousᴮ)
open import UAT.Act.Base F L using (Shallow-UAT)
import UAT.Act.Logistic F L NE as Lg
import UAT.Act.SiLU F L NE as Si
import UAT.Act.Piecewise F L as Pw
import UAT.Act.ELU F L NE as El
import UAT.Act.Softplus F L NE isLog as Sp
import UAT.Act.ExpSmooth F L NE as Ex
import UAT.Act.SinSmooth F L isTrig as Sn
import UAT.Link.ActMLP Rs ops s law dlaw as M
import UAT.Link.ActDeep Rs ops s law dlaw as DP
import UAT.Act.Transfer F L as Tr
open import Data.Nat.Logarithm using (⌈log₂_⌉)

private
  CR : CommutativeRing k ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The program's arithmetic: literals, −, ÷

private
  two : Carrier
  two = 1# + 1#

  lit1 : fromℕ s 1 ≈ 1#
  lit1 = trans (+-cong refl (+-identityˡ 0#)) (+-identityʳ 1#)

  lit2 : fromℕ s 2 ≈ two
  lit2 = +-cong (+-identityʳ 1#) (+-identityʳ 1#)

  -- 0 − v is − x
  neg-sem : ∀ {v x} → v ≈ x → O._−_ s (fromℕ s 0) v ≈ - x
  neg-sem e = trans (−-def _ _) (trans (+-cong refl (-‿cong e)) (+-identityˡ _))

  -- a ÷ y is a · z⁻¹ for y ≈ z # 0
  ÷-inv : ∀ {a y z} → y ≈ z → (p : z # 0#) → O._÷_ s a y ≈ (a * (z ⁻¹[ p ]))
  ÷-inv {a} {y} {z} yz p =
    trans (sym (*-identityʳ q))
   (trans (*-cong refl (sym (⁻¹-inverse p)))
   (trans (sym (*-assoc q z (z ⁻¹[ p ])))
          (*-cong (trans (*-cong refl (sym yz)) (÷-def a (#-respˡ-≈ (sym yz) p))) refl)))
    where q = O._÷_ s a y

  0<1+exp : ∀ x → 0# < (1# + O.e^ s x)
  0<1+exp x = 0<+0< 0<1 (exp-pos x)

------------------------------------------------------------------------
-- exp, sin, cos

expB sinB cosB : Body₁ s
expB a = exp {fl = isFloatˢ} a
sinB a = sin {fl = isFloatˢ} a
cosB a = cos {fl = isFloatˢ} a

exp-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ expB ⟧ (v , lift _) ≈ O.e^ s x
exp-sem = exp-cong

sin-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ sinB ⟧ (v , lift _) ≈ O.sine s x
sin-sem = sin-cong

cos-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ cosB ⟧ (v , lift _) ≈ O.cosine s x
cos-sem = cos-cong

module ExpNet = M.Act expB (O.e^ s) exp-sem
module SinNet = M.Act sinB (O.sine s) sin-sem
module CosNet = M.Act cosB (O.cosine s) cos-sem

-- Universality of the two-layer networks  dense ⊳ actᵗ f ▹ dense, in every
-- dimension, with the activation e^, sin, cos.
exp-uat-mlp : ∀ d l u → Universal d (ExpNet.MLP d) ExpNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
exp-uat-mlp d l u = ExpNet.mlp-universal d l u (Ex.exp-uat isArchimedean d l u)

sin-uat-mlp : ∀ d l u → Universal d (SinNet.MLP d) SinNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
sin-uat-mlp d l u = SinNet.mlp-universal d l u (Sn.sin-uat isArchimedean d l u)

cos-uat-mlp : ∀ d l u → Universal d (CosNet.MLP d) CosNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
cos-uat-mlp d l u = CosNet.mlp-universal d l u (Sn.cos-uat isArchimedean d l u)

------------------------------------------------------------------------
-- logistic, tanh, SiLU

logisticB tanhB siluB : Body₁ s
logisticB a = D.logistic s isFloatˢ a
tanhB a = D.tanh s isFloatˢ a
siluB a = D.silu s isFloatˢ a

logistic-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ logisticB ⟧ (v , lift _) ≈ Lg.logistic x
logistic-sem {v} {x} e =
  trans (÷-inv (+-cong lit1 (exp-cong (neg-sem e))) (0<⇒#0 (0<1+exp (- x))))
 (trans (*-cong lit1 refl)
 (trans (*-identityˡ _)
        (⁻¹-cong refl _ _)))

-- 1 − 2 / (t + 1) = 2 q − 1 for q = 1 / (1 + e), t e = 1.
tanh-alg : ∀ p q t e → ((t + 1#) * p) ≈ 1# → ((1# + e) * q) ≈ 1# → (t * e) ≈ 1# →
           (1# + - (two * p)) ≈ ((two * q) + - 1#)
tanh-alg p q t e hp hq het =
  trans (solve 1 (λ p → con (+ 1) :+ :- ((con (+ 1) :+ con (+ 1)) :* p)
                      := (((con (+ 1) :+ con (+ 1)) :* con (+ 1)) :+ :- ((con (+ 1) :+ con (+ 1)) :* p)) :+ :- con (+ 1))
                refl p)
 (trans (+-cong (+-cong (*-cong refl (sym hp)) refl) refl)
 (trans (solve 2 (λ p t → (((con (+ 1) :+ con (+ 1)) :* ((t :+ con (+ 1)) :* p)) :+ :- ((con (+ 1) :+ con (+ 1)) :* p)) :+ :- con (+ 1)
                        := ((con (+ 1) :+ con (+ 1)) :* (p :* t)) :+ :- con (+ 1))
                refl p t)
        (+-cong (*-cong refl (sym q≈pt)) refl)))
  where
  q≈pt : q ≈ (p * t)
  q≈pt = inverse-unique {1# + e} {q} {p * t} hq
    (trans (solve 3 (λ e p t → (con (+ 1) :+ e) :* (p :* t) := p :* (t :+ t :* e)) refl e p t)
    (trans (*-cong refl (+-cong refl het))
    (trans (*-comm p (t + 1#)) hp)))

tanh-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ tanhB ⟧ (v , lift _) ≈ Lg.tanh x
tanh-sem {v} {x} e =
  trans (−-def _ _)
 (trans (+-cong lit1 (-‿cong (trans (÷-inv (+-cong (exp-cong (*-cong lit2 e)) lit1) pp)
                                     (*-cong lit2 refl))))
        (tanh-alg p q t E (⁻¹-inverse pp) (Lg.logistic-D (two * x)) (exp-neg-inverse (two * x))))
  where
  t = O.e^ s (two * x)
  E = O.e^ s (- (two * x))
  pp : (t + 1#) # 0#
  pp = 0<⇒#0 (0<+0< (exp-pos (two * x)) 0<1)
  p = (t + 1#) ⁻¹[ pp ]
  q = Lg.logistic (two * x)

silu-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ siluB ⟧ (v , lift _) ≈ Si.silu x
silu-sem e = *-cong e (logistic-sem e)

module LogisticNet = M.Act logisticB Lg.logistic logistic-sem
module TanhNet = M.Act tanhB Lg.tanh tanh-sem
module SiluNet = M.Act siluB Si.silu silu-sem

logistic-uat-mlp : ∀ d l u → Universal d (LogisticNet.MLP d) LogisticNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
logistic-uat-mlp d l u = LogisticNet.mlp-universal d l u (Lg.logistic-uat isArchimedean d l u)

tanh-uat-mlp : ∀ d l u → Universal d (TanhNet.MLP d) TanhNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
tanh-uat-mlp d l u = TanhNet.mlp-universal d l u (Lg.tanh-uat isArchimedean d l u)

silu-uat-mlp : ∀ d l u → Universal d (SiluNet.MLP d) SiluNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
silu-uat-mlp d l u = SiluNet.mlp-universal d l u (Si.silu-uat isArchimedean d l u)

------------------------------------------------------------------------
-- max and min (− max (− x) (− y)), with ties

private
  max-sem : ∀ {a b x y} → a ≈ x → b ≈ y → O._⊔_ s a b ≈ (x ∨ y)
  max-sem ea eb = trans (⊔≈∨ dlaw ties _ _) (⊔-cong ea eb)

  min-sem : ∀ {a b x y} → a ≈ x → b ≈ y →
            O._−_ s (fromℕ s 0) (O._⊔_ s (O._−_ s (fromℕ s 0) a) (O._−_ s (fromℕ s 0) b)) ≈ (x ∧ y)
  min-sem ea eb =
    trans (neg-sem (max-sem (neg-sem ea) (neg-sem eb)))
   (trans (-‿⊔ (- _) (- _))
          (⊓-cong (-‿involutive _) (-‿involutive _)))

------------------------------------------------------------------------
-- The clamp, leaky ReLU, ELU

hardSigmoidB : Body₁ s
hardSigmoidB a = D.hardSigmoid s isFloatˢ a

hardSigmoid-sem : ∀ {v x} → v ≈ x →
  Ar.⟦ body₁ hardSigmoidB ⟧ (v , lift _) ≈ Pw.hardSigmoid x
hardSigmoid-sem e = min-sem (max-sem e refl) lit1

module HardSigmoidNet = M.Act hardSigmoidB Pw.hardSigmoid hardSigmoid-sem

hardSigmoid-uat-mlp : ∀ d l u →
  Universal d (HardSigmoidNet.MLP d) HardSigmoidNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
hardSigmoid-uat-mlp d l u = HardSigmoidNet.mlp-universal d l u (Pw.hardSigmoid-uat isArchimedean d l u)

-- The slope p / q, as the program computes it.
slope : ℕ → ℕ → Carrier
slope p q = O._÷_ s (fromℕ s p) (fromℕ s q)

leakyB : ℕ → ℕ → Body₁ s
leakyB p q a = D.leakyReLU s isFloatˢ p q a

leaky-sem : ∀ p q {v x} → v ≈ x →
  Ar.⟦ body₁ (leakyB p q) ⟧ (v , lift _) ≈ Pw.leakyReLU (slope p q) x
leaky-sem p q e = max-sem (*-cong refl e) e

module LeakyNet p q = M.Act (leakyB p q) (Pw.leakyReLU (slope p q)) (leaky-sem p q)

-- For 0 ≤ p / q < 1 (as computed by the model).
leaky-uat-mlp : ∀ p q → 0# ≤ slope p q → slope p q < 1# → ∀ d l u →
  Universal d (LeakyNet.MLP p q d) (LeakyNet.⟦_⟧ᵐ p q) l u (IsUniformlyContinuousᴮ d l u)
leaky-uat-mlp p q 0≤α α<1 d l u =
  LeakyNet.mlp-universal p q d l u (Pw.leakyReLU-uat isArchimedean 0≤α α<1 d l u)

eluB : ℕ → ℕ → Body₁ s
eluB p q a = D.elu s isFloatˢ p q a

elu-sem : ∀ p q {v x} → v ≈ x →
  Ar.⟦ body₁ (eluB p q) ⟧ (v , lift _) ≈ El.elu (slope p q) x
elu-sem p q e =
  +-cong (max-sem e refl)
         (*-cong refl (trans (−-def _ _) (+-cong (exp-cong (min-sem e refl)) (-‿cong lit1))))

module EluNet p q = M.Act (eluB p q) (El.elu (slope p q)) (elu-sem p q)

elu-uat-mlp : ∀ p q → 0# ≤ slope p q → ∀ d l u →
  Universal d (EluNet.MLP p q d) (EluNet.⟦_⟧ᵐ p q) l u (IsUniformlyContinuousᴮ d l u)
elu-uat-mlp p q 0≤α d l u = EluNet.mlp-universal p q d l u (El.elu-uat isArchimedean 0≤α d l u)

------------------------------------------------------------------------
-- Softplus, as max (x, 0) + ln (1 + exp (− ∣ x ∣))

softplusB : Body₁ s
softplusB a = D.softplus s isFloatˢ a

private
  -- ≈ is stable under double negation (it is ≤ both ways)
  ¬¬-≈ : ∀ {p} {P : Set p} {x y} → DoubleNegation P → (P → x ≈ y) → x ≈ y
  ¬¬-≈ nn f = ≤-antisym (¬¬-≤ nn (λ q → ≤-respʳ-≈ (f q) ≤-refl))
                        (¬¬-≤ nn (λ q → ≤-respʳ-≈ (sym (f q)) ≤-refl))

  -- exp (max (v, 0)) · (1 + exp (− ∣ v ∣)) = 1 + exp x, for v ≈ x: both
  -- sides are exp x + 1 (x ≥ 0) or 1 + exp x (x ≤ 0)
  softplus-core : ∀ {v x} → v ≈ x →
    (O.e^ s (O._⊔_ s v (fromℕ s 0)) *
     (fromℕ s 1 + O.e^ s (O._−_ s (fromℕ s 0) (O._⊔_ s v (O._−_ s (fromℕ s 0) v)))))
    ≈ (1# + O.e^ s x)
  softplus-core {v} {x} e = ¬¬-≈ (≤⊎>-¬¬ x 0#) split
    where
    nv : O._−_ s (fromℕ s 0) v ≈ - v
    nv = neg-sem refl

    split : (x ≤ 0# ⊎ 0# < x) → _
    split (inj₁ x≤0) =
      trans (*-cong (trans (exp-cong M≈0) exp-0) (+-cong lit1 (exp-cong (trans (neg-sem A≈-x) (-‿involutive x)))))
            (*-identityˡ _)
      where
      v≤0 : v ≤ 0#
      v≤0 = ≤-respˡ-≈ (sym e) x≤0

      M≈0 : O._⊔_ s v (fromℕ s 0) ≈ 0#
      M≈0 = trans (max-sem refl refl) (x≤y⇒x⊔y≈y v≤0)

      v≤-v : v ≤ (- v)
      v≤-v = ≤-trans v≤0 (≤-respʳ-≈ (+-identityˡ (- v)) (≤⇒0≤- v≤0))

      A≈-x : O._⊔_ s v (O._−_ s (fromℕ s 0) v) ≈ (- x)
      A≈-x = trans (max-sem refl nv) (trans (x≤y⇒x⊔y≈y v≤-v) (-‿cong e))
    split (inj₂ 0<x) =
      trans (*-cong (exp-cong M≈x) (+-cong lit1 (exp-cong (neg-sem A≈x))))
     (trans (solve 2 (λ a b → a :* (con (+ 1) :+ b) := a :+ a :* b) refl (O.e^ s x) (O.e^ s (- x)))
     (trans (+-cong refl (exp-neg-inverse x)) (+-comm _ 1#)))
      where
      0≤v : 0# ≤ v
      0≤v = ≤-respʳ-≈ (sym e) (<⇒≤ 0<x)

      M≈x : O._⊔_ s v (fromℕ s 0) ≈ x
      M≈x = trans (max-sem refl refl) (trans (y≤x⇒x⊔y≈x 0≤v) e)

      -v≤v : (- v) ≤ v
      -v≤v = ≤-trans (≤-respˡ-≈ (+-identityˡ (- v)) (≤⇒-≤0 0≤v)) 0≤v

      A≈x : O._⊔_ s v (O._−_ s (fromℕ s 0) v) ≈ x
      A≈x = trans (max-sem refl nv) (trans (y≤x⇒x⊔y≈x -v≤v) e)

softplus-sem : ∀ {v x} → v ≈ x →
  Ar.⟦ body₁ softplusB ⟧ (v , lift _) ≈ Sp.softplus x
softplus-sem {v} {x} e =
  exp-injective
    (trans (exp-+ _ _)
    (trans (*-cong refl (IsLog.exp-log isLog (<-respʳ-≈ (+-cong (sym lit1) refl) (0<1+exp _))))
    (trans (softplus-core e)
           (sym (IsLog.exp-log isLog (0<1+exp x))))))

module SoftplusNet = M.Act softplusB Sp.softplus softplus-sem

softplus-uat-mlp : ∀ d l u →
  Universal d (SoftplusNet.MLP d) SoftplusNet.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
softplus-uat-mlp d l u = SoftplusNet.mlp-universal d l u (Sp.softplus-uat isArchimedean d l u)

------------------------------------------------------------------------
-- Deep networks: ⌈log₂ (d + 1)⌉ + 1 hidden layers (UAT.Act.Transfer)
--
-- The depth-logarithmic universality of step 2 holds for every σ that
-- respects ≈ and has shallow σ-networks universal in one dimension (they
-- approximate relu on every [−R, R]); the link is UAT.Link.ActDeep.

deep-log : ∀ f σ (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _) ≈ σ x) →
  (∀ {x y} → x ≈ y → σ x ≈ σ y) → (∀ l u → Shallow-UAT σ 1 l u) → ∀ d l u →
  Universal d (DP.Act.DeepMLP f σ sem d (ℕ.suc ⌈log₂ ℕ.suc d ⌉)) (DP.Act.⟦_⟧ᴰ f σ sem) l u
            (IsUniformlyContinuousᴮ d l u)
deep-log f σ sem cσ sh1 d l u =
  DP.Act.deep-universal f σ sem d (ℕ.suc ⌈log₂ ℕ.suc d ⌉) l u
    (Tr.deep-uat-log σ cσ isArchimedean (Tr.approxReLU σ sh1) d l u)

private
  tanh-cong : ∀ {x y} → x ≈ y → Lg.tanh x ≈ Lg.tanh y
  tanh-cong e = +-cong (*-cong refl (Lg.logistic-cong (*-cong refl e))) refl

  silu-cong : ∀ {x y} → x ≈ y → Si.silu x ≈ Si.silu y
  silu-cong e = *-cong e (Lg.logistic-cong e)

logistic-uat-deep : ∀ d l u → _
logistic-uat-deep = deep-log logisticB Lg.logistic logistic-sem Lg.logistic-cong
                      (Lg.logistic-uat isArchimedean 1)

tanh-uat-deep : ∀ d l u → _
tanh-uat-deep = deep-log tanhB Lg.tanh tanh-sem tanh-cong (Lg.tanh-uat isArchimedean 1)

silu-uat-deep : ∀ d l u → _
silu-uat-deep = deep-log siluB Si.silu silu-sem silu-cong (Si.silu-uat isArchimedean 1)

exp-uat-deep : ∀ d l u → _
exp-uat-deep = deep-log expB (O.e^ s) exp-sem exp-cong (Ex.exp-uat isArchimedean 1)

sin-uat-deep : ∀ d l u → _
sin-uat-deep = deep-log sinB (O.sine s) sin-sem sin-cong (Sn.sin-uat isArchimedean 1)

cos-uat-deep : ∀ d l u → _
cos-uat-deep = deep-log cosB (O.cosine s) cos-sem cos-cong (Sn.cos-uat isArchimedean 1)

hardSigmoid-uat-deep : ∀ d l u → _
hardSigmoid-uat-deep = deep-log hardSigmoidB Pw.hardSigmoid hardSigmoid-sem Pw.hardSigmoid-cong
                         (Pw.hardSigmoid-uat isArchimedean 1)

softplus-uat-deep : ∀ d l u → _
softplus-uat-deep = deep-log softplusB Sp.softplus softplus-sem Sp.softplus-cong
                      (Sp.softplus-uat isArchimedean 1)

leaky-uat-deep : ∀ p q → 0# ≤ slope p q → slope p q < 1# → ∀ d l u → _
leaky-uat-deep p q 0≤α α<1 =
  deep-log (leakyB p q) (Pw.leakyReLU (slope p q)) (leaky-sem p q) (Pw.leakyReLU-cong (slope p q))
           (Pw.leakyReLU-uat isArchimedean 0≤α α<1 1)

elu-uat-deep : ∀ p q → 0# ≤ slope p q → ∀ d l u → _
elu-uat-deep p q 0≤α =
  deep-log (eluB p q) (El.elu (slope p q)) (elu-sem p q) (El.elu-cong (slope p q))
           (El.elu-uat isArchimedean 0≤α 1)
