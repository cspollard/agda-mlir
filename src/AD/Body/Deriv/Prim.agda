{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivatives of the scalar primitives along paths, at the float type
-- s₀ of a lawful model (Semantics.Lawful: LawfulReal and LawfulDeriv).
--
-- Fix an interval [l, u] with l < u.  A path is a function
-- t ↦ f t on the scalars of s₀, and "Der f f′" is agda-reals' uniform
-- derivative on [l, u] (Data.Real.Abstract.Derivative.Base): f′ is the
-- derivative of f there, with a modulus.  For each primitive this
-- module shows that composing it with differentiable paths gives a
-- differentiable path whose derivative is the primitive's forward
-- derivative (the T of AD.Body.Semantics) along the paths' derivatives:
--
--   add, mul, sub, const     the sum/product rules (no condition)
--   div                      the quotient rule, given that the divisor
--                            is bounded away from 0 on [l, u] (Apart)
--   exp, sin, cos            the chain rule with exp′ = exp (IsNaturalExp),
--                            sin′ = cos, cos′ = − sin (IsTrig)
--   log, sqrt                the chain rule with log′ = 1/x and
--                            √′ = 1/(2√x) on [a, d], given a lower bound
--                            0 < a on the argument (Pos)
--   max, ge                  away from ties, one argument below the other
--                            throughout [l, u] (NoTie): max is then that
--                            argument and [x ≥ y] a constant
--
-- The conditions are uniform on [l, u]: pointwise apartness from 0 is
-- not enough constructively (a positive continuous function on a
-- compact interval need not be bounded away from 0 without the fan
-- theorem), and the quotient and inverse rules of agda-reals ask for
-- the bounds.  Each implies the pointwise domain condition (Def of
-- AD.Body.Semantics) at every point of [l, u] (apart⇒#0, pos⇒0<).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; 0<√)

module AD.Body.Deriv.Prim {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
  {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s₀ : Scalar}
  (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law)
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProps
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.Apartness.Structures using (IsHeytingField)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

private
  module O = RealOps ops
  open LawfulReal law
    using (_#_; _<_; -_; isOrderedHeytingField; −-def; ÷-def; ⊔-<; ⊔->; ≥ᶜ-<; ≥ᶜ->; select-<; select->; select-0;
           isNaturalExp; isLog)
  open LawfulDeriv dlaw using (_∨_; isLattice; isArchimedean; isTrig; √-cong)
  module LR = LawfulReal law

  F = isOrderedHeytingField
  L = isLattice
  arch = isArchimedean

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open Semiring (Rs s₀) using (_≈_; _+_; _*_; 0#; 1#)
open IsOrderedHeytingField F
  using (_≤_; refl; reflexive; sym; trans; setoid; isCommutativeRing;
         *-assoc; *-identityʳ;
         +-cong; *-cong; *-congʳ; *-congˡ; *-comm; -‿cong; +-mono-<; 0<1; +-identityˡ;
         <⇒≤; ≤-refl; ≤-trans; ≤-antisym; <-≤-trans; ≤-<-trans; <-respˡ-≈)
open import Data.Real.Abstract.Field.Properties F using (0<⇒#0; 0<+0<)
open import Upstream.Field.Properties F using (*-cancelʳ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤⇔; 0<∣x∣⇒#0)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open IsPseudoOrderedLattice L using (⊔-cong; x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Root.Structures F L using (IsSqrt)
open import Data.Real.Abstract.Derivative.Base F L public using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Rules F L public
  using (derivative-resp-f; derivative-resp-f′)
open import Data.Real.Abstract.Derivative.Rules F L
  using (derivative-const; derivative-id; derivative-+; derivative-neg)
open import Data.Real.Abstract.Derivative.BoundFree F L
  using (derivative-*′; derivative-/′; derivative-∘′)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒bounded-f)
open import Data.Real.Abstract.Derivative.Exp F L using (exp-derivative)
open import Data.Real.Abstract.Derivative.Trig isTrig using (sin-derivative; cos-derivative)
open import Data.Real.Abstract.Derivative.Elementary.Log F L isNaturalExp isLog using (log-derivative)
open import Data.Real.Abstract.Derivative.Elementary.Root F L using (sqrt-derivative)

private
  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = isCommutativeRing }
  open RingProps (CommutativeRing.ring CR) using (-‿distribˡ-*)

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; _:-_; :-_; _:=_; con)

A : Set c
A = Semiring.Carrier (Rs s₀)

infixl 6 _−_
infixl 7 _÷_
_÷_ _−_ : A → A → A
x ÷ y = O._÷_ s₀ x y
x − y = O._−_ s₀ x y

-- Derivatives on [l, u].
Der : (A → A) → (A → A) → Set (c ⊔ˡ ℓ₂)
Der = IsDerivative l u

In : A → Set ℓ₂
In t = t ∈[ l , u ]

------------------------------------------------------------------------
-- Uniform domain conditions on [l, u]

-- bounded away from 0
Apart : (A → A) → Set (c ⊔ˡ ℓ₂)
Apart g = Σ[ K ∈ ℕ ] (∀ t → In t → 1/[1+ K ] ≤ ∣ g t ∣)

-- bounded below by a positive constant
Pos : (A → A) → Set (c ⊔ˡ ℓ₂)
Pos f = Σ[ a ∈ A ] (0# < a ∧ (∀ t → In t → a ≤ f t))

-- one argument below the other throughout: no tie
NoTie : (A → A) → (A → A) → Set (c ⊔ˡ ℓ₂)
NoTie f g = (∀ t → In t → f t < g t) ⊎ (∀ t → In t → g t < f t)

apart⇒#0 : ∀ {g} → Apart g → ∀ t → In t → g t # 0#
apart⇒#0 (K , lb) t t∈ = 0<∣x∣⇒#0 (<-≤-trans (0<1/[1+] K) (lb t t∈))

pos⇒0< : ∀ {f} → Pos f → ∀ t → In t → 0# < f t
pos⇒0< (a , 0<a , lb) t t∈ = <-≤-trans 0<a (lb t t∈)

------------------------------------------------------------------------
-- Algebra

private
  ÷≈ : ∀ a {y} → y # 0# → a ÷ y ≈ a * (1# ÷ y)
  ÷≈ a {y} y#0 = *-cancelʳ y#0 (trans (÷-def a y#0)
    (sym (trans (*-assoc a _ y) (trans (*-congˡ (÷-def 1# y#0)) (*-identityʳ a)))))

  0−≈ : ∀ a → 0# − a ≈ - a
  0−≈ a = trans (−-def 0# a) (+-identityˡ (- a))

  -- (1 ÷ y) · v ≈ v ÷ y, for y apart from 0
  inv*≈÷ : ∀ v {y} → y # 0# → (1# ÷ y) * v ≈ v ÷ y
  inv*≈÷ v y#0 = trans (*-comm _ v) (sym (÷≈ v y#0))

  x<1+x : ∀ x → x < 1# + x
  x<1+x x = <-respˡ-≈ (+-identityˡ x) (+-mono-< x 0<1)

  -- x ∨ 0 ≈ x for 0 ≤ x
  ∨0 : ∀ {x} → 0# ≤ x → (x ∨ 0#) ≈ x
  ∨0 {x} 0≤x = ≤-antisym (⊔-lub ≤-refl 0≤x) (x≤x⊔y x 0#)

l∈ : In l
l∈ = mk∈ ≤-refl (<⇒≤ l<u)

------------------------------------------------------------------------
-- The chain rule for outer functions differentiable on every interval
-- above a lower bound of the path (all of ℝ, or (0, ∞) for log and √).

private
  range : ∀ {f f′} a → Der f f′ → (∀ t → In t → a ≤ f t) →
          Σ[ d ∈ A ] (a < d ∧ (∀ t → In t → f t ∈[ a , d ]))
  range {f} a Df lo = 1# + fromℕ K , a<d , λ t t∈ → mk∈ (lo t t∈) (≤-trans (up t t∈) (<⇒≤ (x<1+x _)))
    where
    B = derivative⇒bounded-f arch l<u Df
    K = proj₁ B
    up : ∀ t → In t → f t ≤ fromℕ K
    up t t∈ = proj₂ (Equivalence.to ∣∣≤⇔ (proj₂ B t t∈))
    a<d : a < 1# + fromℕ K
    a<d = ≤-<-trans (≤-trans (lo l l∈) (up l l∈)) (x<1+x _)

  lower : ∀ {f f′} → Der f f′ → Σ[ a ∈ A ] (∀ t → In t → a ≤ f t)
  lower {f} Df = - fromℕ (proj₁ B) , λ t t∈ → proj₁ (Equivalence.to ∣∣≤⇔ (proj₂ B t t∈))
    where B = derivative⇒bounded-f arch l<u Df

chainFrom : ∀ {f f′ g g′} a → (∀ t → In t → a ≤ f t) → Der f f′ →
            (∀ {d} → a < d → IsDerivative a d g g′) →
            Der (λ t → g (f t)) (λ t → g′ (f t) * f′ t)
chainFrom a lo Df Dg = derivative-∘′ arch l<u (proj₁ (proj₂ R)) (proj₂ (proj₂ R)) Df (Dg (proj₁ (proj₂ R)))
  where R = range a Df lo

chain : ∀ {f f′ g g′} → Der f f′ → (∀ {a d} → a < d → IsDerivative a d g g′) →
        Der (λ t → g (f t)) (λ t → g′ (f t) * f′ t)
chain Df Dg = chainFrom (proj₁ (lower Df)) (proj₂ (lower Df)) Df Dg

------------------------------------------------------------------------
-- The primitives

d-const : ∀ k → Der (λ _ → k) (λ _ → 0#)
d-const = derivative-const

-- A path constant (propositionally) on [l, u] has derivative 0.
d-constᵉ : ∀ {q} k → (∀ t → In t → q t ≡ k) → Der q (λ _ → 0#)
d-constᵉ k e = derivative-resp-f (λ t t∈ → reflexive (≡.sym (e t t∈))) (derivative-const k)

d-add : ∀ {f f′ g g′} → Der f f′ → Der g g′ →
        Der (λ t → f t + g t) (λ t → f′ t + g′ t)
d-add = derivative-+

d-mul : ∀ {f f′ g g′} → Der f f′ → Der g g′ →
        Der (λ t → f t * g t) (λ t → f′ t * g t + f t * g′ t)
d-mul = derivative-*′ arch l<u

d-sub : ∀ {f f′ g g′} → Der f f′ → Der g g′ →
        Der (λ t → f t − g t) (λ t → f′ t − g′ t)
d-sub {f} {f′} {g} {g′} Df Dg =
  derivative-resp-f (λ t _ → sym (−-def (f t) (g t)))
    (derivative-resp-f′ (λ t _ → sym (−-def (f′ t) (g′ t))) (derivative-+ Df (derivative-neg Dg)))

d-div : ∀ {f f′ g g′} → Apart g → Der f f′ → Der g g′ →
        Der (λ t → f t ÷ g t) (λ t → f′ t ÷ g t − (f t ÷ g t) * (g′ t ÷ g t))
d-div {f} {f′} {g} {g′} ap Df Dg =
  derivative-/′ arch l<u (proj₁ ap) (proj₂ ap) (λ t t∈ → ÷-def (f t) (apart⇒#0 ap t t∈)) h′spec Df Dg
  where
  h′spec : ∀ t → In t → (f′ t ÷ g t − (f t ÷ g t) * (g′ t ÷ g t)) * (g t * g t)
                         ≈ f′ t * g t + - (f t * g′ t)
  h′spec t t∈ =
    trans (*-congʳ (−-def _ _))
      (trans (solve 4 (λ a b c y → (a :+ :- (b :* c)) :* (y :* y)
                                   := (a :* y) :* y :+ :- ((b :* y) :* (c :* y))) refl
                (f′ t ÷ g t) (f t ÷ g t) (g′ t ÷ g t) (g t))
             (+-cong (*-congʳ (÷-def (f′ t) y#0)) (-‿cong (*-cong (÷-def (f t) y#0) (÷-def (g′ t) y#0)))))
    where y#0 = apart⇒#0 ap t t∈

d-max : ∀ {f f′ g g′} → NoTie f g → Der f f′ → Der g g′ →
        Der (λ t → O._⊔_ s₀ (f t) (g t))
            (λ t → O._≥ᶜ_ s₀ (f t) (g t) * f′ t + (g′ t − O._≥ᶜ_ s₀ (f t) (g t) * g′ t))
d-max {f} {f′} {g} {g′} (inj₁ lt) Df Dg =
  derivative-resp-f (λ t t∈ → sym (⊔-< (lt t t∈)))
    (derivative-resp-f′ (λ t t∈ → sym (eq (≥ᶜ-< (lt t t∈)))) Dg)
  where
  eq : ∀ {G v w} → G ≈ 0# → G * v + (w − G * w) ≈ w
  eq {G} {v} {w} G≈0 =
    trans (+-cong (*-congʳ G≈0) (trans (−-def w _) (+-cong refl (-‿cong (*-congʳ G≈0)))))
      (solve 2 (λ v w → con (+ 0) :* v :+ (w :+ :- (con (+ 0) :* w)) := w) refl v w)
d-max {f} {f′} {g} {g′} (inj₂ gt) Df Dg =
  derivative-resp-f (λ t t∈ → sym (⊔-> (gt t t∈)))
    (derivative-resp-f′ (λ t t∈ → sym (eq (≥ᶜ-> (gt t t∈)))) Df)
  where
  eq : ∀ {G v w} → G ≈ 1# → G * v + (w − G * w) ≈ v
  eq {G} {v} {w} G≈1 =
    trans (+-cong (*-congʳ G≈1) (trans (−-def w _) (+-cong refl (-‿cong (*-congʳ G≈1)))))
      (solve 2 (λ v w → con (+ 1) :* v :+ (w :+ :- (con (+ 1) :* w)) := v) refl v w)

-- select away from the switch: the condition keeps a sign, or is 0.
-- m is the mask the tangent uses: one and zero selected by c.
Switched : (A → A) → Set (c ⊔ˡ ℓ₂)
Switched k = NoTie k (λ _ → 0#) ⊎ (∀ t → In t → ¬ (k t # 0#))

d-select : ∀ {one zero k f f′ g g′} → one ≈ 1# → zero ≈ 0# → Switched k →
           Der f f′ → Der g g′ →
           Der (λ t → O.selectᶜ s₀ (k t) (f t) (g t))
               (λ t → O.selectᶜ s₀ (k t) one zero * f′ t +
                      (g′ t − O.selectᶜ s₀ (k t) one zero * g′ t))
d-select {one} {zero} {k} {f} {f′} {g} {g′} one≈ zero≈ sw Df Dg = go sw
  where
  first : ∀ {G v w} → G ≈ 1# → G * v + (w − G * w) ≈ v
  first {G} {v} {w} G≈1 =
    trans (+-cong (*-congʳ G≈1) (trans (−-def w _) (+-cong refl (-‿cong (*-congʳ G≈1)))))
      (solve 2 (λ v w → con (+ 1) :* v :+ (w :+ :- (con (+ 1) :* w)) := v) refl v w)

  second : ∀ {G v w} → G ≈ 0# → G * v + (w − G * w) ≈ w
  second {G} {v} {w} G≈0 =
    trans (+-cong (*-congʳ G≈0) (trans (−-def w _) (+-cong refl (-‿cong (*-congʳ G≈0)))))
      (solve 2 (λ v w → con (+ 0) :* v :+ (w :+ :- (con (+ 0) :* w)) := w) refl v w)

  nonzero : (∀ t → In t → ∀ x y → O.selectᶜ s₀ (k t) x y ≈ x) →
            Der (λ t → O.selectᶜ s₀ (k t) (f t) (g t))
                (λ t → O.selectᶜ s₀ (k t) one zero * f′ t +
                       (g′ t − O.selectᶜ s₀ (k t) one zero * g′ t))
  nonzero pick =
    derivative-resp-f (λ t t∈ → sym (pick t t∈ _ _))
      (derivative-resp-f′ (λ t t∈ → sym (first (trans (pick t t∈ _ _) one≈))) Df)

  go : Switched k → _
  go (inj₁ (inj₁ lt)) = nonzero (λ t t∈ _ _ → select-< (lt t t∈))
  go (inj₁ (inj₂ gt)) = nonzero (λ t t∈ _ _ → select-> (gt t t∈))
  go (inj₂ z) =
    derivative-resp-f (λ t t∈ → sym (select-0 (k≈0 t t∈)))
      (derivative-resp-f′ (λ t t∈ → sym (second (trans (select-0 (k≈0 t t∈)) zero≈))) Dg)
    where k≈0 = λ t t∈ → proj₁ (IsHeytingField.tight (IsOrderedHeytingField.isHeytingField F) (k t) 0#) (z t t∈)

d-ge : ∀ {f g} → NoTie f g → Der (λ t → O._≥ᶜ_ s₀ (f t) (g t)) (λ _ → 0#)
d-ge (inj₁ lt) = derivative-resp-f (λ t t∈ → sym (≥ᶜ-< (lt t t∈))) (derivative-const 0#)
d-ge (inj₂ gt) = derivative-resp-f (λ t t∈ → sym (≥ᶜ-> (gt t t∈))) (derivative-const 1#)

d-exp : ∀ {f f′} → Der f f′ → Der (λ t → O.e^ s₀ (f t)) (λ t → O.e^ s₀ (f t) * f′ t)
d-exp Df = chain Df (λ {a} {d} _ → exp-derivative isNaturalExp arch a d)

d-sin : ∀ {f f′} → Der f f′ → Der (λ t → O.sine s₀ (f t)) (λ t → O.cosine s₀ (f t) * f′ t)
d-sin Df = chain Df (λ {a} {d} _ → sin-derivative arch a d)

d-cos : ∀ {f f′} → Der f f′ →
        Der (λ t → O.cosine s₀ (f t)) (λ t → 0# − O.sine s₀ (f t) * f′ t)
d-cos {f} {f′} Df =
  derivative-resp-f′ (λ t _ → trans (sym (-‿distribˡ-* _ (f′ t))) (sym (0−≈ _)))
    (chain Df (λ {a} {d} _ → cos-derivative arch a d))

private
  -- points of [a, d] with 0 < a are apart from 0
  pos#0 : ∀ {a d x} → 0# < a → x ∈[ a , d ] → x # 0#
  pos#0 0<a x∈ = 0<⇒#0 (<-≤-trans 0<a (_∈[_,_].lo x∈))

  pos0≤ : ∀ {a d x} → 0# < a → x ∈[ a , d ] → 0# ≤ x
  pos0≤ 0<a x∈ = <⇒≤ (<-≤-trans 0<a (_∈[_,_].lo x∈))

d-log : ∀ {f f′} → Pos f → Der f f′ → Der (λ t → O.ln s₀ (f t)) (λ t → f′ t ÷ f t)
d-log {f} {f′} (a , 0<a , lo) Df =
  derivative-resp-f′ (λ t t∈ → inv*≈÷ (f′ t) (0<⇒#0 (pos⇒0< (a , 0<a , lo) t t∈)))
    (chainFrom a lo Df Dlog)
  where
  Dlog : ∀ {d} → a < d → IsDerivative a d (O.ln s₀) (λ x → 1# ÷ x)
  Dlog _ = log-derivative arch 0<a (O.ln s₀) (λ x → 1# ÷ x) (λ x p x∈ → refl)
             (λ x x∈ → ÷-def 1# (pos#0 0<a x∈))

-- √ x = √ (x ∨ 0) for 0 ≤ x, and x ↦ √ (x ∨ 0) is an IsSqrt.
private
  √ᶜ : A → A
  √ᶜ x = O.√ s₀ (x ∨ 0#)

  √ᶜ≈ : ∀ {x} → 0# ≤ x → √ᶜ x ≈ O.√ s₀ x
  √ᶜ≈ 0≤x = √-cong (∨0 0≤x)

  isSqrtᶜ : IsSqrt √ᶜ
  isSqrtᶜ = record
    { √-cong   = λ e → √-cong (⊔-cong e refl)
    ; √-nonneg = λ x → LR.√-nonneg (x ∨ 0#)
    ; √-square = λ {x} 0≤x → trans (LR.√-square (y≤x⊔y x 0#)) (∨0 0≤x)
    ; √-clamp  = λ x → √-cong (sym (∨0 (y≤x⊔y x 0#)))
    }

  √+√#0 : ∀ {x} → 0# < x → O.√ s₀ x + O.√ s₀ x # 0#
  √+√#0 0<x = 0<⇒#0 (0<+0< (0<√ law 0<x) (0<√ law 0<x))

d-sqrt : ∀ {f f′} → Pos f → Der f f′ →
         Der (λ t → O.√ s₀ (f t)) (λ t → f′ t ÷ (O.√ s₀ (f t) + O.√ s₀ (f t)))
d-sqrt {f} {f′} (a , 0<a , lo) Df =
  derivative-resp-f′ (λ t t∈ → inv*≈÷ (f′ t) (√+√#0 (pos⇒0< (a , 0<a , lo) t t∈)))
    (chainFrom a lo Df Dsqrt)
  where
  g′ : A → A
  g′ x = 1# ÷ (O.√ s₀ x + O.√ s₀ x)

  Dsqrt : ∀ {d} → a < d → IsDerivative a d (O.√ s₀) g′
  Dsqrt _ = derivative-resp-f (λ x x∈ → √ᶜ≈ (pos0≤ 0<a x∈))
    (sqrt-derivative arch isSqrtᶜ 0<a g′
      (λ x x∈ → trans (*-congˡ (+-cong (√ᶜ≈ (pos0≤ 0<a x∈)) (√ᶜ≈ (pos0≤ 0<a x∈))))
                      (÷-def 1# (√+√#0 (<-≤-trans 0<a (_∈[_,_].lo x∈))))))

-- The line t ↦ x + t·v has derivative v.
d-line : ∀ x v → Der (λ t → x + t * v) (λ _ → v)
d-line x v = derivative-resp-f′ (λ t _ → solve 2 (λ v t → con (+ 0) :+ (con (+ 1) :* v :+ t :* con (+ 0)) := v) refl v t)
  (derivative-+ (derivative-const x) (derivative-*′ arch l<u derivative-id (derivative-const v)))
