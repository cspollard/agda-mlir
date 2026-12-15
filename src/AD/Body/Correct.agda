{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Correctness of reverse-mode AD for scalar bodies (AD.Body), in every
-- lawful model (Semantics.Lawful.LawfulReal at a float type s₀).
--
-- Tangents are taken at s₀: the inner product of two s₀ values is their
-- product, and every other scalar type (and tensors, absent from
-- bodies) has the zero inner product, i.e. is treated as constant.
--
-- Derivatives (the forward derivative T of AD.Reverse.Correct; that
-- they are the true derivatives, away from ties and on uniform domains,
-- is AD.Body.Deriv), at (x, y) along (v, w):
--   add  v + w            mul  v·y + x·w         const  0
--   sub  v − w            div  v/y − (x/y)·(w/y)
--   max  g·v + (w − g·w), g = [x ≥ y]  (a choice at ties)
--   ge   0                exp  eˣ·v              log    v/x
--   sqrt v/(√x + √x)       sin  cos x · v         cos    0 − sin x · v
--   xori shrui shli remui uitofp  0  (integer bit operations, lawless)
-- Domains (Def): div needs y # 0, log and sqrt need 0 < x; nothing
-- else.  These hypotheses are where the laws of ÷ are used: a ÷ y is
-- replaced by a · (1 ÷ y) only given y # 0 (÷≈); for log 0 < x gives
-- x # 0, and for sqrt 0 < √x (Semantics.Lawful.0<√: the laws of √)
-- gives √x + √x # 0.  sin and cos need no law.
--
-- Theorem (correct): for every body f with a reverse derivative,
--   Def f x  →  ⟨ R f (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩,
-- and the same for Rᵒ (symbolic zeros, used by grad): correctᵒ.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; 0<√)

module AD.Body.Correct {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProps
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
  renaming (sym to ≡sym)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Arith using (add; mul; const; isFloat)
open import Data.Bool.Base using () renaming (T to True)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import AD.Body using (zeroᵗ; plusᵗ; Rᴳ; Zᴳ; Rᵒ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ; ⟦_⟧ₒ)
import AD.Reverse.Correct zeroᵗ plusᵗ Rᴳ Zᴳ (Rs s₀) ⟦_⟧ᵀ as RC

private
  module O = RealOps ops
  module S s = Semiring (Rs s)
  open LawfulReal law using (isFloatˢ; _#_; _<_; -_; isOrderedHeytingField; −-def; ÷-def; field′)

------------------------------------------------------------------------
-- Inner products, derivatives and domains

dotS : ∀ s → Dec (s ≡ s₀) → Car s → Car s → Car s₀
dotS s (yes refl) x y = S._*_ s₀ x y
dotS s (no _)     _ _ = S.0# s₀

dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Car s₀
dotᵗ (scalar s)   = dotS s (s ≟ˢ s₀)
dotᵗ (tensor _ _) = λ _ _ → S.0# s₀

-- A condition on s₀ values, vacuous at other scalar types.
DefS : ∀ s → Dec (s ≡ s₀) → (Car s₀ → Set ℓ₂) → Car s → Set ℓ₂
DefS s (yes refl) P x = P x
DefS s (no _)     P x = ⊤

-- Tangents exist at float types only: add and mul have the literal 0 at
-- an integer type (as D, AD.Forward.Body.Syntax); `onFloat` is the
-- identity at a float type and 0 at the others.
onFloat : ∀ s → Car s → Car s
onFloat f32 a = a
onFloat f64 a = a
onFloat s   a = S.0# s

onFloat-float : ∀ s → True (isFloat s) → ∀ a → onFloat s a ≡ a
onFloat-float f32 _ a = refl
onFloat-float f64 _ a = refl

Tᴳ : ∀ {A B} → Body A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
Tᴳ (inj₁ (add s))     (x , y) (v , w) = onFloat s (S._+_ s v w)
Tᴳ (inj₁ (mul s))     (x , y) (v , w) = onFloat s (S._+_ s (S._*_ s v y) (S._*_ s x w))
Tᴳ (inj₁ (const s n)) _       _       = S.0# s
Tᴳ (inj₂ (sub s))     (x , y) (v , w) = O._−_ s v w
Tᴳ (inj₂ (div s))     (x , y) (v , w) =
  O._−_ s (O._÷_ s v y) (S._*_ s (O._÷_ s x y) (O._÷_ s w y))
Tᴳ (inj₂ (max s))     (x , y) (v , w) =
  S._+_ s (S._*_ s (O._≥ᶜ_ s x y) v) (O._−_ s w (S._*_ s (O._≥ᶜ_ s x y) w))
Tᴳ (inj₂ (ge s))      _       _       = S.0# s
Tᴳ (inj₂ (exp s))     x       v       = S._*_ s (O.e^ s x) v
Tᴳ (inj₂ (log s))     x       v       = O._÷_ s v x
Tᴳ (inj₂ (sqrt s))    x       v       = O._÷_ s v (S._+_ s (O.√ s x) (O.√ s x))
Tᴳ (inj₂ (sin s))     x       v       = S._*_ s (O.cosine s x) v
Tᴳ (inj₂ (cos s))     x       v       = O._−_ s (S.0# s) (S._*_ s (O.sine s x) v)
Tᴳ (inj₂ (xori s))    _       _       = S.0# s
Tᴳ (inj₂ (shrui s))   _       _       = S.0# s
Tᴳ (inj₂ (shli s))    _       _       = S.0# s
Tᴳ (inj₂ (remui s))   _       _       = S.0# s
Tᴳ (inj₂ (uitofp s t)) _      _       = S.0# t

Defᴳ : ∀ {A B} → Body A B → ⟦ A ⟧ₒ → Set ℓ₂
Defᴳ (inj₂ (div s)) (x , y) = DefS s (s ≟ˢ s₀) (λ y → y # S.0# s₀) y
Defᴳ (inj₂ (log s)) x       = DefS s (s ≟ˢ s₀) (λ x → S.0# s₀ < x) x
Defᴳ (inj₂ (sqrt s)) x      = DefS s (s ≟ˢ s₀) (λ x → S.0# s₀ < x) x
Defᴳ _              _       = ⊤

module M = RC.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ
open import Syntax.Free Body using (gen)

------------------------------------------------------------------------
-- Algebra at s₀

private
  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing isOrderedHeytingField }
    where open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

  open CommutativeRing CR
    using (Carrier; _≈_; _+_; _*_; 0#; 1#; sym; trans; setoid;
           +-cong; +-congˡ; +-congʳ; *-cong; *-congˡ; *-congʳ; *-assoc; *-identityʳ;
           distribˡ; distribʳ; zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; -‿cong;
           commutativeSemiring; ring) renaming (refl to ≈refl)
  open RingProps ring using (-‿distribˡ-*; -‿distribʳ-*)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
    using (solve; _:+_; _:*_; _:=_)
  open import Algebra.Ordered.Lemmas field′ using (pos⇒#0; *-cancelʳ)
  open import Data.Real.Abstract.Field.Properties isOrderedHeytingField using (0<+0<)
  open SetoidReasoning setoid

  infixl 6 _−_
  infixl 7 _÷_
  _÷_ _−_ : Carrier → Carrier → Carrier
  x ÷ y = O._÷_ s₀ x y
  x − y = O._−_ s₀ x y

  -- Division by an element apart from 0 is multiplication by 1 ÷ y.
  ÷≈ : ∀ a {y} → y # 0# → a ÷ y ≈ a * (1# ÷ y)
  ÷≈ a {y} y#0 = *-cancelʳ y#0 (begin
    (a ÷ y) * y         ≈⟨ ÷-def a y#0 ⟩
    a                   ≈⟨ *-identityʳ a ⟨
    a * 1#              ≈⟨ *-congˡ (÷-def 1# y#0) ⟨
    a * ((1# ÷ y) * y)  ≈⟨ *-assoc a _ y ⟨
    (a * (1# ÷ y)) * y  ∎)

  0−≈ : ∀ a → 0# − a ≈ - a
  0−≈ a = trans (−-def 0# a) (+-identityˡ (- a))

  -- b·R − b·S, from P ≈ b·R and Q ≈ b·S.
  lin : ∀ {P Q b R S} → P ≈ b * R → Q ≈ b * S → P + - Q ≈ b * (R + - S)
  lin {P} {Q} {b} {R} {S} p q = begin
    P + - Q             ≈⟨ +-cong p (-‿cong q) ⟩
    b * R + - (b * S)   ≈⟨ +-congˡ (-‿distribʳ-* b S) ⟩
    b * R + b * - S     ≈⟨ distribˡ b R (- S) ⟨
    b * (R + - S)       ∎

  0+0 : 0# + 0# ≈ 0#
  0+0 = +-identityˡ 0#

------------------------------------------------------------------------
-- Obligations: zero, plus, and each generator

zeroOK : ∀ t → M.ZOK (‵ t) (zeroᵗ t)
zeroOK (scalar s)   = go s (s ≟ˢ s₀)
  where go : ∀ s e (v : Car s) → dotS s e (S.0# s) v ≈ 0#
        go s (yes refl) v = zeroˡ v
        go s (no _)     v = ≈refl
zeroOK (tensor _ _) = tt

plusOK : ∀ t → M.POK (‵ t) (plusᵗ t)
plusOK (scalar s)   = go s (s ≟ˢ s₀)
  where go : ∀ s e (a a′ v : Car s) → dotS s e (S._+_ s a a′) v ≈ dotS s e a v + dotS s e a′ v
        go s (yes refl) a a′ v = distribʳ v a a′
        go s (no _)     a a′ v = sym 0+0
plusOK (tensor _ _) = tt

-- Null derivatives: zero cotangents pair to 0 with every tangent.
dotS-zeroˡ : ∀ s e (v : Car s) → dotS s e (S.0# s) v ≈ 0#
dotS-zeroˡ s (yes refl) v = zeroˡ v
dotS-zeroˡ s (no _)     v = ≈refl

dotS-zeroʳ : ∀ s e (b : Car s) → dotS s e b (S.0# s) ≈ 0#
dotS-zeroʳ s (yes refl) b = zeroʳ b
dotS-zeroʳ s (no _)     b = ≈refl

zero₂ : ∀ s e (b v w : Car s) →
        dotS s e (S.0# s) v + dotS s e (S.0# s) w ≈ dotS s e b (S.0# s)
zero₂ s e b v w =
  trans (+-cong (dotS-zeroˡ s e v) (dotS-zeroˡ s e w)) (trans 0+0 (sym (dotS-zeroʳ s e b)))

genOK : ∀ {A B} (σ : Body A B) → M.OK (gen σ) (Rᴳ σ)
genOK (inj₁ (add s)) = λ { (x , y) b (v , w) _ → go s (s ≟ˢ s₀) b v w }
  where go : ∀ s e (b v w : Car s) → dotS s e b v + dotS s e b w ≈ dotS s e b (onFloat s (S._+_ s v w))
        go s (yes refl) b v w =
          subst (λ u → b * v + b * w ≈ b * u) (≡sym (onFloat-float s₀ isFloatˢ _)) (sym (distribˡ b v w))
        go s (no _)     b v w = 0+0
genOK (inj₁ (mul s)) = λ { (x , y) b (v , w) _ → go s (s ≟ˢ s₀) x y b v w }
  where go : ∀ s e (x y b v w : Car s) →
             dotS s e (S._*_ s b y) v + dotS s e (S._*_ s b x) w
             ≈ dotS s e b (onFloat s (S._+_ s (S._*_ s v y) (S._*_ s x w)))
        go s (yes refl) x y b v w =
          subst (λ u → (b * y) * v + (b * x) * w ≈ b * u) (≡sym (onFloat-float s₀ isFloatˢ _))
            (solve 5 (λ x y b v w → (b :* y) :* v :+ (b :* x) :* w := b :* (v :* y :+ x :* w)) ≈refl x y b v w)
        go s (no _)     x y b v w = 0+0
genOK (inj₁ (const s n)) = λ { _ b v _ → go s (s ≟ˢ s₀) b }
  where go : ∀ s e (b : Car s) → 0# ≈ dotS s e b (S.0# s)
        go s (yes refl) b = sym (zeroʳ b)
        go s (no _)     b = ≈refl
genOK (inj₂ (sub s)) = λ { (x , y) b (v , w) _ → go s (s ≟ˢ s₀) b v w }
  where go : ∀ s e (b v w : Car s) →
             dotS s e b v + dotS s e (O._−_ s (S.0# s) b) w ≈ dotS s e b (O._−_ s v w)
        go s (yes refl) b v w = begin
          b * v + (0# − b) * w   ≈⟨ +-congˡ (*-congʳ (0−≈ b)) ⟩
          b * v + - b * w        ≈⟨ +-congˡ (-‿distribˡ-* b w) ⟨
          b * v + - (b * w)      ≈⟨ lin ≈refl ≈refl ⟩
          b * (v + - w)          ≈⟨ *-congˡ (−-def v w) ⟨
          b * (v − w)            ∎
        go s (no _)     b v w = 0+0
genOK (inj₂ (div s)) = λ { (x , y) b (v , w) d → go s (s ≟ˢ s₀) x y b v w d }
  where go : ∀ s e (x y b v w : Car s) → DefS s e (λ y → y # 0#) y →
             dotS s e (O._÷_ s b y) v
               + dotS s e (O._−_ s (S.0# s) (O._÷_ s (S._*_ s b (O._÷_ s x y)) y)) w
             ≈ dotS s e b (O._−_ s (O._÷_ s v y) (S._*_ s (O._÷_ s x y) (O._÷_ s w y)))
        go s (yes refl) x y b v w y#0 = begin
          (b ÷ y) * v + (0# − ((b * (x ÷ y)) ÷ y)) * w
            ≈⟨ +-cong (*-congʳ (÷≈ b y#0)) (*-congʳ (0−≈ _)) ⟩
          (b * i) * v + - ((b * (x ÷ y)) ÷ y) * w
            ≈⟨ +-congˡ (-‿distribˡ-* _ w) ⟨
          (b * i) * v + - (((b * (x ÷ y)) ÷ y) * w)
            ≈⟨ +-congˡ (-‿cong (*-congʳ (trans (÷≈ _ y#0) (*-congʳ (*-congˡ (÷≈ x y#0)))))) ⟩
          (b * i) * v + - (((b * (x * i)) * i) * w)
            ≈⟨ lin (solve 3 (λ b i v → (b :* i) :* v := b :* (v :* i)) ≈refl b i v)
                   (solve 4 (λ b i x w → ((b :* (x :* i)) :* i) :* w := b :* ((x :* i) :* (w :* i))) ≈refl b i x w) ⟩
          b * ((v * i) + - ((x * i) * (w * i)))
            ≈⟨ *-congˡ (+-cong (÷≈ v y#0) (-‿cong (*-cong (÷≈ x y#0) (÷≈ w y#0)))) ⟨
          b * ((v ÷ y) + - ((x ÷ y) * (w ÷ y)))
            ≈⟨ *-congˡ (−-def _ _) ⟨
          b * ((v ÷ y) − ((x ÷ y) * (w ÷ y)))
            ∎
          where i = 1# ÷ y
        go s (no _)     x y b v w _ = 0+0
genOK (inj₂ (max s)) = λ { (x , y) b (v , w) _ → go s (s ≟ˢ s₀) x y b v w }
  where go : ∀ s e (x y b v w : Car s) →
             dotS s e (S._*_ s b (O._≥ᶜ_ s x y)) v
               + dotS s e (O._−_ s b (S._*_ s b (O._≥ᶜ_ s x y))) w
             ≈ dotS s e b (S._+_ s (S._*_ s (O._≥ᶜ_ s x y) v) (O._−_ s w (S._*_ s (O._≥ᶜ_ s x y) w)))
        go s (yes refl) x y b v w = begin
          (b * g) * v + (b − b * g) * w
            ≈⟨ +-congˡ (*-congʳ (−-def b _)) ⟩
          (b * g) * v + (b + - (b * g)) * w
            ≈⟨ +-congˡ (distribʳ w b _) ⟩
          (b * g) * v + (b * w + - (b * g) * w)
            ≈⟨ +-congˡ (+-congˡ (-‿distribˡ-* _ w)) ⟨
          (b * g) * v + (b * w + - ((b * g) * w))
            ≈⟨ +-cong (solve 3 (λ b g v → (b :* g) :* v := b :* (g :* v)) ≈refl b g v)
                      (lin ≈refl (solve 3 (λ b g w → (b :* g) :* w := b :* (g :* w)) ≈refl b g w)) ⟩
          b * (g * v) + b * (w + - (g * w))
            ≈⟨ distribˡ b _ _ ⟨
          b * (g * v + (w + - (g * w)))
            ≈⟨ *-congˡ (+-congˡ (−-def w _)) ⟨
          b * (g * v + (w − g * w))
            ∎
          where g = O._≥ᶜ_ s₀ x y
        go s (no _)     x y b v w = 0+0
genOK (inj₂ (ge s)) = λ { (x , y) b (v , w) _ → zero₂ s (s ≟ˢ s₀) b v w }
genOK (inj₂ (xori s))  = λ { (x , y) b (v , w) _ → zero₂ s (s ≟ˢ s₀) b v w }
genOK (inj₂ (shrui s)) = λ { (x , y) b (v , w) _ → zero₂ s (s ≟ˢ s₀) b v w }
genOK (inj₂ (shli s))  = λ { (x , y) b (v , w) _ → zero₂ s (s ≟ˢ s₀) b v w }
genOK (inj₂ (remui s)) = λ { (x , y) b (v , w) _ → zero₂ s (s ≟ˢ s₀) b v w }
genOK (inj₂ (uitofp s t)) = λ x b v _ →
  trans (dotS-zeroˡ s (s ≟ˢ s₀) v) (sym (dotS-zeroʳ t (t ≟ˢ s₀) b))
genOK (inj₂ (exp s)) = λ x b v _ → go s (s ≟ˢ s₀) x b v
  where go : ∀ s e (x b v : Car s) →
             dotS s e (S._*_ s b (O.e^ s x)) v ≈ dotS s e b (S._*_ s (O.e^ s x) v)
        go s (yes refl) x b v = *-assoc b _ v
        go s (no _)     x b v = ≈refl
genOK (inj₂ (log s)) = λ x b v d → go s (s ≟ˢ s₀) x b v d
  where go : ∀ s e (x b v : Car s) → DefS s e (λ x → 0# < x) x →
             dotS s e (O._÷_ s b x) v ≈ dotS s e b (O._÷_ s v x)
        go s (yes refl) x b v 0<x = begin
          (b ÷ x) * v          ≈⟨ *-congʳ (÷≈ b x#0) ⟩
          (b * i) * v          ≈⟨ solve 3 (λ b i v → (b :* i) :* v := b :* (v :* i)) ≈refl b i v ⟩
          b * (v * i)          ≈⟨ *-congˡ (÷≈ v x#0) ⟨
          b * (v ÷ x)          ∎
          where i = 1# ÷ x
                x#0 = pos⇒#0 0<x
        go s (no _)     x b v _ = ≈refl
genOK (inj₂ (sqrt s)) = λ x b v d → go s (s ≟ˢ s₀) x b v d
  where go : ∀ s e (x b v : Car s) → DefS s e (λ x → 0# < x) x →
             dotS s e (O._÷_ s b (S._+_ s (O.√ s x) (O.√ s x))) v
             ≈ dotS s e b (O._÷_ s v (S._+_ s (O.√ s x) (O.√ s x)))
        go s (yes refl) x b v 0<x = begin
          (b ÷ r) * v          ≈⟨ *-congʳ (÷≈ b r#0) ⟩
          (b * i) * v          ≈⟨ solve 3 (λ b i v → (b :* i) :* v := b :* (v :* i)) ≈refl b i v ⟩
          b * (v * i)          ≈⟨ *-congˡ (÷≈ v r#0) ⟨
          b * (v ÷ r)          ∎
          where q = O.√ s₀ x
                r = q + q
                i = 1# ÷ r
                0<q = 0<√ law 0<x
                r#0 = pos⇒#0 (0<+0< 0<q 0<q)
        go s (no _)     x b v _ = ≈refl
genOK (inj₂ (sin s)) = λ x b v _ → go s (s ≟ˢ s₀) x b v
  where go : ∀ s e (x b v : Car s) →
             dotS s e (S._*_ s b (O.cosine s x)) v ≈ dotS s e b (S._*_ s (O.cosine s x) v)
        go s (yes refl) x b v = *-assoc b _ v
        go s (no _)     x b v = ≈refl
genOK (inj₂ (cos s)) = λ x b v _ → go s (s ≟ˢ s₀) x b v
  where go : ∀ s e (x b v : Car s) →
             dotS s e (O._−_ s (S.0# s) (S._*_ s b (O.sine s x))) v
             ≈ dotS s e b (O._−_ s (S.0# s) (S._*_ s (O.sine s x) v))
        go s (yes refl) x b v = begin
          (0# − b * sx) * v     ≈⟨ *-congʳ (0−≈ _) ⟩
          - (b * sx) * v        ≈⟨ -‿distribˡ-* _ v ⟨
          - ((b * sx) * v)      ≈⟨ -‿cong (*-assoc b sx v) ⟩
          - (b * (sx * v))      ≈⟨ -‿distribʳ-* b _ ⟩
          b * - (sx * v)        ≈⟨ *-congˡ (0−≈ _) ⟨
          b * (0# − sx * v)     ∎
          where sx = O.sine s₀ x
        go s (no _)     x b v = ≈refl

-- Constants, [x ≥ y] and the bit operations have null derivatives (Zᴳ).
zgOK : ∀ {A B} (σ : Body A B) → M.ZT (Zᴳ σ) σ
zgOK (inj₁ (add s))     = tt
zgOK (inj₁ (mul s))     = tt
zgOK (inj₁ (const s n)) = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (sub s))     = tt
zgOK (inj₂ (div s))     = tt
zgOK (inj₂ (max s))     = tt
zgOK (inj₂ (ge s))      = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (exp s))     = tt
zgOK (inj₂ (log s))     = tt
zgOK (inj₂ (sqrt s))    = tt
zgOK (inj₂ (sin s))     = tt
zgOK (inj₂ (cos s))     = tt
zgOK (inj₂ (xori s))    = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (shrui s))   = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (shli s))    = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (remui s))   = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₂ (uitofp s t)) = λ _ _ b → dotS-zeroʳ t (t ≟ˢ s₀) b

------------------------------------------------------------------------
-- The theorem: for R, and for Rᵒ (symbolic zeros; used by grad)

open M.Proof zeroOK plusOK genOK zgOK public using (correct; correct-just; correctᵒ)
open M public using (T; Def; dot; OK)
