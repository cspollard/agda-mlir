{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic specification of scalar bodies (Body = Arith ⊕ Real), in
-- every lawful model (Semantics.Lawful.LawfulReal at a float type s₀):
-- the inner product, the forward derivative Tᴳ and the domains Defᴳ of
-- each generator.  No proof about a derivative (AD.Body.Deriv) is
-- here; the linear fibre language's proofs
-- (AD.Body.Lin.*) are stated against this module.
--
-- Tangents are taken at s₀: the inner product of two s₀ values is their
-- product, and every other scalar type (and tensors, absent from
-- bodies) has the zero inner product, i.e. is treated as constant.
--
-- Derivatives (that they are the true derivatives, away from ties and on
-- uniform domains, is AD.Body.Deriv), at (x, y) along (v, w):
--   add  v + w            mul  v·y + x·w         const  0
--   sub  v − w            div  v/y − (x/y)·(w/y)
--   max  g·v + (w − g·w), g = [x ≥ y]  (a choice at ties)
--   ge   0                exp  eˣ·v              log    v/x
--   sqrt v/(√x + √x)       sin  cos x · v         cos    0 − sin x · v
--   xori shrui shli remui uitofp  0  (integer bit operations, lawless)
-- Domains (Def): div needs y # 0, log and sqrt need 0 < x; nothing else.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Body.Semantics {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Arith using (add; mul; const; isFloat)
open import Data.Bool.Base using () renaming (T to True)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ; ⟦_⟧ₒ)
import AD.Model {Body} (Rs s₀) ⟦_⟧ᵀ as Base

private
  module O = RealOps ops
  module S s = Semiring (Rs s)
  open LawfulReal law using (_#_; _<_)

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

-- 1 where select takes its first branch, 0 where it takes its second
mask : ∀ s → Car s → Car s
mask s c = O.selectᶜ s c (⟦ inj₁ (const s 1) ⟧ᴳ _) (⟦ inj₁ (const s 0) ⟧ᴳ _)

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
Tᴳ (inj₂ (tanh s))    x       v       =
  S._*_ s (O._−_ s (⟦ inj₁ (const s 1) ⟧ᴳ _) (S._*_ s (O.tanhᶜ s x) (O.tanhᶜ s x))) v
Tᴳ (inj₂ (log1p s))   x       v       =
  O._÷_ s v (S._+_ s (⟦ inj₁ (const s 1) ⟧ᴳ _) x)
Tᴳ (inj₂ (expm1 s))   x       v       = S._*_ s (O.e^ s x) v
Tᴳ (inj₂ (absf s))    x       v       =
  S._*_ s (O._−_ s (S._+_ s g g) (⟦ inj₁ (const s 1) ⟧ᴳ _)) v
  where g = O._≥ᶜ_ s x (⟦ inj₁ (const s 0) ⟧ᴳ _)
Tᴳ (inj₂ (erf s))     x       v       =
  S._*_ s (S._*_ s c2spi (O.e^ s (O._−_ s (⟦ inj₁ (const s 0) ⟧ᴳ _) (S._*_ s x x)))) v
  where
    one = ⟦ inj₁ (const s 1) ⟧ᴳ _
    c2spi = O._÷_ s (⟦ inj₁ (const s 2) ⟧ᴳ _) (O.√ s (S._*_ s (⟦ inj₁ (const s 4) ⟧ᴳ _) (O.atan2ᶜ s one one)))
Tᴳ (inj₂ (floor s))   _       _       = S.0# s
Tᴳ (inj₂ (ceil s))    _       _       = S.0# s
Tᴳ (inj₂ (powf s))    (x , y) (v , w) =
  S._+_ s (O._÷_ s (S._*_ s (S._*_ s p y) v) x) (S._*_ s (S._*_ s p (O.ln s x)) w)
  where p = O.powᶜ s x y
Tᴳ (inj₂ (atan2 s))   (y , x) (dy , dx) =
  O._÷_ s (O._−_ s (S._*_ s x dy) (S._*_ s y dx)) (S._+_ s (S._*_ s x x) (S._*_ s y y))
Tᴳ (inj₂ (xori s))    _       _       = S.0# s
Tᴳ (inj₂ (shrui s))   _       _       = S.0# s
Tᴳ (inj₂ (shli s))    _       _       = S.0# s
Tᴳ (inj₂ (remui s))   _       _       = S.0# s
Tᴳ (inj₂ (uitofp s t)) _      _       = S.0# t
Tᴳ (inj₂ (select s))  (c , _) (_ , (v , w)) =
  S._+_ s (S._*_ s (mask s c) v) (O._−_ s w (S._*_ s (mask s c) w))

Defᴳ : ∀ {A B} → Body A B → ⟦ A ⟧ₒ → Set ℓ₂
Defᴳ (inj₂ (div s))   (x , y) = DefS s (s ≟ˢ s₀) (λ y → y # S.0# s₀) y
Defᴳ (inj₂ (log s))   x       = DefS s (s ≟ˢ s₀) (λ x → S.0# s₀ < x) x
Defᴳ (inj₂ (sqrt s))  x       = DefS s (s ≟ˢ s₀) (λ x → S.0# s₀ < x) x
Defᴳ (inj₂ (log1p s)) x       = DefS s (s ≟ˢ s₀) (λ y → y # S.0# s₀) (S._+_ s (⟦ inj₁ (const s 1) ⟧ᴳ _) x)
Defᴳ (inj₂ (powf s))  (x , _) = DefS s (s ≟ˢ s₀) (λ x → S.0# s₀ < x) x
Defᴳ (inj₂ (atan2 s)) (y , x) = DefS s (s ≟ˢ s₀) (λ r → r # S.0# s₀) (S._+_ s (S._*_ s x x) (S._*_ s y y))
Defᴳ _                _       = ⊤

module M = Base.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ

-- Null derivatives: zero cotangents pair to 0 with every tangent.
dotS-zeroˡ : ∀ s e (v : Car s) → S._≈_ s₀ (dotS s e (S.0# s) v) (S.0# s₀)
dotS-zeroˡ s (yes refl) v = S.zeroˡ s₀ v
dotS-zeroˡ s (no _)     v = S.refl s₀

dotS-zeroʳ : ∀ s e (b : Car s) → S._≈_ s₀ (dotS s e b (S.0# s)) (S.0# s₀)
dotS-zeroʳ s (yes refl) b = S.zeroʳ s₀ b
dotS-zeroʳ s (no _)     b = S.refl s₀
