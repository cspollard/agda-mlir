{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse derivatives of scalar bodies (Body = Arith ⊕ Real), as Body
-- morphisms, so the linalg rules (AD.Full) can put them in generics.
--
-- For output cotangent b at a point (x, y):
--   add  (b, b)            mul  (b·y, b·x)        const  —
--   sub  (b, −b)           div  (b/y, −(b·(x/y))/y)
--   max  (b·[x≥y], b − b·[x≥y])   (ties: the gradient goes to x)
--   exp  b · exp x         ge   (0, 0)            (an indicator)
--   log  b / x
--   sqrt b / (√x + √x)     sin  b · cos x      cos  0 − b · sin x
--   xori shrui shli remui  (0, 0)    uitofp  0   (bits: constant)
------------------------------------------------------------------------

module AD.Body where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Syntax.Free Body hiding (Δ)

private
  x y b : ∀ {s} → (S s × S s) × S s ⇒ S s
  x = π₁ ∘ π₁
  y = π₂ ∘ π₁
  b = π₂

  addᴮ mulᴮ : ∀ s {A} → A ⇒ S s → A ⇒ S s → A ⇒ S s
  addᴮ s f g = gen (inj₁ (add s)) ∘ ⟨ f , g ⟩
  mulᴮ s f g = gen (inj₁ (mul s)) ∘ ⟨ f , g ⟩

  zeroᴮ : ∀ s {A} → A ⇒ S s
  zeroᴮ s = gen (inj₁ (const s 0)) ∘ !

zeroᵗ : ∀ t → Maybe (𝟙 ⇒ ‵ t)
zeroᵗ (scalar s)   = just (gen (inj₁ (const s 0)))
zeroᵗ (tensor _ _) = nothing

plusᵗ : ∀ t → Maybe (‵ t × ‵ t ⇒ ‵ t)
plusᵗ (scalar s)   = just (gen (inj₁ (add s)))
plusᵗ (tensor _ _) = nothing

Rᴳ : ∀ {A B} → Body A B → Maybe (A × B ⇒ A)
Rᴳ (inj₁ (add s))     = just ⟨ b , b ⟩
Rᴳ (inj₁ (mul s))     = just ⟨ mulᴮ s b y , mulᴮ s b x ⟩
Rᴳ (inj₁ (const s n)) = just !
Rᴳ (inj₂ (sub s {fl})) = just ⟨ b , neg ⟩
  where neg = gen (inj₂ (sub s {fl})) ∘ ⟨ zeroᴮ s , b ⟩
Rᴳ (inj₂ (div s {fl})) = just ⟨ divᴮ b y , gen (inj₂ (sub s {fl})) ∘ ⟨ zeroᴮ s , divᴮ (mulᴮ s b (divᴮ x y)) y ⟩ ⟩
  where divᴮ : ∀ {A} → A ⇒ S s → A ⇒ S s → A ⇒ S s
        divᴮ f g = gen (inj₂ (div s {fl})) ∘ ⟨ f , g ⟩
Rᴳ (inj₂ (max s {fl})) = just ⟨ bg , gen (inj₂ (sub s {fl})) ∘ ⟨ b , bg ⟩ ⟩
  where bg = mulᴮ s b (gen (inj₂ (ge s {fl})) ∘ ⟨ x , y ⟩)
Rᴳ (inj₂ (ge s))      = just ⟨ zeroᴮ s , zeroᴮ s ⟩
Rᴳ (inj₂ (exp s {fl})) = just (mulᴮ s π₂ (gen (inj₂ (exp s {fl})) ∘ π₁))
Rᴳ (inj₂ (log s {fl})) = just (gen (inj₂ (div s {fl})) ∘ ⟨ π₂ , π₁ ⟩)
Rᴳ (inj₂ (sqrt s {fl})) = just (gen (inj₂ (div s {fl})) ∘ ⟨ π₂ , addᴮ s r r ⟩)
  where r = gen (inj₂ (sqrt s {fl})) ∘ π₁
Rᴳ (inj₂ (sin s {fl})) = just (mulᴮ s π₂ (gen (inj₂ (cos s {fl})) ∘ π₁))
Rᴳ (inj₂ (cos s {fl})) =
  just (gen (inj₂ (sub s {fl})) ∘ ⟨ zeroᴮ s , mulᴮ s π₂ (gen (inj₂ (sin s {fl})) ∘ π₁) ⟩)
Rᴳ (inj₂ (xori s))    = just ⟨ zeroᴮ s , zeroᴮ s ⟩
Rᴳ (inj₂ (shrui s))   = just ⟨ zeroᴮ s , zeroᴮ s ⟩
Rᴳ (inj₂ (shli s))    = just ⟨ zeroᴮ s , zeroᴮ s ⟩
Rᴳ (inj₂ (remui s))   = just ⟨ zeroᴮ s , zeroᴮ s ⟩
Rᴳ (inj₂ (uitofp s t)) = just (zeroᴮ s)

-- Generators whose derivative is 0 (their rule gives a zero cotangent).
Zᴳ : ∀ {A B} → Body A B → Bool
Zᴳ (inj₁ (const s n)) = true
Zᴳ (inj₂ (ge s))      = true
Zᴳ (inj₂ (xori s))    = true
Zᴳ (inj₂ (shrui s))   = true
Zᴳ (inj₂ (shli s))    = true
Zᴳ (inj₂ (remui s))   = true
Zᴳ (inj₂ (uitofp s t)) = true
Zᴳ _                  = false

open import AD.Reverse zeroᵗ plusᵗ Rᴳ Zᴳ public
