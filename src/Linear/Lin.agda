{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lin R: shapes and R-matrices.
--
--   objects    Shape
--   S ⇒ T      Mat S T = Pos T → Pos S → R, the linear map R^S → R^T
--   ∘          matrix product, ∑ over the middle shape
--   id         Kronecker delta
--
-- A semiring is enough.  ⊕ is a biproduct; here it is used as the
-- cartesian product (with 𝟘 terminal), which is what the Obj-level ×
-- of the DSL maps to.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)

module Linear.Lin {c ℓ} (R : Semiring c ℓ) where

open import Level using (0ℓ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)

open import Linear.Shape
open import Linear.Sum R

open Semiring R hiding (zero)
  renaming (_≈_ to _≈ᴿ_; refl to reflᴿ; sym to symᴿ; trans to transᴿ)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    S T U V : Shape

------------------------------------------------------------------------
-- Matrices

Mat : Shape → Shape → Set c
Mat S T = Pos T → Pos S → Carrier

-- Apply a matrix to a vector.
apply : Mat S T → (Pos S → Carrier) → Pos T → Carrier
apply {S} M v t = ∑ S (λ s → M t s * v s)

infix 4 _≈_
_≈_ : Mat S T → Mat S T → Set ℓ
M ≈ N = ∀ t s → M t s ≈ᴿ N t s

idM : Mat S S
idM {S} = δ S

infixr 9 _∘M_
_∘M_ : Mat U T → Mat S U → Mat S T
_∘M_ {U} N M t s = ∑ U (λ u → N t u * M u s)

------------------------------------------------------------------------
-- Category laws

∘M-assoc : ∀ (f : Mat S T) (g : Mat T U) (h : Mat U V) →
           (h ∘M g) ∘M f ≈ h ∘M (g ∘M f)
∘M-assoc {S} {T} {U} f g h v s = begin
  ∑ T (λ t → ∑ U (λ u → h v u * g u t) * f t s)
    ≈⟨ ∑-cong T (λ t → ∑-*ʳ U (f t s) _) ⟩
  ∑ T (λ t → ∑ U (λ u → (h v u * g u t) * f t s))
    ≈⟨ ∑-comm T U _ ⟩
  ∑ U (λ u → ∑ T (λ t → (h v u * g u t) * f t s))
    ≈⟨ ∑-cong U (λ u → ∑-cong T (λ t → *-assoc _ _ _)) ⟩
  ∑ U (λ u → ∑ T (λ t → h v u * (g u t * f t s)))
    ≈⟨ ∑-cong U (λ u → symᴿ (∑-*ˡ T (h v u) _)) ⟩
  ∑ U (λ u → h v u * ∑ T (λ t → g u t * f t s))  ∎

∘M-identityˡ : ∀ (f : Mat S T) → idM ∘M f ≈ f
∘M-identityˡ {S} {T} f t s = ∑-δˡ T t (λ u → f u s)

∘M-identityʳ : ∀ (f : Mat S T) → f ∘M idM ≈ f
∘M-identityʳ {S} {T} f t s = ∑-δʳ S s (f t)

∘M-resp-≈ : ∀ {f h : Mat U T} {g i : Mat S U} → f ≈ h → g ≈ i → f ∘M g ≈ h ∘M i
∘M-resp-≈ {U} f≈h g≈i t s = ∑-cong U (λ u → *-cong (f≈h t u) (g≈i u s))

Lin : Category 0ℓ c ℓ
Lin = categoryHelper record
  { Obj       = Shape
  ; _⇒_       = Mat
  ; _≈_       = _≈_
  ; id        = idM
  ; _∘_       = _∘M_
  ; assoc     = λ {_ _ _ _ f g h} → ∘M-assoc f g h
  ; identityˡ = λ {_ _ f} → ∘M-identityˡ f
  ; identityʳ = λ {_ _ f} → ∘M-identityʳ f
  ; equiv     = record
    { refl  = λ t s → reflᴿ
    ; sym   = λ e t s → symᴿ (e t s)
    ; trans = λ e₁ e₂ t s → transᴿ (e₁ t s) (e₂ t s)
    }
  ; ∘-resp-≈  = ∘M-resp-≈
  }

------------------------------------------------------------------------
-- Matrices act on vectors

apply-cong : ∀ {M N : Mat S T} → M ≈ N → ∀ v t → apply M v t ≈ᴿ apply N v t
apply-cong {S} e v t = ∑-cong S (λ s → *-cong (e t s) reflᴿ)

-- Applying a product is applying one matrix after the other.
apply-∘ : ∀ (N : Mat U T) (M : Mat S U) v t → apply N (apply M v) t ≈ᴿ apply (N ∘M M) v t
apply-∘ {U} {T} {S} N M v t = begin
  ∑ U (λ u → N t u * ∑ S (λ s → M u s * v s))
    ≈⟨ ∑-cong U (λ u → ∑-*ˡ S (N t u) _) ⟩
  ∑ U (λ u → ∑ S (λ s → N t u * (M u s * v s)))
    ≈⟨ ∑-comm U S _ ⟩
  ∑ S (λ s → ∑ U (λ u → N t u * (M u s * v s)))
    ≈⟨ ∑-cong S (λ s → ∑-cong U (λ u → symᴿ (*-assoc _ _ _))) ⟩
  ∑ S (λ s → ∑ U (λ u → (N t u * M u s) * v s))
    ≈⟨ ∑-cong S (λ s → symᴿ (∑-*ʳ U (v s) _)) ⟩
  ∑ S (λ s → ∑ U (λ u → N t u * M u s) * v s)  ∎

------------------------------------------------------------------------
-- ⊕ as cartesian product, 𝟘 terminal

π₁M : Mat (S ⊕ T) S
π₁M {S} {T} a = δ (S ⊕ T) (inj₁ a)

π₂M : Mat (S ⊕ T) T
π₂M {S} {T} b = δ (S ⊕ T) (inj₂ b)

⟨_,_⟩M : Mat U S → Mat U T → Mat U (S ⊕ T)
⟨ f , g ⟩M (inj₁ a) = f a
⟨ f , g ⟩M (inj₂ b) = g b

open import Categories.Category.Cartesian Lin using (Cartesian)

Lin-cartesian : Cartesian
Lin-cartesian = record
  { terminal = record
    { ⊤             = 𝟘
    ; ⊤-is-terminal = record
      { !        = λ ()
      ; !-unique = λ f ()
      }
    }
  ; products = record
    { product = λ {S} {T} → record
      { A×B      = S ⊕ T
      ; π₁       = π₁M
      ; π₂       = π₂M
      ; ⟨_,_⟩    = ⟨_,_⟩M
      ; project₁ = λ {_ f g} a u → ∑-δˡ (S ⊕ T) (inj₁ a) (λ p → ⟨ f , g ⟩M p u)
      ; project₂ = λ {_ f g} b u → ∑-δˡ (S ⊕ T) (inj₂ b) (λ p → ⟨ f , g ⟩M p u)
      ; unique   = λ {_ h f g} e₁ e₂ →
          λ { (inj₁ a) u → transᴿ (symᴿ (e₁ a u)) (∑-δˡ (S ⊕ T) (inj₁ a) (λ p → h p u))
            ; (inj₂ b) u → transᴿ (symᴿ (e₂ b u)) (∑-δˡ (S ⊕ T) (inj₂ b) (λ p → h p u))
            }
      }
    }
  }

LinCC : CartesianCategory 0ℓ c ℓ
LinCC = record { U = Lin ; cartesian = Lin-cartesian }
