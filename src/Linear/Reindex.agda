{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reindexing.  A map of positions f : Pos S → Pos T gives
--
--   f*  : T ⇒ S in Lin    (f*) s t = δ (f s) t     gather / broadcast
--   f_! : S ⇒ T in Lin    (f_!) t s = δ t (f s)    sum over fibres
--
-- and these are functors  (·)* : Idx^op → Lin  and  (·)_! : Idx → Lin,
-- where Idx has shapes as objects and position maps as morphisms.
-- f_! is the transpose of f*.  Only a semiring is needed.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)

module Linear.Reindex {c ℓ} (R : Semiring c ℓ) where

open import Level using (0ℓ)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Functor.Core using (Functor)

open import Linear.Shape
open import Linear.Sum R
open import Linear.Lin R

open Semiring R hiding (zero; _≈_)
  renaming (refl to reflᴿ; sym to symᴿ; trans to transᴿ)
open Semiring R using () renaming (_≈_ to _≈ᴿ_)

private
  variable
    S T U : Shape

------------------------------------------------------------------------
-- The category of position maps

_⇒ᴵ_ : Shape → Shape → Set
S ⇒ᴵ T = Pos S → Pos T

Idx : Category 0ℓ 0ℓ 0ℓ
Idx = categoryHelper record
  { Obj       = Shape
  ; _⇒_       = _⇒ᴵ_
  ; _≈_       = λ f g → ∀ x → f x ≡ g x
  ; id        = id
  ; _∘_       = λ g f → g ∘ f
  ; assoc     = λ x → ≡.refl
  ; identityˡ = λ x → ≡.refl
  ; identityʳ = λ x → ≡.refl
  ; equiv     = record
    { refl  = λ x → ≡.refl
    ; sym   = λ e x → ≡.sym (e x)
    ; trans = λ e₁ e₂ x → ≡.trans (e₁ x) (e₂ x)
    }
  ; ∘-resp-≈  = λ {_ _ _ f h g i} e₁ e₂ x → ≡.trans (≡.cong f (e₂ x)) (e₁ (i x))
  }

------------------------------------------------------------------------
-- Pullback and pushforward

infix 10 _* _!

_* : S ⇒ᴵ T → Mat T S
_* {S} {T} f s t = δ T (f s) t

_! : S ⇒ᴵ T → Mat S T
_! {S} {T} f t s = δ T t (f s)

*-id : (id {A = Pos S}) * ≈ idM
*-id s t = reflᴿ

!-id : (id {A = Pos S}) ! ≈ idM
!-id t s = reflᴿ

*-∘ : ∀ (f : S ⇒ᴵ T) (g : T ⇒ᴵ U) → (g ∘ f) * ≈ f * ∘M g *
*-∘ {S} {T} {U} f g s u = symᴿ (∑-δˡ T (f s) (λ t → δ U (g t) u))

!-∘ : ∀ (f : S ⇒ᴵ T) (g : T ⇒ᴵ U) → (g ∘ f) ! ≈ g ! ∘M f !
!-∘ {S} {T} {U} f g u s = symᴿ (∑-δʳ T (f s) (λ t → δ U u (g t)))

*-resp : ∀ {f g : S ⇒ᴵ T} → (∀ x → f x ≡ g x) → f * ≈ g *
*-resp {T = T} e s t = reflexive (≡.cong (λ x → δ T x t) (e s))

!-resp : ∀ {f g : S ⇒ᴵ T} → (∀ x → f x ≡ g x) → f ! ≈ g !
!-resp {T = T} e t s = reflexive (≡.cong (δ T t) (e s))

Pull : Functor (Category.op Idx) Lin
Pull = record
  { F₀           = λ S → S
  ; F₁           = _*
  ; identity     = λ {S} → *-id {S}
  ; homomorphism = λ {_ _ _ f g} → *-∘ g f
  ; F-resp-≈     = *-resp
  }

Push : Functor Idx Lin
Push = record
  { F₀           = λ S → S
  ; F₁           = _!
  ; identity     = λ {S} → !-id {S}
  ; homomorphism = λ {_ _ _ f g} → !-∘ f g
  ; F-resp-≈     = !-resp
  }

------------------------------------------------------------------------
-- Transpose

_ᵀ : Mat S T → Mat T S
(M ᵀ) s t = M t s

δᶠ-sym : ∀ {n} (i j : Pos (ι n)) → δᶠ i j ≈ᴿ δᶠ j i
δᶠ-sym zero    zero    = reflᴿ
δᶠ-sym zero    (suc j) = reflᴿ
δᶠ-sym (suc i) zero    = reflᴿ
δᶠ-sym (suc i) (suc j) = δᶠ-sym i j

δ-sym : ∀ S (a b : Pos S) → δ S a b ≈ᴿ δ S b a
δ-sym 𝟏       a        b        = reflᴿ
δ-sym (ι n)   a        b        = δᶠ-sym a b
δ-sym (S ⊗ T) (a , b)  (c , d)  = *-cong (δ-sym S a c) (δ-sym T b d)
δ-sym (S ⊕ T) (inj₁ a) (inj₁ c) = δ-sym S a c
δ-sym (S ⊕ T) (inj₁ a) (inj₂ d) = reflᴿ
δ-sym (S ⊕ T) (inj₂ b) (inj₁ c) = reflᴿ
δ-sym (S ⊕ T) (inj₂ b) (inj₂ d) = δ-sym T b d

!-transpose : ∀ (f : S ⇒ᴵ T) → f ! ≈ (f *) ᵀ
!-transpose {T = T} f t s = δ-sym T t (f s)

------------------------------------------------------------------------
-- What they compute

-- f* is precomposition: a gather.
*-apply : ∀ (f : S ⇒ᴵ T) (v : Pos T → Carrier) s → apply (f *) v s ≈ᴿ v (f s)
*-apply {T = T} f v s = ∑-δˡ T (f s) v

-- f_! sums v over each fibre of f.
!-apply : ∀ (f : S ⇒ᴵ T) (v : Pos S → Carrier) t →
          apply (f !) v t ≈ᴿ ∑ S (λ s → δ T t (f s) * v s)
!-apply f v t = reflᴿ
