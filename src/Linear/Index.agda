{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Index maps as syntax: what an MLIR affine_map expresses without
-- arithmetic (projections, diagonals, permutations, units).
--
-- Objects are product shapes `Prod` (⊕-free).  A map S → T in normal
-- form chooses, for each axis of T, an axis of S of the same extent.
-- This is the free cartesian category on the axes: composition is
-- substitution of axes, and ⟦_⟧ is a faithful cartesian functor into
-- Idx (equality of index maps is equality of their meanings).
------------------------------------------------------------------------

module Linear.Index where

open import Level using (0ℓ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; map; upTo)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String; intersperse)
  renaming (_++_ to _<>_)
open import Data.Unit.Base using (tt)
open import Function.Base using (id; _∘′_)
open import Relation.Binary.PropositionalEquality.Core as ≡
  using (_≡_; refl; cong; cong₂; trans; sym)
open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Functor.Core using (Functor)

open import Linear.Shape as Sh using (Shape; Pos)
open import Linear.Idx using (Idx)

infixr 7 _⊗_
infixr 4 _,_

------------------------------------------------------------------------
-- Product shapes and their axes

data Prod : Set where
  𝟏   : Prod
  ι   : ℕ → Prod
  _⊗_ : Prod → Prod → Prod

⌜_⌝ : Prod → Shape
⌜ 𝟏 ⌝     = Sh.𝟏
⌜ ι n ⌝   = Sh.ι n
⌜ S ⊗ T ⌝ = ⌜ S ⌝ Sh.⊗ ⌜ T ⌝

P : Prod → Set
P S = Pos ⌜ S ⌝

private
  variable
    S S′ T U V : Prod
    n : ℕ

data Axis : Prod → ℕ → Set where
  here  : Axis (ι n) n
  left  : Axis S n → Axis (S ⊗ T) n
  right : Axis T n → Axis (S ⊗ T) n

-- The coordinate of a position along an axis.
at : Axis S n → P S → Fin n
at here      i       = i
at (left a)  (p , _) = at a p
at (right a) (_ , q) = at a q

------------------------------------------------------------------------
-- Index maps

data _⇒ⁱ_ (S : Prod) : Prod → Set where
  unit : S ⇒ⁱ 𝟏
  ax   : Axis S n → S ⇒ⁱ ι n
  _,_  : S ⇒ⁱ T → S ⇒ⁱ U → S ⇒ⁱ (T ⊗ U)

⟦_⟧ : S ⇒ⁱ T → P S → P T
⟦ unit  ⟧ p = tt
⟦ ax a  ⟧ p = at a p
⟦ f , g ⟧ p = ⟦ f ⟧ p , ⟦ g ⟧ p

infix 4 _≈_
_≈_ : (f g : S ⇒ⁱ T) → Set
f ≈ g = ∀ p → ⟦ f ⟧ p ≡ ⟦ g ⟧ p

-- Renaming the axes of the source.
rename : (∀ {n} → Axis S n → Axis S′ n) → S ⇒ⁱ T → S′ ⇒ⁱ T
rename ρ unit    = unit
rename ρ (ax a)  = ax (ρ a)
rename ρ (f , g) = rename ρ f , rename ρ g

rename-⟦⟧ : ∀ (ρ : ∀ {n} → Axis S n → Axis S′ n) {p q} →
            (∀ {n} (a : Axis S n) → at (ρ a) q ≡ at a p) →
            ∀ (f : S ⇒ⁱ T) → ⟦ rename ρ f ⟧ q ≡ ⟦ f ⟧ p
rename-⟦⟧ ρ e unit    = refl
rename-⟦⟧ ρ e (ax a)  = e a
rename-⟦⟧ ρ e (f , g) = cong₂ _,_ (rename-⟦⟧ ρ e f) (rename-⟦⟧ ρ e g)

------------------------------------------------------------------------
-- Category structure

idⁱ : ∀ S → S ⇒ⁱ S
idⁱ 𝟏       = unit
idⁱ (ι n)   = ax here
idⁱ (S ⊗ T) = rename left (idⁱ S) , rename right (idⁱ T)

π₁ⁱ : (S ⊗ T) ⇒ⁱ S
π₁ⁱ {S} = rename left (idⁱ S)

π₂ⁱ : (S ⊗ T) ⇒ⁱ T
π₂ⁱ {T = T} = rename right (idⁱ T)

-- The axis of S that f assigns to an axis of T.
sel : S ⇒ⁱ T → Axis T n → Axis S n
sel (ax a)  here      = a
sel (f , g) (left b)  = sel f b
sel (f , g) (right b) = sel g b

infixr 9 _∘ⁱ_
_∘ⁱ_ : T ⇒ⁱ U → S ⇒ⁱ T → S ⇒ⁱ U
g ∘ⁱ f = rename (sel f) g

------------------------------------------------------------------------
-- ⟦_⟧ is a functor

at-sel : ∀ (f : S ⇒ⁱ T) (b : Axis T n) p → at (sel f b) p ≡ at b (⟦ f ⟧ p)
at-sel (ax a)  here      p = refl
at-sel (f , g) (left b)  p = at-sel f b p
at-sel (f , g) (right b) p = at-sel g b p

⟦⟧-∘ : ∀ (g : T ⇒ⁱ U) (f : S ⇒ⁱ T) p → ⟦ g ∘ⁱ f ⟧ p ≡ ⟦ g ⟧ (⟦ f ⟧ p)
⟦⟧-∘ g f p = rename-⟦⟧ (sel f) (λ b → at-sel f b p) g

⟦⟧-id : ∀ S (p : P S) → ⟦ idⁱ S ⟧ p ≡ p
⟦⟧-id 𝟏       tt      = refl
⟦⟧-id (ι n)   i       = refl
⟦⟧-id (S ⊗ T) (p , q) =
  cong₂ _,_ (trans (rename-⟦⟧ left  (λ a → refl) (idⁱ S)) (⟦⟧-id S p))
            (trans (rename-⟦⟧ right (λ a → refl) (idⁱ T)) (⟦⟧-id T q))

⟦⟧-π₁ : ∀ (p : P S) (q : P T) → ⟦ π₁ⁱ {S} {T} ⟧ (p , q) ≡ p
⟦⟧-π₁ {S} p q = trans (rename-⟦⟧ left (λ a → refl) (idⁱ S)) (⟦⟧-id S p)

⟦⟧-π₂ : ∀ (p : P S) (q : P T) → ⟦ π₂ⁱ {S} {T} ⟧ (p , q) ≡ q
⟦⟧-π₂ {T = T} p q = trans (rename-⟦⟧ right (λ a → refl) (idⁱ T)) (⟦⟧-id T q)

Index : Category 0ℓ 0ℓ 0ℓ
Index = categoryHelper record
  { Obj       = Prod
  ; _⇒_       = _⇒ⁱ_
  ; _≈_       = _≈_
  ; id        = idⁱ _
  ; _∘_       = _∘ⁱ_
  ; assoc     = λ {_ _ _ _ f g h} p →
      trans (⟦⟧-∘ (h ∘ⁱ g) f p)
     (trans (⟦⟧-∘ h g (⟦ f ⟧ p))
       (sym (trans (⟦⟧-∘ h (g ∘ⁱ f) p) (cong ⟦ h ⟧ (⟦⟧-∘ g f p)))))
  ; identityˡ = λ {_ B f} p → trans (⟦⟧-∘ (idⁱ B) f p) (⟦⟧-id B (⟦ f ⟧ p))
  ; identityʳ = λ {A _ f} p → trans (⟦⟧-∘ f (idⁱ A) p) (cong ⟦ f ⟧ (⟦⟧-id A p))
  ; equiv     = record
    { refl  = λ p → refl
    ; sym   = λ e p → sym (e p)
    ; trans = λ e₁ e₂ p → trans (e₁ p) (e₂ p)
    }
  ; ∘-resp-≈  = λ {_ _ _ f h g i} e₁ e₂ p →
      trans (⟦⟧-∘ f g p)
     (trans (cong ⟦ f ⟧ (e₂ p))
     (trans (e₁ (⟦ i ⟧ p)) (sym (⟦⟧-∘ h i p))))
  }

open import Categories.Category.Cartesian Index using (Cartesian)

Index-cartesian : Cartesian
Index-cartesian = record
  { terminal = record
    { ⊤             = 𝟏
    ; ⊤-is-terminal = record { ! = unit ; !-unique = λ f p → refl }
    }
  ; products = record
    { product = λ {S} {T} → record
      { A×B      = S ⊗ T
      ; π₁       = π₁ⁱ
      ; π₂       = π₂ⁱ
      ; ⟨_,_⟩    = _,_
      ; project₁ = λ {_ h i} p →
          trans (⟦⟧-∘ π₁ⁱ (h , i) p) (⟦⟧-π₁ {S} {T} (⟦ h ⟧ p) (⟦ i ⟧ p))
      ; project₂ = λ {_ h i} p →
          trans (⟦⟧-∘ π₂ⁱ (h , i) p) (⟦⟧-π₂ {S} {T} (⟦ h ⟧ p) (⟦ i ⟧ p))
      ; unique   = λ {_ h i j} e₁ e₂ p →
          cong₂ _,_
            (trans (sym (e₁ p)) (trans (⟦⟧-∘ π₁ⁱ h p) (⟦⟧-π₁ {S} {T} _ _)))
            (trans (sym (e₂ p)) (trans (⟦⟧-∘ π₂ⁱ h p) (⟦⟧-π₂ {S} {T} _ _)))
      }
    }
  }

IndexCC : CartesianCategory 0ℓ 0ℓ 0ℓ
IndexCC = record { U = Index ; cartesian = Index-cartesian }

-- The meaning functor into position maps; faithful by definition of ≈.
⟦_⟧F : Functor Index Idx
⟦_⟧F = record
  { F₀           = ⌜_⌝
  ; F₁           = ⟦_⟧
  ; identity     = λ {S} → ⟦⟧-id S
  ; homomorphism = λ {_ _ _ f g} → ⟦⟧-∘ g f
  ; F-resp-≈     = λ e → e
  }

------------------------------------------------------------------------
-- Printing as an MLIR affine_map.  Axes of S are numbered d0, d1, …
-- left to right, which is the order of Linear.Shape.Flat.dims ⌜ S ⌝.

rank : Prod → ℕ
rank 𝟏       = 0
rank (ι n)   = 1
rank (S ⊗ T) = rank S + rank T

axisIx : Axis S n → ℕ
axisIx here                  = 0
axisIx (left a)              = axisIx a
axisIx (right {S = S} a)     = rank S + axisIx a

results : S ⇒ⁱ T → List ℕ
results unit    = []
results (ax a)  = axisIx a ∷ []
results (f , g) = results f ++ results g

private
  d : ℕ → String
  d i = "d" <> showℕ i

  tuple : List String → String
  tuple xs = "(" <> intersperse ", " xs <> ")"

affineMap : S ⇒ⁱ T → String
affineMap {S} f =
  "affine_map<" <> tuple (map d (upTo (rank S))) <> " -> " <> tuple (map d (results f)) <> ">"
