{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Affine index maps: what linalg reads its inputs through.
--
-- Like Linear.Index's projections, with one more kind of result, the
-- window
--
--   win st a b : S ⇒ᵃ ι (suc (st ⋆ m + q))      reads  st·i + j
--
-- for an output axis a of extent suc m and a window axis b of extent
-- suc q, at stride st: convolutions and pooling.  The extent is
-- computed (never compared), so it is exact for symbolic sizes; at
-- stride 1 it is suc (m + q), definitionally.
--
-- Affine maps do not compose with each other (st·(st′·i + j) + k needs
-- three axes), so they are not a category.  They compose with
-- projections on the right (renaming axes) and include projections
-- (lift); that is all fusion needs.  linalg's output maps stay
-- projections, except in `scatterᵃ` (Signature.Linalg), which sums
-- over the fibres of an affine map: reverse-mode AD uses it for the
-- cotangent of an input read through a window.
------------------------------------------------------------------------

module Linear.Index.Affine where

open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.List.Base using (List; []; _∷_; _++_; map; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-mono-≤)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product.Base using (Σ; _,_)
open import Data.String.Base using (String; intersperse) renaming (_++_ to _<>_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)

open import Linear.Index as I using (Prod; P; 𝟏; ι; _⊗_; Axis; here; left; right; at; _⇒ⁱ_; rank; axisIx; sel; at-sel; idⁱ)

infixr 4 _,_

private
  variable
    S T U : Prod
    m n q : ℕ

------------------------------------------------------------------------
-- Strided offsets

-- st ⋆ m = st · m, with 1 ⋆ m = m by definition.
infixl 7 _⋆_
_⋆_ : ℕ → ℕ → ℕ
zero          ⋆ m = zero
suc zero      ⋆ m = m
suc (suc st)  ⋆ m = m + suc st ⋆ m

⋆-mono : ∀ st {a b} → a ≤ b → st ⋆ a ≤ st ⋆ b
⋆-mono zero         h = z≤n
⋆-mono (suc zero)   h = h
⋆-mono (suc (suc st)) h = +-mono-≤ h (⋆-mono (suc st) h)

-- st·i + j.
winF : ∀ st → Fin (suc m) → Fin (suc q) → Fin (suc (st ⋆ m + q))
winF {m} {q} st i j =
  fromℕ< {st ⋆ toℕ i + toℕ j} (s≤s (+-mono-≤ (⋆-mono st (toℕ≤pred[n] i)) (toℕ≤pred[n] j)))

------------------------------------------------------------------------
-- Maps

data _⇒ᵃ_ (S : Prod) : Prod → Set where
  unit : S ⇒ᵃ 𝟏
  ax   : Axis S n → S ⇒ᵃ ι n
  win  : ∀ st → Axis S (suc m) → Axis S (suc q) → S ⇒ᵃ ι (suc (st ⋆ m + q))
  _,_  : S ⇒ᵃ T → S ⇒ᵃ U → S ⇒ᵃ (T ⊗ U)

⟦_⟧ᵃ : S ⇒ᵃ T → P S → P T
⟦ unit       ⟧ᵃ p = tt
⟦ ax a       ⟧ᵃ p = at a p
⟦ win st a b ⟧ᵃ p = winF st (at a p) (at b p)
⟦ f , g      ⟧ᵃ p = ⟦ f ⟧ᵃ p , ⟦ g ⟧ᵃ p

-- Projections are affine.
fromⁱ : S ⇒ⁱ T → S ⇒ᵃ T
fromⁱ I.unit      = unit
fromⁱ (I.ax a)    = ax a
fromⁱ (f I., g)   = fromⁱ f , fromⁱ g

⟦⟧-fromⁱ : ∀ (f : S ⇒ⁱ T) p → ⟦ fromⁱ f ⟧ᵃ p ≡ I.⟦ f ⟧ p
⟦⟧-fromⁱ I.unit    p = refl
⟦⟧-fromⁱ (I.ax a)  p = refl
⟦⟧-fromⁱ (f I., g) p = cong₂ _,_ (⟦⟧-fromⁱ f p) (⟦⟧-fromⁱ g p)

idᵃ : ∀ S → S ⇒ᵃ S
idᵃ S = fromⁱ (idⁱ S)

-- Read through a projection first: rename the axes.
infixr 9 _∘ᵃⁱ_
_∘ᵃⁱ_ : T ⇒ᵃ U → S ⇒ⁱ T → S ⇒ᵃ U
unit       ∘ᵃⁱ f = unit
ax a       ∘ᵃⁱ f = ax (sel f a)
win st a b ∘ᵃⁱ f = win st (sel f a) (sel f b)
(g , h)    ∘ᵃⁱ f = (g ∘ᵃⁱ f) , (h ∘ᵃⁱ f)

⟦⟧-∘ᵃⁱ : ∀ (g : T ⇒ᵃ U) (f : S ⇒ⁱ T) p → ⟦ g ∘ᵃⁱ f ⟧ᵃ p ≡ ⟦ g ⟧ᵃ (I.⟦ f ⟧ p)
⟦⟧-∘ᵃⁱ unit       f p = refl
⟦⟧-∘ᵃⁱ (ax a)     f p = at-sel f a p
⟦⟧-∘ᵃⁱ (win st a b) f p = cong₂ (winF st) (at-sel f a p) (at-sel f b p)
⟦⟧-∘ᵃⁱ (g , h)    f p = cong₂ _,_ (⟦⟧-∘ᵃⁱ g f p) (⟦⟧-∘ᵃⁱ h f p)

-- Is it a projection?  (Then it composes like one.)
Proj : S ⇒ᵃ T → Set
Proj {S} {T} f = Σ (S ⇒ⁱ T) (λ g → ∀ p → I.⟦ g ⟧ p ≡ ⟦ f ⟧ᵃ p)

proj? : (f : S ⇒ᵃ T) → Maybe (Proj f)
proj? unit         = just (I.unit , λ p → refl)
proj? (ax a)       = just (I.ax a , λ p → refl)
proj? (win st a b) = nothing
proj? (f , g)      = proj? f >>= λ { (f′ , e) → proj? g >>= λ { (g′ , e′) →
                       just ((f′ I., g′) , λ p → cong₂ _,_ (e p) (e′ p)) } }

------------------------------------------------------------------------
-- Printing as an MLIR affine_map (axes of S numbered d0, d1, … as in
-- Linear.Index).

-- The axes read directly (these determine linalg's loop bounds).
dimsᵃ : S ⇒ᵃ T → List ℕ
dimsᵃ unit         = []
dimsᵃ (ax a)       = axisIx a ∷ []
dimsᵃ (win st a b) = []
dimsᵃ (f , g)      = dimsᵃ f ++ dimsᵃ g

private
  d : ℕ → String
  d i = "d" <> showℕ i

  tuple : List String → String
  tuple xs = "(" <> intersperse ", " xs <> ")"

  strided : ℕ → String → String
  strided (suc zero) x = x
  strided st         x = x <> " * " <> showℕ st

  exprs : S ⇒ᵃ T → List String
  exprs unit         = []
  exprs (ax a)       = d (axisIx a) ∷ []
  exprs (win st a b) = (strided st (d (axisIx a)) <> " + " <> d (axisIx b)) ∷ []
  exprs (f , g)      = exprs f ++ exprs g

affineMapᵃ : S ⇒ᵃ T → String
affineMapᵃ {S} f =
  "affine_map<" <> tuple (map d (upTo (rank S))) <> " -> " <> tuple (exprs f) <> ">"
