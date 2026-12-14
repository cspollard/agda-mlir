{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntax of Syntax.Free is a cartesian category (agda-categories),
-- for the equality of any theory (Over Th).  The names exported here
-- are those of the empty theory, i.e. of Syntax.Free.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Free.Category (Σ : Sig) where

open import Level using (0ℓ)
open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)

open import Syntax.Ty
open import Syntax.Free Σ using (noAxioms)
open import Syntax.Free.Core Σ using (Theory)

module Over (Th : Theory) where
  open import Syntax.Free.Core Σ
  open import Syntax.Free.Quotient Σ Th


  Free : Category 0ℓ 0ℓ 0ℓ
  Free = record
    { Obj       = Obj
    ; _⇒_       = _⇒_
    ; _≈_       = _≈_
    ; id        = id
    ; _∘_       = _∘_
    ; assoc     = assoc
    ; sym-assoc = ≈-sym assoc
    ; identityˡ = identityˡ
    ; identityʳ = identityʳ
    ; identity² = identityˡ
    ; equiv     = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
    ; ∘-resp-≈  = ∘-resp-≈
    }

  open import Categories.Category.Cartesian Free using (Cartesian)

  Free-cartesian : Cartesian
  Free-cartesian = record
    { terminal = record
      { ⊤             = 𝟙
      ; ⊤-is-terminal = record { ! = ! ; !-unique = !-unique }
      }
    ; products = record
      { product = λ {A} {B} → record
        { A×B      = A × B
        ; π₁       = π₁
        ; π₂       = π₂
        ; ⟨_,_⟩    = ⟨_,_⟩
        ; project₁ = project₁
        ; project₂ = project₂
        ; unique   = unique
        }
      }
    }

  FreeCC : CartesianCategory 0ℓ 0ℓ 0ℓ
  FreeCC = record { U = Free ; cartesian = Free-cartesian }

open Over noAxioms public
