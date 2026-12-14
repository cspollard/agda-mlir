{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Code size of forward-mode AD (AD.Forward.Linalg) against the
-- primal program and the reverse mode (AD.Full), on tensor programs.  For each case the same program is written once, over any
-- signature that contains Linalg, and emitted three
-- ways, each after CSE:
--
--   p<k>   the program         In ⇒ Tsr 𝟏 f64
--   d<k>   its forward derivative D f : Bun In ⇒ Bun (Tsr 𝟏 f64)
--   g<k>   its gradient           grad f : In ⇒ In  (AD.Full)
--
-- `size` is a tool for counting ops in the printed text
-- (scripts/forward-size.sh); there is no run-time test here, the
-- correctness of D is the theorem AD.Forward.Linalg.D-correct.
------------------------------------------------------------------------

module Testing.Forward where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; Σ-syntax) renaming (_×_ to _∧_)
open import Data.String.Base using (String; unlines) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index using (𝟏; ι; _⊗_; unit; π₁ⁱ)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; mul)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; map; reduce; mapReduce; sumᶜ; maxᶜ; []; _∷_; Tsr; mulBody)
open import Testing.Grad using (mixB; trigB)
open import AD.Forward.Linalg.Syntax using (D)
import Signature.Linalg.Named as N
import Syntax.Free Body as B
import Syntax.Free Linalg as FL

------------------------------------------------------------------------
-- The cases, over any signature containing Linalg

module Cases (Σ′ : Sig) where
  open import Syntax.Free Σ′ renaming (_⇒_ to _⇒′_) public

  module With (L : ∀ {X Y} (g : Linalg X Y) → X ⇒′ Y) where

    Mat : Obj
    Mat = Tsr (ι 8 ⊗ ι 8) f64

    total : ∀ {Z} → Tsr Z f64 ⇒′ Tsr 𝟏 f64
    total = L (reduce f64 sumᶜ unit)

    sq : ∀ {Z} → Tsr Z f64 ⇒′ Tsr Z f64
    sq {Z} = L (map f64 (idᵃ Z ∷ []) (B.gen (inj₁ (mul f64)) B.∘ B.⟨ B.π₁ , B.π₁ ⟩)) ∘ ⟨ id , ! ⟩

    zipMap : ∀ {Z} → (S f64 × (S f64 × 𝟙) B.⇒ S f64) → Tsr Z f64 × Tsr Z f64 ⇒′ Tsr Z f64
    zipMap {Z} b = L (map f64 (idᵃ Z ∷ idᵃ Z ∷ []) b) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

    record Case : Set where
      constructor case
      field
        In   : Obj
        loss : In ⇒′ Tsr 𝟏 f64

    cases : List Case
    cases =
        case Mat (total ∘ sq)
      ∷ case Mat (total ∘ sq ∘ sq ∘ sq ∘ sq)
      ∷ case (Mat × Mat) (total ∘ zipMap mixB)
      ∷ case (Mat × Mat) (total ∘ zipMap trigB)
      ∷ case (Mat × Mat) (total ∘ sq ∘ zipMap trigB ∘ ⟨ sq ∘ π₁ , π₂ ⟩)
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64) (total ∘ sq ∘ L (reduce f64 maxᶜ π₁ⁱ))
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 3 ⊗ ι 4) f64)
          (total ∘ sq ∘ L (mapReduce f64 maxᶜ (idᵃ _ ∷ idᵃ _ ∷ []) π₁ⁱ (mulBody f64)) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 4 ⊗ ι 2) f64)
          (total ∘ sq ∘ L (N.matmul f64 3 4 2) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
      ∷ []

------------------------------------------------------------------------
-- The three families

open import Signature.Full using (Σ; printΣ; eqΣ)
open import Signature.Linalg using (printLinalg)
open import Signature.Linalg.DecEq using (eqLinalg)
open import AD.Full using (grad)
import Codegen.Functor Linalg as EmitL
import Codegen.Functor Σ as EmitF
import Codegen.CSE Linalg eqLinalg as CseL
import Codegen.CSE Σ eqΣ as CseF
open import Codegen.Emit using (module Emit)

module Pr = Cases Linalg
module Fu = Cases Σ

module PrL = Pr.With (λ g → Pr.gen g)
module FuL = Fu.With (λ g → Fu.gen (inj₂ (inj₁ g)))

module EL = Emit printLinalg
module EF = Emit printΣ

one : 𝟙 Fu.⇒′ Tsr 𝟏 f64
one = Fu.gen (inj₂ (inj₁ (map f64 [] (B.gen (inj₁ (Signature.Arith.const f64 1)))))) 

private
  name : String → ℕ → String
  name p k = p <> showℕ k

  indexed : ∀ {X : Set} → ℕ → List X → List (ℕ ∧ X)
  indexed k []       = []
  indexed k (x ∷ xs) = (k , x) ∷ indexed (k + 1) xs

-- p<k>: the programs.
primal : String
primal = EL.render (List.map (λ (k , PrL.case A f) → EL.code (name "p" k) A (Tsr 𝟏 f64) (CseL.cseC (EmitL.emit f)))
                             (indexed 0 PrL.cases))

-- d<k>: their forward derivatives.
forward : String
forward = EL.render (List.map (λ (k , PrL.case A f) → EL.code (name "d" k) _ _ (CseL.cseC (EmitL.emit (D f))))
                              (indexed 0 PrL.cases))

-- g<k>: their gradients.
reverse : String
reverse = EF.render (List.concatMap (λ (k , FuL.case A f) → go k A (grad one f)) (indexed 0 FuL.cases))
  where go : ∀ k A → Maybe (A Fu.⇒′ A) → List EF.TopDecl
        go k A nothing  = []
        go k A (just g) = EF.code (name "g" k) A A (CseF.cseC (EmitF.emit g)) ∷ []
