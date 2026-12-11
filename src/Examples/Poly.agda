{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Example: p(x) = x·x + 1 over the Arith signature.
--
-- * two syntactically different programs, proven equal in the free
--   category (using agda-categories' generic product reasoning);
-- * hence equal in EVERY reference semantics, by functoriality;
-- * a type-checked test of the Float oracle.
------------------------------------------------------------------------

module Examples.Poly where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Signature.Arith
open import Syntax.Free Arith
open import Syntax.Free.Category Arith using (Free; Free-cartesian)
open import Semantics.Float using (Float-rawSemiring)
open import Codegen.Functor Arith using (emit; emit-resp-≈)

one : 𝟙 ⇒ F32
one = gen (constf 1)

-- Direct form.
poly : F32 ⇒ F32
poly = gen addf ∘ ⟨ gen mulf ∘ Δ , one ∘ ! ⟩

-- Staged form: duplicate, then multiply in the first component.
poly′ : F32 ⇒ F32
poly′ = gen addf ∘ (gen mulf ⁂ id) ∘ ⟨ Δ , one ∘ ! ⟩

-- Equal as morphisms of the free cartesian category.
poly′≈poly : poly′ ≈ poly
poly′≈poly = begin
  gen addf ∘ (gen mulf ⁂ id) ∘ ⟨ Δ , one ∘ ! ⟩
    ≈⟨ refl⟩∘⟨ ⟨⟩∘ ⟩
  gen addf ∘ ⟨ (gen mulf ∘ π₁) ∘ ⟨ Δ , one ∘ ! ⟩ , (id ∘ π₂) ∘ ⟨ Δ , one ∘ ! ⟩ ⟩
    ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₂ ○ identityˡ) ⟩
  gen addf ∘ ⟨ gen mulf ∘ Δ , one ∘ ! ⟩
    ∎
  where
    open import Categories.Category.Core using (module Category)
    open Category Free using (module HomReasoning)
    open HomReasoning
    open import Categories.Morphism.Reasoning Free using (pullʳ)
    open import Categories.Category.BinaryProducts Free using (module BinaryProducts)
    open import Categories.Category.Cartesian Free using (Cartesian)
    open BinaryProducts (Cartesian.products Free-cartesian) using (⟨⟩∘; ⟨⟩-cong₂)

-- Therefore equal in every reference semantics, by functoriality.
module _ {c ℓ} (R : RawSemiring c ℓ) where
  open Reference R

  poly′-meaning : ∀ x → ⟦ poly′ ⟧ x ≡ ⟦ poly ⟧ x
  poly′-meaning = ⟦⟧-resp-≈ poly′≈poly

-- ... and generate code with the same dataflow (op order, names and
-- sharing may differ).
open import Codegen.Category Arith using () renaming (_≈_ to _≈ᶜ_)

poly′-code : emit poly′ ≈ᶜ emit poly
poly′-code = emit-resp-≈ poly′≈poly

-- Float oracle (no laws assumed; this is a computation, not a proof
-- about reals).
private
  open Reference Float-rawSemiring

  test : ⟦ poly ⟧ 3.0 ≡ 10.0
  test = refl

  -- The generated SSA block, evaluated in Agda, computes the same.
  test-code : toS (Sem (emit poly) (‵ 3.0)) ≡ 10.0
  test-code = refl
