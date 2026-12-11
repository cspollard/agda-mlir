{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The front end is correct: in every Sets model, compiling a term and
-- interpreting the morphism is evaluating the term in an environment,
--
--   ⟦ compile t ⟧ ρ ≡ eval t ρ,
--
-- where eval is the obvious environment semantics (variables look up,
-- let′ x ≔ e ⨾ b evaluates b with x bound to the value of e).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj; 𝟙; _×_)

module Syntax.Term.Sound (Σ : Sig) {c} (V : Ty → Set c) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
import Level

open import Syntax.Term Σ

SetsCC : CartesianCategory (Level.suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC V using (⟦_⟧ₒ; Gens; module Interpret)

module _ (⟦_⟧ᴳ : Gens) where
  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  private
    variable
      Γ : Cx
      A : Obj

  Env : Cx → Set c
  Env Γ = ⟦ ⟪ Γ ⟫ ⟧ₒ

  lookupᵉ : Γ ∋ A → Env Γ → ⟦ A ⟧ₒ
  lookupᵉ here      (_ , a) = a
  lookupᵉ (there v) (ρ , _) = lookupᵉ v ρ

  eval : Tm Γ A → Env Γ → ⟦ A ⟧ₒ
  eval (var v)    ρ = lookupᵉ v ρ
  eval ⟨⟩         ρ = Level.lift _
  eval (a , b)    ρ = eval a ρ , eval b ρ
  eval (fst t)    ρ = proj₁ (eval t ρ)
  eval (snd t)    ρ = proj₂ (eval t ρ)
  eval (op g t)   ρ = ⟦ g ⟧ᴳ (eval t ρ)
  eval (call f t) ρ = ⟦ f ⟧ (eval t ρ)
  eval (bind e b) ρ = eval b (ρ , eval e ρ)

  lookup-sound : ∀ (v : Γ ∋ A) ρ → ⟦ lookup v ⟧ ρ ≡ lookupᵉ v ρ
  lookup-sound here      (_ , a) = refl
  lookup-sound (there v) (ρ , _) = lookup-sound v ρ

  compile-sound : ∀ (t : Tm Γ A) ρ → ⟦ compile t ⟧ ρ ≡ eval t ρ
  compile-sound (var v)    ρ = lookup-sound v ρ
  compile-sound ⟨⟩         ρ = refl
  compile-sound (a , b)    ρ = cong₂ _,_ (compile-sound a ρ) (compile-sound b ρ)
  compile-sound (fst t)    ρ = cong proj₁ (compile-sound t ρ)
  compile-sound (snd t)    ρ = cong proj₂ (compile-sound t ρ)
  compile-sound (op g t)   ρ = cong ⟦ g ⟧ᴳ (compile-sound t ρ)
  compile-sound (call f t) ρ = cong ⟦ f ⟧ (compile-sound t ρ)
  compile-sound (bind e b) ρ =
    trans (cong (λ x → ⟦ compile b ⟧ (ρ , x)) (compile-sound e ρ))
          (compile-sound b (ρ , eval e ρ))
