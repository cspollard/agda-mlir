{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep sets (UAT.md, phase 4, step 4): networks ρ (Σᵢ φ xᵢ) on N
-- elements of A, as mathematical objects.
--
--   SetNet Dφ        a feature network φ : A → Aᴷ of depth Dφ and a
--                    readout network ρ : Aᴷ → A; K, the latent
--                    dimension, and ρ's depth are part of the network
--   ⟦ net ⟧ˢᵉᵗ N x   ρ (Σᵢ<N φ (x i))
--   ⟦⟧ˢᵉᵗ-symmetric  every deep-sets network is symmetric: the sum
--                    over a list does not see its order
--
-- The statement (proved in UAT.Set):
--
--   DeepSets-UAT Dφ N l u   deep-sets networks with features of depth
--                           Dφ are universal for the uniformly
--                           continuous symmetric targets on [l, u]ᴺ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Net.Set
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ; listPt; Symmetric)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong)

------------------------------------------------------------------------
-- Networks

record SetNet (Dφ : ℕ) : Set a where
  field
    K  : ℕ
    Dρ : ℕ
    φ  : Deep 1 Dφ K
    ρ  : Deep K Dρ 1

-- The features of one element y, summed over the elements.
feat : ∀ {Dφ K} → Deep 1 Dφ K → ℕ → A → A
feat φ k y = ⟦ φ ⟧ᵈ (λ _ → y) k

⟦_⟧ˢᵉᵗ : ∀ {Dφ} → SetNet Dφ → ℕ → Point → A
⟦ net ⟧ˢᵉᵗ N x = ⟦ ρ ⟧ᵈ (λ k → Σ[< N ] (λ i → feat φ k (x i))) 0
  where open SetNet net

------------------------------------------------------------------------
-- Symmetric by construction

private
  sumL : (A → A) → List A → A
  sumL g []       = 0#
  sumL g (x ∷ xs) = g x + sumL g xs

  sumL-↭ : ∀ g {xs ys : List A} → xs ↭ ys → sumL g xs ≈ sumL g ys
  sumL-↭ g Perm.refl          = refl
  sumL-↭ g (Perm.prep x p)    = +-cong refl (sumL-↭ g p)
  sumL-↭ g (Perm.swap x y p)  =
    trans (+-cong refl (+-cong refl (sumL-↭ g p)))
          (trans (sym (+-assoc _ _ _)) (trans (+-cong (+-comm (g x) (g y)) refl) (+-assoc _ _ _)))
  sumL-↭ g (Perm.trans p₁ p₂) = trans (sumL-↭ g p₁) (sumL-↭ g p₂)

  Σ-listPt : ∀ g xs → (Σ[< length xs ] (λ i → g (listPt xs i))) ≈ sumL g xs
  Σ-listPt g []       = refl
  Σ-listPt g (x ∷ xs) =
    trans (Σ-split (λ i → g (listPt (x ∷ xs) i)) 1 (length xs))
          (+-cong (+-identityˡ (g x)) (Σ-listPt g xs))

  Σ-listPt-↭ : ∀ g N {xs ys : List A} → length xs ≡ N → xs ↭ ys →
               (Σ[< N ] (λ i → g (listPt xs i))) ≈ (Σ[< N ] (λ i → g (listPt ys i)))
  Σ-listPt-↭ g _ {xs} {ys} ≡.refl p =
    trans (Σ-listPt g xs)
          (trans (sumL-↭ g p)
                 (sym (≡.subst (λ n → (Σ[< n ] (λ i → g (listPt ys i))) ≈ sumL g ys)
                               (≡.sym (↭-length p)) (Σ-listPt g ys))))

⟦⟧ˢᵉᵗ-symmetric : ∀ {Dφ} (net : SetNet Dφ) N → Symmetric N (⟦ net ⟧ˢᵉᵗ N)
⟦⟧ˢᵉᵗ-symmetric net N xs ys len p =
  ⟦⟧ᵈ-cong ρ (λ k _ → Σ-listPt-↭ (feat φ k) N len p) 0
  where open SetNet net

------------------------------------------------------------------------
-- The statement

DeepSets-UAT : (Dφ N : ℕ) (l u : A) → Set _
DeepSets-UAT Dφ N l u =
  Universal N (SetNet Dφ) (λ net → ⟦ net ⟧ˢᵉᵗ N) (λ _ → l) (λ _ → u)
            (λ f → IsUniformlyContinuousᴮ N (λ _ → l) (λ _ → u) f × Symmetric N f)
