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
--
-- Elements of Aᵈ (phase 4, step 5; proved in UAT.SetD):
--
--   SetNetᵈ d Dφ      φ : Aᵈ → Aᴷ, ρ : Aᴷ → A; ⟦ net ⟧ˢᵉᵗᵈ N x = ρ (Σᵢ<N φ (x i))
--   ⟦⟧ˢᵉᵗᵈ-symmetric  symmetric under every permutation of [N]
--                     (UAT.Series.Σ-perm)
--   DeepSetsᵈ-UAT d Dφ N l u
--   Block d Dφ Dρ     a network with ρ's depth fixed, for building sums:
--                     zeroᵇ, b₁ ⊕ᵇ b₂ (φ₁ ∥ φ₂, then ρ₁ and ρ₂ side by
--                     side and added), c ⊙ᵇ b, Σᵇ (over [< K ]) and Σᶠᵇ
--                     (over families, as UAT.Series.Σᶠ), each with its
--                     semantics: ⟦ b₁ ⊕ᵇ b₂ ⟧ ≈ ⟦ b₁ ⟧ + ⟦ b₂ ⟧, and so on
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

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split; Σ-cong)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Complete F using (1/[1+_])

open import UAT.Base F L
  using (Point; Universal; IsUniformlyContinuousᴮ; listPt; Symmetric;
         Tuple; _∈ᵀ[_,_]; IsUniformlyContinuousᵀ; IsPerm; Symmetricᵀ)
open import UAT.Family using (pick; _∷ᶠ_)
open import UAT.Net.Deep F L
  using (Deep; Affine; aff; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; _∥_; ⟦∥⟧; diag; ⟦diag⟧; post; ⟦post⟧; zeroᵈ; ⟦zeroᵈ⟧)
open import UAT.Series F L using (Σ-perm; Σᶠ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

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

------------------------------------------------------------------------
-- Elements of Aᵈ

record SetNetᵈ (d Dφ : ℕ) : Set a where
  field
    K  : ℕ
    Dρ : ℕ
    φ  : Deep d Dφ K
    ρ  : Deep K Dρ 1

⟦_⟧ˢᵉᵗᵈ : ∀ {d Dφ} → SetNetᵈ d Dφ → ℕ → Tuple → A
⟦ net ⟧ˢᵉᵗᵈ N x = ⟦ ρ ⟧ᵈ (λ k → Σ[< N ] (λ i → ⟦ φ ⟧ᵈ (x i) k)) 0
  where open SetNetᵈ net

⟦⟧ˢᵉᵗᵈ-symmetric : ∀ {d Dφ} (net : SetNetᵈ d Dφ) N → Symmetricᵀ N (⟦ net ⟧ˢᵉᵗᵈ N)
⟦⟧ˢᵉᵗᵈ-symmetric net N σ p x = ⟦⟧ᵈ-cong ρ (λ k _ → Σ-perm p (λ i → ⟦ φ ⟧ᵈ (x i) k)) 0
  where open SetNetᵈ net

DeepSetsᵈ-UAT : (d Dφ N : ℕ) (l u : Point) → Set _
DeepSetsᵈ-UAT d Dφ N l u =
  ∀ f → IsUniformlyContinuousᵀ N d l u f × Symmetricᵀ N f →
  ∀ n → Σ[ net ∈ SetNetᵈ d Dφ ] (∀ x → _∈ᵀ[_,_] {N} {d} x l u → ∣ f x - ⟦ net ⟧ˢᵉᵗᵈ N x ∣ ≤ 1/[1+ n ])

------------------------------------------------------------------------
-- Building networks by sums

record Block (d Dφ Dρ : ℕ) : Set a where
  field
    K : ℕ
    φ : Deep d Dφ K
    ρ : Deep K Dρ 1

⟦_⟧ᵇ : ∀ {d Dφ Dρ} → Block d Dφ Dρ → ℕ → Tuple → A
⟦ b ⟧ᵇ N x = ⟦ ρ ⟧ᵈ (λ k → Σ[< N ] (λ i → ⟦ φ ⟧ᵈ (x i) k)) 0
  where open Block b

toSetNetᵈ : ∀ {d Dφ Dρ} → Block d Dφ Dρ → SetNetᵈ d Dφ
toSetNetᵈ {Dρ = Dρ} b = record { K = K ; Dρ = Dρ ; φ = φ ; ρ = ρ }
  where open Block b

private
  Asum : Affine 2 1
  Asum = record { W = λ _ _ → 1# ; b = λ _ → 0# }

  Ascale : A → Affine 1 1
  Ascale c = record { W = λ _ _ → c ; b = λ _ → 0# }

  -- Summing over the elements commutes with placing side by side.
  Σ-pick : ∀ n N (p q : ℕ → ℕ → A) k →
           (Σ[< N ] λ i → pick n (p i) (q i) k) ≈
           pick n (λ k → Σ[< N ] λ i → p i k) (λ k → Σ[< N ] λ i → q i k) k
  Σ-pick zero    N p q k       = refl
  Σ-pick (suc n) N p q zero    = refl
  Σ-pick (suc n) N p q (suc k) = Σ-pick n N (λ i j → p i (suc j)) q k

zeroᵇ : ∀ {d Dφ Dρ} → Block d Dφ Dρ
zeroᵇ = record { K = 1 ; φ = zeroᵈ ; ρ = zeroᵈ }

⟦zeroᵇ⟧ : ∀ {d Dφ Dρ} N x → ⟦ zeroᵇ {d} {Dφ} {Dρ} ⟧ᵇ N x ≈ 0#
⟦zeroᵇ⟧ {Dρ = Dρ} N x = ⟦zeroᵈ⟧ Dρ _

infixl 6 _⊕ᵇ_

_⊕ᵇ_ : ∀ {d Dφ Dρ} → Block d Dφ Dρ → Block d Dφ Dρ → Block d Dφ Dρ
b₁ ⊕ᵇ b₂ = record
  { K = Block.K b₁ ℕ.+ Block.K b₂
  ; φ = Block.φ b₁ ∥ Block.φ b₂
  ; ρ = post Asum (diag (Block.ρ b₁) (Block.ρ b₂))
  }

⟦⊕ᵇ⟧ : ∀ {d Dφ Dρ} (b₁ b₂ : Block d Dφ Dρ) N x → ⟦ b₁ ⊕ᵇ b₂ ⟧ᵇ N x ≈ (⟦ b₁ ⟧ᵇ N x + ⟦ b₂ ⟧ᵇ N x)
⟦⊕ᵇ⟧ b₁ b₂ N x =
  trans (⟦post⟧ Asum (diag ρ₁ ρ₂) Z 0)
  (trans (solve 2 (λ p q → ((con (+ 0) :+ (con (+ 1) :* p)) :+ (con (+ 1) :* q)) :+ con (+ 0) := p :+ q)
                  refl (⟦ diag ρ₁ ρ₂ ⟧ᵈ Z 0) (⟦ diag ρ₁ ρ₂ ⟧ᵈ Z 1))
         (+-cong (out 0) (out 1)))
  where
  open Block b₁ renaming (K to K₁; φ to φ₁; ρ to ρ₁)
  open Block b₂ renaming (K to K₂; φ to φ₂; ρ to ρ₂)

  Z Z₁ Z₂ : Point
  Z  k = Σ[< N ] λ i → ⟦ φ₁ ∥ φ₂ ⟧ᵈ (x i) k
  Z₁ k = Σ[< N ] λ i → ⟦ φ₁ ⟧ᵈ (x i) k
  Z₂ k = Σ[< N ] λ i → ⟦ φ₂ ⟧ᵈ (x i) k

  Z≈ : ∀ k → Z k ≈ pick K₁ Z₁ Z₂ k
  Z≈ k = trans (Σ-cong N (λ i → ⟦∥⟧ φ₁ φ₂ (x i) k))
               (Σ-pick K₁ N (λ i → ⟦ φ₁ ⟧ᵈ (x i)) (λ i → ⟦ φ₂ ⟧ᵈ (x i)) k)

  out : ∀ j → ⟦ diag ρ₁ ρ₂ ⟧ᵈ Z j ≈ pick 1 (⟦ ρ₁ ⟧ᵈ Z₁) (⟦ ρ₂ ⟧ᵈ Z₂) j
  out j = trans (⟦⟧ᵈ-cong (diag ρ₁ ρ₂) (λ k _ → Z≈ k) j) (⟦diag⟧ ρ₁ ρ₂ Z₁ Z₂ j)

infixr 7 _⊙ᵇ_

_⊙ᵇ_ : ∀ {d Dφ Dρ} → A → Block d Dφ Dρ → Block d Dφ Dρ
c ⊙ᵇ b = record { K = Block.K b ; φ = Block.φ b ; ρ = post (Ascale c) (Block.ρ b) }

⟦⊙ᵇ⟧ : ∀ {d Dφ Dρ} c (b : Block d Dφ Dρ) N x → ⟦ c ⊙ᵇ b ⟧ᵇ N x ≈ (c * ⟦ b ⟧ᵇ N x)
⟦⊙ᵇ⟧ c b N x =
  trans (⟦post⟧ (Ascale c) (Block.ρ b) _ 0)
        (solve 2 (λ c y → (con (+ 0) :+ (c :* y)) :+ con (+ 0) := c :* y) refl c (⟦ b ⟧ᵇ N x))

Σᵇ : ∀ {d Dφ Dρ} → ℕ → (ℕ → Block d Dφ Dρ) → Block d Dφ Dρ
Σᵇ zero    g = zeroᵇ
Σᵇ (suc K) g = Σᵇ K g ⊕ᵇ g K

⟦Σᵇ⟧ : ∀ {d Dφ Dρ} K (g : ℕ → Block d Dφ Dρ) N x → ⟦ Σᵇ K g ⟧ᵇ N x ≈ (Σ[< K ] λ k → ⟦ g k ⟧ᵇ N x)
⟦Σᵇ⟧ {d} {Dφ} {Dρ} zero g N x = ⟦zeroᵇ⟧ {d} {Dφ} {Dρ} N x
⟦Σᵇ⟧ (suc K) g N x = trans (⟦⊕ᵇ⟧ (Σᵇ K g) (g K) N x) (+-cong (⟦Σᵇ⟧ K g N x) refl)

-- Over families, as Σᶠ: given a sum of blocks over X whose semantics
-- is a congruent sum S, the same recursion gives Σᶠ x₀ S.
module _ {x} {X : Set x} {d Dφ Dρ : ℕ} (x₀ : X) (S : (X → A) → A)
         (S-cong : ∀ {f g} → (∀ w → f w ≈ g w) → S f ≈ S g)
         (SB : (X → Block d Dφ Dρ) → Block d Dφ Dρ)
         (⟦SB⟧ : ∀ G N y → ⟦ SB G ⟧ᵇ N y ≈ S (λ w → ⟦ G w ⟧ᵇ N y)) where

  Σᶠᵇ : ℕ → ((ℕ → X) → Block d Dφ Dρ) → Block d Dφ Dρ
  Σᶠᵇ zero    G = G (λ _ → x₀)
  Σᶠᵇ (suc n) G = SB (λ w → Σᶠᵇ n (λ v → G (w ∷ᶠ v)))

  ⟦Σᶠᵇ⟧ : ∀ n G N y → ⟦ Σᶠᵇ n G ⟧ᵇ N y ≈ Σᶠ x₀ S n (λ v → ⟦ G v ⟧ᵇ N y)
  ⟦Σᶠᵇ⟧ zero    G N y = refl
  ⟦Σᶠᵇ⟧ (suc n) G N y =
    trans (⟦SB⟧ _ N y) (S-cong (λ w → ⟦Σᶠᵇ⟧ n (λ v → G (w ∷ᶠ v)) N y))
