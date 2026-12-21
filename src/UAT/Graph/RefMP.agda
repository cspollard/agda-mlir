{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The reference-distance rounds as message-passing rounds (UAT.md,
-- phase 8): the data of roundᵗ for G¹ and G² (UAT.Graph.RefRounds).
--
-- For any family of costs, 1-Lipschitz in the message, the map
-- y ↦ (matchD n 1# (cost j) y)_j is symmetric in the messages, uniformly
-- continuous (the modulus is the identity) and maps into [0, 1]ᵏ
-- (Gen).  G¹ is that for cost¹ on states in a box of node features;
-- G² for cost² on states in [0, 1]^dim.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.RefMP
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)

open import UAT.Base F L using (Point; Close; Tuple; _∈ᵀ[_,_]; _∈ᴮ[_,_]; Closeᵀ; IsPerm; Symmetricᵀ)
open import UAT.Graph.Base F L using (IsUniformlyContinuousᵀᵛ)
import Data.Nat.Properties as ℕP
open import UAT.Graph.Match F L
open import UAT.Graph.Perm F L using (IsPerm-inv)
open import UAT.Graph.Ref F L
open import Upstream.Field.Abs F L using (∣x-y∣≤⇐)

module Gen (n c dd k : ℕ) (lB uB : Point) (cost : ℕ → ℕ → Point → A)
           (lip : ∀ j → j ℕ.< k → ∀ s → s ℕ.< n → ∀ {y y′ ε} → 0# ≤ ε →
                  (∀ i → i ℕ.< c ℕ.+ dd → ∣ y i - y′ i ∣ ≤ ε) → cost j s y ≤ (cost j s y′ + ε)) where

  G : Tuple → Point
  G y j = matchD n 1# (cost j) y

  estG : ∀ m x y → Closeᵀ n (c ℕ.+ dd) 1/[1+ m ] x y → Close k 1/[1+ m ] (G x) (G y)
  estG m x y cl j j< =
    ∣x-y∣≤⇐ (match-lip n 1# (cost j) x y (0≤1/[1+] m)
             (λ s w s< w< → lip j j< s s< (0≤1/[1+] m) (cl w w<)))
          (match-lip n 1# (cost j) y x (0≤1/[1+] m)
             (λ s w s< w< → lip j j< s s< (0≤1/[1+] m)
                (λ i i< → ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) (cl w w< i i<))))

  uc : IsUniformlyContinuousᵀᵛ n (c ℕ.+ dd) k lB uB G
  uc = record { ω = λ m → m ; est = λ m x y _ _ cl → estG m x y cl }

  sy : ∀ j → j ℕ.< k → Symmetricᵀ n (λ y → G y j)
  sy j j< σ p x = ≤-antisym
    (match-perm n 1# (cost j) (λ i → x (σ i)) x (IsPerm.inv p) (IsPerm-inv p)
       (λ w w< → ≡.cong x (≡.sym (IsPerm.σ∘inv p w w<))))
    (match-perm n 1# (cost j) x (λ i → x (σ i)) σ p (λ w w< → ≡.refl))

  maps : ∀ y → _∈ᴮ[_,_] {k} (G y) (λ _ → 0#) (λ _ → 1#)
  maps y j j< = mk∈ (0≤match n 1# (cost j) (<⇒≤ 0<1) y) (match-≤t n 1# (cost j) y)

------------------------------------------------------------------------
-- The target: round 1, R′ more rounds, a readout

open import UAT.Net.Graph F L using (msgs)
open import UAT.Graph.Base F L using (Edges; cat)
open import UAT.Base F L using (IsUniformlyContinuousᵀ)
open import UAT.Graph.RefRounds F L
open import UAT.Graph.MPNN F L using (MP; readoutᵗ; roundᵗ; ⟦_⟧ᵐᵖ; roundsᵗ)

module Target (c n d : ℕ) (Ly : Layout n) (Ea : ℕ → Edges) (xa : ℕ → Tuple)
              (lE uE : Point) (l u : Point) where
  open Layout Ly

  private
    box0 box1 : Point
    box0 = λ _ → 0#
    box1 = λ _ → 1#

  module R¹ = Gen n c d dim (cat c lE l) (cat c uE u)
                (λ j s y → cost¹ c d Ea xa (proj₁ (dec j)) (proj₂ (dec j)) s y)
                (λ j j< s s< 0≤ε cl → cost¹-lip c d Ea xa (proj₁ (dec j)) (proj₂ (dec j)) s 0≤ε cl)

  module R² = Gen n c dim dim (cat c lE box0) (cat c uE box1)
                (λ j s y → cost² c Ea idx (proj₁ (dec j)) (proj₂ (dec j)) s y)
                (λ j j< s s< 0≤ε cl →
                   cost²-lip c dim Ea idx (proj₁ (dec j)) (proj₂ (dec j)) s 0≤ε
                     (idx-lt (proj₁ (dec j)) s (proj₁ (dec-lt j j<)) s<) cl)

  chain : ℕ → (ρ : Tuple → A) → IsUniformlyContinuousᵀ n dim box0 box1 ρ → Symmetricᵀ n ρ →
          MP c n lE uE dim box0 box1
  chain zero    ρ uc sy = readoutᵗ ρ uc sy
  chain (suc r) ρ uc sy =
    roundᵗ dim box0 box1 (G² c n d Ly Ea xa) R².uc R².sy (λ y _ → R².maps y) (chain r ρ uc sy)

  full : ℕ → (ρ : Tuple → A) → IsUniformlyContinuousᵀ n dim box0 box1 ρ → Symmetricᵀ n ρ →
         MP c n lE uE d l u
  full r ρ uc sy =
    roundᵗ dim box0 box1 (G¹ c n d Ly Ea xa) R¹.uc R¹.sy (λ y _ → R¹.maps y) (chain r ρ uc sy)

  rounds-full : ∀ r ρ uc sy → roundsᵗ c n lE uE (full r ρ uc sy) ≡ suc r
  rounds-full r ρ uc sy = ≡.cong suc (go r)
    where
    go : ∀ r → roundsᵗ c n lE uE (chain r ρ uc sy) ≡ r
    go zero    = ≡.refl
    go (suc r) = ≡.cong suc (go r)

  sem-chain : ∀ r q ρ uc sy E x →
              ⟦_⟧ᵐᵖ c n lE uE (chain r ρ uc sy) E (st c n d Ly Ea xa q E x) ≡ ρ (st c n d Ly Ea xa (q ℕ.+ r) E x)
  sem-chain zero    q ρ uc sy E x = ≡.cong (λ z → ρ (st c n d Ly Ea xa z E x)) (≡.sym (ℕP.+-identityʳ q))
  sem-chain (suc r) q ρ uc sy E x =
    ≡.trans (sem-chain r (suc q) ρ uc sy E x)
            (≡.cong (λ z → ρ (st c n d Ly Ea xa z E x)) (≡.sym (ℕP.+-suc q r)))

  sem-full : ∀ r ρ uc sy E x →
             ⟦_⟧ᵐᵖ c n lE uE (full r ρ uc sy) E x ≡ ρ (st c n d Ly Ea xa r E x)
  sem-full r ρ uc sy E x = sem-chain r zero ρ uc sy E x
