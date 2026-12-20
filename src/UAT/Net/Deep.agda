{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep ReLU networks (UAT.md, phase 3), as mathematical objects, and
-- the combinators the box theorem builds them with.
--
--   Affine m n     an affine map Aᵐ → Aⁿ: aff A x j = Σᵢ Wⱼᵢ xᵢ + bⱼ
--   Deep m D n     D hidden ReLU layers, then an affine output layer:
--                    ⟦ out A ⟧ᵈ x   = aff A x
--                    ⟦ hid A N ⟧ᵈ x = ⟦ N ⟧ᵈ (relu ∘ aff A x)
--   fromShallow    a Shallow network is a Deep one with D = 1
--   diag N₁ N₂     block-diagonal: N₁ on the first k₁ inputs, N₂ on
--                  the rest, outputs side by side (⟦diag⟧)
--   N₁ ∥ N₂        both on the same input, outputs side by side (⟦∥⟧)
--   stackᵈ K g     K + 1 scalar networks g 0, …, g K on the same input,
--                  outputs side by side (⟦stackᵈ⟧)
--   B ∘ᵃ A         composition of affine maps (aff-∘, by Σ-swap)
--   N₁ ▷ N₂        N₁, then N₂, at depth D₁ + D₂: N₁'s output layer merges
--                  into N₂'s first layer (pre)
--   snoc N B C     N, then a hidden layer B and an output layer C
--   maxᵈ, minᵈ     the max and min of two scalar networks of depth D,
--                  at depth D + 1 (x ⊔ y = x + (y − x) ⊔ 0, and dually)
--   padᵈ           the same function one layer deeper (x = x ⊔ 0 − (−x) ⊔ 0)
--   post B N       N with the affine map B after its output layer
--   constᵈ, coordᵈ the constant c and the map c − x i, at depth 0
--   padTo D        a depth-0 network as a depth-D one (padᵈ, D times)
--   zeroᵈ, ⊕ᵈ, Σᵈ  the zero network, the sum of two scalar networks of
--                  the same depth, a finite sum of them
--   castᵈ, +ᵗ      depth bookkeeping: casting along D ≡ D′, and an
--                  addition that recurses on its second argument
--                  through the first, so suc D +ᵗ n is D +ᵗ suc n
--   maxTᵈ, minTᵈ   balanced trees of maxᵈ, minᵈ over 2ᵏ leaves of depth 0,
--                  at depth k: the least upper (greatest lower) bound
--                  of the leaves
--
-- The statement for deep networks (UAT.md, phase 3):
--
--   DeepReLU-UAT d D l u   ReLU networks of depth D are universal for
--                          uniformly continuous targets on the box
--
-- Points and outputs are ℕ-indexed families (UAT.md §1); "side by
-- side" is UAT.Family.pick.  Networks side by side share a depth; padᵈ
-- evens depths out.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Net.Deep
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _^_; _∸_)
open import Data.Product.Base using (Σ-syntax; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-split; Σ-zero; Σ-+; Σ-*ˡ; Σ-*ʳ; Σ-neg)
open import Upstream.Series.Base F L using (Σ-swap; Σ-0*; δ; Σ-δ)
open import Upstream.Field.Lattice F L using (x⊔0-[-x]⊔0; x+[y-x]⊔0; x-[x-y]⊔0)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Family using (pick; pick-<; pick-+; pick-map)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu)

≡⇒≈ : ∀ {x y} → x ≡ y → x ≈ y
≡⇒≈ ≡.refl = refl

relu-cong : ∀ {y z} → y ≈ z → relu y ≈ relu z
relu-cong y≈z = IsPseudoOrderedLattice.⊔-cong L y≈z refl

-- Families equal below n, or everywhere.
_≋[_]_ : Point → ℕ → Point → Set _
x ≋[ m ] y = ∀ i → i ℕ.< m → x i ≈ y i

pick-cong : ∀ n {p p′ q q′} → (∀ j → p j ≈ p′ j) → (∀ j → q j ≈ q′ j) →
            ∀ j → pick n p q j ≈ pick n p′ q′ j
pick-cong zero    ep eq j       = eq j
pick-cong (suc n) ep eq zero    = ep 0
pick-cong (suc n) ep eq (suc j) = pick-cong n (λ i → ep (suc i)) eq j

-- Two families of pairs side by side, through a function of both.
pick-zip : ∀ {b c} {B : Set b} {C : Set c} (g : B → C → A) n p q r s j →
  g (pick n p q j) (pick n r s j) ≡ pick n (λ i → g (p i) (r i)) (λ i → g (q i) (s i)) j
pick-zip g zero    p q r s j       = ≡.refl
pick-zip g (suc n) p q r s zero    = ≡.refl
pick-zip g (suc n) p q r s (suc j) = pick-zip g n (λ i → p (suc i)) q (λ i → r (suc i)) s j

------------------------------------------------------------------------
-- Affine maps and networks

record Affine (m n : ℕ) : Set a where
  field
    W : ℕ → ℕ → A     -- Wⱼᵢ, output j, input i
    b : ℕ → A

aff : ∀ {m n} → Affine m n → Point → Point
aff {m} A x j = (Σ[< m ] λ i → W j i * x i) + b j
  where open Affine A

aff-cong : ∀ {m n} (A : Affine m n) {x y} → x ≋[ m ] y → ∀ j → aff A x j ≈ aff A y j
aff-cong {m} A e j = +-cong (Σ-cong< m (λ i i<m → *-cong refl (e i i<m))) refl

data Deep (m : ℕ) : ℕ → ℕ → Set a where
  out : ∀ {n} → Affine m n → Deep m 0 n
  hid : ∀ {k D n} → Affine m k → Deep k D n → Deep m (suc D) n

⟦_⟧ᵈ : ∀ {m D n} → Deep m D n → Point → Point
⟦ out A   ⟧ᵈ x = aff A x
⟦ hid A N ⟧ᵈ x = ⟦ N ⟧ᵈ (λ j → relu (aff A x j))

⟦⟧ᵈ-cong : ∀ {m D n} (N : Deep m D n) {x y} → x ≋[ m ] y → ∀ j → ⟦ N ⟧ᵈ x j ≈ ⟦ N ⟧ᵈ y j
⟦⟧ᵈ-cong (out A)   e j = aff-cong A e j
⟦⟧ᵈ-cong (hid A N) e j = ⟦⟧ᵈ-cong N (λ i _ → relu-cong (aff-cong A e i)) j

------------------------------------------------------------------------
-- Shallow networks are deep networks with one hidden layer

fromShallow : ∀ d (N : Shallow) → Deep d 1 1
fromShallow d N =
  hid {k = h} (record { W = w ; b = b }) (out (record { W = λ _ j → c j ; b = λ _ → c₀ }))
  where open Shallow N

fromShallow-≈ : ∀ d N x → ⟦ fromShallow d N ⟧ᵈ x 0 ≈ ⟦ N ⟧ˢ d relu x
fromShallow-≈ d N x = +-comm _ _

------------------------------------------------------------------------
-- Side by side

-- Rows of both maps on the same input.
stack : ∀ {m n₁ n₂} → Affine m n₁ → Affine m n₂ → Affine m (n₁ ℕ.+ n₂)
stack {n₁ = n₁} A₁ A₂ = record
  { W = pick n₁ (Affine.W A₁) (Affine.W A₂)
  ; b = pick n₁ (Affine.b A₁) (Affine.b A₂)
  }

aff-stack : ∀ {m n₁ n₂} (A₁ : Affine m n₁) (A₂ : Affine m n₂) x j →
            aff (stack A₁ A₂) x j ≡ pick n₁ (aff A₁ x) (aff A₂ x) j
aff-stack {m} {n₁} A₁ A₂ x j =
  pick-zip (λ w c → (Σ[< m ] λ i → w i * x i) + c) n₁
           (Affine.W A₁) (Affine.W A₂) (Affine.b A₁) (Affine.b A₂) j

-- Block-diagonal: A₁ reads the first k₁ inputs, A₂ the next k₂.
diagAff : ∀ {k₁ k₂ n₁ n₂} → Affine k₁ n₁ → Affine k₂ n₂ → Affine (k₁ ℕ.+ k₂) (n₁ ℕ.+ n₂)
diagAff {k₁} {n₁ = n₁} A₁ A₂ = record
  { W = pick n₁ (λ j → pick k₁ (Affine.W A₁ j) (λ _ → 0#))
                (λ j → pick k₁ (λ _ → 0#) (Affine.W A₂ j))
  ; b = pick n₁ (Affine.b A₁) (Affine.b A₂)
  }

aff-diag : ∀ {k₁ k₂ n₁ n₂} (A₁ : Affine k₁ n₁) (A₂ : Affine k₂ n₂) y₁ y₂ j →
           aff (diagAff A₁ A₂) (pick k₁ y₁ y₂) j ≈ pick n₁ (aff A₁ y₁) (aff A₂ y₂) j
aff-diag {k₁} {k₂} {n₁} A₁ A₂ y₁ y₂ j =
  trans (≡⇒≈ (pick-zip (λ w c → (Σ[< k₁ ℕ.+ k₂ ] λ i → w i * y i) + c) n₁
                          (λ j → pick k₁ (W₁ j) (λ _ → 0#)) (λ j → pick k₁ (λ _ → 0#) (W₂ j)) b₁ b₂ j))
        (pick-cong n₁ left right j)
  where
  y = pick k₁ y₁ y₂
  open Affine A₁ renaming (W to W₁; b to b₁)
  open Affine A₂ renaming (W to W₂; b to b₂)

  left : ∀ j → ((Σ[< k₁ ℕ.+ k₂ ] λ i → pick k₁ (W₁ j) (λ _ → 0#) i * y i) + b₁ j) ≈ aff A₁ y₁ j
  left j = +-cong
    (trans (Σ-split _ k₁ k₂)
    (trans (+-cong (Σ-cong< k₁ (λ i i<k₁ → *-cong (≡⇒≈ (pick-< k₁ (W₁ j) _ i i<k₁))
                                                   (≡⇒≈ (pick-< k₁ y₁ y₂ i i<k₁))))
                   (trans (Σ-cong k₂ (λ i → trans (*-cong (≡⇒≈ (pick-+ k₁ (W₁ j) _ i)) refl)
                                                  (zeroˡ _)))
                          (Σ-zero k₂)))
           (+-identityʳ _)))
    refl

  right : ∀ j → ((Σ[< k₁ ℕ.+ k₂ ] λ i → pick k₁ (λ _ → 0#) (W₂ j) i * y i) + b₂ j) ≈ aff A₂ y₂ j
  right j = +-cong
    (trans (Σ-split _ k₁ k₂)
    (trans (+-cong (trans (Σ-cong< k₁ (λ i i<k₁ → trans (*-cong (≡⇒≈ (pick-< k₁ _ (W₂ j) i i<k₁)) refl)
                                                        (zeroˡ _)))
                          (Σ-zero k₁))
                   (Σ-cong k₂ (λ i → *-cong (≡⇒≈ (pick-+ k₁ _ (W₂ j) i))
                                             (≡⇒≈ (pick-+ k₁ y₁ y₂ i)))))
           (+-identityˡ _)))
    refl

diag : ∀ {k₁ k₂ D n₁ n₂} → Deep k₁ D n₁ → Deep k₂ D n₂ → Deep (k₁ ℕ.+ k₂) D (n₁ ℕ.+ n₂)
diag (out A₁)    (out A₂)    = out (diagAff A₁ A₂)
diag (hid A₁ N₁) (hid A₂ N₂) = hid (diagAff A₁ A₂) (diag N₁ N₂)

-- relu after a side-by-side layer is side by side.
relu-pick : ∀ n p q j → relu (pick n p q j) ≈ pick n (λ i → relu (p i)) (λ i → relu (q i)) j
relu-pick n p q j = ≡⇒≈ (pick-map relu n p q j)

⟦diag⟧ : ∀ {k₁ k₂ D n₁ n₂} (N₁ : Deep k₁ D n₁) (N₂ : Deep k₂ D n₂) y₁ y₂ j →
         ⟦ diag N₁ N₂ ⟧ᵈ (pick k₁ y₁ y₂) j ≈ pick n₁ (⟦ N₁ ⟧ᵈ y₁) (⟦ N₂ ⟧ᵈ y₂) j
⟦diag⟧ (out A₁) (out A₂) y₁ y₂ j = aff-diag A₁ A₂ y₁ y₂ j
⟦diag⟧ {k₁} (hid {k = h₁} A₁ N₁) (hid A₂ N₂) y₁ y₂ j =
  trans (⟦⟧ᵈ-cong (diag N₁ N₂)
          (λ i _ → trans (relu-cong (aff-diag A₁ A₂ y₁ y₂ i))
                         (relu-pick h₁ (aff A₁ y₁) (aff A₂ y₂) i)) j)
        (⟦diag⟧ N₁ N₂ (λ i → relu (aff A₁ y₁ i)) (λ i → relu (aff A₂ y₂ i)) j)

_∥_ : ∀ {m D n₁ n₂} → Deep m D n₁ → Deep m D n₂ → Deep m D (n₁ ℕ.+ n₂)
out A₁    ∥ out A₂    = out (stack A₁ A₂)
hid A₁ N₁ ∥ hid A₂ N₂ = hid (stack A₁ A₂) (diag N₁ N₂)

⟦∥⟧ : ∀ {m D n₁ n₂} (N₁ : Deep m D n₁) (N₂ : Deep m D n₂) x j →
      ⟦ N₁ ∥ N₂ ⟧ᵈ x j ≈ pick n₁ (⟦ N₁ ⟧ᵈ x) (⟦ N₂ ⟧ᵈ x) j
⟦∥⟧ (out A₁) (out A₂) x j = ≡⇒≈ (aff-stack A₁ A₂ x j)
⟦∥⟧ (hid {k = h₁} A₁ N₁) (hid A₂ N₂) x j =
  trans (⟦⟧ᵈ-cong (diag N₁ N₂)
          (λ i _ → trans (relu-cong (≡⇒≈ (aff-stack A₁ A₂ x i)))
                         (relu-pick h₁ (aff A₁ x) (aff A₂ x) i)) j)
        (⟦diag⟧ N₁ N₂ (λ i → relu (aff A₁ x i)) (λ i → relu (aff A₂ x i)) j)

-- K + 1 scalar networks side by side: output k is g k.
stackᵈ : ∀ {m D} K → (ℕ → Deep m D 1) → Deep m D (suc K)
stackᵈ zero    g = g 0
stackᵈ (suc K) g = g 0 ∥ stackᵈ K (λ k → g (suc k))

⟦stackᵈ⟧ : ∀ {m D} K (g : ℕ → Deep m D 1) x k → k ℕ.≤ K → ⟦ stackᵈ K g ⟧ᵈ x k ≈ ⟦ g k ⟧ᵈ x 0
⟦stackᵈ⟧ zero    g x zero    _         = refl
⟦stackᵈ⟧ (suc K) g x zero    _         = ⟦∥⟧ (g 0) (stackᵈ K (λ k → g (suc k))) x 0
⟦stackᵈ⟧ (suc K) g x (suc k) (s≤s k≤K) =
  trans (⟦∥⟧ (g 0) (stackᵈ K (λ k → g (suc k))) x (suc k)) (⟦stackᵈ⟧ K (λ k → g (suc k)) x k k≤K)

------------------------------------------------------------------------
-- Composing affine maps, and a hidden layer after the output

_∘ᵃ_ : ∀ {m k n} → Affine k n → Affine m k → Affine m n
_∘ᵃ_ {m} {k} B A = record
  { W = λ j i → Σ[< k ] λ l → Affine.W B j l * Affine.W A l i
  ; b = λ j → (Σ[< k ] λ l → Affine.W B j l * Affine.b A l) + Affine.b B j
  }

aff-∘ : ∀ {m k n} (B : Affine k n) (A : Affine m k) x j → aff (B ∘ᵃ A) x j ≈ aff B (aff A x) j
aff-∘ {m} {k} B A x j = sym (trans (+-cong main refl) (+-assoc _ _ _))
  where
  open Affine A renaming (W to Wa; b to ba)
  open Affine B renaming (W to Wb; b to bb)
  main : (Σ[< k ] λ l → Wb j l * ((Σ[< m ] λ i → Wa l i * x i) + ba l))
       ≈ ((Σ[< m ] λ i → (Σ[< k ] λ l → Wb j l * Wa l i) * x i) + (Σ[< k ] λ l → Wb j l * ba l))
  main =
    trans (Σ-cong k (λ l → distribˡ (Wb j l) _ _))
    (trans (Σ-+ _ _ k)
    (+-cong
      (trans (Σ-cong k (λ l → sym (Σ-*ˡ (Wb j l) (λ i → Wa l i * x i) m)))
      (trans (Σ-swap (λ l i → Wb j l * (Wa l i * x i)) k m)
             (Σ-cong m (λ i → trans (Σ-cong k (λ l → sym (*-assoc _ _ _)))
                                    (Σ-*ʳ (x i) (λ l → Wb j l * Wa l i) k)))))
      refl))

-- An affine map before the first layer.
pre : ∀ {m k D n} → Affine m k → Deep k D n → Deep m D n
pre A (out B)   = out (B ∘ᵃ A)
pre A (hid B N) = hid (B ∘ᵃ A) N

⟦pre⟧ : ∀ {m k D n} (A : Affine m k) (N : Deep k D n) x j → ⟦ pre A N ⟧ᵈ x j ≈ ⟦ N ⟧ᵈ (aff A x) j
⟦pre⟧ A (out B)   x j = aff-∘ B A x j
⟦pre⟧ A (hid B N) x j = ⟦⟧ᵈ-cong N (λ i _ → relu-cong (aff-∘ B A x i)) j

-- N₁, then N₂.
infixr 9 _▷_

_▷_ : ∀ {m k D₁ D₂ n} → Deep m D₁ k → Deep k D₂ n → Deep m (D₁ ℕ.+ D₂) n
out A   ▷ N₂ = pre A N₂
hid A N ▷ N₂ = hid A (N ▷ N₂)

⟦▷⟧ : ∀ {m k D₁ D₂ n} (N₁ : Deep m D₁ k) (N₂ : Deep k D₂ n) x j →
      ⟦ N₁ ▷ N₂ ⟧ᵈ x j ≈ ⟦ N₂ ⟧ᵈ (⟦ N₁ ⟧ᵈ x) j
⟦▷⟧ (out A)   N₂ x j = ⟦pre⟧ A N₂ x j
⟦▷⟧ (hid A N) N₂ x j = ⟦▷⟧ N N₂ (λ i → relu (aff A x i)) j

-- N, then a hidden layer B and an output layer C.
snoc : ∀ {m D n k p} → Deep m D n → Affine n k → Affine k p → Deep m (suc D) p
snoc (out A)   B C = hid (B ∘ᵃ A) (out C)
snoc (hid A N) B C = hid A (snoc N B C)

⟦snoc⟧ : ∀ {m D n k p} (N : Deep m D n) (B : Affine n k) (C : Affine k p) x j →
         ⟦ snoc N B C ⟧ᵈ x j ≈ aff C (λ i → relu (aff B (⟦ N ⟧ᵈ x) i)) j
⟦snoc⟧ (out A)   B C x j = aff-cong C (λ i _ → relu-cong (aff-∘ B A x i)) j
⟦snoc⟧ (hid A N) B C x j = ⟦snoc⟧ N B C (λ i → relu (aff A x i)) j

------------------------------------------------------------------------
-- Max, min and the identity, one hidden layer each

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  open import Data.Real.Abstract.Solver.Ring CR

  -- y ↦ (y₀, − y₀, y₁ − y₀), then (p, q, r) ↦ p − q + r
  Wmax Wmin : ℕ → ℕ → A
  Wmax 0 0       = 1#
  Wmax 1 0       = - 1#
  Wmax 2 0       = - 1#
  Wmax 2 1       = 1#
  Wmax _ _       = 0#
  Wmin 0 0       = 1#
  Wmin 1 0       = - 1#
  Wmin 2 0       = 1#
  Wmin 2 1       = - 1#
  Wmin _ _       = 0#

  Vmax Vmin : ℕ → ℕ → A
  Vmax _ 0 = 1#
  Vmax _ 1 = - 1#
  Vmax _ 2 = 1#
  Vmax _ _ = 0#
  Vmin _ 0 = 1#
  Vmin _ 1 = - 1#
  Vmin _ 2 = - 1#
  Vmin _ _ = 0#

  Wid : ℕ → ℕ → A
  Wid 0 _ = 1#
  Wid _ _ = - 1#

Bmax Bmin : Affine 2 3
Bmax = record { W = Wmax ; b = λ _ → 0# }
Bmin = record { W = Wmin ; b = λ _ → 0# }

Cmax Cmin : Affine 3 1
Cmax = record { W = Vmax ; b = λ _ → 0# }
Cmin = record { W = Vmin ; b = λ _ → 0# }

-- y ↦ (y₀, − y₀), then (p, q) ↦ p − q
Bid : Affine 1 2
Bid = record { W = Wid ; b = λ _ → 0# }

Cid : Affine 2 1
Cid = record { W = λ _ i → Wid i 0 ; b = λ _ → 0# }

private
  out₃ : ∀ s t p q r → ((((0# + (1# * p)) + (s * q)) + (t * r)) + 0#) ≈ ((p + (s * q)) + (t * r))
  out₃ s t p q r = solve 5 (λ s t p q r → (((con (+ 0) :+ (con (+ 1) :* p)) :+ (s :* q)) :+ (t :* r)) :+ con (+ 0)
                                        := (p :+ (s :* q)) :+ (t :* r)) refl s t p q r

  in₂ : ∀ s t y₀ y₁ → (((0# + (s * y₀)) + (t * y₁)) + 0#) ≈ ((s * y₀) + (t * y₁))
  in₂ s t y₀ y₁ = solve 4 (λ s t y₀ y₁ → ((con (+ 0) :+ (s :* y₀)) :+ (t :* y₁)) :+ con (+ 0)
                                        := (s :* y₀) :+ (t :* y₁)) refl s t y₀ y₁

  e₀ : ∀ y₀ y₁ → ((1# * y₀) + (0# * y₁)) ≈ y₀
  e₀ y₀ y₁ = solve 2 (λ y₀ y₁ → (con (+ 1) :* y₀) :+ (con (+ 0) :* y₁) := y₀) refl y₀ y₁

  e₁ : ∀ y₀ y₁ → (((- 1#) * y₀) + (0# * y₁)) ≈ (- y₀)
  e₁ y₀ y₁ = solve 2 (λ y₀ y₁ → ((:- con (+ 1)) :* y₀) :+ (con (+ 0) :* y₁) := :- y₀) refl y₀ y₁

  e₂ : ∀ y₀ y₁ → (((- 1#) * y₀) + (1# * y₁)) ≈ (y₁ - y₀)
  e₂ y₀ y₁ = solve 2 (λ y₀ y₁ → ((:- con (+ 1)) :* y₀) :+ (con (+ 1) :* y₁) := y₁ :- y₀) refl y₀ y₁

  e₃ : ∀ y₀ y₁ → ((1# * y₀) + ((- 1#) * y₁)) ≈ (y₀ - y₁)
  e₃ y₀ y₁ = solve 2 (λ y₀ y₁ → (con (+ 1) :* y₀) :+ ((:- con (+ 1)) :* y₁) := y₀ :- y₁) refl y₀ y₁

  -1* : ∀ x → ((- 1#) * x) ≈ (- x)
  -1* x = solve 1 (λ x → (:- con (+ 1)) :* x := :- x) refl x

  1* : ∀ x → (1# * x) ≈ x
  1* = *-identityˡ

max-layer : ∀ y → aff Cmax (λ i → relu (aff Bmax y i)) 0 ≈ (y 0 ⊔ y 1)
max-layer y =
  trans (out₃ (- 1#) 1# _ _ _)
  (trans (+-cong (+-cong (relu-cong (trans (in₂ _ _ _ _) (e₀ (y 0) (y 1))))
                         (trans (-1* _) (-‿cong (relu-cong (trans (in₂ _ _ _ _) (e₁ (y 0) (y 1)))))))
                 (trans (1* _) (relu-cong (trans (in₂ _ _ _ _) (e₂ (y 0) (y 1))))))
  (trans (+-cong (x⊔0-[-x]⊔0 (y 0)) refl) (x+[y-x]⊔0 (y 0) (y 1))))

min-layer : ∀ y → aff Cmin (λ i → relu (aff Bmin y i)) 0 ≈ (y 0 ⊓ y 1)
min-layer y =
  trans (out₃ (- 1#) (- 1#) _ _ _)
  (trans (+-cong (+-cong (relu-cong (trans (in₂ _ _ _ _) (e₀ (y 0) (y 1))))
                         (trans (-1* _) (-‿cong (relu-cong (trans (in₂ _ _ _ _) (e₁ (y 0) (y 1)))))))
                 (trans (-1* _) (-‿cong (relu-cong (trans (in₂ _ _ _ _) (e₃ (y 0) (y 1)))))))
  (trans (+-cong (x⊔0-[-x]⊔0 (y 0)) refl) (x-[x-y]⊔0 (y 0) (y 1))))

id-layer : ∀ y → aff Cid (λ i → relu (aff Bid y i)) 0 ≈ y 0
id-layer y =
  trans (solve 3 (λ s p q → ((con (+ 0) :+ (con (+ 1) :* p)) :+ (s :* q)) :+ con (+ 0) := p :+ (s :* q))
               refl (- 1#) _ _)
  (trans (+-cong (relu-cong (solve 1 (λ y → (con (+ 0) :+ (con (+ 1) :* y)) :+ con (+ 0) := y) refl (y 0)))
                 (trans (-1* _) (-‿cong (relu-cong (solve 1 (λ y → (con (+ 0) :+ ((:- con (+ 1)) :* y)) :+ con (+ 0) := :- y) refl (y 0))))))
         (x⊔0-[-x]⊔0 (y 0)))

-- The max and min of two scalar networks of the same depth, and a
-- network one layer deeper computing the same function.
maxᵈ minᵈ : ∀ {m D} → Deep m D 1 → Deep m D 1 → Deep m (suc D) 1
maxᵈ N₁ N₂ = snoc (N₁ ∥ N₂) Bmax Cmax
minᵈ N₁ N₂ = snoc (N₁ ∥ N₂) Bmin Cmin

padᵈ : ∀ {m D} → Deep m D 1 → Deep m (suc D) 1
padᵈ N = snoc N Bid Cid

⟦maxᵈ⟧ : ∀ {m D} (N₁ N₂ : Deep m D 1) x → ⟦ maxᵈ N₁ N₂ ⟧ᵈ x 0 ≈ (⟦ N₁ ⟧ᵈ x 0 ⊔ ⟦ N₂ ⟧ᵈ x 0)
⟦maxᵈ⟧ N₁ N₂ x =
  trans (⟦snoc⟧ (N₁ ∥ N₂) Bmax Cmax x 0)
  (trans (max-layer (⟦ N₁ ∥ N₂ ⟧ᵈ x))
         (IsPseudoOrderedLattice.⊔-cong L (⟦∥⟧ N₁ N₂ x 0) (⟦∥⟧ N₁ N₂ x 1)))

⟦minᵈ⟧ : ∀ {m D} (N₁ N₂ : Deep m D 1) x → ⟦ minᵈ N₁ N₂ ⟧ᵈ x 0 ≈ (⟦ N₁ ⟧ᵈ x 0 ⊓ ⟦ N₂ ⟧ᵈ x 0)
⟦minᵈ⟧ N₁ N₂ x =
  trans (⟦snoc⟧ (N₁ ∥ N₂) Bmin Cmin x 0)
  (trans (min-layer (⟦ N₁ ∥ N₂ ⟧ᵈ x))
         (IsPseudoOrderedLattice.⊓-cong L (⟦∥⟧ N₁ N₂ x 0) (⟦∥⟧ N₁ N₂ x 1)))

⟦padᵈ⟧ : ∀ {m D} (N : Deep m D 1) x → ⟦ padᵈ N ⟧ᵈ x 0 ≈ ⟦ N ⟧ᵈ x 0
⟦padᵈ⟧ N x = trans (⟦snoc⟧ N Bid Cid x 0) (id-layer (⟦ N ⟧ᵈ x))

------------------------------------------------------------------------
-- An affine map after the output layer

post : ∀ {m D n p} → Affine n p → Deep m D n → Deep m D p
post B (out A)   = out (B ∘ᵃ A)
post B (hid A N) = hid A (post B N)

⟦post⟧ : ∀ {m D n p} (B : Affine n p) (N : Deep m D n) x j →
         ⟦ post B N ⟧ᵈ x j ≈ aff B (⟦ N ⟧ᵈ x) j
⟦post⟧ B (out A)   x j = aff-∘ B A x j
⟦post⟧ B (hid A N) x j = ⟦post⟧ B N (λ i → relu (aff A x i)) j

------------------------------------------------------------------------
-- Constants and coordinates, at depth 0

constᵈ : ∀ {m} → A → Deep m 0 1
constᵈ c = out (record { W = λ _ _ → 0# ; b = λ _ → c })

⟦constᵈ⟧ : ∀ {m} c x → ⟦ constᵈ {m} c ⟧ᵈ x 0 ≈ c
⟦constᵈ⟧ {m} c x = trans (+-cong (Σ-0* m x) refl) (+-identityˡ c)

coordᵈ : ∀ {m} → ℕ → A → Deep m 0 1
coordᵈ i c = out (record { W = λ _ j → - δ i j ; b = λ _ → c })

⟦coordᵈ⟧ : ∀ {m} i c x → i ℕ.< m → ⟦ coordᵈ {m} i c ⟧ᵈ x 0 ≈ (c - x i)
⟦coordᵈ⟧ {m} i c x i<m =
  trans (+-cong (trans (Σ-cong m (λ j → solve 2 (λ a b → (:- a) :* b := :- (a :* b)) refl (δ i j) (x j)))
                (trans (Σ-neg (λ j → δ i j * x j) m) (-‿cong (Σ-δ m i x i<m))))
                refl)
        (+-comm (- x i) c)

------------------------------------------------------------------------
-- Padding, zero and sums

padTo : ∀ {m} D → Deep m 0 1 → Deep m D 1
padTo zero    N = N
padTo (suc D) N = padᵈ (padTo D N)

⟦padTo⟧ : ∀ {m} D (N : Deep m 0 1) x → ⟦ padTo D N ⟧ᵈ x 0 ≈ ⟦ N ⟧ᵈ x 0
⟦padTo⟧ zero    N x = refl
⟦padTo⟧ (suc D) N x = trans (⟦padᵈ⟧ (padTo D N) x) (⟦padTo⟧ D N x)

zeroᵈ : ∀ {m D} → Deep m D 1
zeroᵈ {D = zero}  = constᵈ 0#
zeroᵈ {D = suc D} = hid {k = 0} (record { W = λ _ _ → 0# ; b = λ _ → 0# }) zeroᵈ

⟦zeroᵈ⟧ : ∀ {m} D x → ⟦ zeroᵈ {m} {D} ⟧ᵈ x 0 ≈ 0#
⟦zeroᵈ⟧ {m} zero x = ⟦constᵈ⟧ {m} 0# x
⟦zeroᵈ⟧ (suc D) x = ⟦zeroᵈ⟧ D _

Bsum : Affine 2 1
Bsum = record { W = λ _ _ → 1# ; b = λ _ → 0# }

infixl 6 _⊕ᵈ_

_⊕ᵈ_ : ∀ {m D} → Deep m D 1 → Deep m D 1 → Deep m D 1
N₁ ⊕ᵈ N₂ = post Bsum (N₁ ∥ N₂)

⟦⊕ᵈ⟧ : ∀ {m D} (N₁ N₂ : Deep m D 1) x → ⟦ N₁ ⊕ᵈ N₂ ⟧ᵈ x 0 ≈ (⟦ N₁ ⟧ᵈ x 0 + ⟦ N₂ ⟧ᵈ x 0)
⟦⊕ᵈ⟧ N₁ N₂ x =
  trans (⟦post⟧ Bsum (N₁ ∥ N₂) x 0)
  (trans (solve 2 (λ p q → ((con (+ 0) :+ (con (+ 1) :* p)) :+ (con (+ 1) :* q)) :+ con (+ 0) := p :+ q)
                  refl (⟦ N₁ ∥ N₂ ⟧ᵈ x 0) (⟦ N₁ ∥ N₂ ⟧ᵈ x 1))
         (+-cong (⟦∥⟧ N₁ N₂ x 0) (⟦∥⟧ N₁ N₂ x 1)))

Σᵈ : ∀ {m D} → ℕ → (ℕ → Deep m D 1) → Deep m D 1
Σᵈ zero    g = zeroᵈ
Σᵈ (suc n) g = Σᵈ n g ⊕ᵈ g n

⟦Σᵈ⟧ : ∀ {m D} n (g : ℕ → Deep m D 1) x → ⟦ Σᵈ n g ⟧ᵈ x 0 ≈ (Σ[< n ] λ k → ⟦ g k ⟧ᵈ x 0)
⟦Σᵈ⟧ {D = D} zero    g x = ⟦zeroᵈ⟧ D x
⟦Σᵈ⟧         (suc n) g x = trans (⟦⊕ᵈ⟧ (Σᵈ n g) (g n) x) (+-cong (⟦Σᵈ⟧ n g x) refl)

------------------------------------------------------------------------
-- Depth bookkeeping

infixl 6 _+ᵗ_

_+ᵗ_ : ℕ → ℕ → ℕ
D +ᵗ zero  = D
D +ᵗ suc n = suc D +ᵗ n

+ᵗ-≡ : ∀ D n → D +ᵗ n ≡ D ℕ.+ n
+ᵗ-≡ D zero    = ≡.sym (ℕP.+-identityʳ D)
+ᵗ-≡ D (suc n) = ≡.trans (+ᵗ-≡ (suc D) n) (≡.sym (ℕP.+-suc D n))

castᵈ : ∀ {m D D′ n} → D ≡ D′ → Deep m D n → Deep m D′ n
castᵈ ≡.refl N = N

⟦castᵈ⟧ : ∀ {m D D′ n} (e : D ≡ D′) (N : Deep m D n) x j → ⟦ castᵈ e N ⟧ᵈ x j ≈ ⟦ N ⟧ᵈ x j
⟦castᵈ⟧ ≡.refl N x j = refl

------------------------------------------------------------------------
-- The statement for deep networks

DeepReLU-UAT : (d D : ℕ) (l u : Point) → Set _
DeepReLU-UAT d D l u =
  Universal d (Deep d D 1) (λ N x → ⟦ N ⟧ᵈ x 0) l u (IsUniformlyContinuousᴮ d l u)

------------------------------------------------------------------------
-- Balanced trees of maxᵈ and minᵈ
--
-- Over the leaves P 0, …, P (2ᵏ − 1), at depth k.  The semantics is
-- given by bounds rather than by a fold: the tree is an upper (lower)
-- bound of every leaf and below (above) every common bound, which is
-- what the box theorem compares with UAT.PL.Lattice's lo and hi.

maxTᵈ minTᵈ : ∀ {m} k → (ℕ → Deep m 0 1) → Deep m k 1
maxTᵈ zero    P = P 0
maxTᵈ (suc k) P = maxᵈ (maxTᵈ k P) (maxTᵈ k (λ j → P (2 ^ k ℕ.+ j)))
minTᵈ zero    P = P 0
minTᵈ (suc k) P = minᵈ (minTᵈ k P) (minTᵈ k (λ j → P (2 ^ k ℕ.+ j)))

private
  -- An index below p + q is in the first part or is p + j′.
  split : ∀ p q j → j ℕ.< p ℕ.+ q → (j ℕ.< p) ⊎ (Σ[ j′ ∈ ℕ ] (j′ ℕ.< q × j ≡ p ℕ.+ j′))
  split p q j j< = go (ℕP.<-≤-connex j p)
    where
    go : (j ℕ.< p) ⊎ (p ℕ.≤ j) → (j ℕ.< p) ⊎ (Σ[ j′ ∈ ℕ ] (j′ ℕ.< q × j ≡ p ℕ.+ j′))
    go (inj₁ j<p) = inj₁ j<p
    go (inj₂ p≤j) = inj₂ (j ∸ p , ℕP.+-cancelˡ-< p (j ∸ p) q (≡.subst (ℕ._< p ℕ.+ q) e j<) , e)
      where
      e : j ≡ p ℕ.+ (j ∸ p)
      e = ≡.sym (ℕP.m+[n∸m]≡n p≤j)

  -- 2 ^ suc k is 2 ^ k + (2 ^ k + 0) by computation.
  left< : ∀ k {j} → j ℕ.< 2 ^ k → j ℕ.< 2 ^ suc k
  left< k j< = ℕP.<-≤-trans j< (ℕP.m≤m+n (2 ^ k) (2 ^ k ℕ.+ 0))

  right< : ∀ k {j} → j ℕ.< 2 ^ k → 2 ^ k ℕ.+ j ℕ.< 2 ^ suc k
  right< k j< = ℕP.+-monoʳ-< (2 ^ k) (ℕP.<-≤-trans j< (ℕP.m≤m+n (2 ^ k) 0))

  right-back : ∀ k {j} → j ℕ.< 2 ^ k ℕ.+ 0 → j ℕ.< 2 ^ k
  right-back k j< = ℕP.<-≤-trans j< (ℕP.≤-reflexive (ℕP.+-identityʳ (2 ^ k)))

  leaf-cong : ∀ {m} (P : ℕ → Deep m 0 1) x {i j} → i ≡ j → ⟦ P i ⟧ᵈ x 0 ≤ ⟦ P j ⟧ᵈ x 0
  leaf-cong P x e = ≤-reflexive (≡⇒≈ (≡.cong (λ i → ⟦ P i ⟧ᵈ x 0) e))

maxT-ub : ∀ {m} k (P : ℕ → Deep m 0 1) x j → j ℕ.< 2 ^ k → ⟦ P j ⟧ᵈ x 0 ≤ ⟦ maxTᵈ k P ⟧ᵈ x 0
maxT-ub zero    P x zero    _           = ≤-refl
maxT-ub zero    P x (suc j) (s≤s ())
maxT-ub (suc k) P x j       j<          =
  ≤-respʳ-≈ (sym (⟦maxᵈ⟧ (maxTᵈ k P) (maxTᵈ k Q) x)) (go (split (2 ^ k) (2 ^ k ℕ.+ 0) j j<))
  where
  Q : ℕ → Deep _ 0 1
  Q i = P (2 ^ k ℕ.+ i)

  go : (j ℕ.< 2 ^ k) ⊎ (Σ[ j′ ∈ ℕ ] (j′ ℕ.< 2 ^ k ℕ.+ 0 × j ≡ 2 ^ k ℕ.+ j′)) →
       ⟦ P j ⟧ᵈ x 0 ≤ (⟦ maxTᵈ k P ⟧ᵈ x 0 ⊔ ⟦ maxTᵈ k Q ⟧ᵈ x 0)
  go (inj₁ j<p)            = ≤-trans (maxT-ub k P x j j<p) (x≤x⊔y _ _)
  go (inj₂ (j′ , j′< , e)) =
    ≤-trans (leaf-cong P x e) (≤-trans (maxT-ub k Q x j′ (right-back k j′<)) (y≤x⊔y _ _))

maxT-lub : ∀ {m} k (P : ℕ → Deep m 0 1) x {c} →
           (∀ j → j ℕ.< 2 ^ k → ⟦ P j ⟧ᵈ x 0 ≤ c) → ⟦ maxTᵈ k P ⟧ᵈ x 0 ≤ c
maxT-lub zero    P x h = h 0 (s≤s z≤n)
maxT-lub (suc k) P x h =
  ≤-respˡ-≈ (sym (⟦maxᵈ⟧ (maxTᵈ k P) (maxTᵈ k (λ j → P (2 ^ k ℕ.+ j))) x))
    (⊔-lub (maxT-lub k P x (λ j j< → h j (left< k j<)))
           (maxT-lub k (λ j → P (2 ^ k ℕ.+ j)) x (λ j j< → h (2 ^ k ℕ.+ j) (right< k j<))))

minT-lb : ∀ {m} k (P : ℕ → Deep m 0 1) x j → j ℕ.< 2 ^ k → ⟦ minTᵈ k P ⟧ᵈ x 0 ≤ ⟦ P j ⟧ᵈ x 0
minT-lb zero    P x zero    _           = ≤-refl
minT-lb zero    P x (suc j) (s≤s ())
minT-lb (suc k) P x j       j<          =
  ≤-respˡ-≈ (sym (⟦minᵈ⟧ (minTᵈ k P) (minTᵈ k Q) x)) (go (split (2 ^ k) (2 ^ k ℕ.+ 0) j j<))
  where
  Q : ℕ → Deep _ 0 1
  Q i = P (2 ^ k ℕ.+ i)

  go : (j ℕ.< 2 ^ k) ⊎ (Σ[ j′ ∈ ℕ ] (j′ ℕ.< 2 ^ k ℕ.+ 0 × j ≡ 2 ^ k ℕ.+ j′)) →
       (⟦ minTᵈ k P ⟧ᵈ x 0 ⊓ ⟦ minTᵈ k Q ⟧ᵈ x 0) ≤ ⟦ P j ⟧ᵈ x 0
  go (inj₁ j<p)            = ≤-trans (x⊓y≤x _ _) (minT-lb k P x j j<p)
  go (inj₂ (j′ , j′< , e)) =
    ≤-trans (x⊓y≤y _ _) (≤-trans (minT-lb k Q x j′ (right-back k j′<)) (leaf-cong P x (≡.sym e)))

minT-glb : ∀ {m} k (P : ℕ → Deep m 0 1) x {c} →
           (∀ j → j ℕ.< 2 ^ k → c ≤ ⟦ P j ⟧ᵈ x 0) → c ≤ ⟦ minTᵈ k P ⟧ᵈ x 0
minT-glb zero    P x h = h 0 (s≤s z≤n)
minT-glb (suc k) P x h =
  ≤-respʳ-≈ (sym (⟦minᵈ⟧ (minTᵈ k P) (minTᵈ k (λ j → P (2 ^ k ℕ.+ j))) x))
    (⊓-glb (minT-glb k P x (λ j j< → h j (left< k j<)))
           (minT-glb k (λ j → P (2 ^ k ℕ.+ j)) x (λ j j< → h (2 ^ k ℕ.+ j) (right< k j<))))
