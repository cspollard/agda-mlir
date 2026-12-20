{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep sets for elements of Aᵈ (UAT.md, phase 4, step 5):
--
--   relu-deep-setsᵈ : IsArchimedean → ∀ d N l u →
--                     DeepSetsᵈ-UAT d (suc ⌈log₂ (suc d)⌉ + 1) N l u
--
-- Every uniformly continuous symmetric f on N-tuples of points of the
-- box Πᵢ<d [ l i , u i ] is approximated to 1/[1+ n ] by a deep-sets
-- network ρ (Σᵢ φ (x i)).  No decoder to ordered tuples exists for
-- d ≥ 2 (UAT.md §4, step 5), so ρ uses f's symmetry directly:
--
--   1. Interpolate (UAT.PL.Product): on a grid of step h,
--      X g = Σ_V W g V x · f (pt ∘ V), with W g V x = Πᵢ hat (V (g i)) (x i),
--      is within ε of f x for every permutation g, since
--      f (pt ∘ V) ≈ f (pt ∘ V ∘ g) by symmetry.
--   2. Symmetrise (UAT.Poly.Ryser): for each V,
--      Σ_s sgn s · Πᵢ c_{V,s} (x i) ≈ Σ_g ε g · W g V x, where
--      c_{V,s} y = Σⱼ<N s j · hat (V j) y ∈ [0, N] (feature) and ε g is 1
--      on surjections (permutations, by pigeonhole) and 0 otherwise.  So
--      R x = c⁻¹ · Σ_V f (pt ∘ V) · Σ_s sgn s · Πᵢ c_{V,s} (x i), with
--      c = Σ_g ε g ≥ 1 the number of permutations, is a weighted mean
--      of the X g over permutations g: within ε of f x (part₁).
--   3. Approximate the products (UAT.Set): Πᵢ zᵢ is symmetric and
--      uniformly continuous on [0, N]ᴺ (prod-symmetric, prod-uc, by the
--      staged Π-lip), so one deep-sets network net′ approximates it to
--      ε′ (relu-deep-sets).  Each (V, s) gives a block with features
--      c_{V,s} ▷ φ′ (c_{V,s} is exact: a sum of hats, UAT.ReLU.Box) and
--      readout ρ′, weighted by c⁻¹ · f (pt ∘ V) · sgn s; the blocks are
--      summed by UAT.Net.Set's block combinators.  The error is ε′ times
--      the total weight Bsum, which is fixed before ε′ is chosen (part₂).
--
-- Errors: 1/[1+ n ⊗ 1 ] each.  Depth: hats at ⌈log₂ (d + 1)⌉ + 1 (balanced
-- trees), then φ′ at 1.  Latent dimension: about (grid size)ᵈᴺ · 2ᴺ
-- blocks; this is an existence proof.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.SetD
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _^_)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; *-mono-≤-nonneg; -‿anti-≤; _⁻¹[_]; ⁻¹-inverseˡ; 0<⇒0<⁻¹; 0<⇒#0)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-⊗; 1/[1+]-half; bound-ℕ; fromℕ≤suc; 1≤fromℕ-suc)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣-cong; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-nonneg; ∣+∣≤; ∣x*y∣≈∣x∣*∣y∣; nonneg-*∣∣;
         0≤∣x∣; *-mono-≤ˡ; 0≤*0≤; -0≈0)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-*ʳ; Σ-zero; Σ-mono<)
open import Upstream.Series.Base F L using (Π[<_]_; Π-lip)

open import UAT.Base F L
  using (Point; _∈ᴮ[_,_]; _∈ᵀ[_,_]; Close; IsUniformlyContinuousᴮ; IsUniformlyContinuousᵀ;
         listPt; Symmetric; IsPerm)
open import UAT.Series F L
  using (module IsSum; Swap; Swap-sym; isSumΣ; swapΣ; Σᶠ; norm; norm-<; Σᶠ-swap; Σᶠ-single≤; single-Σ)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; _▷_; ⟦▷⟧; Σᵈ; ⟦Σᵈ⟧)
open import UAT.Net.Set F L
  using (SetNet; ⟦_⟧ˢᵉᵗ; ⟦_⟧ˢᵉᵗᵈ; DeepSetsᵈ-UAT; Block; ⟦_⟧ᵇ; toSetNetᵈ; _⊙ᵇ_; ⟦⊙ᵇ⟧; Σᵇ; ⟦Σᵇ⟧; Σᶠᵇ; ⟦Σᶠᵇ⟧)
open import UAT.PL.Lattice F L using (Vertex; module Hats)
open import UAT.PL.Histogram F L using (Σ-1)
open import UAT.PL.Product F L using (module Product)
open import UAT.Poly.Ryser F L using (ΣS; ΣG; isSumS; isSumG; ind; sgn; ε; ryser; Hits; hits?; ε-hit; ε-miss; perm)
open import UAT.ReLU.Box F L using (module Net; reach; ≤2^⌈log₂⌉)
open import UAT.Set F L using (relu-deep-sets)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The product target on [0, N]ᴺ

Prod : ℕ → Point → A
Prod N z = Π[< N ] z

private
  prodL : List A → A
  prodL []       = 1#
  prodL (x ∷ xs) = x * prodL xs

  prodL-↭ : ∀ {xs ys : List A} → xs ↭ ys → prodL xs ≈ prodL ys
  prodL-↭ Perm.refl          = refl
  prodL-↭ (Perm.prep x p)    = *-cong refl (prodL-↭ p)
  prodL-↭ (Perm.swap x y p)  =
    trans (*-cong refl (*-cong refl (prodL-↭ p)))
          (trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm x y) refl) (*-assoc _ _ _)))
  prodL-↭ (Perm.trans p₁ p₂) = trans (prodL-↭ p₁) (prodL-↭ p₂)

  Π-listPt : ∀ xs → (Π[< length xs ] listPt xs) ≈ prodL xs
  Π-listPt []       = refl
  Π-listPt (x ∷ xs) = *-cong refl (Π-listPt xs)

prod-symmetric : ∀ N → Symmetric N (Prod N)
prod-symmetric _ xs ys ≡.refl p =
  trans (Π-listPt xs)
  (trans (prodL-↭ p)
         (sym (≡.subst (λ n → (Π[< n ] listPt ys) ≈ prodL ys) (≡.sym (↭-length p)) (Π-listPt ys))))

-- ∣ Π z − Π z′ ∣ ≤ N·δ·Bᴺ with B = N + 1 (Π-lip), and N·Bᴺ ≤ K₃.
prod-uc : IsArchimedean → ∀ N → IsUniformlyContinuousᴮ N (λ _ → 0#) (λ _ → fromℕ N) (Prod N)
prod-uc arch N = record { ω = λ m → m ⊗ K₃ ; est = est }
  where
  B C : A
  B = fromℕ (suc N)
  C = fromℕ N * (Π[< N ] λ _ → B)

  K₃ : ℕ
  K₃ = proj₁ (bound-ℕ arch C)

  ∣∣≤B : ∀ {z} → z ∈[ 0# , fromℕ N ] → ∣ z ∣ ≤ B
  ∣∣≤B z∈ = ∣∣≤-intro (≤-trans (_∈[_,_].hi z∈) (fromℕ≤suc N))
                      (≤-trans (≤-respʳ-≈ -0≈0 (-‿anti-≤ (_∈[_,_].lo z∈))) (0≤fromℕ (suc N)))

  est : ∀ m x y → _∈ᴮ[_,_] {N} x (λ _ → 0#) (λ _ → fromℕ N) → _∈ᴮ[_,_] {N} y (λ _ → 0#) (λ _ → fromℕ N) →
        Close N 1/[1+ m ⊗ K₃ ] x y → ∣ Prod N x - Prod N y ∣ ≤ 1/[1+ m ]
  est m x y x∈ y∈ close =
    ≤-trans (Π-lip N (1≤fromℕ-suc N) (λ i i<N → ∣∣≤B (x∈ i i<N)) (λ i i<N → ∣∣≤B (y∈ i i<N)) close)
    (≤-respˡ-≈ (sym nδ)
      (≤-respʳ-≈ (trans (*-comm δ _) (1/[1+]-⊗ m K₃))
        (*-mono-≤ˡ (0≤1/[1+] (m ⊗ K₃)) (≤-trans (proj₂ (bound-ℕ arch C)) (fromℕ≤suc K₃)))))
    where
    δ = 1/[1+ m ⊗ K₃ ]

    nδ : ((Σ[< N ] λ _ → δ) * (Π[< N ] λ _ → B)) ≈ (δ * C)
    nδ = trans (*-cong (trans (Σ-cong N (λ _ → sym (*-identityˡ δ)))
                       (trans (Σ-*ʳ δ (λ _ → 1#) N)
                       (trans (*-cong (Σ-1 N) refl) (*-comm (fromℕ N) δ)))) refl)
               (*-assoc δ (fromℕ N) _)

------------------------------------------------------------------------
-- The features c_{V,s} y = Σⱼ<N s j · hat (V j) y, exactly as networks

private
  ind-nonneg : ∀ b → 0# ≤ ind b
  ind-nonneg zero    = ≤-refl
  ind-nonneg (suc _) = <⇒≤ 0<1

  ind≤1 : ∀ b → ind b ≤ 1#
  ind≤1 zero    = <⇒≤ 0<1
  ind≤1 (suc _) = ≤-refl

module Features (d k : ℕ) (d<2ᵏ : d ℕ.< 2 ^ k) (l u : Point) (M N′ : ℕ) where

  open Hats d l u M N′
  open Product d l u M N′

  feature : ℕ → (ℕ → Vertex) → (ℕ → ℕ) → Point → A
  feature N V s y = Σ[< N ] λ j → ind (s j) * hat (V j) y

  feature∈ : ∀ N V s y → feature N V s y ∈[ 0# , fromℕ N ]
  feature∈ N V s y =
    mk∈ (≤-respˡ-≈ (Σ-zero N) (Σ-mono< N (λ j _ → 0≤*0≤ (ind-nonneg (s j)) (hat-nonneg (V j) y))))
        (≤-respʳ-≈ (Σ-1 N) (Σ-mono< N (λ j _ → term≤1 j)))
    where
    term≤1 : ∀ j → (ind (s j) * hat (V j) y) ≤ 1#
    term≤1 j = ≤-trans (*-mono-≤ˡ (ind-nonneg (s j)) (hat-≤1 (V j) y))
                       (≤-respˡ-≈ (sym (*-identityʳ _)) (ind≤1 (s j)))

  -- c · hat v, at depth k + 1 (UAT.ReLU.Box, balanced trees).
  hatnet : A → Vertex → Deep d (suc k) 1
  hatnet c v = Net.hatᵈ d l u M N′ (λ _ → c) v (Net.Tree.hiT d l u M N′ (λ _ → c) k d<2ᵏ v)
                                                (Net.Tree.loT d l u M N′ (λ _ → c) k d<2ᵏ v)

  ⟦hatnet⟧ : ∀ c v x → ⟦ hatnet c v ⟧ᵈ x 0 ≈ (hat v x * c)
  ⟦hatnet⟧ c v x =
    Net.⟦hatᵈ⟧ d l u M N′ (λ _ → c) v (Net.Tree.hiT d l u M N′ (λ _ → c) k d<2ᵏ v)
                                        (Net.Tree.loT d l u M N′ (λ _ → c) k d<2ᵏ v) x
               (Net.Tree.⟦hiT⟧ d l u M N′ (λ _ → c) k d<2ᵏ v x)
               (Net.Tree.⟦loT⟧ d l u M N′ (λ _ → c) k d<2ᵏ v x)

  featᵈ : ℕ → (ℕ → Vertex) → (ℕ → ℕ) → Deep d (suc k) 1
  featᵈ N V s = Σᵈ N (λ j → hatnet (ind (s j)) (V j))

  ⟦featᵈ⟧ : ∀ N V s y → ⟦ featᵈ N V s ⟧ᵈ y 0 ≈ feature N V s y
  ⟦featᵈ⟧ N V s y =
    trans (⟦Σᵈ⟧ N _ y) (Σ-cong N (λ j → trans (⟦hatnet⟧ (ind (s j)) (V j) y) (*-comm _ _)))

------------------------------------------------------------------------
-- The theorem

relu-deep-setsᵈ : IsArchimedean → ∀ d N l u → DeepSetsᵈ-UAT d (suc ⌈log₂ (suc d) ⌉ ℕ.+ 1) N l u
relu-deep-setsᵈ arch d N l u f (uc , symm) n = net , within
  where
  open IsUniformlyContinuousᵀ uc

  k : ℕ
  k = ⌈log₂ (suc d) ⌉

  d<2ᵏ : d ℕ.< 2 ^ k
  d<2ᵏ = ≤2^⌈log₂⌉ (suc d)

  e M N′ : ℕ
  e  = n ⊗ 1
  M  = ω e
  N′ = proj₁ (reach arch d l u M)

  open Hats d l u M N′
  open Product d l u M N′
  open Features d k d<2ᵏ l u M N′

  u≤tN : ∀ i → i ℕ.< d → u i ≤ t i N′
  u≤tN = proj₂ (reach arch d l u M)

  module Gs = IsSum (isSumG N)
  module Ss = IsSum (isSumS N)
  module Ts = IsSum (isSumᵗ N)
  module Vs = IsSum isSumVx

  val : (ℕ → Vertex) → A
  val V = f (λ i → pt (V i))

  ----------------------------------------------------------------------
  -- c, the number of permutations of [N], and its inverse

  ε-split : ∀ g → Hits N g ⊎ Σ[ j ∈ ℕ ] (j ℕ.< N × (∀ i → i ℕ.< N → g i ≢ j)) → 0# ≤ ε N g
  ε-split g (inj₁ hit)            = ≤-respʳ-≈ (sym (ε-hit N g hit)) (<⇒≤ 0<1)
  ε-split g (inj₂ (j , j<N , no)) = ≤-reflexive (sym (ε-miss N g j j<N no))

  ε-nonneg : ∀ g → 0# ≤ ε N g
  ε-nonneg g = ε-split g (hits? N g)

  c : A
  c = ΣG N (ε N)

  idN : ℕ → ℕ
  idN = norm 0 (λ g → Σ[< N ] g) N (λ i → i)

  1≤c : 1# ≤ c
  1≤c = ≤-respˡ-≈ (ε-hit N idN (λ j j<N → j , j<N , norm-< 0 (λ g → Σ[< N ] g) N (λ i → i) j j<N))
          (Σᶠ-single≤ 0 (λ g → Σ[< N ] g) (isSumΣ N) (λ g w Dw nn → single-Σ N g w Dw nn)
                      N (ε N) (λ i → i) (λ i i<N → i<N) (λ g _ → ε-nonneg g))

  0<c : 0# < c
  0<c = <-≤-trans 0<1 1≤c

  ci : A
  ci = c ⁻¹[ 0<⇒#0 0<c ]

  0≤ci : 0# ≤ ci
  0≤ci = <⇒≤ (0<⇒0<⁻¹ 0<c (0<⇒#0 0<c))

  ci*c : (ci * c) ≈ 1#
  ci*c = ⁻¹-inverseˡ (0<⇒#0 0<c)

  ----------------------------------------------------------------------
  -- The network

  coef : (ℕ → Vertex) → (ℕ → ℕ) → A
  coef V s = ci * (val V * sgn N s)

  Bsum : A
  Bsum = Σᵗ N (λ V → ΣS N (λ s → ∣ coef V s ∣))

  K₂ n′ : ℕ
  K₂ = proj₁ (bound-ℕ arch Bsum)
  n′ = e ⊗ K₂

  Pd = relu-deep-sets arch N 0# (fromℕ N) (0≤fromℕ N) (Prod N) (prod-uc arch N , prod-symmetric N) n′

  net′ : SetNet 1
  net′ = proj₁ Pd

  open SetNet net′ renaming (K to K′; Dρ to Dρ′; φ to φ′; ρ to ρ′)

  Dφ : ℕ
  Dφ = suc k ℕ.+ 1

  block : (ℕ → Vertex) → (ℕ → ℕ) → Block d Dφ Dρ′
  block V s = record { K = K′ ; φ = featᵈ N V s ▷ φ′ ; ρ = ρ′ }

  Σvxᵇ : (Vertex → Block d Dφ Dρ′) → Block d Dφ Dρ′
  Σvxᵇ = Σᶠᵇ 0 (λ g → Σ[< K ] g) (Σ-cong K) (Σᵇ K) (⟦Σᵇ⟧ K) d

  ⟦Σvxᵇ⟧ : ∀ G N₀ y → ⟦ Σvxᵇ G ⟧ᵇ N₀ y ≈ Σvx (λ v → ⟦ G v ⟧ᵇ N₀ y)
  ⟦Σvxᵇ⟧ = ⟦Σᶠᵇ⟧ 0 (λ g → Σ[< K ] g) (Σ-cong K) (Σᵇ K) (⟦Σᵇ⟧ K) d

  Σᵗᵇ : ((ℕ → Vertex) → Block d Dφ Dρ′) → Block d Dφ Dρ′
  Σᵗᵇ = Σᶠᵇ (λ _ → 0) Σvx Vs.cong Σvxᵇ ⟦Σvxᵇ⟧ N

  ΣSᵇ : ((ℕ → ℕ) → Block d Dφ Dρ′) → Block d Dφ Dρ′
  ΣSᵇ = Σᶠᵇ 0 (λ g → Σ[< 2 ] g) (Σ-cong 2) (Σᵇ 2) (⟦Σᵇ⟧ 2) N

  net = toSetNetᵈ (Σᵗᵇ (λ V → ΣSᵇ (λ s → coef V s ⊙ᵇ block V s)))

  swapTG : Swap (Σᵗ N) (ΣG N)
  swapTG = Σᶠ-swap (λ _ → 0) Σvx isSumVx {T = ΣG N}
             (Σᶠ-swap 0 (λ g → Σ[< K ] g) (isSumΣ K) {T = ΣG N}
               (Swap-sym {S = ΣG N} {T = λ g → Σ[< K ] g}
                 (Σᶠ-swap 0 (λ g → Σ[< N ] g) (isSumΣ N) {T = λ g → Σ[< K ] g} (swapΣ N K) N))
               d)
             N

  ----------------------------------------------------------------------
  -- The error

  within : ∀ x → _∈ᵀ[_,_] {N} {d} x l u → ∣ f x - ⟦ net ⟧ˢᵉᵗᵈ N x ∣ ≤ 1/[1+ n ]
  within x x∈ = ∣∣≤-resp-≈ split (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ part₁ part₂))
    where
    P B : (ℕ → Vertex) → (ℕ → ℕ) → A
    P V s = Prod N (λ i → feature N V s (x i))
    B V s = ⟦ block V s ⟧ᵇ N x

    R : A
    R = Σᵗ N (λ V → ΣS N (λ s → coef V s * P V s))

    Z : A
    Z = Σᵗ N (λ V → ΣS N (λ s → coef V s * B V s))

    net≈ : ⟦ net ⟧ˢᵉᵗᵈ N x ≈ Z
    net≈ =
      trans (⟦Σᶠᵇ⟧ (λ _ → 0) Σvx Vs.cong Σvxᵇ ⟦Σvxᵇ⟧ N _ N x)
            (Ts.cong (λ V → trans (⟦Σᶠᵇ⟧ 0 (λ g → Σ[< 2 ] g) (Σ-cong 2) (Σᵇ 2) (⟦Σᵇ⟧ 2) N _ N x)
                                  (Ss.cong (λ s → ⟦⊙ᵇ⟧ (coef V s) (block V s) N x))))

    split : ((f x - R) + (R - ⟦ net ⟧ˢᵉᵗᵈ N x)) ≈ (f x - ⟦ net ⟧ˢᵉᵗᵈ N x)
    split = solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (f x) R (⟦ net ⟧ˢᵉᵗᵈ N x)

    --------------------------------------------------------------------
    -- part₂: each block is within ε′ of its product

    B≈ : ∀ V s → B V s ≈ ⟦ net′ ⟧ˢᵉᵗ N (λ i → feature N V s (x i))
    B≈ V s = ⟦⟧ᵈ-cong ρ′ (λ j _ → Σ-cong N (λ i →
               trans (⟦▷⟧ (featᵈ N V s) φ′ (x i) j)
                     (⟦⟧ᵈ-cong φ′ (λ { zero _ → ⟦featᵈ⟧ N V s (x i) ; (suc _) (s≤s ()) }) j))) 0

    P-B : ∀ V s → ∣ P V s - B V s ∣ ≤ 1/[1+ n′ ]
    P-B V s = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (B≈ V s))))
                (proj₂ Pd (λ i → feature N V s (x i)) (λ i _ → feature∈ N V s (x i)))

    diff≈ : Σᵗ N (λ V → ΣS N (λ s → coef V s * (P V s - B V s))) ≈ (R - Z)
    diff≈ =
      trans (Ts.cong (λ V → trans (Ss.cong (λ s → solve 3 (λ q p b → q :* (p :- b) := q :* p :- q :* b)
                                                         refl (coef V s) (P V s) (B V s)))
                                  (Ss.minus _ _)))
            (Ts.minus _ _)

    part₂ : ∣ R - ⟦ net ⟧ˢᵉᵗᵈ N x ∣ ≤ 1/[1+ e ]
    part₂ =
      ∣∣≤-resp-≈ (trans diff≈ (+-cong refl (-‿cong (sym net≈))))
        (≤-trans (Ts.∣∣≤ _)
        (≤-trans (Ts.mono (λ V → ≤-trans (Ss.∣∣≤ _) (Ss.mono (λ s →
                    ≤-respˡ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ _ _)) (*-mono-≤ˡ (0≤∣x∣ _) (P-B V s))))))
        (≤-trans (≤-reflexive (trans (Ts.cong (λ V → Ss.*ʳ ε′ (λ s → ∣ coef V s ∣))) (Ts.*ʳ ε′ _)))
        (≤-respʳ-≈ (1/[1+]-⊗ e K₂)
          (*-mono-≤-nonneg (0≤1/[1+] n′) (≤-trans (proj₂ (bound-ℕ arch Bsum)) (fromℕ≤suc K₂)))))))
      where
      ε′ = 1/[1+ n′ ]

    --------------------------------------------------------------------
    -- part₁: R is a mean of interpolants over the permutations

    ε₁ : A
    ε₁ = 1/[1+ e ]

    X : (ℕ → ℕ) → A
    X g = Σᵗ N (λ V → W g N V x * val V)

    Z₁ : A
    Z₁ = ΣG N (λ g → ε N g * X g)

    R≈ : R ≈ (ci * Z₁)
    R≈ =
      trans (Ts.cong (λ V →
               trans (Ss.cong (λ s → solve 4 (λ i v g p → (i :* (v :* g)) :* p := i :* (v :* (g :* p)))
                                            refl ci (val V) (sgn N s) (P V s)))
               (trans (Ss.*ˡ ci _) (*-cong refl (Ss.*ˡ (val V) _)))))
      (trans (Ts.*ˡ ci _)
      (*-cong refl
        (trans (Ts.cong (λ V →
                  trans (*-cong refl (ryser N (λ i j → hat (V j) (x i))))
                  (trans (sym (Gs.*ˡ (val V) _))
                         (Gs.cong (λ g → solve 3 (λ v q w → v :* (q :* w) := q :* (w :* v))
                                               refl (val V) (ε N g) (W g N V x))))))
        (trans (swapTG (λ V g → ε N g * (W g N V x * val V)))
               (Gs.cong (λ g → Ts.*ˡ (ε N g) _))))))

    near : ∀ {g} (p : IsPerm N g) V → (∀ i → i ℕ.< N → Close d h (x i) (pt (V (g i)))) → ∣ f x - val V ∣ ≤ ε₁
    near {g} p V close =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (symm g p (λ i → pt (V i)))))
        (est e x (λ i → pt (V (g i))) x∈ (λ i i<N → pt∈ (V (g i)) (x∈ i i<N)) close)

    term : ∀ g → (∀ i → i ℕ.< N → g i ℕ.< N) → ∣ ε N g * (f x - X g) ∣ ≤ (ε N g * ε₁)
    term g g< = cases (hits? N g)
      where
      cases : Hits N g ⊎ Σ[ j ∈ ℕ ] (j ℕ.< N × (∀ i → i ℕ.< N → g i ≢ j)) →
              ∣ ε N g * (f x - X g) ∣ ≤ (ε N g * ε₁)
      cases (inj₁ hit) =
        ∣∣≤-resp-≈ (sym (trans (*-cong e1 refl) (*-identityˡ _)))
          (≤-respʳ-≈ (sym (trans (*-cong e1 refl) (*-identityˡ ε₁)))
            (bound-W val (perm N g g< hit) x∈ u≤tN (near (perm N g g< hit))))
        where e1 = ε-hit N g hit
      cases (inj₂ (j , j<N , no)) =
        ∣∣≤-resp-≈ (sym (trans (*-cong e0 refl) (zeroˡ _)))
          (≤-respʳ-≈ (sym (trans (*-cong e0 refl) (zeroˡ ε₁))) (∣∣≤-nonneg ≤-refl))
        where e0 = ε-miss N g j j<N no

    bound₁ : ∣ (c * f x) - Z₁ ∣ ≤ (c * ε₁)
    bound₁ =
      ∣∣≤-resp-≈ eq
        (≤-trans (Gs.∣∣≤ _)
        (≤-trans (Gs.mono< (λ g g< → term g g<))
                 (≤-reflexive (Gs.*ʳ ε₁ (ε N)))))
      where
      eq : ΣG N (λ g → ε N g * (f x - X g)) ≈ ((c * f x) - Z₁)
      eq = trans (Gs.cong (λ g → solve 3 (λ q a b → q :* (a :- b) := q :* a :- q :* b) refl (ε N g) (f x) (X g)))
           (trans (Gs.minus _ _) (+-cong (Gs.*ʳ (f x) (ε N)) refl))

    part₁ : ∣ f x - R ∣ ≤ ε₁
    part₁ =
      ∣∣≤-resp-≈ (trans eq (+-cong refl (-‿cong (sym R≈))))
        (≤-respˡ-≈ (nonneg-*∣∣ 0≤ci _)
          (≤-trans (*-mono-≤ˡ 0≤ci bound₁)
                   (≤-reflexive (trans (sym (*-assoc ci c ε₁)) (trans (*-cong ci*c refl) (*-identityˡ ε₁))))))
      where
      eq : (ci * ((c * f x) - Z₁)) ≈ (f x - (ci * Z₁))
      eq = trans (solve 4 (λ i c f z → i :* ((c :* f) :- z) := ((i :* c) :* f) :- (i :* z)) refl ci c (f x) Z₁)
                 (+-cong (trans (*-cong ci*c refl) (*-identityˡ (f x))) refl)
