{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The marked target of an equivariant map (UAT.md, phase 6, step 3).
--
--   Equivariant n d₁ f     f (X ∘ σ) i c ≈ f X (σ i) c, for σ a permutation of [n],
--                          i < n and c < d₁
--   IsUCᵗ n d₀ d₁ l u f    a modulus ω c for every output coordinate c < d₁,
--                          for X, Y in the box: closeness in the first d₀
--                          coordinates of every token
--   Fmark n d₀ f c Z      Σⱼ Z j d₀ · f Z j c: token j carries a weight in its
--                          coordinate d₀, and f_j is weighted by it
--   Fmark-symmetric        Fmark is symmetric when f is equivariant
--   Fmark-uc               Fmark is uniformly continuous on the box
--                          Πᵢ<d₀ [lᵢ, uᵢ] × [0, 1] (needs the bound of
--                          UAT.Transformer.Bounded)
--   boxL d₀ l, boxU d₀ u   that box
--
-- At a point (x j, [i = j])ⱼ the weights are one-hot, so Fmark is f_i.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Target
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤-≤; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-resp-≈; ∣∣-cong; ∣∣≤-nonneg; ∣∣≤-intro; ∣x-y∣≈∣y-x∣; ∣∣≤-lower; ∣∣≤-upper; *-mono-≤ˡ)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-mono-≤; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; fromℕ-*; 0≤1/[1+]; 1/[1+]-⊗; 1/[1+]-anti; 1/[1+]-half)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-∣∣≤; Σ-mono<; Σ-*ʳ)
open import UAT.PL.Histogram F L using (Σ-1)
open import Data.Real.Abstract.Inverse F L using (≤0-approx)

open import UAT.Base F L
  using (Point; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsPerm; Symmetricᵀ; IsUniformlyContinuousᵀ)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Series F L using (Σ-perm; isSumΣ; module IsSum)
open import UAT.Transformer.Bounded F L using (bounded-tuple)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Statements

Equivariant : ℕ → ℕ → (Tuple → Tuple) → Set _
Equivariant n d₁ f = ∀ σ → IsPerm n σ → ∀ X i c → i ℕ.< n → c ℕ.< d₁ → f (λ j → X (σ j)) i c ≈ f X (σ i) c

record IsUCᵗ (n d₀ d₁ : ℕ) (l u : Point) (f : Tuple → Tuple) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ → ℕ
    est : ∀ c → c ℕ.< d₁ → ∀ m X Y → _∈ᵀ[_,_] {n} {d₀} X l u → _∈ᵀ[_,_] {n} {d₀} Y l u →
          Closeᵀ n d₀ 1/[1+ ω c m ] X Y → ∀ i → i ℕ.< n → ∣ f X i c - f Y i c ∣ ≤ 1/[1+ m ]

------------------------------------------------------------------------
-- The box with a weight in [0, 1]

boxL boxU : ℕ → Point → Point
boxL d₀ l = pick d₀ l (λ _ → 0#)
boxU d₀ u = pick d₀ u (λ _ → 1#)

pick-at : ∀ {x} {X : Set x} n (p q : ℕ → X) → pick n p q n ≡ q 0
pick-at n p q = ≡.subst (λ e → pick n p q e ≡ q 0) (ℕP.+-identityʳ n) (pick-+ n p q 0)

-- The first d₀ coordinates are in the box.
restrict : ∀ {n d₀ l u Z} → _∈ᵀ[_,_] {n} {suc d₀} Z (boxL d₀ l) (boxU d₀ u) → _∈ᵀ[_,_] {n} {d₀} Z l u
restrict {n} {d₀} {l} {u} {Z} Z∈ j j<n e e<d₀ =
  ≡.subst₂ (λ p q → Z j e ∈[ p , q ])
           (pick-< d₀ l (λ _ → 0#) e e<d₀) (pick-< d₀ u (λ _ → 1#) e e<d₀)
           (Z∈ j j<n e (ℕP.m<n⇒m<1+n e<d₀))

-- The weights are in [0, 1].
weight∈ : ∀ {n d₀ l u Z} → _∈ᵀ[_,_] {n} {suc d₀} Z (boxL d₀ l) (boxU d₀ u) →
          ∀ j → j ℕ.< n → Z j d₀ ∈[ 0# , 1# ]
weight∈ {n} {d₀} {l} {u} {Z} Z∈ j j<n =
  ≡.subst₂ (λ p q → Z j d₀ ∈[ p , q ])
           (pick-at d₀ l (λ _ → 0#)) (pick-at d₀ u (λ _ → 1#))
           (Z∈ j j<n d₀ (ℕP.n<1+n d₀))

------------------------------------------------------------------------
-- The target F (Z) = Σⱼ Z j d₀ · f Z j c

Fmark : ℕ → ℕ → (Tuple → Tuple) → ℕ → Tuple → A
Fmark n d₀ f c Z = Σ[< n ] λ j → (Z j d₀ * f Z j c)

Fmark-symmetric : ∀ n d₀ d₁ f c → c ℕ.< d₁ → Equivariant n d₁ f → Symmetricᵀ n (Fmark n d₀ f c)
Fmark-symmetric n d₀ d₁ f c c<d₁ eqv σ p Z =
  trans (Σ-cong< n (λ j j<n → *-cong refl (eqv σ p Z j c j<n c<d₁)))
        (Σ-perm p (λ k → Z k d₀ * f Z k c))

scale≤ : ∀ q k N → N ℕ.≤ suc k → (fromℕ N * 1/[1+ q ⊗ k ]) ≤ 1/[1+ q ]
scale≤ q k N N≤ =
  ≤-respʳ-≈ (1/[1+]-⊗ q k) (*-mono-≤-nonneg (0≤1/[1+] (q ⊗ k)) (fromℕ-mono-≤ N≤))

Fmark-uc : IsArchimedean → ∀ n d₀ d₁ l u f → IsUCᵗ n d₀ d₁ l u f → ∀ c → c ℕ.< d₁ →
           IsUniformlyContinuousᵀ n (suc d₀) (boxL d₀ l) (boxU d₀ u) (Fmark n d₀ f c)
Fmark-uc arch n d₀ d₁ l u f uc c c<d₁ = record { ω = λ M → ω (e M) ℕ.+ g M ; est = est }
  where
  open IsUCᵗ uc using () renaming (ω to ω′)
  ω : ℕ → ℕ
  ω = ω′ c

  bnd : Σ[ KB ∈ ℕ ] (∀ Z → _∈ᵀ[_,_] {n} {d₀} Z l u → ∀ j → j ℕ.< n → ∣ f Z j c ∣ ≤ fromℕ KB)
  bnd = bounded-tuple arch n d₀ l u (λ Z j → f Z j c) ω
          (λ m X Y X∈ Y∈ cl j j<n → IsUCᵗ.est uc c c<d₁ m X Y X∈ Y∈ cl j j<n)

  KB : ℕ
  KB = proj₁ bnd

  e g : ℕ → ℕ
  e M = (M ⊗ 1) ⊗ n
  g M = (M ⊗ 1) ⊗ (n ℕ.* KB)

  est : ∀ M Z Z′ → _∈ᵀ[_,_] {n} {suc d₀} Z (boxL d₀ l) (boxU d₀ u) →
        _∈ᵀ[_,_] {n} {suc d₀} Z′ (boxL d₀ l) (boxU d₀ u) →
        Closeᵀ n (suc d₀) 1/[1+ ω (e M) ℕ.+ g M ] Z Z′ →
        ∣ Fmark n d₀ f c Z - Fmark n d₀ f c Z′ ∣ ≤ 1/[1+ M ]
  est M Z Z′ Z∈ Z′∈ cl =
    ≤-trans (∣∣≤-resp-≈ (IsSum.minus (isSumΣ n) (λ j → Z j d₀ * f Z j c) (λ j → Z′ j d₀ * f Z′ j c))
                        (≤-trans (Σ-∣∣≤ _ n) (Σ-mono< n term)))
    (≤-respˡ-≈ (sym total)
    (≤-respʳ-≈ (1/[1+]-half M)
       (+-mono-≤-≤ (scale≤ (M ⊗ 1) n n (ℕP.n≤1+n n))
                   (scale≤ (M ⊗ 1) (n ℕ.* KB) (n ℕ.* KB) (ℕP.n≤1+n (n ℕ.* KB))))))
    where
    ε δ′ B r : A
    ε  = 1/[1+ e M ]
    δ′ = 1/[1+ g M ]
    B  = fromℕ KB
    r  = ((1# * ε) + (δ′ * B))

    cl₀ : Closeᵀ n d₀ 1/[1+ ω (e M) ] Z Z′
    cl₀ j j<n e′ e′<d₀ = ≤-trans (cl j j<n e′ (ℕP.m<n⇒m<1+n e′<d₀))
                                 (1/[1+]-anti (ℕP.m≤m+n (ω (e M)) (g M)))

    term : ∀ j → j ℕ.< n → ∣ (Z j d₀ * f Z j c) - (Z′ j d₀ * f Z′ j c) ∣ ≤ r
    term j j<n =
      ∣∣≤-resp-≈ (solve 4 (λ z z′ y y′ → ((z :* (y :- y′)) :+ ((z :- z′) :* y′)) := ((z :* y) :- (z′ :* y′)))
                         refl (Z j d₀) (Z′ j d₀) (f Z j c) (f Z′ j c))
        (∣+∣≤ (∣*∣≤ zm df) (∣*∣≤ dm bd))
      where
      df : ∣ f Z j c - f Z′ j c ∣ ≤ ε
      df = IsUCᵗ.est uc c c<d₁ (e M) Z Z′ (restrict Z∈) (restrict Z′∈) cl₀ j j<n
      dm : ∣ Z j d₀ - Z′ j d₀ ∣ ≤ δ′
      dm = ≤-trans (cl j j<n d₀ (ℕP.n<1+n d₀)) (1/[1+]-anti (ℕP.m≤n+m (g M) (ω (e M))))
      bd : ∣ f Z′ j c ∣ ≤ B
      bd = proj₂ bnd Z′ (restrict Z′∈) j j<n
      zm : ∣ Z j d₀ ∣ ≤ 1#
      zm = ≤-trans (∣∣≤-nonneg (_∈[_,_].lo (weight∈ Z∈ j j<n))) (_∈[_,_].hi (weight∈ Z∈ j j<n))

    -- n · r is at most the two halves
    total : (Σ[< n ] λ _ → r) ≈ ((fromℕ n * ε) + (fromℕ (n ℕ.* KB) * δ′))
    total =
      trans (Σ-cong n (λ _ → sym (*-identityˡ r)))
      (trans (Σ-*ʳ r (λ _ → 1#) n)
      (trans (*-cong (Σ-1 n) refl)
      (trans (solve 4 (λ N ε′ d b → N :* ((con (+ 1) :* ε′) :+ (d :* b)) := (N :* ε′) :+ ((N :* b) :* d))
                      refl (fromℕ n) ε δ′ B)
             (+-cong refl (*-cong (sym (fromℕ-* n KB)) refl)))))

------------------------------------------------------------------------
-- A weighted sum with weights in [-1, 1] and bounded values is close
-- when weights and values are

Σ-prod-close : ∀ n (z z′ y y′ : ℕ → A) (ε δ′ : A) KB →
  (∀ k → k ℕ.< n → ∣ z k ∣ ≤ 1#) → (∀ k → k ℕ.< n → ∣ z k - z′ k ∣ ≤ δ′) →
  (∀ k → k ℕ.< n → ∣ y k - y′ k ∣ ≤ ε) → (∀ k → k ℕ.< n → ∣ y′ k ∣ ≤ fromℕ KB) →
  ∣ (Σ[< n ] λ k → z k * y k) - (Σ[< n ] λ k → z′ k * y′ k) ∣
    ≤ ((fromℕ n * ε) + (fromℕ (n ℕ.* KB) * δ′))
Σ-prod-close n z z′ y y′ ε δ′ KB zb dz dy by =
  ≤-trans (∣∣≤-resp-≈ (IsSum.minus (isSumΣ n) (λ k → z k * y k) (λ k → z′ k * y′ k))
             (≤-trans (Σ-∣∣≤ _ n) (Σ-mono< n term)))
          (≤-respʳ-≈ total ≤-refl)
  where
  r : A
  r = (1# * ε) + (δ′ * fromℕ KB)

  term : ∀ k → k ℕ.< n → ∣ (z k * y k) - (z′ k * y′ k) ∣ ≤ r
  term k k<n =
    ∣∣≤-resp-≈ (solve 4 (λ z z′ y y′ → ((z :* (y :- y′)) :+ ((z :- z′) :* y′)) := ((z :* y) :- (z′ :* y′)))
                       refl (z k) (z′ k) (y k) (y′ k))
      (∣+∣≤ (∣*∣≤ (zb k k<n) (dy k k<n)) (∣*∣≤ (dz k k<n) (by k k<n)))

  total : (Σ[< n ] λ _ → r) ≈ ((fromℕ n * ε) + (fromℕ (n ℕ.* KB) * δ′))
  total =
    trans (Σ-cong n (λ _ → sym (*-identityˡ r)))
    (trans (Σ-*ʳ r (λ _ → 1#) n)
    (trans (*-cong (Σ-1 n) refl)
    (trans (solve 4 (λ N ε′ d b → N :* ((con (+ 1) :* ε′) :+ (d :* b)) := (N :* ε′) :+ ((N :* b) :* d))
                    refl (fromℕ n) ε δ′ (fromℕ KB))
           (+-cong refl (*-cong (sym (fromℕ-* n KB)) refl)))))

-- n ε + N δ is at most 1/[1+ q ] when δ is small enough
two-scale : ∀ q N₁ g₁ N₂ g₂ → ((q ⊗ 1) ⊗ N₁) ℕ.≤ g₁ → ((q ⊗ 1) ⊗ N₂) ℕ.≤ g₂ →
            ((fromℕ N₁ * 1/[1+ g₁ ]) + (fromℕ N₂ * 1/[1+ g₂ ])) ≤ 1/[1+ q ]
two-scale q N₁ g₁ N₂ g₂ h₁ h₂ = ≤-respʳ-≈ (1/[1+]-half q) (+-mono-≤-≤ (part N₁ g₁ h₁) (part N₂ g₂ h₂))
  where
  part : ∀ N g → ((q ⊗ 1) ⊗ N) ℕ.≤ g → (fromℕ N * 1/[1+ g ]) ≤ 1/[1+ q ⊗ 1 ]
  part N g h = ≤-trans (*-mono-≤ˡ (0≤fromℕ N) (1/[1+]-anti h)) (scale≤ (q ⊗ 1) N N (ℕP.n≤1+n N))

------------------------------------------------------------------------
-- A uniformly continuous map respects equality of the tokens' inputs

UC-≈ : IsArchimedean → ∀ n d₀ d₁ l u f → IsUCᵗ n d₀ d₁ l u f → ∀ X Y →
       _∈ᵀ[_,_] {n} {d₀} X l u → _∈ᵀ[_,_] {n} {d₀} Y l u →
       (∀ j → j ℕ.< n → ∀ e → e ℕ.< d₀ → X j e ≈ Y j e) →
       ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ → f X i c ≈ f Y i c
UC-≈ arch n d₀ d₁ l u f uc X Y X∈ Y∈ eq i i<n c c<d₁ = ≤-antisym′ x≤y y≤x
  where
  bnd : ∀ m → ∣ f X i c - f Y i c ∣ ≤ 1/[1+ m ]
  bnd m = IsUCᵗ.est uc c c<d₁ m X Y X∈ Y∈
            (λ j j<n e e<d₀ → ≈0⇒∣∣≤ (trans (+-cong (eq j j<n e e<d₀) refl) (-‿inverseʳ (Y j e)))
                                      (0≤1/[1+] (IsUCᵗ.ω uc c m)))
            i i<n

  d≤0 : (f X i c - f Y i c) ≤ 0#
  d≤0 = ≤0-approx arch (λ m → ∣∣≤-lower (bnd m))

  e≤0 : (- (f X i c - f Y i c)) ≤ 0#
  e≤0 = ≤0-approx arch (λ m → ∣∣≤-upper (bnd m))

  x≤y : f X i c ≤ f Y i c
  x≤y = ≤-respˡ-≈ (solve 2 (λ x y → (x :- y) :+ y := x) refl (f X i c) (f Y i c))
          (≤-respʳ-≈ (+-identityˡ (f Y i c)) (+-mono-≤ (f Y i c) d≤0))

  y≤x : f Y i c ≤ f X i c
  y≤x = ≤-respˡ-≈ (solve 2 (λ x y → (:- (x :- y)) :+ x := y) refl (f X i c) (f Y i c))
          (≤-respʳ-≈ (+-identityˡ (f X i c)) (+-mono-≤ (f X i c) e≤0))
