{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transformers with positional encodings are universal (UAT.md, phase 6,
-- step 4).
--
--   relu-transformer-pos
--     For a uniformly continuous F : (A^d₀)ⁿ → (A^d₁)ⁿ on [l, u]ⁿ (no
--     symmetry), every precision m has a transformer whose output on the
--     tokens x_j with the one-hot position e_j in d₀ … d₀ + n − 1 is
--     within 1/[1+ m ] of F.
--
-- The equivariant theorem (UAT.Transformer.Equivariant) at dimension
-- d₀ + n applies to
--
--   posT Z i c = Σₖ Z_i,d₀+k · F (clamp (Σⱼ Z_j,d₀+k · Z_j)) k c
--
-- which averages F over the token mixture W k = Σⱼ pⱼₖ xⱼ, clamped into
-- the box (the mixture of tokens can leave the box).  posT is equivariant
-- (the mixture does not depend on the order of the tokens), uniformly
-- continuous on the box with positions in [0, 1], and on one-hot positions
-- W k = x k, so posT = F.  The box [l, u] must be well formed (l ≤ u).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Positional
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base as Sum using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-nonneg)
open import Upstream.Field.Abs F L using (∣x⊓u-y⊓u∣≤; ∣x⊔u-y⊔u∣≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x; y≤x⇒x⊔y≈x)
open IsPseudoOrderedLattice L using (y≤x⊔y; x⊓y≤y; ⊓-cong; ⊔-cong)
open import Upstream.Series.Base F L using (δ; Σ-δ)

open import UAT.Base F L using (Point; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsPerm)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Net.Deep F L using (≡⇒≈)
open import UAT.Net.Transformer F L
open import UAT.Series F L using (Σ-perm)
open import UAT.Transformer.Bounded F L using (bounded-tuple; box-bound)
open import UAT.Transformer.Target F L
open import UAT.Transformer.Equivariant F L using (relu-transformer-equivariant)

------------------------------------------------------------------------
-- Definitions

δ-sym : ∀ i j → δ i j ≡ δ j i
δ-sym zero    zero    = ≡.refl
δ-sym zero    (suc j) = ≡.refl
δ-sym (suc i) zero    = ≡.refl
δ-sym (suc i) (suc j) = δ-sym i j

-- The tokens with their one-hot positions.
posEnc : ℕ → Tuple → Tuple
posEnc d₀ X j = pick d₀ (X j) (λ k → δ j k)

clampT : Point → Point → Tuple → Tuple
clampT l u V k e = (V k e ⊔ l e) ⊓ u e

-- Σⱼ pⱼₖ xⱼ
mixT : ℕ → ℕ → Tuple → Tuple
mixT d₀ n Z k e = Σ[< n ] λ j → (Z j (d₀ ℕ.+ k) * Z j e)

Wt : ℕ → ℕ → Point → Point → Tuple → Tuple
Wt d₀ n l u Z = clampT l u (mixT d₀ n Z)

posT : ℕ → ℕ → Point → Point → (Tuple → Tuple) → Tuple → Tuple
posT d₀ n l u F′ Z i c = Σ[< n ] λ k → (Z i (d₀ ℕ.+ k) * F′ (Wt d₀ n l u Z) k c)

------------------------------------------------------------------------
-- The clamp

clamp-∈ : ∀ {d₀ l u} → (∀ e → e ℕ.< d₀ → l e ≤ u e) → ∀ n V → _∈ᵀ[_,_] {n} {d₀} (clampT l u V) l u
clamp-∈ wf n V k k<n e e<d₀ = mk∈ (⊓-glb (y≤x⊔y (V k e) _) (wf e e<d₀)) (x⊓y≤y _ _)

clamp-id : ∀ {y lo hi} → lo ≤ y → y ≤ hi → ((y ⊔ lo) ⊓ hi) ≈ y
clamp-id lo≤y y≤hi = trans (⊓-cong (y≤x⇒x⊔y≈x lo≤y) refl) (x≤y⇒x⊓y≈x y≤hi)

clamp-close : ∀ {x y lo hi c} → ∣ x - y ∣ ≤ c → ∣ ((x ⊔ lo) ⊓ hi) - ((y ⊔ lo) ⊓ hi) ∣ ≤ c
clamp-close h = ∣x⊓u-y⊓u∣≤ (∣x⊔u-y⊔u∣≤ h)

------------------------------------------------------------------------
-- Membership in the box with positions

restrictP : ∀ {n d₀ m l u Z} → _∈ᵀ[_,_] {n} {d₀ ℕ.+ m} Z (boxL d₀ l) (boxU d₀ u) →
            _∈ᵀ[_,_] {n} {d₀} Z l u
restrictP {m = m} {l} {u} {Z} Z∈ j j<n e e<d₀ =
  ≡.subst₂ (λ p q → Z j e ∈[ p , q ])
           (pick-< _ l (λ _ → 0#) e e<d₀) (pick-< _ u (λ _ → 1#) e e<d₀)
           (Z∈ j j<n e (ℕP.<-≤-trans e<d₀ (ℕP.m≤m+n _ m)))

pos∈ : ∀ {n d₀ l u Z} → _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} Z (boxL d₀ l) (boxU d₀ u) →
       ∀ j → j ℕ.< n → ∀ k → k ℕ.< n → Z j (d₀ ℕ.+ k) ∈[ 0# , 1# ]
pos∈ {n} {d₀} {l} {u} {Z} Z∈ j j<n k k<n =
  ≡.subst₂ (λ p q → Z j (d₀ ℕ.+ k) ∈[ p , q ])
           (pick-+ d₀ l (λ _ → 0#) k) (pick-+ d₀ u (λ _ → 1#) k)
           (Z∈ j j<n (d₀ ℕ.+ k) (ℕP.+-monoʳ-< d₀ k<n))

≤1 : ∀ {x} → x ∈[ 0# , 1# ] → ∣ x ∣ ≤ 1#
≤1 x∈ = ≤-trans (∣∣≤-nonneg (_∈[_,_].lo x∈)) (_∈[_,_].hi x∈)

posEnc∈ : ∀ n d₀ l u X → _∈ᵀ[_,_] {n} {d₀} X l u →
          _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} (posEnc d₀ X) (boxL d₀ l) (boxU d₀ u)
posEnc∈ n d₀ l u X X∈ j j<n e e<dn =
  Sum.[ (λ e<d₀ → ≡.subst₂ (λ p q → posEnc d₀ X j e ∈[ p , q ])
                    (≡.sym (pick-< d₀ l (λ _ → 0#) e e<d₀)) (≡.sym (pick-< d₀ u (λ _ → 1#) e e<d₀))
                    (≡.subst (λ v → v ∈[ l e , u e ]) (≡.sym (pick-< d₀ (X j) (λ k → δ j k) e e<d₀))
                             (X∈ j j<n e e<d₀)))
      , (λ d₀≤e →
           let k   = e ℕ.∸ d₀
               eq  = ℕP.m+[n∸m]≡n d₀≤e
               k<n = ℕP.+-cancelˡ-< d₀ k n (≡.subst (ℕ._< d₀ ℕ.+ n) (≡.sym eq) e<dn)
           in ≡.subst (λ e′ → posEnc d₀ X j e′ ∈[ boxL d₀ l e′ , boxU d₀ u e′ ]) eq
                (≡.subst₂ (λ p q → posEnc d₀ X j (d₀ ℕ.+ k) ∈[ p , q ])
                   (≡.sym (pick-+ d₀ l (λ _ → 0#) k)) (≡.sym (pick-+ d₀ u (λ _ → 1#) k))
                   (≡.subst (λ v → v ∈[ 0# , 1# ]) (≡.sym (pick-+ d₀ (X j) (λ k′ → δ j k′) k))
                            (δ∈ j k))))
      ]′ (ℕP.<-≤-connex e d₀)
  where open import UAT.Transformer.Equivariant F L using (δ∈)

------------------------------------------------------------------------
-- posT is equivariant

posT-equivariant : IsArchimedean → ∀ n d₀ d₁ l u F′ → (∀ e → e ℕ.< d₀ → l e ≤ u e) →
                   IsUCᵗ n d₀ d₁ l u F′ → Equivariant n d₁ (posT d₀ n l u F′)
posT-equivariant arch n d₀ d₁ l u F′ wf uc σ p Z i c i<n c<d₁ =
  Σ-cong< n (λ k k<n → *-cong refl
    (UC-≈ arch n d₀ d₁ l u F′ uc (Wt d₀ n l u (λ j → Z (σ j))) (Wt d₀ n l u Z)
          (clamp-∈ wf n _) (clamp-∈ wf n _)
          (λ k′ _ e _ → ⊓-cong (⊔-cong (Σ-perm p (λ j → (Z j (d₀ ℕ.+ k′) * Z j e))) refl) refl)
          k k<n c c<d₁))

------------------------------------------------------------------------
-- posT on one-hot positions is F

Wt-pos : ∀ n d₀ l u X → _∈ᵀ[_,_] {n} {d₀} X l u →
         ∀ k → k ℕ.< n → ∀ e → e ℕ.< d₀ → Wt d₀ n l u (posEnc d₀ X) k e ≈ X k e
Wt-pos n d₀ l u X X∈ k k<n e e<d₀ =
  trans (⊓-cong (⊔-cong mix refl) refl)
        (clamp-id (_∈[_,_].lo (X∈ k k<n e e<d₀)) (_∈[_,_].hi (X∈ k k<n e e<d₀)))
  where
  mix : mixT d₀ n (posEnc d₀ X) k e ≈ X k e
  mix = trans (Σ-cong< n (λ j _ →
                 trans (*-cong (≡⇒≈ (pick-+ d₀ (X j) (λ k′ → δ j k′) k)) (≡⇒≈ (pick-< d₀ (X j) (λ k′ → δ j k′) e e<d₀)))
                       (*-cong (≡⇒≈ (δ-sym j k)) refl)))
              (Σ-δ n k (λ j → X j e) k<n)

posT-pos : IsArchimedean → ∀ n d₀ d₁ l u F′ → (∀ e → e ℕ.< d₀ → l e ≤ u e) →
           IsUCᵗ n d₀ d₁ l u F′ → ∀ X → _∈ᵀ[_,_] {n} {d₀} X l u →
           ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ → posT d₀ n l u F′ (posEnc d₀ X) i c ≈ F′ X i c
posT-pos arch n d₀ d₁ l u F′ wf uc X X∈ i i<n c c<d₁ =
  trans (Σ-cong< n (λ k _ → *-cong (≡⇒≈ (pick-+ d₀ (X i) (λ k′ → δ i k′) k)) refl))
  (trans (Σ-δ n i (λ k → F′ (Wt d₀ n l u (posEnc d₀ X)) k c) i<n)
         (UC-≈ arch n d₀ d₁ l u F′ uc (Wt d₀ n l u (posEnc d₀ X)) X (clamp-∈ wf n _) X∈
               (Wt-pos n d₀ l u X X∈) i i<n c c<d₁))

------------------------------------------------------------------------
-- posT is uniformly continuous on the box

posT-uc : IsArchimedean → ∀ n d₀ d₁ l u F′ → (∀ e → e ℕ.< d₀ → l e ≤ u e) →
          IsUCᵗ n d₀ d₁ l u F′ →
          IsUCᵗ n (d₀ ℕ.+ n) d₁ (boxL d₀ l) (boxU d₀ u) (posT d₀ n l u F′)
posT-uc arch n d₀ d₁ l u F′ wf uc = record { ω = ωP ; est = estP }
  where
  Kx : ℕ
  Kx = proj₁ (box-bound arch d₀ l u)

  bndOf : ∀ c → Dec (c ℕ.< d₁) →
          Σ[ K ∈ ℕ ] (c ℕ.< d₁ → ∀ V → _∈ᵀ[_,_] {n} {d₀} V l u → ∀ k → k ℕ.< n → ∣ F′ V k c ∣ ≤ fromℕ K)
  bndOf c (yes c<d₁) =
    let b = bounded-tuple arch n d₀ l u (λ V k → F′ V k c) (IsUCᵗ.ω uc c)
              (λ m X Y X∈ Y∈ cl j j<n → IsUCᵗ.est uc c c<d₁ m X Y X∈ Y∈ cl j j<n)
    in proj₁ b , (λ _ → proj₂ b)
  bndOf c (no ¬c<d₁) = 0 , (λ c<d₁ → ⊥-elim (¬c<d₁ c<d₁))

  KB : ℕ → ℕ
  KB c = proj₁ (bndOf c (c ℕP.<? d₁))

  bF : ∀ c → c ℕ.< d₁ → ∀ V → _∈ᵀ[_,_] {n} {d₀} V l u → ∀ k → k ℕ.< n → ∣ F′ V k c ∣ ≤ fromℕ (KB c)
  bF c = proj₂ (bndOf c (c ℕP.<? d₁))

  -- the precision asked of F, and of the tokens
  m₂ : ℕ → ℕ
  m₂ M = (M ⊗ 1) ⊗ n

  qq : ℕ → ℕ → ℕ
  qq c M = IsUCᵗ.ω uc c (m₂ M)

  ωP : ℕ → ℕ → ℕ
  ωP c M = (((qq c M ⊗ 1) ⊗ n) ℕ.+ ((qq c M ⊗ 1) ⊗ (n ℕ.* Kx))) ℕ.+ ((M ⊗ 1) ⊗ (n ℕ.* KB c))

  estP : ∀ c → c ℕ.< d₁ → ∀ M Z Z′ →
         _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} Z (boxL d₀ l) (boxU d₀ u) →
         _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} Z′ (boxL d₀ l) (boxU d₀ u) →
         Closeᵀ n (d₀ ℕ.+ n) 1/[1+ ωP c M ] Z Z′ → ∀ i → i ℕ.< n →
         ∣ posT d₀ n l u F′ Z i c - posT d₀ n l u F′ Z′ i c ∣ ≤ 1/[1+ M ]
  estP c c<d₁ M Z Z′ Z∈ Z′∈ cl i i<n =
    ≤-trans (Σ-prod-close n (λ k → Z i (d₀ ℕ.+ k)) (λ k → Z′ i (d₀ ℕ.+ k))
               (λ k → F′ (Wt d₀ n l u Z) k c) (λ k → F′ (Wt d₀ n l u Z′) k c)
               1/[1+ m₂ M ] 1/[1+ ωP c M ] (KB c)
               (λ k k<n → ≤1 (pos∈ Z∈ i i<n k k<n))
               (λ k k<n → cl i i<n (d₀ ℕ.+ k) (ℕP.+-monoʳ-< d₀ k<n))
               (λ k k<n → IsUCᵗ.est uc c c<d₁ (m₂ M) (Wt d₀ n l u Z) (Wt d₀ n l u Z′)
                            (clamp-∈ wf n _) (clamp-∈ wf n _) (cW M Z Z′ Z∈ Z′∈ cl) k k<n)
               (λ k k<n → bF c c<d₁ (Wt d₀ n l u Z′) (clamp-∈ wf n _) k k<n))
            (two-scale M n (m₂ M) (n ℕ.* KB c) (ωP c M) ℕP.≤-refl
               (ℕP.m≤n+m ((M ⊗ 1) ⊗ (n ℕ.* KB c))
                         (((qq c M ⊗ 1) ⊗ n) ℕ.+ ((qq c M ⊗ 1) ⊗ (n ℕ.* Kx)))))
    where
    -- the mixtures are close
    cW : ∀ M Z Z′ → _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} Z (boxL d₀ l) (boxU d₀ u) →
         _∈ᵀ[_,_] {n} {d₀ ℕ.+ n} Z′ (boxL d₀ l) (boxU d₀ u) →
         Closeᵀ n (d₀ ℕ.+ n) 1/[1+ ωP c M ] Z Z′ →
         Closeᵀ n d₀ 1/[1+ qq c M ] (Wt d₀ n l u Z) (Wt d₀ n l u Z′)
    cW M Z Z′ Z∈ Z′∈ cl k k<n e e<d₀ =
      clamp-close
        (≤-trans (Σ-prod-close n (λ j → Z j (d₀ ℕ.+ k)) (λ j → Z′ j (d₀ ℕ.+ k))
                   (λ j → Z j e) (λ j → Z′ j e) 1/[1+ ωP c M ] 1/[1+ ωP c M ] Kx
                   (λ j j<n → ≤1 (pos∈ Z∈ j j<n k k<n))
                   (λ j j<n → cl j j<n (d₀ ℕ.+ k) (ℕP.+-monoʳ-< d₀ k<n))
                   (λ j j<n → cl j j<n e (ℕP.<-≤-trans e<d₀ (ℕP.m≤m+n d₀ n)))
                   (λ j j<n → proj₂ (box-bound arch d₀ l u) e e<d₀ (Z′ j e) (restrictP Z′∈ j j<n e e<d₀)))
                 (two-scale (qq c M) n (ωP c M) (n ℕ.* Kx) (ωP c M)
                    (ℕP.≤-trans (ℕP.m≤m+n ((qq c M ⊗ 1) ⊗ n) ((qq c M ⊗ 1) ⊗ (n ℕ.* Kx)))
                                (ℕP.m≤m+n _ ((M ⊗ 1) ⊗ (n ℕ.* KB c))))
                    (ℕP.≤-trans (ℕP.m≤n+m ((qq c M ⊗ 1) ⊗ (n ℕ.* Kx)) ((qq c M ⊗ 1) ⊗ n))
                                (ℕP.m≤m+n _ ((M ⊗ 1) ⊗ (n ℕ.* KB c))))))

------------------------------------------------------------------------
-- The theorem

relu-transformer-pos :
  IsArchimedean → ∀ n d₀ d₁ (l u : Point) (F′ : Tuple → Tuple) →
  (∀ e → e ℕ.< d₀ → l e ≤ u e) → IsUCᵗ n d₀ d₁ l u F′ → ∀ m →
  Σ[ D ∈ ℕ ] Σ[ net ∈ TNet D ] ((d₀ ℕ.+ n) ℕ.+ d₁ ℕ.≤ D) ×
    (∀ μ → Mean n μ → ∀ X → _∈ᵀ[_,_] {n} {d₀} X l u →
     ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ →
     ∣ projᵗ (d₀ ℕ.+ n) (⟦ net ⟧ᵗ μ n (padᵗ (d₀ ℕ.+ n) (posEnc d₀ X))) i c - F′ X i c ∣ ≤ 1/[1+ m ])
relu-transformer-pos arch n d₀ d₁ l u F′ wf uc m =
  proj₁ r , proj₁ (proj₂ r) , proj₁ (proj₂ (proj₂ r)) , λ μ hμ X X∈ i i<n c c<d₁ →
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (posT-pos arch n d₀ d₁ l u F′ wf uc X X∈ i i<n c c<d₁)))
      (proj₂ (proj₂ (proj₂ r)) μ hμ (posEnc d₀ X) (posEnc∈ n d₀ l u X X∈) i i<n c c<d₁)
  where
  r = relu-transformer-equivariant arch n (d₀ ℕ.+ n) d₁ (boxL d₀ l) (boxU d₀ u) (posT d₀ n l u F′)
        (posT-equivariant arch n d₀ d₁ l u F′ wf uc) (posT-uc arch n d₀ d₁ l u F′ wf uc) m
