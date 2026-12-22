{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transformers are universal for equivariant maps (UAT.md, phase 6,
-- step 3).
--
--   relu-transformer-equivariant
--     For a uniformly continuous equivariant f on [l, u]ⁿ (tokens in A^d₀,
--     outputs in A^d₁), every precision m has a transformer (blocks with
--     one attention matrix and one ReLU network each, mean attention
--     weights μ with n μ = 1) whose output, read from the coordinates
--     d₀ … d₀ + d₁ − 1 of the padded input, is within 1/[1+ m ] of f.
--
-- Per output coordinate c the marked map F_c (UAT.Transformer.Target) is
-- a symmetric uniformly continuous function, so UAT.SetD approximates it
-- by a deep set; UAT.Transformer.Chain computes that deep set at every
-- token.  The chains for c = 0 … d₁ − 1 run one after the other, chain c
-- writing at the cell d₀ + c and from a frontier fr c on, which each
-- chain moves on.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Equivariant
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using ()
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣∣≤-resp-≈; ∣∣-cong; ∣x-y∣≈∣y-x∣)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-*ʳ)
open import Upstream.Series.Base F L using (δ; Σ-δ)
import Upstream.Series.Base F L as USB

open import UAT.Base F L using (Point; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsUniformlyContinuousᵀ; Symmetricᵀ)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Net.Deep F L using (≡⇒≈)
open import UAT.Net.Set F L using (SetNetᵈ; ⟦_⟧ˢᵉᵗᵈ; DeepSetsᵈ-UAT)
open import UAT.SetD F L using (relu-deep-setsᵈ)
open import UAT.Net.Transformer F L
open import UAT.Transformer.Layout F L using (Fresh)
open import UAT.Transformer.Mark F L using (marked; δ-case)
open import UAT.Transformer.Chain F L using (module Chain)
open import UAT.Transformer.Target F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

δ∈ : ∀ i j → δ i j ∈[ 0# , 1# ]
δ∈ zero    zero    = mk∈ (<⇒≤ 0<1) ≤-refl
δ∈ zero    (suc j) = mk∈ ≤-refl (<⇒≤ 0<1)
δ∈ (suc i) zero    = mk∈ ≤-refl (<⇒≤ 0<1)
δ∈ (suc i) (suc j) = δ∈ i j

-- The statement; the dimension D is the final frontier.
relu-transformer-equivariant :
  IsArchimedean → ∀ n d₀ d₁ (l u : Point) (f : Tuple → Tuple) →
  Equivariant n d₁ f → IsUCᵗ n d₀ d₁ l u f → ∀ m →
  Σ[ D ∈ ℕ ] Σ[ net ∈ TNet D ] (d₀ ℕ.+ d₁ ℕ.≤ D) ×
    (∀ μ → Mean n μ → ∀ X → _∈ᵀ[_,_] {n} {d₀} X l u →
     ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ →
     ∣ projᵗ d₀ (⟦ net ⟧ᵗ μ n (padᵗ d₀ X)) i c - f X i c ∣ ≤ 1/[1+ m ])
relu-transformer-equivariant arch n d₀ d₁ l u f eqv uc m = fr d₁ , allT (fr d₁) d₁ , fr0≤ d₁ , main
  where
  m′ : ℕ
  m′ = m ⊗ 1

  Dφ : ℕ
  Dφ = ⌈log₂ (suc (suc d₀)) ⌉ ℕ.+ 1

  rds = relu-deep-setsᵈ arch (suc d₀) n (boxL d₀ l) (boxU d₀ u)

  -- a network for F_c, or for 0 when c is not an output
  Zero : Tuple → A
  Zero _ = 0#

  zero-good : IsUniformlyContinuousᵀ n (suc d₀) (boxL d₀ l) (boxU d₀ u) Zero × Symmetricᵀ n Zero
  zero-good = record { ω = λ _ → 0 ; est = λ M X Y _ _ _ → ≈0⇒∣∣≤ (-‿inverseʳ 0#) (0≤1/[1+] M) }
    , (λ σ p x → refl)

  chosen : ∀ c → Dec (c ℕ.< d₁) →
           Σ[ net ∈ SetNetᵈ (suc d₀) (suc Dφ) ]
             (c ℕ.< d₁ → ∀ x → _∈ᵀ[_,_] {n} {suc d₀} x (boxL d₀ l) (boxU d₀ u) →
              ∣ Fmark n d₀ f c x - ⟦ net ⟧ˢᵉᵗᵈ n x ∣ ≤ 1/[1+ m′ ])
  chosen c (yes c<d₁) =
    proj₁ (rds (Fmark n d₀ f c) (Fmark-uc arch n d₀ d₁ l u f uc c c<d₁ , Fmark-symmetric n d₀ d₁ f c c<d₁ eqv) m′)
    , (λ _ → proj₂ (rds (Fmark n d₀ f c) (Fmark-uc arch n d₀ d₁ l u f uc c c<d₁ , Fmark-symmetric n d₀ d₁ f c c<d₁ eqv) m′))
  chosen c (no ¬c<d₁) =
    proj₁ (rds Zero zero-good m′) , (λ c<d₁ → ⊥-elim (¬c<d₁ c<d₁))

  netOf : ℕ → SetNetᵈ (suc d₀) (suc Dφ)
  netOf c = proj₁ (chosen c (c ℕP.<? d₁))

  okOf : ∀ c → c ℕ.< d₁ → ∀ x → _∈ᵀ[_,_] {n} {suc d₀} x (boxL d₀ l) (boxU d₀ u) →
         ∣ Fmark n d₀ f c x - ⟦ netOf c ⟧ˢᵉᵗᵈ n x ∣ ≤ 1/[1+ m′ ]
  okOf c = proj₂ (chosen c (c ℕP.<? d₁))

  module C (c : ℕ) = Chain d₀ {Dφ} (netOf c)

  o₀ : ℕ
  o₀ = d₀ ℕ.+ d₁

  fr : ℕ → ℕ
  fr zero    = o₀
  fr (suc k) = C.fB k (fr k)

  ν : A
  ν = Σ[< n ] (λ _ → 1#)

  allT : ∀ D → ℕ → TNet D
  allT D zero    = []
  allT D (suc k) = allT D k ++ C.chain k D ν (fr k) (d₀ ℕ.+ k)

  fr0≤ : ∀ k → o₀ ℕ.≤ fr k
  fr0≤ zero    = ℕP.≤-refl
  fr0≤ (suc k) = ℕP.≤-trans (fr0≤ k) (C.o≤fB k (fr k))

  fr-add : ∀ j k → fr j ℕ.≤ fr (j ℕ.+ k)
  fr-add j zero    = ℕP.≤-reflexive (≡.cong fr (≡.sym (ℕP.+-identityʳ j)))
  fr-add j (suc k) =
    ℕP.≤-trans (fr-add j k)
      (ℕP.≤-trans (C.o≤fB (j ℕ.+ k) (fr (j ℕ.+ k)))
                  (ℕP.≤-reflexive (≡.cong fr (≡.sym (ℕP.+-suc j k)))))

  fr-mono : ∀ j k → j ℕ.≤ k → fr j ℕ.≤ fr k
  fr-mono j k j≤k =
    ℕP.≤-trans (fr-add j (k ℕ.∸ j)) (ℕP.≤-reflexive (≡.cong fr (ℕP.m+[n∸m]≡n j≤k)))

  ----------------------------------------------------------------------
  -- One input

  module Run (μ : A) (hμ : Mean n μ) (X : Tuple) (X∈ : _∈ᵀ[_,_] {n} {d₀} X l u) where

    X⁰ : Tuple
    X⁰ = padᵗ d₀ X

    D : ℕ
    D = fr d₁

    hν : (ν * μ) ≈ 1#
    hν = trans (sym (Σ-*ʳ μ (λ _ → 1#) n)) (trans (Σ-cong n (λ _ → *-identityˡ μ)) hμ)

    Y : ℕ → Tuple
    Y zero    = X⁰
    Y (suc k) = ⟦ C.chain k D ν (fr k) (d₀ ℕ.+ k) ⟧ᵗ μ n (Y k)

    Y≡ : ∀ k → Y k ≡ ⟦ allT D k ⟧ᵗ μ n X⁰
    Y≡ zero    = ≡.refl
    Y≡ (suc k) = ≡.trans (≡.cong (⟦ C.chain k D ν (fr k) (d₀ ℕ.+ k) ⟧ᵗ μ n) (Y≡ k))
                         (≡.sym (⟦++⟧ (allT D k) (C.chain k D ν (fr k) (d₀ ℕ.+ k)) μ n X⁰))

    T : ℕ → ℕ → A
    T c i = ⟦ netOf c ⟧ˢᵉᵗᵈ n (marked d₀ X (λ k → δ i k))

    Inv : ℕ → Set _
    Inv k = (∀ i → i ℕ.< n → ∀ e → e ℕ.< d₀ → Y k i e ≈ X i e)
          × (∀ i → i ℕ.< n → ∀ c → c ℕ.< k → Y k i (d₀ ℕ.+ c) ≈ T c i)
          × (∀ i → i ℕ.< n → ∀ e → d₀ ℕ.+ k ℕ.≤ e → e ℕ.< o₀ → Y k i e ≈ 0#)
          × (∀ i → i ℕ.< n → Fresh (fr k) (Y k i))

    pad0 : ∀ i e → d₀ ℕ.≤ e → X⁰ i e ≈ 0#
    pad0 i e d₀≤e =
      ≡.subst (λ q → X⁰ i q ≈ 0#) (ℕP.m+[n∸m]≡n d₀≤e) (≡⇒≈ (padᵗ-≥ d₀ X i (e ℕ.∸ d₀)))

    base : Inv 0
    base = (λ i _ e e<d₀ → ≡⇒≈ (padᵗ-< d₀ X i e e<d₀))
         , (λ i _ c ())
         , (λ i _ e h _ → pad0 i e (ℕP.≤-trans (ℕP.m≤m+n d₀ 0) h))
         , (λ i _ e h → pad0 i e (ℕP.≤-trans (ℕP.m≤m+n d₀ d₁) h))

    step : ∀ k → k ℕ.< d₁ → Inv k → Inv (suc k)
    step k k<d₁ (ia , ib , ic , id) = ra , rb , rc , rd
      where
      hd : d₀ ℕ.≤ fr k
      hd = ℕP.≤-trans (ℕP.m≤m+n d₀ d₁) (fr0≤ k)

      dk<o₀ : d₀ ℕ.+ k ℕ.< o₀
      dk<o₀ = ℕP.+-monoʳ-< d₀ k<d₁

      hq : d₀ ℕ.+ k ℕ.< fr k
      hq = ℕP.<-≤-trans dk<o₀ (fr0≤ k)

      hF : C.fB k (fr k) ℕ.≤ D
      hF = fr-mono (suc k) d₁ k<d₁

      zq : ∀ i → i ℕ.< n → Y k i (d₀ ℕ.+ k) ≈ 0#
      zq i i<n = ic i i<n (d₀ ℕ.+ k) ℕP.≤-refl dk<o₀

      module S = C.Spec k D ν μ n (fr k) (d₀ ℕ.+ k) X (Y k) hν hF hd hq id zq ia

      ne< : ∀ {e} → e ℕ.< d₀ → e ≢ d₀ ℕ.+ k
      ne< e<d₀ eq = ℕP.<⇒≱ e<d₀ (≡.subst (d₀ ℕ.≤_) (≡.sym eq) (ℕP.m≤m+n d₀ k))

      ra : ∀ i → i ℕ.< n → ∀ e → e ℕ.< d₀ → Y (suc k) i e ≈ X i e
      ra i i<n e e<d₀ = trans (S.chain-keep i i<n e (ℕP.<-≤-trans e<d₀ hd) (ne< e<d₀)) (ia i i<n e e<d₀)

      rb : ∀ i → i ℕ.< n → ∀ c → c ℕ.< suc k → Y (suc k) i (d₀ ℕ.+ c) ≈ T c i
      rb i i<n c c<sk =
        Sum.[ (λ c<k → trans (S.chain-keep i i<n (d₀ ℕ.+ c)
                                (ℕP.<-≤-trans (ℕP.+-monoʳ-< d₀ (ℕP.<-trans c<k k<d₁)) (fr0≤ k))
                                (λ eq → ℕP.<-irrefl (ℕP.+-cancelˡ-≡ d₀ c k eq) c<k))
                              (ib i i<n c c<k))
            , (λ c≡k → ≡.subst (λ q → Y (suc k) i (d₀ ℕ.+ q) ≈ T q i) (≡.sym c≡k) (S.chain-out i i<n))
            ]′ (ℕP.m<1+n⇒m<n∨m≡n c<sk)

      rc : ∀ i → i ℕ.< n → ∀ e → d₀ ℕ.+ suc k ℕ.≤ e → e ℕ.< o₀ → Y (suc k) i e ≈ 0#
      rc i i<n e h e<o₀ =
        trans (S.chain-keep i i<n e (ℕP.<-≤-trans e<o₀ (fr0≤ k))
                 (λ eq → ℕP.<-irrefl (≡.sym eq) dk<e))
              (ic i i<n e (ℕP.<⇒≤ dk<e) e<o₀)
        where dk<e : d₀ ℕ.+ k ℕ.< e
              dk<e = ≡.subst (ℕ._≤ e) (ℕP.+-suc d₀ k) h

      rd : ∀ i → i ℕ.< n → Fresh (fr (suc k)) (Y (suc k) i)
      rd i i<n = S.chain-fresh i i<n

    inv : ∀ k → k ℕ.≤ d₁ → Inv k
    inv zero    _    = base
    inv (suc k) k<d₁ = step k k<d₁ (inv k (ℕP.<⇒≤ k<d₁))

    Zm∈ : ∀ i → _∈ᵀ[_,_] {n} {suc d₀} (marked d₀ X (λ k → δ i k)) (boxL d₀ l) (boxU d₀ u)
    Zm∈ i j j<n e e<sd =
      Sum.[ (λ e<d₀ → ≡.subst₂ (λ p q → marked d₀ X (λ k → δ i k) j e ∈[ p , q ])
                         (≡.sym (pick-< d₀ l (λ _ → 0#) e e<d₀)) (≡.sym (pick-< d₀ u (λ _ → 1#) e e<d₀))
                         (≡.subst (λ v → v ∈[ l e , u e ]) (≡.sym (pick-< d₀ (X j) (λ _ → δ i j) e e<d₀))
                                  (X∈ j j<n e e<d₀)))
          , (λ e≡d₀ → ≡.subst (λ e′ → marked d₀ X (λ k → δ i k) j e′ ∈[ boxL d₀ l e′ , boxU d₀ u e′ ])
                         (≡.sym e≡d₀)
                         (≡.subst₂ (λ p q → marked d₀ X (λ k → δ i k) j d₀ ∈[ p , q ])
                            (≡.sym (pick-at d₀ l (λ _ → 0#))) (≡.sym (pick-at d₀ u (λ _ → 1#)))
                            (≡.subst (λ v → v ∈[ 0# , 1# ]) (≡.sym (pick-at d₀ (X j) (λ _ → δ i j))) (δ∈ i j))))
          ]′ (ℕP.m<1+n⇒m<n∨m≡n e<sd)

    final : ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ →
            ∣ projᵗ d₀ (⟦ allT D d₁ ⟧ᵗ μ n X⁰) i c - f X i c ∣ ≤ 1/[1+ m ]
    final i i<n c c<d₁ =
      ∣∣≤-resp-≈ eqn (≤-respʳ-≈ (1/[1+]-half m) (∣+∣≤ e1 e2))
      where
      Zm : Tuple
      Zm = marked d₀ X (λ k → δ i k)

      Yv : A
      Yv = projᵗ d₀ (⟦ allT D d₁ ⟧ᵗ μ n X⁰) i c

      Ycv : Yv ≈ T c i
      Ycv = trans (≡⇒≈ (≡.sym (≡.cong (λ Q → Q i (d₀ ℕ.+ c)) (Y≡ d₁))))
                  (proj₁ (proj₂ (inv d₁ ℕP.≤-refl)) i i<n c c<d₁)

      Fm≈ : Fmark n d₀ f c Zm ≈ f Zm i c
      Fm≈ = trans (Σ-cong< n (λ j _ → *-cong (≡⇒≈ (pick-at d₀ (X j) (λ _ → δ i j))) refl))
                  (Σ-δ n i (λ j → f Zm j c) i<n)

      acc : ∣ Fmark n d₀ f c Zm - T c i ∣ ≤ 1/[1+ m′ ]
      acc = okOf c c<d₁ Zm (Zm∈ i)

      e1 : ∣ T c i - Fmark n d₀ f c Zm ∣ ≤ 1/[1+ m′ ]
      e1 = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (Fmark n d₀ f c Zm) (T c i)) acc

      cl : Closeᵀ n d₀ 1/[1+ IsUCᵗ.ω uc c m′ ] Zm X
      cl j j<n e e<d₀ =
        ≈0⇒∣∣≤ (trans (+-cong (≡⇒≈ (pick-< d₀ (X j) (λ _ → δ i j) e e<d₀)) refl) (-‿inverseʳ (X j e)))
               (0≤1/[1+] (IsUCᵗ.ω uc c m′))

      e2 : ∣ f Zm i c - f X i c ∣ ≤ 1/[1+ m′ ]
      e2 = IsUCᵗ.est uc c c<d₁ m′ Zm X (restrict (Zm∈ i)) X∈ cl i i<n

      eqn : ((T c i - Fmark n d₀ f c Zm) + (f Zm i c - f X i c)) ≈ (Yv - f X i c)
      eqn = trans (+-cong refl (+-cong (sym Fm≈) refl))
            (trans (solve 3 (λ t fm fx → (t :- fm) :+ (fm :- fx) := t :- fx)
                            refl (T c i) (Fmark n d₀ f c Zm) (f X i c))
                   (+-cong (sym Ycv) refl))

  main : ∀ μ → Mean n μ → ∀ X → _∈ᵀ[_,_] {n} {d₀} X l u →
         ∀ i → i ℕ.< n → ∀ c → c ℕ.< d₁ →
         ∣ projᵗ d₀ (⟦ allT (fr d₁) d₁ ⟧ᵗ μ n (padᵗ d₀ X)) i c - f X i c ∣ ≤ 1/[1+ m ]
  main μ hμ X X∈ = Run.final μ hμ X X∈
