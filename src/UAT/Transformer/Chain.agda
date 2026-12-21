{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One marked deep set as a transformer (UAT.md, phase 6, step 2).
--
-- For net = (φ, ρ) : SetNetᵈ (d₀ + 1) (1 + D′), with K features, the blocks
-- `chain` compute, at every token i, the value
--
--   ρ (Σⱼ<n φ (x_j, [i = j]))        (⟦ net ⟧ˢᵉᵗᵈ n (marked d₀ x (δ i)))
--
-- from the tokens x_j in the coordinates 0 … d₀ − 1, in three stages:
--   1. φ (x, 1) ∥ φ (x, 0) per token, written at qA, …, qA + 2K − 1 (embed);
--   2. one attention block with Q = K = 0 adds μ · Σⱼ φ (x_j, 0) to the
--      fresh coordinates fA, …, fA + K − 1 (poolB);
--   3. ρ, after the affine map ν·(pooled) + φ (x, 1) − φ (x, 0), is written
--      at the single coordinate qc (embed; ν μ ≈ 1).
--
--   chain-out     the value at qc
--   chain-keep    the coordinates below o other than qc are unchanged
--   chain-fresh   the coordinates from fB o on are 0 again
-- Needed: the tokens are 0 from o on and at qc, d₀ ≤ o, qc < o, and the
-- frontier fB o fits in the dimension D.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Chain
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong)

open import UAT.Base F L using (Point; Tuple)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Net.Deep F L
  using (Deep; Affine; aff; aff-cong; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; _∥_; ⟦∥⟧; pre; ⟦pre⟧; padᵈ; ⟦padᵈ⟧; ≡⇒≈)
open import UAT.Net.Set F L using (SetNetᵈ; ⟦_⟧ˢᵉᵗᵈ)
open import UAT.Net.Transformer F L
open import UAT.Transformer.Layout F L
open import UAT.Transformer.Embed F L
open import UAT.Transformer.Mark F L
open import Upstream.Series.Base F L using (δ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module Chain (d₀ : ℕ) {D′ : ℕ} (net : SetNetᵈ (suc d₀) (suc D′)) where

  open SetNetᵈ net using (K; Dρ; φ; ρ)

  -- φ (x, c), and φ (x, 1) next to φ (x, 0).
  mk : A → Deep d₀ (suc D′) K
  mk c = pre (markAff d₀ c) φ

  ψ : Deep d₀ (suc D′) (K ℕ.+ K)
  ψ = mk 1# ∥ mk 0#

  ρ⁺ : Deep K (suc Dρ) 1
  ρ⁺ = padᵈ ρ

  -- The coordinates, from the frontier o: ψ is written at qA, the pooled
  -- features at fA, and ρ's hidden layers from oB on.
  qA fA oB fB : ℕ → ℕ
  qA o = fin o ψ
  fA o = qA o ℕ.+ (K ℕ.+ K)
  oB o = fA o ℕ.+ K
  fB o = fin (oB o) ρ⁺

  o≤fB : ∀ o → o ℕ.≤ fB o
  o≤fB o = ℕP.≤-trans (fin-≥ o ψ) (ℕP.≤-trans (ℕP.m≤m+n (qA o) (K ℕ.+ K))
             (ℕP.≤-trans (ℕP.m≤m+n (fA o) K) (fin-≥ (oB o) ρ⁺)))

  -- ν · (pooled) + φ (x, 1) − φ (x, 0).
  GB : (D : ℕ) → A → ℕ → Affine D K
  GB D ν o = record
    { W = λ t i → ((ν * δ (fA o ℕ.+ t) i) + (δ (qA o ℕ.+ t) i + ((- 1#) * δ ((qA o ℕ.+ K) ℕ.+ t) i)))
    ; b = λ _ → 0#
    }

  chain : ∀ D → A → ℕ → ℕ → TNet D
  chain D ν o qc =
    embed D (Sel D d₀ 0) o (qA o) ψ
    ++ (poolB D K (qA o ℕ.+ K) (fA o) ∷ embed D (GB D ν o) (oB o) qc ρ⁺)

  module Spec (D : ℕ) (ν μ : A) (nn o qc : ℕ) (x X : Tuple)
              (hν : (ν * μ) ≈ 1#) (hF : fB o ℕ.≤ D) (hd : d₀ ℕ.≤ o) (hq : qc ℕ.< o)
              (frX : ∀ i → i ℕ.< nn → Fresh o (X i))
              (zqX : ∀ i → i ℕ.< nn → X i qc ≈ 0#)
              (hx : ∀ i → i ℕ.< nn → ∀ e → e ℕ.< d₀ → X i e ≈ x i e) where

    X¹ X² X³ Y : Tuple
    X¹ = ⟦ embed D (Sel D d₀ 0) o (qA o) ψ ⟧ᵗ μ nn X
    X² = ⟦ poolB D K (qA o ℕ.+ K) (fA o) ⟧ᵇ μ nn X¹
    X³ = ⟦ embed D (GB D ν o) (oB o) qc ρ⁺ ⟧ᵗ μ nn X²
    Y  = ⟦ chain D ν o qc ⟧ᵗ μ nn X

    Y≡ : Y ≡ X³
    Y≡ = ⟦++⟧ (embed D (Sel D d₀ 0) o (qA o) ψ) _ μ nn X

    -- arithmetic
    o≤qA : o ℕ.≤ qA o
    o≤qA = fin-≥ o ψ
    qA≤fA : qA o ℕ.≤ fA o
    qA≤fA = ℕP.m≤m+n (qA o) (K ℕ.+ K)
    fA≤oB : fA o ℕ.≤ oB o
    fA≤oB = ℕP.m≤m+n (fA o) K
    oB≤fB : oB o ℕ.≤ fB o
    oB≤fB = fin-≥ (oB o) ρ⁺
    o≤oB : o ℕ.≤ oB o
    o≤oB = ℕP.≤-trans o≤qA (ℕP.≤-trans qA≤fA fA≤oB)
    oB≤D : oB o ℕ.≤ D
    oB≤D = ℕP.≤-trans oB≤fB hF
    qA≤D : qA o ℕ.≤ D
    qA≤D = ℕP.≤-trans qA≤fA (ℕP.≤-trans fA≤oB oB≤D)
    d₀≤D : d₀ ℕ.≤ D
    d₀≤D = ℕP.≤-trans hd (ℕP.≤-trans o≤oB oB≤D)

    -- every coordinate of a stage is within the dimension
    qA+K<fA : ∀ t → t ℕ.< K → ((qA o ℕ.+ K) ℕ.+ t) ℕ.< fA o
    qA+K<fA t t<K =
      ≡.subst (ℕ._< fA o) (≡.sym (ℕP.+-assoc (qA o) K t)) (ℕP.+-monoʳ-< (qA o) (ℕP.+-monoʳ-< K t<K))

    qA+t<fA : ∀ t → t ℕ.< K → (qA o ℕ.+ t) ℕ.< fA o
    qA+t<fA t t<K = ℕP.+-monoʳ-< (qA o) (ℕP.<-≤-trans t<K (ℕP.m≤m+n K K))

    fA+t<oB : ∀ t → t ℕ.< K → (fA o ℕ.+ t) ℕ.< oB o
    fA+t<oB t t<K = ℕP.+-monoʳ-< (fA o) t<K

    ------------------------------------------------------------------
    -- Stage 1

    EA : ∀ i → i ℕ.< nn → Emb (K ℕ.+ K) o (qA o) (qA o) (X i) (X¹ i) (⟦ ψ ⟧ᵈ (aff (Sel D d₀ 0) (X i)))
    EA i i<nn =
      embed-spec D (Sel D d₀ 0) o (qA o) ψ μ nn X i qA≤D (inj₂ ℕP.≤-refl) (frX i i<nn)
        (λ j _ → frX i i<nn (qA o ℕ.+ j) (ℕP.≤-trans o≤qA (ℕP.m≤m+n (qA o) j)))

    w-eq : ∀ i → i ℕ.< nn → ∀ e → e ℕ.< d₀ → aff (Sel D d₀ 0) (X i) e ≈ x i e
    w-eq i i<nn e e<d₀ = trans (aff-Sel d₀≤D (X i) e e<d₀) (hx i i<nn e e<d₀)

    ψ-val : ∀ c i → i ℕ.< nn → ∀ t → ⟦ mk c ⟧ᵈ (aff (Sel D d₀ 0) (X i)) t
            ≈ ⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → c)) t
    ψ-val c i i<nn t =
      trans (⟦pre⟧ (markAff d₀ c) φ (aff (Sel D d₀ 0) (X i)) t)
            (⟦⟧ᵈ-cong φ (λ e e<sd →
               trans (aff-cong (markAff d₀ c) (w-eq i i<nn) e) (aff-mark d₀ c (x i) e e<sd)) t)

    A-out₁ : ∀ i → i ℕ.< nn → ∀ t → t ℕ.< K →
             X¹ i (qA o ℕ.+ t) ≈ ⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 1#)) t
    A-out₁ i i<nn t t<K =
      trans (Emb.out′ (EA i i<nn) t (ℕP.<-≤-trans t<K (ℕP.m≤m+n K K)))
      (trans (⟦∥⟧ (mk 1#) (mk 0#) (aff (Sel D d₀ 0) (X i)) t)
      (trans (≡⇒≈ (pick-< K (⟦ mk 1# ⟧ᵈ (aff (Sel D d₀ 0) (X i))) (⟦ mk 0# ⟧ᵈ (aff (Sel D d₀ 0) (X i))) t t<K))
             (ψ-val 1# i i<nn t)))

    A-out₀ : ∀ i → i ℕ.< nn → ∀ t → t ℕ.< K →
             X¹ i ((qA o ℕ.+ K) ℕ.+ t) ≈ ⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 0#)) t
    A-out₀ i i<nn t t<K =
      trans (≡⇒≈ (≡.cong (X¹ i) (ℕP.+-assoc (qA o) K t)))
      (trans (Emb.out′ (EA i i<nn) (K ℕ.+ t) (ℕP.+-monoʳ-< K t<K))
      (trans (⟦∥⟧ (mk 1#) (mk 0#) (aff (Sel D d₀ 0) (X i)) (K ℕ.+ t))
      (trans (≡⇒≈ (pick-+ K (⟦ mk 1# ⟧ᵈ (aff (Sel D d₀ 0) (X i))) (⟦ mk 0# ⟧ᵈ (aff (Sel D d₀ 0) (X i))) t))
             (ψ-val 0# i i<nn t))))

    A-below : ∀ i → i ℕ.< nn → ∀ e → e ℕ.< o → X¹ i e ≈ X i e
    A-below i i<nn e e<o =
      Emb.below (EA i i<nn) e e<o (below⇒Off (K ℕ.+ K) (ℕP.<-≤-trans e<o o≤qA))

    A-above : ∀ i → i ℕ.< nn → ∀ e → fA o ℕ.≤ e → X¹ i e ≈ X i e
    A-above i i<nn e fA≤e =
      Emb.above (EA i i<nn) e (ℕP.≤-trans qA≤fA fA≤e) (beyond⇒Off (K ℕ.+ K) fA≤e)

    ------------------------------------------------------------------
    -- Stage 2

    fresh¹ : ∀ i → i ℕ.< nn → ∀ e → fA o ℕ.≤ e → X¹ i e ≈ 0#
    fresh¹ i i<nn e fA≤e = trans (A-above i i<nn e fA≤e) (frX i i<nn e (ℕP.≤-trans o≤qA (ℕP.≤-trans qA≤fA fA≤e)))

    r+K≤D : (qA o ℕ.+ K) ℕ.+ K ℕ.≤ D
    r+K≤D = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (qA o) K K)) (ℕP.≤-trans fA≤oB oB≤D)

    pooled : ∀ i → i ℕ.< nn → ∀ t → t ℕ.< K →
             X² i (fA o ℕ.+ t) ≈ (μ * (Σ[< nn ] λ j → ⟦ φ ⟧ᵈ (pick d₀ (x j) (λ _ → 0#)) t))
    pooled i i<nn t t<K =
      trans (pool-hit D K (qA o ℕ.+ K) (fA o) μ nn X¹ i t t<K r+K≤D
               (fresh¹ i i<nn (fA o ℕ.+ t) (ℕP.m≤m+n (fA o) t)))
            (*-cong refl (Σ-cong< nn (λ j j<nn → A-out₀ j j<nn t t<K)))

    keep² : ∀ i e → Off (fA o) K e → X² i e ≈ X¹ i e
    keep² i e off = pool-miss D K (qA o ℕ.+ K) (fA o) μ nn X¹ i e off

    ------------------------------------------------------------------
    -- Stage 3

    fresh² : ∀ i → i ℕ.< nn → Fresh (oB o) (X² i)
    fresh² i i<nn e oB≤e =
      trans (keep² i e (beyond⇒Off K oB≤e)) (fresh¹ i i<nn e (ℕP.≤-trans (ℕP.m≤m+n (fA o) K) oB≤e))

    zq² : ∀ i → i ℕ.< nn → X² i qc ≈ 0#
    zq² i i<nn =
      trans (keep² i qc (below⇒Off K (ℕP.<-≤-trans hq (ℕP.≤-trans o≤qA qA≤fA))))
      (trans (A-below i i<nn qc hq) (zqX i i<nn))

    qc+1≤oB : qc ℕ.+ 1 ℕ.≤ oB o
    qc+1≤oB = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm qc 1)) (ℕP.≤-trans hq o≤oB)

    EB : ∀ i → i ℕ.< nn → Emb 1 (oB o) (fB o) qc (X² i) (X³ i) (⟦ ρ⁺ ⟧ᵈ (aff (GB D ν o) (X² i)))
    EB i i<nn =
      embed-spec D (GB D ν o) (oB o) qc ρ⁺ μ nn X² i hF (inj₁ qc+1≤oB) (fresh² i i<nn)
        (λ { zero _ → ≡.subst (λ e → X² i e ≈ 0#) (≡.sym (ℕP.+-identityʳ qc)) (zq² i i<nn)
           ; (suc j) (s≤s ()) })

    off1 : ∀ e → e ≢ qc → Off qc 1 e
    off1 e ne zero    _          eq = ne (≡.trans eq (ℕP.+-identityʳ qc))
    off1 e ne (suc j) (s≤s ())

    -- The affine map applied to a token after stage 2.
    agg : ∀ i → i ℕ.< nn → ∀ t → t ℕ.< K →
          aff (GB D ν o) (X² i) t
          ≈ (Σ[< nn ] λ j → ⟦ φ ⟧ᵈ (marked d₀ x (λ k → δ i k) j) t)
    agg i i<nn t t<K =
      trans (trans (+-identityʳ _)
                   (row-sum D ν (fA o ℕ.+ t) (qA o ℕ.+ t) ((qA o ℕ.+ K) ℕ.+ t) (X² i)
                      (ℕP.<-≤-trans (fA+t<oB t t<K) oB≤D)
                      (ℕP.<-≤-trans (qA+t<fA t t<K) (ℕP.≤-trans fA≤oB oB≤D))
                      (ℕP.<-≤-trans (qA+K<fA t t<K) (ℕP.≤-trans fA≤oB oB≤D))))
      (trans (+-cong (*-cong refl (pooled i i<nn t t<K))
                     (+-cong (trans (keep² i (qA o ℕ.+ t) (below⇒Off K (qA+t<fA t t<K))) (A-out₁ i i<nn t t<K))
                             (*-cong refl (trans (keep² i ((qA o ℕ.+ K) ℕ.+ t) (below⇒Off K (qA+K<fA t t<K)))
                                                 (A-out₀ i i<nn t t<K)))))
      (trans (+-cong (trans (sym (*-assoc ν μ S)) (trans (*-cong hν refl) (*-identityˡ S))) refl)
      (trans (+-cong refl (solve 2 (λ p q → p :+ ((:- con (+ 1)) :* q) := p :- q) refl
                                   (⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 1#)) t) (⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 0#)) t)))
             (sym (marked-sum d₀ φ nn x i t i<nn)))))
      where S = Σ[< nn ] λ j → ⟦ φ ⟧ᵈ (pick d₀ (x j) (λ _ → 0#)) t

    ------------------------------------------------------------------
    -- The three results

    chain-out : ∀ i → i ℕ.< nn → Y i qc ≈ ⟦ net ⟧ˢᵉᵗᵈ nn (marked d₀ x (λ k → δ i k))
    chain-out i i<nn =
      trans (≡⇒≈ (≡.cong (λ T → T i qc) Y≡))
      (trans (≡⇒≈ (≡.sym (≡.cong (X³ i) (ℕP.+-identityʳ qc))))
      (trans (Emb.out′ (EB i i<nn) 0 (s≤s z≤n))
      (trans (⟦padᵈ⟧ ρ (aff (GB D ν o) (X² i)))
             (⟦⟧ᵈ-cong ρ (λ t t<K → agg i i<nn t t<K) 0))))

    chain-keep : ∀ i → i ℕ.< nn → ∀ e → e ℕ.< o → e ≢ qc → Y i e ≈ X i e
    chain-keep i i<nn e e<o ne =
      trans (≡⇒≈ (≡.cong (λ T → T i e) Y≡))
      (trans (Emb.below (EB i i<nn) e (ℕP.<-≤-trans e<o o≤oB) (off1 e ne))
      (trans (keep² i e (below⇒Off K (ℕP.<-≤-trans e<o (ℕP.≤-trans o≤qA qA≤fA))))
             (A-below i i<nn e e<o)))

    chain-fresh : ∀ i → i ℕ.< nn → Fresh (fB o) (Y i)
    chain-fresh i i<nn e fB≤e =
      trans (≡⇒≈ (≡.cong (λ T → T i e) Y≡))
      (trans (Emb.above (EB i i<nn) e fB≤e (beyond⇒Off 1 (ℕP.≤-trans qc+1≤oB (ℕP.≤-trans oB≤fB fB≤e))))
             (fresh² i i<nn e (ℕP.≤-trans oB≤fB fB≤e)))
