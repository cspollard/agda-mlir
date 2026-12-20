{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Multi-head self-attention (PLAN.md §4, "Set, graph and attention
-- models", step 6), as in Yun et al.  On X : Batch n d, with H heads of
-- width k and parameters W_Q, W_K, W_V : d × H × k and W_O : H × k × d:
--
--   Q = einsum "nd,dhk->nhk" X W_Q       (K, V likewise)
--   S = einsum "ihk,jhk->hij" Q K        scores, then S / √k  (+ mask)
--   A = softmax over j of S              the index map (h, i, j) ↦ (h, i)
--   Z = einsum "hij,jhk->ihk" A V        Σⱼ A(h, i, j) V(j, h, k)
--   Y = einsum "nhk,hkd->nd" Z W_O
--
-- The einsum form is kept for emission (each is one generic).  Its
-- meaning is the softmax-weighted aggregation of the values over j:
-- mix-entry says an entry of Z is Σⱼ A(h, i, j)·V(j, h, c), the
-- weighted sum of NN.Aggregate.Sums.weighted-perm.
--
--   attnᵗ, maskedAttnᵗ   the terms, in any context
--   attention             Layer (Batch n d) (Batch n d)
--   Laws                  proj-entry, score-entry, mix-entry, out-entry
--   (whole-layer laws: NN.Attention.Entry, NN.Attention.Equivariance)
------------------------------------------------------------------------

module NN.Attention where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Product.Base using (_,_)
open import Level using (lift)
open import Data.Unit.Base using (tt)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (ι; _⊗_; π₁ⁱ; π₂ⁱ; _∘ⁱ_) renaming (_,_ to _,ⁱ_)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr; module Reference)
import Signature.Linalg.Named as N
open import Signature.Real using (RealOps)
open import Surface.Linalg
  using (Tm; Cx; _▸_; ⟨⟩; _,_; fst; snd; bind; var; here; there; map₁; map₂; id′; einsumˢ; lit; compile; ⟪_⟫)
open import NN.MLP using (Batch)
open import NN.Layer using (Layer; zerosᴿ)
open import NN.Softmax using (softmaxᵗ)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR

-- Parameters: W_Q, W_K, W_V and W_O.
Proj : ℕ → ℕ → ℕ → Scalar → Obj
Proj d H k s = Tsr (ι d ⊗ ι H ⊗ ι k) s

Params : ℕ → ℕ → ℕ → Scalar → Obj
Params d H k s = (Proj d H k s × Proj d H k s) × (Proj d H k s × Tsr (ι H ⊗ ι k ⊗ ι d) s)

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open import Surface.Linalg using (module Float)
  open Float s fl using (_/_; sqrt)

  module _ {n H k : ℕ} where
    -- Q Kᵀ per head: H × n × n.
    scoreᵗ : ∀ {Γ} → Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s) → Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s) →
             Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    scoreᵗ q kk = einsumˢ "ihk,jhk->hij" (('i' , n) ∷ ('j' , n) ∷ ('h' , H) ∷ ('k' , k) ∷ []) (q , kk , ⟨⟩)

    -- Σⱼ A(h, i, j) V(j, h, c): n × H × k.
    mixᵗ : ∀ {Γ} → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s) → Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s) →
           Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    mixᵗ a v = einsumˢ "hij,jhk->ihk" (('i' , n) ∷ ('j' , n) ∷ ('h' , H) ∷ ('k' , k) ∷ []) (a , v , ⟨⟩)

    -- Softmax over j.
    weightsᵗ : ∀ {Γ} → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s) → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    weightsᵗ = softmaxᵗ s fl {Z = ι H ⊗ ι n ⊗ ι n} {T = ι H ⊗ ι n} (π₁ⁱ ,ⁱ π₁ⁱ ∘ⁱ π₂ⁱ) _

    -- The scores, scaled by 1/√k.
    scaleᵗ : ∀ {Γ} → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s) → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    scaleᵗ = map₁ id′ (λ a → a / sqrt (lit k))

    -- An additive mask n × n (for example −∞ above the diagonal).
    maskᵗ : ∀ {Γ} → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s) → Tm Γ (Tsr (ι n ⊗ ι n) s) → Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    maskᵗ sc m = map₂ id′ (fromⁱ π₂ⁱ) (λ a b → Surface.Linalg._+_ a b) sc m


  module _ {n d H k : ℕ} where
    -- X W : n × H × k.
    projᵗ : ∀ {Γ} → Tm Γ (Batch n d s) → Tm Γ (Proj d H k s) → Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    projᵗ x w = einsumˢ "nd,dhk->nhk" (('n' , n) ∷ ('d' , d) ∷ ('h' , H) ∷ ('k' , k) ∷ []) (x , w , ⟨⟩)

    -- Z W_O.
    outᵗ : ∀ {Γ} → Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s) → Tm Γ (Tsr (ι H ⊗ ι k ⊗ ι d) s) → Tm Γ (Batch n d s)
    outᵗ z w = einsumˢ "nhk,hkd->nd" (('n' , n) ∷ ('d' , d) ∷ ('h' , H) ∷ ('k' , k) ∷ []) (z , w , ⟨⟩)

    -- The stages of attention, each in the context of the ones before
    -- (Γ ▸ (x , p) ▸ Q ▸ K ▸ V ▸ A); the inputs are bound first, so no
    -- weakening is needed.
    XP T₃ T₄ : Obj
    XP = Batch n d s × Params d H k s
    T₃ = Tsr (ι n ⊗ ι H ⊗ ι k) s
    T₄ = Tsr (ι H ⊗ ι n ⊗ ι n) s

    qᵗ : ∀ {Γ} → Tm (Γ ▸ XP) (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    qᵗ = projᵗ (fst (var here)) (fst (fst (snd (var here))))

    kᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃) (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    kᵗ = projᵗ (fst (var (there here))) (snd (fst (snd (var (there here)))))

    vᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃) (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    vᵗ = projᵗ (fst (var (there (there here)))) (fst (snd (snd (var (there (there here))))))

    -- Scores, scaled scores and weights (context …▸ V).
    sdᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃ ▸ T₃) (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    sdᵗ = scoreᵗ {n} {H} {k} (var (there (there here))) (var (there here))

    scᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃ ▸ T₃) (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    scᵗ = scaleᵗ {n} {H} {k} sdᵗ

    aᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃ ▸ T₃) (Tsr (ι H ⊗ ι n ⊗ ι n) s)
    aᵗ = weightsᵗ {n} {H} {k} scᵗ

    -- The mix and the output (context …▸ V ▸ A).
    zᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃ ▸ T₃ ▸ T₄) (Tsr (ι n ⊗ ι H ⊗ ι k) s)
    zᵗ = mixᵗ {n} {H} {k} (var here) (var (there here))

    oᵗ : ∀ {Γ} → Tm (Γ ▸ XP ▸ T₃ ▸ T₃ ▸ T₃ ▸ T₄) (Batch n d s)
    oᵗ = outᵗ zᵗ (snd (snd (snd (var (there (there (there (there here))))))))

    -- Attention, in any context.
    attnᵗ : ∀ {Γ} → Tm Γ (Batch n d s) → Tm Γ (Params d H k s) → Tm Γ (Batch n d s)
    attnᵗ x p = bind (x , p) (bind qᵗ (bind kᵗ (bind vᵗ (bind aᵗ oᵗ))))

    -- With an additive mask n × n between the scale and the softmax.
    -- The stages, in the context Γ ▸ (x , m , p) ▸ Q ▸ K ▸ V ▸ A.
    XMP : Obj
    XMP = Batch n d s × (Tsr (ι n ⊗ ι n) s × Params d H k s)

    qᵐ : ∀ {Γ} → Tm (Γ ▸ XMP) T₃
    qᵐ = projᵗ (fst (var here)) (fst (fst (snd (snd (var here)))))

    kᵐ : ∀ {Γ} → Tm (Γ ▸ XMP ▸ T₃) T₃
    kᵐ = projᵗ (fst (var (there here))) (snd (fst (snd (snd (var (there here))))))

    vᵐ : ∀ {Γ} → Tm (Γ ▸ XMP ▸ T₃ ▸ T₃) T₃
    vᵐ = projᵗ (fst (var (there (there here)))) (fst (snd (snd (snd (var (there (there here)))))))

    -- The masked, scaled scores, and their softmax.
    uᵐ : ∀ {Γ} → Tm (Γ ▸ XMP ▸ T₃ ▸ T₃ ▸ T₃) T₄
    uᵐ = maskᵗ {n} {H} {k} (scaleᵗ {n} {H} {k} (scoreᵗ {n} {H} {k} (var (there (there here))) (var (there here))))
                 (fst (snd (var (there (there (there here))))))

    aᵐ : ∀ {Γ} → Tm (Γ ▸ XMP ▸ T₃ ▸ T₃ ▸ T₃) T₄
    aᵐ = weightsᵗ {n} {H} {k} uᵐ

    oᵐ : ∀ {Γ} → Tm (Γ ▸ XMP ▸ T₃ ▸ T₃ ▸ T₃ ▸ T₄) (Batch n d s)
    oᵐ = outᵗ (mixᵗ {n} {H} {k} (var here) (var (there here)))
              (snd (snd (snd (snd (var (there (there (there (there here)))))))))

    maskedAttnᵗ : ∀ {Γ} → Tm Γ (Batch n d s) → Tm Γ (Tsr (ι n ⊗ ι n) s) → Tm Γ (Params d H k s) →
                  Tm Γ (Batch n d s)
    maskedAttnᵗ x m p = bind (x , m , p) (bind qᵐ (bind kᵐ (bind vᵐ (bind aᵐ oᵐ))))

  -- The layer: W_Q, W_K, W_V by He initialisation (fan-in d), W_O (fan-in H·k).
  attention : ∀ n d H k → Layer (Batch n d s) (Batch n d s)
  attention n d H k = record
    { Par  = Params d H k s
    ; fwd  = attnᵗ
    ; init = pairᴿ (pairᴿ (he d) (he d)) (pairᴿ (he d) (Rnd.he (ι H ⊗ ι k ⊗ ι d) s {fl} (H · k)))
    }
    where
    he : ∀ d → Rnd.Key FR.⇒ Proj d H k s
    he d = Rnd.he (ι d ⊗ ι H ⊗ ι k) s {fl} d
    pairᴿ : ∀ {A B} → Rnd.Key FR.⇒ A → Rnd.Key FR.⇒ B → Rnd.Key FR.⇒ A × B
    pairᴿ a b = FR.⟨ a FR.∘ FR.π₁ , b FR.∘ FR.π₂ ⟩ FR.∘ Rnd.split

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ)
            (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh
  open N.Laws Rs ops using (einsum-sum)

  private
    module R s = Semiring (Rs s)

  -- Q = X W_Q: Q(i, h, c) = Σⱼ X(i, j) W(j, h, c).
  proj-entry : ∀ {Γ} s .(fl : True (isFloat s)) {n d H k} (x : Tm Γ (Batch n d s)) (w : Tm Γ (Proj d H k s))
               (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) i h c →
               R._≈_ s (⟦ compile (projᵗ s fl x w) ⟧ ρ (i , h , c))
                       (∑ (R.rawSemiring s) (Sh.ι d)
                          (λ j → R._*_ s (⟦ compile x ⟧ ρ (i , j)) (⟦ compile w ⟧ ρ (j , h , c))))
  proj-entry s fl {n} {d} {H} {k} x w ρ i h c =
    einsum-sum s "nd,dhk->nhk" (('n' , n) ∷ ('d' , d) ∷ ('h' , H) ∷ ('k' , k) ∷ []) _
               (⟦ compile x ⟧ ρ , ⟦ compile w ⟧ ρ , lift tt) (i , h , c)

  -- S = Q Kᵀ: S(h, i, j) = Σ_c Q(i, h, c) K(j, h, c).
  score-entry : ∀ {Γ} s .(fl : True (isFloat s)) {n H k} (q kk : Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s))
                (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) h i j →
                R._≈_ s (⟦ compile (scoreᵗ s fl q kk) ⟧ ρ (h , i , j))
                        (∑ (R.rawSemiring s) (Sh.ι k)
                           (λ c → R._*_ s (⟦ compile q ⟧ ρ (i , h , c)) (⟦ compile kk ⟧ ρ (j , h , c))))
  score-entry s fl {n} {H} {k} q kk ρ h i j =
    einsum-sum s "ihk,jhk->hij" (('i' , n) ∷ ('j' , n) ∷ ('h' , H) ∷ ('k' , k) ∷ []) _
               (⟦ compile q ⟧ ρ , ⟦ compile kk ⟧ ρ , lift tt) (h , i , j)

  -- Z = A V: Z(i, h, c) = Σⱼ A(h, i, j) V(j, h, c), the sum over j of the
  -- weights times the values (NN.Aggregate.Sums.weighted-perm).
  mix-entry : ∀ {Γ} s .(fl : True (isFloat s)) {n H k} (a : Tm Γ (Tsr (ι H ⊗ ι n ⊗ ι n) s))
              (v : Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) i h c →
              R._≈_ s (⟦ compile (mixᵗ s fl a v) ⟧ ρ (i , h , c))
                      (∑ (R.rawSemiring s) (Sh.ι n)
                         (λ j → R._*_ s (⟦ compile a ⟧ ρ (h , i , j)) (⟦ compile v ⟧ ρ (j , h , c))))
  mix-entry s fl {n} {H} {k} a v ρ i h c =
    einsum-sum s "hij,jhk->ihk" (('i' , n) ∷ ('j' , n) ∷ ('h' , H) ∷ ('k' , k) ∷ []) _
               (⟦ compile a ⟧ ρ , ⟦ compile v ⟧ ρ , lift tt) (i , h , c)

  -- Y = Z W_O: Y(i, e) = Σ_{h, c} Z(i, h, c) W_O(h, c, e).
  out-entry : ∀ {Γ} s .(fl : True (isFloat s)) {n d H k} (z : Tm Γ (Tsr (ι n ⊗ ι H ⊗ ι k) s))
              (w : Tm Γ (Tsr (ι H ⊗ ι k ⊗ ι d) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) i e →
              R._≈_ s (⟦ compile (outᵗ s fl z w) ⟧ ρ (i , e))
                      (∑ (R.rawSemiring s) (Sh.ι H Sh.⊗ Sh.ι k)
                         (λ { (h , c) → R._*_ s (⟦ compile z ⟧ ρ (i , h , c)) (⟦ compile w ⟧ ρ (h , c , e)) }))
  out-entry s fl {n} {d} {H} {k} z w ρ i e =
    einsum-sum s "nhk,hkd->nd" (('n' , n) ∷ ('d' , d) ∷ ('h' , H) ∷ ('k' , k) ∷ []) _
               (⟦ compile z ⟧ ρ , ⟦ compile w ⟧ ρ , lift tt) (i , e)
