{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Attention is equivariant (PLAN.md §4, "Set, graph and attention
-- models", step 6), in any lawful model: permuting the token rows of
-- the input by π permutes the rows of every stage, and of the output.
--
-- Stated on the entries of the stages (the entry laws of NN.Attention,
-- and the softmax law of NN.Softmax.Stable), so it holds for the
-- program of `attnᵗ`; NN.Attention.Laws instantiates it.
--
--   attn-core   if Q′ = Q ∘ π, K′ = K ∘ π, V′ = V ∘ π (rows), then
--               the scores, scaled scores, weights, mixes and outputs
--               of the primed stages are those of the unprimed at π.
--
-- Used: the sum over j does not see π (∑ᶠ-perm), exp respects ≈, and
-- the weights follow (weighted-perm).  The max in the stabilised softmax
-- never enters: the softmax law has no max (NN.Softmax.Stable).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module NN.Attention.Equivariance {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Linear.Index using (ι; _⊗_; P; _⇒ⁱ_)
import Linear.Index as I
import Linear.Einsum.Base
import Linear.Shape as Sh
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
import Algebra.Apartness.Bundles
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)

open LawfulReal L
open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
open OrderedHeytingFieldWithExp withExp using (exp-cong)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong)
open import Linear.Sum.Base rawSemiring using (∑ᶠ; ∑)
open import NN.Aggregate using (module Sums)
open import NN.Attention.Weights Rs s using (gᵃ; scatter-attn)
open import NN.Softmax.Stable using ()
  renaming (divCong to divCong′; fibre-sum#0 to fibre-sum#0′; softmaxᵗ-plain to softmax-plain′)
open import Algebra.Apartness.Properties.HeytingCommutativeRing
  (Algebra.Apartness.Bundles.HeytingField.heytingCommutativeRing heytingField) using (#-congʳ)

private
  module O = RealOps ops
  E : Carrier → Carrier
  E = O.e^ s
  div : Carrier → Carrier → Carrier
  div = O._÷_ s

  divCong : ∀ {a a′ y y′} → y # 0# → a ≈ a′ → y ≈ y′ → div a y ≈ div a′ y′
  divCong = divCong′ Rs ops s L

-- A sum over j of exp (T h i j) is apart from 0 (there is a j).
den#0 : ∀ {n H} (T : P (ι H ⊗ ι n ⊗ ι n) → Carrier) (h : Fin H) (i j : Fin n) →
        ∑ᶠ n (λ j′ → E (T (h , i , j′))) # 0#
den#0 {n} {H} T h i j =
  #-congʳ (scatter-attn n H (λ z → E (T z)) h i)
          (fibre-sum#0′ Rs ops s L (gᵃ n H) T (h , i , j) (h , i) ≡.refl)

module _ {n H k d : ℕ} (π : Permutation′ n) (rk : Carrier) (rk#0 : rk # 0#)
  (Q K V Q′ K′ V′ : P (ι n ⊗ ι H ⊗ ι k) → Carrier)
  (Sd Sc A Sd′ Sc′ A′ : P (ι H ⊗ ι n ⊗ ι n) → Carrier)
  (Z Z′ : P (ι n ⊗ ι H ⊗ ι k) → Carrier)
  (WO : P (ι H ⊗ ι k ⊗ ι d) → Carrier) (Y Y′ : P (ι n ⊗ ι d) → Carrier)
  -- the primed stages read the rows of the unprimed at π
  (hQ : ∀ i h c → Q′ (i , h , c) ≈ Q (π ⟨$⟩ʳ i , h , c))
  (hK : ∀ i h c → K′ (i , h , c) ≈ K (π ⟨$⟩ʳ i , h , c))
  (hV : ∀ i h c → V′ (i , h , c) ≈ V (π ⟨$⟩ʳ i , h , c))
  -- the entry laws of the stages, for both
  (sd  : ∀ h i j → Sd (h , i , j) ≈ ∑ᶠ k (λ c → Q (i , h , c) * K (j , h , c)))
  (sd′ : ∀ h i j → Sd′ (h , i , j) ≈ ∑ᶠ k (λ c → Q′ (i , h , c) * K′ (j , h , c)))
  (sc  : ∀ z → Sc z ≈ div (Sd z) rk)
  (sc′ : ∀ z → Sc′ z ≈ div (Sd′ z) rk)
  (sm  : ∀ h i j → A (h , i , j) ≈ div (E (Sc (h , i , j)))
                       (Linear.Einsum.Base.scatter rawSemiring (gᵃ n H) (λ q → E (Sc q)) (h , i)))
  (sm′ : ∀ h i j → A′ (h , i , j) ≈ div (E (Sc′ (h , i , j)))
                       (Linear.Einsum.Base.scatter rawSemiring (gᵃ n H) (λ q → E (Sc′ q)) (h , i)))
  (mx  : ∀ i h c → Z (i , h , c) ≈ ∑ᶠ n (λ j → A (h , i , j) * V (j , h , c)))
  (mx′ : ∀ i h c → Z′ (i , h , c) ≈ ∑ᶠ n (λ j → A′ (h , i , j) * V′ (j , h , c)))
  (ot  : ∀ i e → Y (i , e) ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → Z (i , h , c) * WO (h , c , e) }))
  (ot′ : ∀ i e → Y′ (i , e) ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → Z′ (i , h , c) * WO (h , c , e) }))
  where

  private
    pf : Fin n → Fin n
    pf i = π ⟨$⟩ʳ i

  -- The scores, scaled, read at π.
  score-perm : ∀ h i j → Sc′ (h , i , j) ≈ Sc (h , pf i , pf j)
  score-perm h i j =
    trans (sc′ _)
    (trans (divCong rk#0
              (trans (sd′ h i j)
                (trans (∑ᶠ-cong k (λ c → *-cong (hQ i h c) (hK j h c)))
                       (sym (sd h (pf i) (pf j)))))
              refl)
           (sym (sc _)))

  -- The weights: the sum over j′ does not see π.
  weight-perm : ∀ h i j → A′ (h , i , j) ≈ A (h , pf i , pf j)
  weight-perm h i j =
    trans (sm′ h i j)
    (trans (divCong (fibre-sum#0′ Rs ops s L (gᵃ n H) Sc′ (h , i , j) (h , i) ≡.refl) refl
                    (scatter-attn n H (λ q → E (Sc′ q)) h i))
    (trans (divCong (den#0 Sc′ h i j) (exp-cong (score-perm h i j))
                    (∑ᶠ-cong n (λ j′ → exp-cong (score-perm h i j′))))
    (trans (divCong (den#0 (λ { (h′ , i′ , j′) → Sc (h′ , pf i′ , pf j′) }) h i j) refl
                    (Sums.∑ᶠ-perm (Rs s) n π (λ j′ → E (Sc (h , pf i , j′)))))
    (trans (sym (divCong (fibre-sum#0′ Rs ops s L (gᵃ n H) Sc (h , pf i , pf j) (h , pf i) ≡.refl) refl
                         (scatter-attn n H (λ q → E (Sc q)) h (pf i))))
           (sym (sm h (pf i) (pf j)))))))

  -- The mixes: the weighted sum over j (weighted-perm).
  mix-perm : ∀ i h c → Z′ (i , h , c) ≈ Z (pf i , h , c)
  mix-perm i h c =
    trans (mx′ i h c)
    (trans (∑ᶠ-cong n (λ j → *-cong (weight-perm h i j) (hV j h c)))
    (trans (Sums.weighted-perm (Rs s) n π (λ j → A (h , pf i , j)) (λ j → V (j , h , c)))
           (sym (mx (pf i) h c))))

  -- The outputs: attention is equivariant.
  attn-core : ∀ i e → Y′ (i , e) ≈ Y (pf i , e)
  attn-core i e =
    trans (ot′ i e)
    (trans (∑-cong (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → *-cong (mix-perm i h c) refl }))
           (sym (ot (pf i) e)))
