{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stable softmax is softmax.
--
--   stable : ⟦ softmaxPF g ⟧ x z ≈ ⟦ softmaxNaive g ⟧ x z
--
-- in every lawful model (Semantics.Lawful): subtracting the fibre's
-- max before exponentiating does not change the result.  Nothing about
-- max is used: any shift constant on each fibre of g cancels (core).
--
-- Proof, at an entry z with fibre t = g z and k = exp (− m t):
--   numerator    exp (x z − m t) ≈ exp (x z) · k
--   denominator  Σ_fibre exp (x − m) ≈ (Σ_fibre exp x) · k
-- and both denominators are apart from 0, since the fibre of t
-- contains z and exp is positive (Linear.Sum.Ordered); so the two
-- quotients agree after cancelling k and the sum.
------------------------------------------------------------------------

module NN.Softmax.Stable where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Syntax.Ty using (Scalar)
open import Linear.Index as I using (Prod; P; ⌜_⌝; _⇒ⁱ_; idⁱ; ⟦⟧-id; results)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; fromⁱ; ⟦⟧-fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Real using (RealOps)
open import Signature.Linalg using (module Reference; distinct; maxᶜ)
open import Semantics.Lawful using (LawfulReal)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
import Algebra.Apartness.Bundles
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)
open import NN.Softmax using (softmaxPF; softmaxNaive)
import Linear.Einsum.Base

module _ {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
         (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where

  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; combine)
  private module O = RealOps ops

  module _ (s : Scalar) (L : LawfulReal Rs ops s ℓ₂) where
    open LawfulReal L
    open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
    open OrderedHeytingFieldWithExp withExp using (exp-cong; exp-+; exp-pos)
    open import Upstream.Field.Properties (OrderedHeytingField.isOrderedHeytingField field′) using (*-cancelʳ)
    open import Algebra.Apartness.Properties.HeytingCommutativeRing
      (Algebra.Apartness.Bundles.HeytingField.heytingCommutativeRing heytingField) using (x#0y#0→xy#0; #-congʳ)
    open import Linear.Sum.Ordered field′ using (δ-view; δ-≡; ∑-pos)
    open import Linear.Sum (Rs s) using (∑-cong; ∑-*ʳ)
    open import Linear.Sum.Base rawSemiring using (δ)

    private
      E : Carrier → Carrier
      E = O.e^ s

      sub div : Carrier → Carrier → Carrier
      sub = O._−_ s
      div = O._÷_ s

      scatter : ∀ {Z T} → Z ⇒ⁱ T → (P Z → Carrier) → P T → Carrier
      scatter = Linear.Einsum.Base.scatter rawSemiring

      E-sub : ∀ a b → E (sub a b) ≈ E a * E (- b)
      E-sub a b = trans (exp-cong (−-def a b)) (exp-+ a (- b))

    -- Any shift m, read on the fibre (h agrees with g), cancels.
    core : ∀ {Z T} (g : Z ⇒ⁱ T) (y : P Z → Carrier) (m : P T → Carrier)
           (h : P Z → P T) → (∀ z → h z ≡ I.⟦ g ⟧ z) →
           (w : P Z) (u : P T) → I.⟦ g ⟧ w ≡ u →
           div (E (sub (y w) (m (h w)))) (scatter g (λ z → E (sub (y z) (m (h z)))) u)
             ≈ div (E (y w)) (scatter g (λ z → E (y z)) u)
    core {Z} {T} g y m h h≡ w u wu =
      *-cancelʳ S₂#0 (*-cancelʳ k#0 (begin
        q₁ * S₂ * k     ≈⟨ *-assoc q₁ S₂ k ⟩
        q₁ * (S₂ * k)   ≈⟨ *-congˡ S₁≈ ⟨
        q₁ * S₁         ≈⟨ ÷-def _ S₁#0 ⟩
        E (sub (y w) (m (h w)))  ≈⟨ shift w (≡.trans (h≡ w) wu) ⟩
        E (y w) * k     ≈⟨ *-congʳ (÷-def _ S₂#0) ⟨
        q₂ * S₂ * k     ∎))
      where
      open import Relation.Binary.Reasoning.Setoid setoid

      k  = E (- m u)
      S₁ = scatter g (λ z → E (sub (y z) (m (h z)))) u
      S₂ = scatter g (λ z → E (y z)) u
      q₁ = div (E (sub (y w) (m (h w)))) S₁
      q₂ = div (E (y w)) S₂

      -- On the fibre of u the shift is m u.
      shift : ∀ z → h z ≡ u → E (sub (y z) (m (h z))) ≈ E (y z) * k
      shift z e = trans (E-sub (y z) (m (h z)))
                        (*-congˡ (exp-cong (reflexive (≡.cong (λ v → - m v) e))))

      term : ∀ z → δ ⌜ T ⌝ u (I.⟦ g ⟧ z) * E (sub (y z) (m (h z))) ≈ δ ⌜ T ⌝ u (I.⟦ g ⟧ z) * E (y z) * k
      term z = by (δ-view ⌜ T ⌝ u (I.⟦ g ⟧ z))
        where
        by : δ ⌜ T ⌝ u (I.⟦ g ⟧ z) ≈ 0# ⊎ u ≡ I.⟦ g ⟧ z → _
        by (inj₁ e) = trans (trans (*-congʳ e) (zeroˡ _))
                            (sym (trans (*-congʳ (trans (*-congʳ e) (zeroˡ _))) (zeroˡ k)))
        by (inj₂ e) = trans (*-congˡ (shift z (≡.trans (h≡ z) (≡.sym e)))) (sym (*-assoc _ _ _))

      S₁≈ : S₁ ≈ S₂ * k
      S₁≈ = trans (∑-cong ⌜ Z ⌝ term) (sym (∑-*ʳ ⌜ Z ⌝ k _))

      -- Every term of S₂ is ≥ 0, and the one at w is > 0.
      pos-at : ∀ z → u ≡ I.⟦ g ⟧ z → 0# < δ ⌜ T ⌝ u (I.⟦ g ⟧ z) * E (y z)
      pos-at z e = <-respʳ-≈ (sym (trans (*-congʳ (δ-≡ ⌜ T ⌝ e)) (*-identityˡ _))) (exp-pos (y z))

      nonneg : ∀ z → 0# ≤ δ ⌜ T ⌝ u (I.⟦ g ⟧ z) * E (y z)
      nonneg z = by (δ-view ⌜ T ⌝ u (I.⟦ g ⟧ z))
        where
        by : δ ⌜ T ⌝ u (I.⟦ g ⟧ z) ≈ 0# ⊎ u ≡ I.⟦ g ⟧ z → _
        by (inj₁ e) = ≤-respʳ-≈ (sym (trans (*-congʳ e) (zeroˡ _))) ≤-refl
        by (inj₂ e) = <⇒≤ (pos-at z e)

      k#0 : k # 0#
      k#0 = 0<⇒#0 (exp-pos _)

      S₂#0 : S₂ # 0#
      S₂#0 = 0<⇒#0 (∑-pos ⌜ Z ⌝ _ nonneg w (pos-at w (≡.sym wu)))

      S₁#0 : S₁ # 0#
      S₁#0 = #-congʳ (sym S₁≈) (x#0y#0→xy#0 S₂#0 k#0)

    stable : ∀ .(fl : True (isFloat s)) {Z T} (g : Z ⇒ⁱ T) .(d : True (distinct (results g)))
             (x : P Z → Carrier) z →
             ⟦ softmaxPF s fl g d ⟧ (x , lift tt) z ≈ ⟦ softmaxNaive s fl g d ⟧ (x , lift tt) z
    stable fl {Z} g d x z =
      core g (λ z′ → x (⟦ idᵃ Z ⟧ᵃ z′)) (combine s maxᶜ g x)
           ⟦ fromⁱ g ⟧ᵃ (⟦⟧-fromⁱ g)
           (⟦ idᵃ Z ⟧ᵃ z) (⟦ fromⁱ g ⟧ᵃ z)
           (≡.trans (≡.cong I.⟦ g ⟧ (≡.trans (⟦⟧-fromⁱ (idⁱ Z) z) (⟦⟧-id Z z)))
                    (≡.sym (⟦⟧-fromⁱ g z)))
