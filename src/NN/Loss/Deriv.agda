{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The gradient that grad computes for the MNIST training loss (the
-- batch-mean softmax cross-entropy of NN.Loss) is the true gradient,
-- in every lawful model (AD.Full.Deriv's hypotheses at the float type
-- s₀), along every differentiable path of logits z and targets y on
-- which every row of the logits has a maximum that each entry of the row
-- is below or equal to throughout (UniformMax):
--
--   loss-DI       : UniformMax π₁ⁱ z → DI (lin (crossEntropy s₀ fl₀ b m)) (z , y)
--   loss-gradient : Rᵉ (lin (crossEntropy …)) ≡ just r → D (z , y) (z′ , y′) →
--                   UniformMax π₁ⁱ z →
--                   t ↦ L (z t , y t) has derivative
--                   t ↦ ⟨ r ((z t , y t) , 1) , (z′ t , y′ t) ⟩
--
-- for b, m ≥ 1 (written suc b′, suc m′, as for NN.Loss.Def).  Of the
-- domain conditions, only UniformMax is a hypothesis; the others are
-- proven along every path:
--   * the row max (reduce maxᶜ π₁ⁱ, the stable log-sum-exp's shift)
--     needs, for each row, an entry at or above the model's −∞ that each
--     entry is below, or equal to, throughout [l, u]: this is the
--     hypothesis;
--   * log's argument, the row sum of exp (z − max), is at least 1 on
--     [l, u] (the term at the maximum is exp 0; Pos with a = 1);
--   * the divisor of / b is the literal b > 0, bounded away from 0
--     (Apart, by the Archimedean property).
--
-- About the hypothesis.  The loss itself is differentiable everywhere
-- (it is shift-invariant: the max's contribution cancels), but the
-- theorem is compositional: it shows that every intermediate value of
-- the program is differentiable, including the row max, so it excludes a
-- row whose two largest logits cross.  There T still gives the true
-- derivative of the loss (the max's tangent cancels in the sum), but
-- proving that needs an argument about this program (shift-invariance
-- of T), not the generic theorem; it is not done.
------------------------------------------------------------------------

module NN.Loss.Deriv where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Shape as Sh using (Shape; Pos)
open import Linear.Index as I using (P; ι; _⊗_; π₁ⁱ; ⟦⟧-π₁; ⌜_⌝)
open import Signature.Arith using (isFloat)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Linalg using (Linalg; module Reference; maxᶜ)
open import Signature.Full using (Σ)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)
import Syntax.Free Linalg as FL
import Syntax.Free Σ as F
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Loss using (crossEntropy; Batch)
import NN.Loss.Def
import Linear.Einsum.Base
import Semantics.Reference

module _ {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

  open import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
  open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (Car; fromℕ)
  import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
  import AD.Full.Deriv.Max law dlaw ties l u l<u as MX
  open import AD.Full.Lin.Emit using (Rᵉ)
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (combine)
  private module Rf = Semantics.Reference (λ s → Semiring.rawSemiring (Rs s))
  import AD.Full.Semantics Rs ops cops s₀ law as FC
  open import Syntax.Free.Universal Σ Rf.RefCC Rf.⟦_⟧ᵀ using (module Interpret)
  open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)

  private
    module O = RealOps ops
    open LawfulReal law using (_<_; -_; isOrderedHeytingField; isExp; −-def; field′)
    open LawfulDeriv dlaw using (isLattice; isArchimedean)
    open Semiring (Rs s₀) using (_≈_; _+_; _*_; 0#; 1#)
    open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
    open IsOrderedHeytingField isOrderedHeytingField
      using (_≤_; sym; trans; reflexive; *-congʳ; *-identityˡ; zeroˡ; +-identityʳ; -‿inverseʳ;
             ≤-refl; ≤-trans; <⇒≤; ≤-respˡ-≈; ≤-respʳ-≈; 0<1; <-respʳ-≈)
    open import Data.Real.Abstract.Exp.Structures using (IsExp)
    open IsExp isExp using (exp-cong; exp-0)
    open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)
    open OrderedHeytingFieldWithExp (LawfulReal.withExp law) using (exp-pos)
    open import Data.Real.Abstract.Field.Properties isOrderedHeytingField using (+-mono-≤-≤)
    open import Data.Real.Abstract.Field.Abs isOrderedHeytingField isLattice using (∣_∣; x≤∣x∣)
    open import Data.Real.Abstract.Complete isOrderedHeytingField using (1/[1+_]; 0<1/[1+]; small-modulus)
    open import Linear.Sum.Ordered field′ using (δ-view; δ-≡; ∑ᶠ-nonneg; ∑-nonneg)
    open import Linear.Sum.Base (Semiring.rawSemiring (Rs s₀)) using (∑; ∑ᶠ; δ)

  lin : ∀ {A C} → A FL.⇒ C → _
  lin = rename (λ g → inj₂ (inj₁ g))

  ----------------------------------------------------------------------
  -- A sum of nonnegative terms is at least each of them.

  private
    ≤+ʳ : ∀ {x y} → 0# ≤ y → x ≤ x + y
    ≤+ʳ {x} 0≤y = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤-≤ ≤-refl 0≤y)

    ≤+ˡ : ∀ {x y z} → 0# ≤ x → y ≤ z → y ≤ x + z
    ≤+ˡ {x} {y} 0≤x y≤z = ≤-respˡ-≈ (IsOrderedHeytingField.+-identityˡ isOrderedHeytingField y)
                            (+-mono-≤-≤ 0≤x y≤z)

  ∑ᶠ-≥ : ∀ n (f : Fin n → Car s₀) → (∀ i → 0# ≤ f i) → ∀ i₀ → f i₀ ≤ ∑ᶠ n f
  ∑ᶠ-≥ (suc n) f h zero    = ≤+ʳ (∑ᶠ-nonneg n (f ∘ suc) (h ∘ suc))
  ∑ᶠ-≥ (suc n) f h (suc i) = ≤+ˡ (h zero) (∑ᶠ-≥ n (f ∘ suc) (h ∘ suc) i)

  ∑-≥ : ∀ S (f : Pos S → Car s₀) → (∀ p → 0# ≤ f p) → ∀ p₀ → f p₀ ≤ ∑ S f
  ∑-≥ Sh.𝟏       f h ⋆         = ≤-refl
  ∑-≥ (Sh.ι n)   f h i         = ∑ᶠ-≥ n f h i
  ∑-≥ (S Sh.⊗ T) f h (s , t)   =
    ≤-trans (∑-≥ T (λ t → f (s , t)) (λ t → h (s , t)) t)
            (∑-≥ S _ (λ s → ∑-nonneg T _ (λ t → h (s , t))) s)
  ∑-≥ (S Sh.⊕ T) f h (inj₁ a)  = ≤-trans (∑-≥ S (f ∘ inj₁) (h ∘ inj₁) a) (≤+ʳ (∑-nonneg T _ (h ∘ inj₂)))
  ∑-≥ (S Sh.⊕ T) f h (inj₂ b)  = ≤+ˡ (∑-nonneg S _ (h ∘ inj₁)) (∑-≥ T (f ∘ inj₂) (h ∘ inj₂) b)

  ----------------------------------------------------------------------
  -- The three conditions

  private
    -- conditions at s₀ (the decision s₀ ≟ s₀ is stuck on the variable)
    yes₀ : (s₀ ≟ˢ s₀) ≡ yes refl
    yes₀ = ≡-≟-identity _≟ˢ_ refl

    di₁ : ∀ {Q x} → Q x → BD.DI₁ s₀ (s₀ ≟ˢ s₀) Q x
    di₁ {Q} {x} h = subst (λ e → BD.DI₁ s₀ e Q x) (≡.sym yes₀) h

    at : ∀ {F Q x} → Q x → At F s₀ (s₀ ≟ˢ s₀) Q x
    at {F} {Q} {x} h = subst (λ e → At F s₀ e Q x) (≡.sym yes₀) h

  module _ (b′ m′ : ℕ) where
    private
      Z = ι (suc b′) ⊗ ι (suc m′)
      E = O.e^ s₀
      sub = O._−_ s₀

      scatter : (P Z → Car s₀) → P (ι (suc b′)) → Car s₀
      scatter = Linear.Einsum.Base.scatter (Semiring.rawSemiring (Rs s₀)) (π₁ⁱ {ι (suc b′)} {ι (suc m′)})

      -- the row sum of exp (z − max)
      se : (ℝ → P Z → Car s₀) → ℝ → P (ι (suc b′)) → Car s₀
      se z t = scatter (λ p → E (sub (z t p) (combine s₀ maxᶜ π₁ⁱ (z t) (proj₁ p))))

    -- log's argument is at least 1, given a uniform maximum in the row.
    logPos : ∀ (z : ℝ → P Z → Car s₀) → UniformMax π₁ⁱ z → ∀ i → BD.Pos (λ t → se z t i)
    logPos z sm i = 1# , 0<1 , λ t t∈ → bound t t∈ (sm i)
      where
      bound : ∀ t → BD.In t → _ → 1# ≤ se z t i
      bound t t∈ ((a , j) , go , n≤m , alt) =
        ≤-respˡ-≈ term≈1 (∑-≥ ⌜ Z ⌝ _ nonneg (a , j))
        where
        m = combine s₀ maxᶜ π₁ⁱ (z t)
        below : ∀ w → I.⟦ π₁ⁱ ⟧ w ≡ i → z t w ≤ z t (a , j)
        below w e = pick (alt w e)
          where pick : (∀ t → BD.In t → z t w < z t (a , j)) ⊎ (∀ t → BD.In t → MX.Equal (z t w) (z t (a , j))) →
                       z t w ≤ z t (a , j)
                pick (inj₁ lt) = <⇒≤ (lt t t∈)
                pick (inj₂ eq) = proj₁ (eq t t∈)

        a≡i : a ≡ i
        a≡i = ≡.trans (≡.sym (⟦⟧-π₁ {ι (suc b′)} {ι (suc m′)} a j)) go

        m≈ : m a ≈ z t (a , j)
        m≈ = trans (reflexive (≡.cong m a≡i)) (MX.max≈ π₁ⁱ z i (a , j) go t (n≤m t t∈) below)

        term≈1 : δ ⌜ ι (suc b′) ⌝ i (I.⟦ π₁ⁱ ⟧ (a , j)) * E (sub (z t (a , j)) (m a)) ≈ 1#
        term≈1 = trans (*-congʳ (δ-≡ ⌜ ι (suc b′) ⌝ (≡.sym go)))
                   (trans (*-identityˡ _)
                     (trans (exp-cong (trans (−-def _ _)
                                        (trans (IsOrderedHeytingField.+-congˡ isOrderedHeytingField
                                                  (IsOrderedHeytingField.-‿cong isOrderedHeytingField m≈))
                                               (-‿inverseʳ _))))
                            exp-0))

        nonneg : ∀ p → 0# ≤ δ ⌜ ι (suc b′) ⌝ i (I.⟦ π₁ⁱ ⟧ p) * E (sub (z t p) (m (proj₁ p)))
        nonneg p = by (δ-view ⌜ ι (suc b′) ⌝ i (I.⟦ π₁ⁱ ⟧ p))
          where
          by : δ ⌜ ι (suc b′) ⌝ i (I.⟦ π₁ⁱ ⟧ p) ≈ 0# ⊎ i ≡ I.⟦ π₁ⁱ ⟧ p → _
          by (inj₁ d) = ≤-respʳ-≈ (sym (trans (*-congʳ d) (zeroˡ _))) ≤-refl
          by (inj₂ e) = ≤-respʳ-≈ (sym (trans (*-congʳ (δ-≡ ⌜ ι (suc b′) ⌝ e)) (*-identityˡ _)))
                                  (<⇒≤ (exp-pos _))

    -- The divisor b is bounded away from 0.
    litApart : BD.Apart (λ _ → fromℕ s₀ (suc b′))
    litApart = K , λ t t∈ → ≤-trans 1/≤x (x≤∣x∣ x)
      where
      x = fromℕ s₀ (suc b′)
      sm = small-modulus isArchimedean (NN.Loss.Def.posℕ Rs ops cops s₀ law b′)
      K = proj₁ sm
      1/≤x : 1/[1+ K ] ≤ x
      1/≤x = ≤-trans (≤+ʳ (<⇒≤ (0<1/[1+] K))) (<⇒≤ (proj₂ sm))

    -- The domain of the loss along (z , y).
    loss-DI : ∀ (z y : ℝ → P Z → Car s₀) → UniformMax π₁ⁱ z →
              DI (lin (crossEntropy s₀ fl₀ (suc b′) (suc m′))) (λ t → z t , y t)
    loss-DI z y sm =
      (((_ , _) , _) , ((_ , ((_ , _) , at sm)) , ((_ , ((((_ , (_ , _)) , (_ , _)) , (λ _ → ((_ , (_ , _)) , (((_ , _) , _) , ((((_ , _) , _) , _) , _))))) , _)) , ((_ , ((((_ , (_ , (_ , _))) , ((_ , (_ , _)) , _)) , (λ _ → ((_ , (_ , _)) , (((_ , _) , _) , (((_ , _) , _) , _))))) , _)) , ((_ , (((_ , _) , ((_ , (_ , _)) , (_ , _))) , (λ i → ((_ , ((_ , _) , ((_ , _) , _))) , ((((_ , _) , (_ , _)) , (_ , _)) , ((((((_ , (_ , _)) , di₁ (logPos z sm i)) , (_ , _)) , _) , _) , _)))))) , (((_ , _) , _) , (λ _ → (_ , ((_ , _) , ((_ , (_ , _)) , di₁ litApart))))))))))

    -- The same after any program p computing the logits.  p is a
    -- variable here, so a network is never unfolded to apply this.
    loss∘-DI : ∀ {A} (p y : A F.⇒ Batch (suc b′) (suc m′) s₀) q → DI p q → DI y q →
               UniformMax π₁ⁱ (λ t → ⟦ p ⟧ (q t)) →
               DI (lin (crossEntropy s₀ fl₀ (suc b′) (suc m′)) F.∘ F.⟨ p , y ⟩) q
    loss∘-DI p y q dp dy sm = (dp , dy) , loss-DI (λ t → ⟦ p ⟧ (q t)) (λ t → ⟦ y ⟧ (q t)) sm

    -- The gradient of the loss is the true gradient.
    loss-gradient : ∀ {r} → Rᵉ (lin (crossEntropy s₀ fl₀ (suc b′) (suc m′))) ≡ just r →
                    ∀ (z y z′ y′ : ℝ → P Z → Car s₀) →
                    D (Batch (suc b′) (suc m′) s₀ × Batch (suc b′) (suc m′) s₀)
                      (λ t → z t , y t) (λ t → z′ t , y′ t) →
                    UniformMax π₁ⁱ z →
                    BD.Der (λ t → ⟦ lin (crossEntropy s₀ fl₀ (suc b′) (suc m′)) ⟧ (z t , y t) ⋆)
                           (λ t → dot (Batch (suc b′) (suc m′) s₀ × Batch (suc b′) (suc m′) s₀)
                                      (⟦ r ⟧ ((z t , y t) , λ _ → 1#)) (z′ t , y′ t))
    loss-gradient {r} e z y z′ y′ dq sm =
      gradient¹ (lin (crossEntropy s₀ fl₀ (suc b′) (suc m′))) e _ _ dq (loss-DI z y sm)
