{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The gradient of what training differentiates, for the two-layer MLP:
-- the softmax cross-entropy (NN.Loss) of mlp (NN.MLP) on a batch of
-- inputs divided by 255, as NN.Loop.lossᴾ composes them and
-- Testing.Train configures them.
--
-- Along every differentiable path q of inputs, targets and parameters
-- on which
--   NoKink      no input of the ReLU is 0: each is positive throughout
--               [l, u], or negative throughout
--   UniformRows every row of the logits has a maximum that each entry
--               is below, or equal to, throughout [l, u]
-- the block the compiler generates for grad computes the true gradient
-- (mlp-gradient).  These are the only hypotheses on the path; every
-- other domain condition is proven.  Both can be met in every model
-- (witness-noKink, witness-rows).
--
-- Note.  UniformMax also asks the maximum to be at or above the model's
-- −∞.  A model may put any value there, and Semantics.Model.Reals puts
-- 0: in that model each row's largest logit must not be negative.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module NN.MLP.Deriv {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Fin.Base using (zero; suc)
open import Data.Maybe.Base using (Maybe; just; is-just)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (yes)
open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index as I using (P; ι; _⊗_; π₁ⁱ; ⟦⟧-π₁)
open import Signature.Linalg using (Linalg)
open import Signature.Full using (Σ)
import Syntax.Free Linalg as FL
import Syntax.Free Σ as F
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Layer using (Par; model)
open import NN.MLP using (mlp; dense; module Laws)
open import NN.Loss using (crossEntropy; Batch)
import NN.Loop as Loop
import NN.Loss.Def
import NN.Loss.Deriv
open import AD.Select using (grad)
import Semantics.Reference

open import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (Car; fromℕ)
import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
import AD.Full.EndToEnd Rs ops cops s₀ law dlaw ties fl₀ l u l<u as E2E
private module Rf = Semantics.Reference (λ s → Semiring.rawSemiring (Rs s))
import AD.Full.Semantics Rs ops cops s₀ law as FC
open import Syntax.Free.Universal Σ Rf.RefCC Rf.⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)
open Laws Rs ops using (dense-entry)
import Linear.Sum (Rs s₀) as Sum
import Linear.Shape as Sh

private
  open LawfulReal law using (field′; _<_)
  open Semiring (Rs s₀) using (_≈_; _+_; _*_; 0#; 1#)
  open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
  open OrderedHeytingField field′
    using (trans; sym; +-congˡ; +-congʳ; +-identityʳ; +-identityˡ; zeroʳ; 0<1; +-mono-<; <-respˡ-≈; <-respʳ-≈; <⇒≤; ≤-refl)

  ninf : Car s₀
  ninf = RealOps.-∞ ops s₀

  ninf<ninf+1 : ninf < ninf + 1#
  ninf<ninf+1 = <-respˡ-≈ (+-identityˡ ninf)
                  (<-respʳ-≈ (OrderedHeytingField.+-comm field′ 1# ninf) (+-mono-< ninf 0<1))

  lin : ∀ {A C} → A FL.⇒ C → A F.⇒ C
  lin = rename (λ g → inj₂ (inj₁ g))

module _ (b′ n h m′ : ℕ) where
  private
    b m : ℕ
    b = suc b′
    m = suc m′
    net = mlp s₀ fl₀ b n h m
    prep = Loop.divideBy s₀ fl₀ (ι b ⊗ ι n) 255

  -- Inputs, targets and parameters.
  Inputs : Obj
  Inputs = (Batch b n s₀ × Batch b m s₀) × Par net

  -- What training differentiates, and the seed of its gradient.
  loss : Inputs F.⇒ _
  loss = Loop.lossᴾ s₀ fl₀ b (ι n) (ι m) net prep (crossEntropy s₀ fl₀ b m)

  one : 𝟙 F.⇒ _
  one = Loop.one s₀ fl₀ b (ι n) (ι m)

  private
    input : Inputs F.⇒ Batch b n s₀ × _
    input = F.⟨ lin prep F.∘ F.π₁ F.∘ F.π₁ , F.π₂ ⟩

  -- The inputs of the ReLU: the first layer's output.
  hidden : Inputs F.⇒ Batch b h s₀
  hidden = lin (model (dense s₀ fl₀ b n h)) F.∘ F.⟨ F.π₁ F.∘ input , F.π₁ F.∘ F.π₂ F.∘ input ⟩

  logits : Inputs F.⇒ Batch b m s₀
  logits = lin (model net) F.∘ input

  NoKink : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  NoKink q = ∀ p → BD.NoTie (λ t → ⟦ hidden ⟧ (q t) p) (λ _ → 0#)

  UniformRows : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  UniformRows q = UniformMax π₁ⁱ (λ t → ⟦ logits ⟧ (q t))

  private
    yes₀ : (s₀ ≟ˢ s₀) ≡ yes refl
    yes₀ = ≡-≟-identity _≟ˢ_ refl

    di₁ : ∀ {Q x} → Q x → BD.DI₁ s₀ (s₀ ≟ˢ s₀) Q x
    di₁ {Q} {x} h = subst (λ e → BD.DI₁ s₀ e Q x) (≡.sym yes₀) h

    di₂ : ∀ {Q x y} → Q x y → BD.DI₂ s₀ (s₀ ≟ˢ s₀) Q x y
    di₂ {Q} {x} {y} h = subst (λ e → BD.DI₂ s₀ e Q x y) (≡.sym yes₀) h

  loss-DI : ∀ q → NoKink q → UniformRows q → DI loss q
  loss-DI q nk sm =
    ((((((_ , _) , prep-DI) , _) , (_ , (((((_ , relu-DI) , _) , _) , _) , _))) , (_ , _)) , NN.Loss.Deriv.loss-DI Rs ops cops s₀ law dlaw ties fl₀ l u l<u b′ m′
              (λ t → ⟦ logits ⟧ (q t)) (λ t → proj₂ (proj₁ (q t))) sm)
    where
    relu-DI = λ p → _ , (_ , (_ , di₂ (nk p)))
    prep-DI = (_ , _) , (λ _ → ((_ , (_ , _)) ,
                di₁ (NN.Loss.Deriv.litApart Rs ops cops s₀ law dlaw ties fl₀ l u l<u 254 0)))

  -- grad succeeds on it, at all sizes.  (Only the constructor is
  -- computed: normalising the program itself does not fit the heap.)
  mlp-grad : True (is-just (grad one loss))
  mlp-grad = ⋆

  -- g is the compiler's gradient of the loss.  Named, like
  -- E2E.IsGradient, so that a caller states it as written here: spelled
  -- out in another module, Agda evaluates the compiler to match it.
  Compiles : Inputs F.⇒ Inputs → Set _
  Compiles g = grad one loss ≡ just g

  private
    one≈ : ⟦ one ⟧ _ ⋆ ≈ 1#
    one≈ = trans (+-congˡ (+-identityʳ _)) (+-identityʳ _)

  -- The block the compiler generates for the gradient computes the
  -- true gradient of the training loss.
  mlp-gradient : ∀ {g} → Compiles g →
                 ∀ q q′ → D Inputs q q′ → NoKink q → UniformRows q →
                 E2E.IsGradient loss g q q′
  mlp-gradient eg q q′ dq nk sm =
    E2E.compiled-gradient one loss eg one≈ q q′ dq (loss-DI q nk sm)

  ----------------------------------------------------------------------
  -- The hypotheses can be met, in every model: with both weight
  -- matrices 0, hidden biases 1 and output biases −∞+1, −∞, …, every
  -- ReLU input is 1 and every row of logits is the output bias, whatever
  -- the inputs and targets do.  So they hold along every path of inputs
  -- and targets, and mlp-gradient applies along every differentiable one
  -- (witness-gradient).  The parameters are held fixed here.

  private
    W₁ : P (ι n ⊗ ι h) → Car s₀
    W₁ _ = 0#
    b₁ : P (ι h) → Car s₀
    b₁ _ = 1#
    W₂ : P (ι h ⊗ ι m) → Car s₀
    W₂ _ = 0#
    b₂ : P (ι m) → Car s₀
    b₂ zero    = ninf + 1#
    b₂ (suc _) = ninf

    -- A dense layer with weights 0 returns its bias.
    zeroᵂ : ∀ k p (x : P (ι b ⊗ ι k) → Car s₀) (bias : P (ι p) → Car s₀) i j →
            Sum.∑ (Sh.ι k) (λ a → x (i , a) * 0#) + bias j ≈ bias j
    zeroᵂ k p x bias i j =
      trans (+-congʳ (Sum.∑-zero (Sh.ι k) (λ a → zeroʳ (x (i , a))))) (+-identityˡ (bias j))

    constant : ∀ {Z} (a : P Z → Car s₀) → BD.DT s₀ (s₀ ≟ˢ s₀) (λ _ → a) (λ _ _ → 0#)
    constant {Z} a = subst (λ e → BD.DT s₀ e {Z} (λ _ → a) (λ _ _ → 0#)) (≡.sym yes₀)
                           (λ p → BD.PR.d-const (a p))

  witness-path : (x : ℝ → P (ι b ⊗ ι n) → Car s₀) (y : ℝ → P (ι b ⊗ ι m) → Car s₀) → ℝ → ⟦ Inputs ⟧ₒ
  witness-path x y t = (x t , y t) , (W₁ , b₁) , (W₂ , b₂)

  witness-noKink : ∀ x y → NoKink (witness-path x y)
  witness-noKink x y (i , j) =
    inj₂ (λ t _ → <-respʳ-≈ (sym (value t)) 0<1)
    where
    value : ∀ t → ⟦ hidden ⟧ (witness-path x y t) (i , j) ≈ 1#
    value t = trans (dense-entry s₀ b n h x₁ W₁ b₁ i j) (zeroᵂ n h x₁ b₁ i j)
      where x₁ = ⟦ lin prep ⟧ (x t)

  witness-rows : ∀ x y → UniformRows (witness-path x y)
  witness-rows x y o =
    (o , zero) , ⟦⟧-π₁ {ι b} {ι m} o zero ,
    (λ t _ → <⇒≤ (<-respʳ-≈ (sym (value t o zero)) ninf<ninf+1)) , others
    where
    value : ∀ t i k → ⟦ logits ⟧ (witness-path x y t) (i , k) ≈ b₂ k
    value t i k = trans (dense-entry s₀ b h m a W₂ b₂ i k) (zeroᵂ h m a b₂ i k)
      where
      -- the ReLU's output
      a : P (ι b ⊗ ι h) → Car s₀
      a p = RealOps._⊔_ ops s₀ (⟦ hidden ⟧ (witness-path x y t) p) 0#

    others : ∀ z → I.⟦ π₁ⁱ ⟧ z ≡ o →
             (∀ t → BD.In t → ⟦ logits ⟧ (witness-path x y t) z < ⟦ logits ⟧ (witness-path x y t) (o , zero))
             ⊎ (∀ t → BD.In t → Equal (⟦ logits ⟧ (witness-path x y t) z) (⟦ logits ⟧ (witness-path x y t) (o , zero)))
    others (i , zero)  e =
      inj₂ (λ t _ → ≡.subst (λ a → Equal (⟦ logits ⟧ (witness-path x y t) (a , zero))
                                          (⟦ logits ⟧ (witness-path x y t) (o , zero)))
                      (≡.sym (≡.trans (≡.sym (⟦⟧-π₁ {ι b} {ι m} i zero)) e)) (≤-refl , ≤-refl))
    others (i , suc k) _ =
      inj₁ (λ t _ → <-respˡ-≈ (sym (value t i (suc k)))
                      (<-respʳ-≈ (sym (value t o zero)) ninf<ninf+1))

  witness-D : ∀ x x′ y y′ → D (Batch b n s₀) x x′ → D (Batch b m s₀) y y′ →
              D Inputs (witness-path x y)
                       (λ t → (x′ t , y′ t) , ((λ _ → 0#) , (λ _ → 0#)) , ((λ _ → 0#) , (λ _ → 0#)))
  witness-D x x′ y y′ dx dy =
    (dx , dy) , (constant W₁ , constant b₁) , (constant W₂ , constant b₂)

  -- The theorem applied there: it is not vacuous.
  witness-gradient : ∀ {g} → Compiles g →
                     ∀ x x′ y y′ → D (Batch b n s₀) x x′ → D (Batch b m s₀) y y′ →
                     E2E.IsGradient loss g (witness-path x y)
                       (λ t → (x′ t , y′ t) , ((λ _ → 0#) , (λ _ → 0#)) , ((λ _ → 0#) , (λ _ → 0#)))
  witness-gradient eg x x′ y y′ dx dy =
    mlp-gradient eg (witness-path x y) _ (witness-D x x′ y y′ dx dy)
                 (witness-noKink x y) (witness-rows x y)
