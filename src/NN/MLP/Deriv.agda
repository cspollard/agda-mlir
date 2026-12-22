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
--   StrictRows  every row of the logits has a strict maximum
-- the block the compiler generates for grad computes the true gradient
-- (mlp-gradient).  These are the only hypotheses on the path; every
-- other domain condition is proven.
--
-- Note.  StrictMax also asks the maximum to be above the model's −∞.
-- A model may put any value there, and Semantics.Model.Reals puts 0:
-- in that model each row's largest logit must be positive.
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

open import Data.Maybe.Base using (Maybe; just; is-just)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (yes)
open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index as I using (P; ι; _⊗_; π₁ⁱ)
open import Signature.Linalg using (Linalg)
open import Signature.Full using (Σ)
import Syntax.Free Linalg as FL
import Syntax.Free Σ as F
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Layer using (Par; model)
open import NN.MLP using (mlp; dense)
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

private
  open LawfulReal law using (field′)
  open Semiring (Rs s₀) using (_≈_; _+_; 0#; 1#)
  open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
  open OrderedHeytingField field′ using (trans; +-congˡ; +-identityʳ)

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

  StrictRows : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  StrictRows q = StrictMax π₁ⁱ (λ t → ⟦ logits ⟧ (q t))

  private
    yes₀ : (s₀ ≟ˢ s₀) ≡ yes refl
    yes₀ = ≡-≟-identity _≟ˢ_ refl

    di₁ : ∀ {Q x} → Q x → BD.DI₁ s₀ (s₀ ≟ˢ s₀) Q x
    di₁ {Q} {x} h = subst (λ e → BD.DI₁ s₀ e Q x) (≡.sym yes₀) h

    di₂ : ∀ {Q x y} → Q x y → BD.DI₂ s₀ (s₀ ≟ˢ s₀) Q x y
    di₂ {Q} {x} {y} h = subst (λ e → BD.DI₂ s₀ e Q x y) (≡.sym yes₀) h

  loss-DI : ∀ q → NoKink q → StrictRows q → DI loss q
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

  private
    one≈ : ⟦ one ⟧ _ ⋆ ≈ 1#
    one≈ = trans (+-congˡ (+-identityʳ _)) (+-identityʳ _)

  -- The block the compiler generates for the gradient computes the
  -- true gradient of the training loss.
  mlp-gradient : ∀ {g} → grad one loss ≡ just g →
                 ∀ q q′ → D Inputs q q′ → NoKink q → StrictRows q →
                 BD.Der (λ t → ⟦ loss ⟧ (q t) ⋆)
                        (λ t → dot Inputs (E2E.computes g (q t)) (q′ t))
  mlp-gradient eg q q′ dq nk sm =
    E2E.compiled-gradient one loss eg one≈ q q′ dq (loss-DI q nk sm)
