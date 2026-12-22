{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The gradient of the CNN's training loss: the softmax cross-entropy of
-- NN.CNN's net on a batch of images divided by 255, as NN.Loop.lossᴾ
-- composes them and Testing.TrainCNN configures them.
--
-- cnn-gradient: the block the compiler emits for `grad` computes the
-- true gradient in images, targets and parameters, along any path on
-- which no ReLU input is 0 and, in every pooling window and every row
-- of logits, each entry is below the maximum or equal to it throughout
-- the path (the maximum at or above the model's −∞).
--
-- Ties that hold throughout are allowed: a window of negative inputs is
-- four zeros after the ReLU, and a patch of constant brightness gives
-- four equal values, as long as the path does not change the image
-- there (as in training, which moves the parameters only).
-- NN.CNN.Witness shows the assumptions can be met.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module NN.CNN.Deriv {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Maybe.Base using (Maybe; just; is-just)
open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (yes)
open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index as I using (Prod; P; ι; _⊗_; π₁ⁱ; ⟦⟧-π₁)
open import Signature.Linalg using (Linalg; Tsr)
open import Signature.Full using (Σ)
import Syntax.Free Linalg as FL
import Syntax.Free Σ as F
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Layer using (Par; model)
open import NN.MLP using (relu)
open import NN.CNN using (net; conv; module Sizes)
open import NN.Layer using (_⊳_)
open import Signature.Linalg.Conv using (Ext; Win; Out₄)
open import Linear.Index.Affine using (winF; _⋆_)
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
  open LawfulReal law using (field′; _<_)
  open Semiring (Rs s₀) using (_≈_; _+_; 0#; 1#)
  open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
  open OrderedHeytingField field′ using (trans; +-congˡ; +-identityʳ; _≤_)

  ninf : Car s₀
  ninf = RealOps.-∞ ops s₀

  lin : ∀ {A C} → A FL.⇒ C → A F.⇒ C
  lin = rename (λ g → inj₂ (inj₁ g))

module _ (b′ c f kh kw ph pw m′ : ℕ) where
  private
    b m : ℕ
    b = suc b′
    m = suc m′
  open Sizes s₀ fl₀ b c f kh kw ph pw m using (oh; ow; Conved; Pooled)

  -- One image.
  Img : Prod
  Img = ι (Ext 1 oh kh) ⊗ ι (Ext 1 ow kw) ⊗ ι c

  private
    cnn = net s₀ fl₀ {b} {c} {f} {kh} {kw} {ph} {pw} {m}
    prep = Loop.divideBy s₀ fl₀ (ι b ⊗ Img) 255

  -- Images, targets and parameters.
  Inputs : Obj
  Inputs = (Tsr (ι b ⊗ Img) s₀ × Batch b m s₀) × Par cnn

  loss : Inputs F.⇒ _
  loss = Loop.lossᴾ s₀ fl₀ b Img (ι m) cnn prep (crossEntropy s₀ fl₀ b m)

  one : 𝟙 F.⇒ _
  one = Loop.one s₀ fl₀ b Img (ι m)

  private
    input : Inputs F.⇒ Tsr (ι b ⊗ Img) s₀ × _
    input = F.⟨ lin prep F.∘ F.π₁ F.∘ F.π₁ , F.π₂ ⟩

    convIn : Inputs F.⇒ Tsr (ι b ⊗ Img) s₀ × _
    convIn = F.⟨ F.π₁ F.∘ input , F.π₁ F.∘ F.π₂ F.∘ input ⟩

  -- The inputs of the ReLU: the convolution plus its bias.
  conved : Inputs F.⇒ Tsr Conved s₀
  conved = lin (model (conv s₀ fl₀ {b} {c} {f} {kh} {kw} {ph} {pw} {m})) F.∘ convIn

  -- The ReLU's output, which is pooled.
  activ : Inputs F.⇒ Tsr Conved s₀
  activ = lin (model (conv s₀ fl₀ {b} {c} {f} {kh} {kw} {ph} {pw} {m} ⊳ relu {fl = fl₀})) F.∘ convIn

  logits : Inputs F.⇒ Batch b m s₀
  logits = Loop.predᴾ s₀ fl₀ b Img (ι m) cnn prep

  NoKink : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  NoKink q = ∀ p → BD.NoTie (λ t → ⟦ conved ⟧ (q t) p) (λ _ → 0#)

  -- Entry w of the window of the ReLU's output that pooling entry i
  -- reads (2×2, stride 2).
  window : (ℝ → ⟦ Inputs ⟧ₒ) → P (Out₄ b ph pw f) → P (Win 1 1) → ℝ → Car s₀
  window q (β , r , s , k) (x , y) t = ⟦ activ ⟧ (q t) (β , winF 2 r x , winF 2 s y , k)

  -- Every window has a maximum, at or above the model's −∞, that each
  -- entry of the window is below, or equal to, throughout.
  UniformWindows : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  UniformWindows q =
    ∀ i → Σ[ w* ∈ P (Win 1 1) ] ((∀ t → BD.In t → ninf ≤ window q i w* t)
                              ∧ (∀ w → (∀ t → BD.In t → window q i w t < window q i w* t)
                                     ⊎ (∀ t → BD.In t → Equal (window q i w t) (window q i w* t))))

  UniformRows : (ℝ → ⟦ Inputs ⟧ₒ) → Set _
  UniformRows q = UniformMax π₁ⁱ (λ t → ⟦ logits ⟧ (q t))

  private
    yes₀ : (s₀ ≟ˢ s₀) ≡ yes refl
    yes₀ = ≡-≟-identity _≟ˢ_ refl

    di₁ : ∀ {Q x} → Q x → BD.DI₁ s₀ (s₀ ≟ˢ s₀) Q x
    di₁ {Q} {x} h = subst (λ e → BD.DI₁ s₀ e Q x) (≡.sym yes₀) h

    di₂ : ∀ {Q x y} → Q x y → BD.DI₂ s₀ (s₀ ≟ˢ s₀) Q x y
    di₂ {Q} {x} {y} h = subst (λ e → BD.DI₂ s₀ e Q x y) (≡.sym yes₀) h

  private
    -- UniformWindows as UniformMax over the fibres of the pool's
    -- iteration space (output position, window position) onto the
    -- output, for any table w of those entries.
    pool-UM : ∀ q → UniformWindows q → (w : ℝ → P (Out₄ b ph pw f ⊗ Win 1 1) → Car s₀) →
              (∀ t o x → w t (o , x) ≡ window q o x t) → UniformMax π₁ⁱ w
    pool-UM q uw w eq o =
      (o , x*) , ⟦⟧-π₁ {Out₄ b ph pw f} {Win 1 1} o x* ,
      (λ t t∈ → ≡.subst (ninf ≤_) (≡.sym (eq t o x*)) (proj₁ (proj₂ (uw o)) t t∈)) , others
      where
      x* = proj₁ (uw o)
      Cases : (ℝ → Car s₀) → (ℝ → Car s₀) → Set _
      Cases u v = (∀ t → BD.In t → u t < v t) ⊎ (∀ t → BD.In t → Equal (u t) (v t))
      move : ∀ x → Cases (window q o x) (window q o x*) → Cases (λ t → w t (o , x)) (λ t → w t (o , x*))
      move x (inj₁ lt) = inj₁ (λ t t∈ → ≡.subst₂ _<_ (≡.sym (eq t o x)) (≡.sym (eq t o x*)) (lt t t∈))
      move x (inj₂ e)  = inj₂ (λ t t∈ → ≡.subst₂ Equal (≡.sym (eq t o x)) (≡.sym (eq t o x*)) (e t t∈))
      pick : ∀ o′ x → o′ ≡ o → Cases (λ t → w t (o′ , x)) (λ t → w t (o , x*))
      pick o′ x refl = move x (proj₂ (proj₂ (uw o)) x)
      others : ∀ z → I.⟦ π₁ⁱ ⟧ z ≡ o → Cases (λ t → w t z) (λ t → w t (o , x*))
      others (o′ , x) e = pick o′ x (≡.trans (≡.sym (⟦⟧-π₁ {Out₄ b ph pw f} {Win 1 1} o′ x)) e)

    at-max : ∀ {Z : Prod} {Q : (ℝ → P Z → Car s₀) → Set _} {x : ℝ → P Z → Car s₀} → Q x →
             At (λ s → P Z → Car s) s₀ (s₀ ≟ˢ s₀) Q x
    at-max {Z} {Q} {x} h = subst (λ e → At (λ s → P Z → Car s) s₀ e Q x) (≡.sym yes₀) h

  loss-DI : ∀ q → NoKink q → UniformWindows q → UniformRows q → DI loss q
  loss-DI q nk sw sm =
    NN.Loss.Deriv.loss∘-DI Rs ops cops s₀ law dlaw ties fl₀ l u l<u b′ m′
      logits (F.π₂ F.∘ F.π₁) q ((((_ , _) , prep-DI) , _) , (_ , ((((((_ , relu-DI) , (_ , ((λ _ → _) , at-max {Z = Out₄ b ph pw f ⊗ Win 1 1} (pool-UM q sw _ (λ _ _ _ → refl))))) , _) , _) , _) , _))) (_ , _) sm
    where
    relu-DI = λ p → _ , (_ , (_ , di₂ (nk p)))
    prep-DI = (_ , _) , (λ _ → ((_ , (_ , _)) ,
                di₁ (NN.Loss.Deriv.litApart Rs ops cops s₀ law dlaw ties fl₀ l u l<u 254 0)))

  -- grad succeeds on it, at all sizes.  (Only the constructor is
  -- computed: normalising the program itself does not fit the heap.)
  cnn-grad : True (is-just (grad one loss))
  cnn-grad = ⋆

  -- g is the compiler's gradient of the loss.  Named for the same
  -- reason as E2E.IsGradient: a caller then states it as written here.
  Compiles : Inputs F.⇒ Inputs → Set _
  Compiles g = grad one loss ≡ just g

  private
    one≈ : ⟦ one ⟧ _ ⋆ ≈ 1#
    one≈ = trans (+-congˡ (+-identityʳ _)) (+-identityʳ _)

  -- The block the compiler generates for the gradient computes the
  -- true gradient of the training loss.
  cnn-gradient : ∀ {g} → Compiles g →
                 ∀ q q′ → D Inputs q q′ → NoKink q → UniformWindows q → UniformRows q →
                 E2E.IsGradient loss g q q′
  cnn-gradient eg q q′ dq nk sw sm =
    E2E.compiled-gradient one loss eg one≈ q q′ dq (loss-DI q nk sw sm)
