{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The CNN gradient theorem of NN.CNN.Deriv is not vacuous: parameters
-- and a batch of images that meet its hypotheses.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module NN.CNN.Witness {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_) renaming (_∧_ to _∧ᵇ_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Nat.Base as ℕ using ()
import Data.Nat.Properties as ℕₚ
open import Data.Nat.Properties using (+-suc)
open import Linear.Index using (⌜_⌝)
import Linear.Shape as Sh
open import Data.List.Base using ([]; _∷_)
open import Level using (lift)
import Linear.Einsum.Spec as Spec
open import Data.Maybe.Base using (Maybe; just; is-just)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (yes)
open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index as I using (Prod; P; ι; _⊗_; π₁ⁱ; ⟦⟧-π₁)
open import Signature.Linalg using (Linalg; Tsr)
open import Signature.Full using (Σ)
import Syntax.Free Linalg as FL
import Surface.Linalg as SL
import Syntax.Free Σ as F
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Layer using (Par; model)
open import NN.MLP using (relu)
open import NN.CNN using (net; conv; pool; dense; module Sizes)
open import NN.Layer using (Layer; _⊳_; _▹_)
open import Signature.Linalg.Conv using (Ext; Win; Out₄)
open import Linear.Index.Affine using (winF; _⋆_)
open import NN.Loss using (crossEntropy; Batch)
import NN.Loop as Loop
import NN.Loss.Def
open import AD.Select using (grad)
import Semantics.Reference
import Signature.Linalg.Conv
import Signature.Linalg.Named

open import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (Car; fromℕ)
import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
import AD.Full.EndToEnd Rs ops cops s₀ law dlaw ties fl₀ l u l<u as E2E
private module Rf = Semantics.Reference (λ s → Semiring.rawSemiring (Rs s))
import AD.Full.Semantics Rs ops cops s₀ law as FC
open import Syntax.Free.Universal Σ Rf.RefCC Rf.⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)
open Signature.Linalg.Conv.Laws Rs ops using (conv2d-entry)
open Signature.Linalg.Named.Laws Rs ops using (einsum-sum)
import Linear.Sum (Rs s₀) as Sum

open import NN.CNN.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u

private
  open LawfulReal law using (field′; _<_)
  open Semiring (Rs s₀) using (_≈_; _+_; _*_; 0#; 1#)
  open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
  open OrderedHeytingField field′
    using (trans; sym; reflexive; +-congˡ; +-congʳ; +-identityʳ; +-identityˡ; *-assoc; *-comm; *-congˡ;
           *-congʳ; *-identityʳ; *-identityˡ; zeroʳ; zeroˡ; #⇒invertible; 0<1; <⇒≤; +-mono-<; +-mono-<ˡ;
           +-mono-≤-<; <-respˡ-≈; <-respʳ-≈; ≤-<-trans; 0<⇒#0; ≤-refl)
  open LawfulReal law using (÷-def; ⊔->; _#_)
  open LawfulDeriv dlaw using (isLattice)
  open import Data.Real.Abstract.Field.Abs (OrderedHeytingField.isOrderedHeytingField field′) isLattice
    using (∣_∣; x≤∣x∣; 0≤∣x∣)

  ninf : Car s₀
  ninf = RealOps.-∞ ops s₀

  ninf<ninf+1 : ninf < ninf + 1#
  ninf<ninf+1 = <-respˡ-≈ (+-identityˡ ninf)
                  (<-respʳ-≈ (OrderedHeytingField.+-comm field′ 1# ninf) (+-mono-< ninf 0<1))

  lin : ∀ {A C} → A FL.⇒ C → A F.⇒ C
  lin = rename (λ g → inj₂ (inj₁ g))

------------------------------------------------------------------------
-- The hypotheses can be met, in every model, for any number of input
-- channels but 0 (with none, every window is constant).  The kernel is
-- 1 at its first position and channel and 0 elsewhere, its bias
-- ∣−∞∣ + 1; the image is 255 at even rows and columns and 0 elsewhere,
-- so that each window has its one bright pixel at the top left; the
-- dense weights are 0 and its biases −∞+1, −∞, ….  The images are held
-- fixed; the targets move along any path.

private
  even : ℕ → Bool
  even zero          = true
  even (suc zero)    = false
  even (suc (suc n)) = even n

  even-twice : ∀ r a → even (r ℕ.+ r ℕ.+ a) ≡ even a
  even-twice zero    a = refl
  even-twice (suc r) a =
    ≡.trans (≡.cong (λ k → even (suc (k ℕ.+ a))) (+-suc r r)) (even-twice r a)

module _ (b′ c′ f kh kw ph pw m′ : ℕ) where
  private
    b ch m : ℕ
    b = suc b′
    ch = suc c′
    m = suc m′
  open Sizes s₀ fl₀ b ch f kh kw ph pw m using (oh; ow; Conved; Pooled; Kernel; Dense)

  private
    n255 : Car s₀
    n255 = fromℕ s₀ 255

    B : Car s₀
    B = ∣ ninf ∣ + 1#

    U : Sh.Shape
    U = ⌜ ι (suc kh) ⊗ ι (suc kw) ⊗ ι ch ⌝

    k₁ : P Kernel → Car s₀
    k₁ (p , q , k , _) = Sum.δ U (zero , zero , zero) (p , q , k)
    b₁ : P (ι f) → Car s₀
    b₁ _ = B
    W₂ : P Dense → Car s₀
    W₂ _ = 0#
    b₂ : P (ι m) → Car s₀
    b₂ zero    = ninf + 1#
    b₂ (suc _) = ninf

    bright : ∀ {h w} → Fin h → Fin w → Car s₀
    bright r s = if even (toℕ r) ∧ᵇ even (toℕ s) then n255 else 0#

    image : P (ι b ⊗ Img b′ ch f kh kw ph pw m′) → Car s₀
    image (_ , r , s , _) = bright r s

  witness-path : (y : ℝ → P (ι b ⊗ ι m) → Car s₀) → ℝ → ⟦ Inputs b′ ch f kh kw ph pw m′ ⟧ₒ
  witness-path y t = (image , y t) , (k₁ , b₁) , (W₂ , b₂)

  private
    0<B : 0# < B
    0<B = <-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-< (0≤∣x∣ ninf) 0<1)

    ninf<B : ninf < B
    ninf<B = ≤-<-trans (x≤∣x∣ ninf) (<-respˡ-≈ (+-identityʳ _) (+-mono-<ˡ ∣ ninf ∣ 0<1))

    n#0 : n255 # 0#
    n#0 = 0<⇒#0 (NN.Loss.Def.posℕ Rs ops cops s₀ law 254)

    -- what the preprocessing makes of a pixel
    cancel : ∀ v a → v * n255 ≈ a * n255 → v ≈ a
    cancel v a e = trans (sym (back v)) (trans (*-congʳ e) (back a))
      where
      back : ∀ z → (z * n255) * proj₁ (#⇒invertible n#0) ≈ z
      back z = trans (*-assoc z n255 _) (trans (*-congˡ (proj₂ (#⇒invertible n#0))) (*-identityʳ z))

    -- a preprocessed pixel: 1 if bright, else 0
    one/0 : Bool → Car s₀
    one/0 t = if t then 1# else 0#

    pixel : ∀ t v → v * n255 ≈ (if t then n255 else 0#) → v ≈ one/0 t
    pixel true  v e = cancel v 1# (trans e (sym (*-identityˡ n255)))
    pixel false v e = cancel v 0# (trans e (sym (zeroˡ n255)))

    -- an entry of the convolution, by whether it reads a bright pixel
    val : Bool → Car s₀
    val t = one/0 t + B

    0<val : ∀ t → 0# < val t
    0<val true  = <-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-< (<⇒≤ 0<1) 0<B)
    0<val false = <-respʳ-≈ (sym (+-identityˡ B)) 0<B

    ninf<val : ∀ t → ninf < val t
    ninf<val true  = <-respˡ-≈ (+-identityˡ ninf) (+-mono-≤-< (<⇒≤ 0<1) ninf<B)
    ninf<val false = <-respʳ-≈ (sym (+-identityˡ B)) ninf<B

    dim<bright : val false < val true
    dim<bright = +-mono-< B 0<1

    lit : ∀ {h w} → Fin (suc h) → Fin (suc w) → Bool
    lit i j = even (toℕ (winF 1 i (zero {kh}))) ∧ᵇ even (toℕ (winF 1 j (zero {kw})))

    x′ : P (ι b ⊗ Img b′ ch f kh kw ph pw m′) → Car s₀
    x′ = ⟦ lin (Loop.divideBy s₀ fl₀ (ι b ⊗ Img b′ ch f kh kw ph pw m′) 255) ⟧ image

    x′-at : ∀ β r s k → x′ (β , r , s , k) ≈ one/0 (even (toℕ r) ∧ᵇ even (toℕ s))
    x′-at β r s k = pixel _ _ (÷-def _ n#0)

    conved-at : ∀ y t β i j g →
                ⟦ conved b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (β , i , j , g) ≈ val (lit i j)
    conved-at y t β i j g =
      trans (+-congʳ
        (trans (conv2d-entry s₀ 1 1 x′ k₁ β i j g)
          (trans (Sum.∑-cong U (λ { (p , q , k) → *-comm (x′ (β , winF 1 i p , winF 1 j q , k))
                                                        (Sum.δ U (zero , zero , zero) (p , q , k)) }))
            (trans (Sum.∑-δˡ U (zero , zero , zero)
                      (λ { (p , q , k) → x′ (β , winF 1 i p , winF 1 j q , k) }))
              (x′-at β (winF 1 i zero) (winF 1 j zero) zero)))))
        refl′
      where refl′ = OrderedHeytingField.refl field′

    activ-at : ∀ y t β i j g →
               ⟦ activ b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (β , i , j , g) ≈ val (lit i j)
    activ-at y t β i j g =
      trans (⊔-> (<-respʳ-≈ (sym (conved-at y t β i j g)) (0<val (lit i j)))) (conved-at y t β i j g)

    -- where pooling reads: only the top left of a window is bright
    toℕ-winF : ∀ st {n o} (i : Fin (suc n)) (j : Fin (suc o)) → toℕ (winF st i j) ≡ ℕ._+_ (_⋆_ st (toℕ i)) (toℕ j)
    toℕ-winF st i j = toℕ-fromℕ< _

    parity : ∀ {n o} (r : Fin (suc n)) (a : Fin 2) →
             even (toℕ (winF 1 (winF 2 r a) (zero {o}))) ≡ even (toℕ a)
    parity r a =
      ≡.trans (≡.cong even (≡.trans (toℕ-winF 1 (winF 2 r a) zero)
                 (≡.trans (ℕₚ.+-identityʳ _) (toℕ-winF 2 r a))))
        (even-twice (toℕ r) (toℕ a))

    window-at : ∀ y t β r s g a a′ →
                window b′ ch f kh kw ph pw m′ (witness-path y) (β , r , s , g) (a , a′) t
                  ≈ val (even (toℕ a) ∧ᵇ even (toℕ a′))
    window-at y t β r s g a a′ =
      trans (activ-at y t β (winF 2 r a) (winF 2 s a′) g)
            (reflexive (≡.cong val (≡.cong₂ _∧ᵇ_ (parity r a) (parity s a′))))

  witness-noKink : ∀ y → NoKink b′ ch f kh kw ph pw m′ (witness-path y)
  witness-noKink y (β , i , j , g) =
    inj₂ (λ t _ → <-respʳ-≈ (sym (conved-at y t β i j g)) (0<val (lit i j)))

  witness-windows : ∀ y → UniformWindows b′ ch f kh kw ph pw m′ (witness-path y)
  witness-windows y (β , r , s , g) =
    (zero , zero) ,
    (λ t _ → <⇒≤ (<-respʳ-≈ (sym (window-at y t β r s g zero zero)) (ninf<val true))) ,
    others
    where
    w : P (Win 1 1) → _
    w = window b′ ch f kh kw ph pw m′ (witness-path y) (β , r , s , g)

    below : ∀ a a′ → even (toℕ a) ∧ᵇ even (toℕ a′) ≡ false → ∀ t → BD.In t → w (a , a′) t < w (zero , zero) t
    below a a′ e t _ =
      <-respˡ-≈ (sym (trans (window-at y t β r s g a a′) (reflexive (≡.cong val e))))
        (<-respʳ-≈ (sym (window-at y t β r s g zero zero)) dim<bright)

    others : ∀ z → (∀ t → BD.In t → w z t < w (zero , zero) t)
                   ⊎ (∀ t → BD.In t → Equal (w z t) (w (zero , zero) t))
    others (zero     , zero)     = inj₂ (λ t _ → ≤-refl , ≤-refl)
    others (zero     , suc zero) = inj₁ (below zero (suc zero) refl)
    others (suc zero , zero)     = inj₁ (below (suc zero) zero refl)
    others (suc zero , suc zero) = inj₁ (below (suc zero) (suc zero) refl)

  private
    -- A dense layer with weights 0, after any layer, returns its bias.
    -- The layer before is a variable, so it is never unfolded.  The
    -- program, its input and the input's type are variables too: were the
    -- type written here as Par before × Par dense, using the lemma on the
    -- network would leave Agda to evaluate it to match the two.
    dense-zero : (before : Layer (Tsr (ι b ⊗ Img b′ ch f kh kw ph pw m′) s₀) (Tsr Pooled s₀))
                 (pre : Tsr (ι b ⊗ Img b′ ch f kh kw ph pw m′) s₀ FL.⇒ Tsr (ι b ⊗ Img b′ ch f kh kw ph pw m′) s₀)
                 (x : P (ι b ⊗ Img b′ ch f kh kw ph pw m′) → Car s₀) (y : P (ι b ⊗ ι m) → Car s₀)
                 (p : ⟦ Par before ⟧ₒ)
                 {A : Obj} (h : A F.⇒ Batch b m s₀) (z : ⟦ A ⟧ₒ) →
                 _≡_ {A = Σ[ A′ ∈ Obj ] ((A′ F.⇒ Batch b m s₀) ∧ ⟦ A′ ⟧ₒ)}
                   (A , h , z)
                   ( _ , Loop.predᴾ s₀ fl₀ b (Img b′ ch f kh kw ph pw m′) (ι m)
                           (before ▹ dense s₀ fl₀ {b} {ch} {f} {kh} {kw} {ph} {pw} {m}) pre
                   , ((x , y) , p , W₂ , b₂)) →
                 ∀ i k → ⟦ h ⟧ z (i , k) ≈ b₂ k
    dense-zero before pre x y p _ _ refl i k =
      trans (+-congʳ (trans (einsum-sum s₀ "bhwc,hwck->bk" env Data.Unit.Base.tt
                               (prev , W₂ , lift Data.Unit.Base.tt) (i , k))
                            (Sum.∑-zero ⌜ Spec.redShape "bhwc,hwck->bk" env ⌝ (λ r → zeroʳ (prev (i , r))))))
            (+-identityˡ (b₂ k))
      where
      env = ('b' , b) ∷ ('h' , suc ph) ∷ ('w' , suc pw) ∷ ('c' , f) ∷ ('k' , m) ∷ []
      -- what the layer before hands on, as the composite program reads it
      prev : P Pooled → Car s₀
      prev = ⟦ lin (SL.fun₂ λ x p → Layer.fwd before x (SL.fst p)) ⟧ (⟦ lin pre ⟧ x , p , W₂ , b₂)

  witness-rows : ∀ y → UniformRows b′ ch f kh kw ph pw m′ (witness-path y)
  witness-rows y o =
    (o , zero) , ⟦⟧-π₁ {ι b} {ι m} o zero ,
    (λ t _ → <⇒≤ (<-respʳ-≈ (sym (value t o zero)) ninf<ninf+1)) , others
    where
    value : ∀ t i k → ⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (i , k) ≈ b₂ k
    value t i k =
      dense-zero before pre image (y t) (k₁ , b₁)
        (logits b′ ch f kh kw ph pw m′) (witness-path y t) refl i k
      where
      before = conv s₀ fl₀ {b} {ch} {f} {kh} {kw} {ph} {pw} {m} ⊳ relu {fl = fl₀} ⊳ pool s₀ fl₀ {b} {ch} {f} {kh} {kw} {ph} {pw} {m}
      pre = Loop.divideBy s₀ fl₀ (ι b ⊗ Img b′ ch f kh kw ph pw m′) 255

    row : Fin b → Fin m → ℝ → Car s₀
    row i k t = ⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (i , k)

    others : ∀ z → I.⟦ π₁ⁱ ⟧ z ≡ o →
             (∀ t → BD.In t → ⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) z
                              < ⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (o , zero))
             ⊎ (∀ t → BD.In t → Equal (⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) z)
                                       (⟦ logits b′ ch f kh kw ph pw m′ ⟧ (witness-path y t) (o , zero)))
    others (i , zero)  e =
      inj₂ (λ t _ → ≡.subst (λ a → Equal (row a zero t) (row o zero t))
                      (≡.sym (≡.trans (≡.sym (⟦⟧-π₁ {ι b} {ι m} i zero)) e)) (≤-refl , ≤-refl))
    others (i , suc k) _ =
      inj₁ (λ t _ → <-respˡ-≈ (sym (value t i (suc k)))
                      (<-respʳ-≈ (sym (value t o zero)) ninf<ninf+1))

  private
    constant : ∀ {Z} (a : P Z → Car s₀) → BD.DT s₀ (s₀ ≟ˢ s₀) (λ _ → a) (λ _ _ → 0#)
    constant {Z} a =
      subst (λ e → BD.DT s₀ e {Z} (λ _ → a) (λ _ _ → 0#)) (≡.sym (≡-≟-identity _≟ˢ_ refl))
            (λ p → BD.PR.d-const (a p))

  -- The last assumption: the path has a derivative.
  witness-D : ∀ y y′ → D (Batch b m s₀) y y′ →
              D (Inputs b′ ch f kh kw ph pw m′) (witness-path y)
                (λ t → ((λ _ → 0#) , y′ t) , ((λ _ → 0#) , (λ _ → 0#)) , ((λ _ → 0#) , (λ _ → 0#)))
  witness-D y y′ dy = (constant image , dy) , (constant k₁ , constant b₁) , (constant W₂ , constant b₂)

  -- The theorem applied there: it is not vacuous.
  witness-gradient : ∀ {g} → Compiles b′ ch f kh kw ph pw m′ g →
                     ∀ y y′ → D (Batch b m s₀) y y′ →
                     E2E.IsGradient (loss b′ ch f kh kw ph pw m′) g (witness-path y)
                       (λ t → ((λ _ → 0#) , y′ t) , ((λ _ → 0#) , (λ _ → 0#)) , ((λ _ → 0#) , (λ _ → 0#)))
  witness-gradient {g} eg y y′ dy =
    cnn-gradient b′ ch f kh kw ph pw m′ {g} eg (witness-path y)
      (λ t → ((λ _ → 0#) , y′ t) , ((λ _ → 0#) , (λ _ → 0#)) , ((λ _ → 0#) , (λ _ → 0#)))
      (witness-D y y′ dy) (witness-noKink y) (witness-windows y) (witness-rows y)
