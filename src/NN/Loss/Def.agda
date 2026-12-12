{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The softmax cross-entropy loss and the softmax lie in the domain of
-- the reverse-mode correctness theorem (AD.Full.Correct), everywhere.
--
--   crossEntropy-Def : Def (crossEntropy s fl (suc b′) (suc m′)) (z , y)
--   softmax-Def      : Def (softmax s fl g d) x
--
-- for every point, every float type s and every LawfulReal model at
-- the float type s₀ (the models of AD.Full.Correct).  The conditions of
-- Def are the divisors and the log arguments of the bodies, at s = s₀:
--   * a divisor of softmax, and the argument of the loss's log, is a
--     sum of exponentials over a fibre of g, and the fibre of the
--     entry's own index contains that entry (for the loss: the batch
--     row i, whose fibre contains (i , 0); m ≥ 1): a sum of
--     nonnegative terms with one positive, hence positive (exp-pos,
--     Linear.Sum.Ordered.∑-pos);
--   * the loss's `/ lit b` has the divisor fromℕ (suc b′) > 0, by
--     induction on the binary literal.
-- At s ≠ s₀ the conditions are vacuous (DefS).  Not needed: m = 0 or
-- b = 0 are outside (log of the empty sum 0), hence the suc's.
--
-- total-correctᵒ turns a domain that is everything into the
-- unconditional statement; loss-correctᵒ and softmax-correctᵒ: the
-- reverse derivative Rᵒ computes the transpose of the derivative T at
-- every point, with no hypothesis.
------------------------------------------------------------------------

module NN.Loss.Def where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Unit.Base using (tt)
open import Level using (lift; _⊔_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index using (P; ι; _⊗_; results)
open import Signature.Arith using (isFloat)
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Linalg using (Linalg; distinct)
open import Signature.Full using (Σ)
open import Semantics.Lawful using (LawfulReal)
import Syntax.Free Linalg as FL
open import Syntax.Free.Subst Linalg Σ using (rename)
open import NN.Loss using (crossEntropy)
open import NN.Softmax using (softmax)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)
open import Data.Nat.Binary.Base using (ℕᵇ; toℕ) renaming (fromℕ to toℕᵇ; zero to zeroᵇ; 2[1+_] to 2[1+_]ᵇ; 1+[2_] to 1+[2_]ᵇ)
open import Data.Nat.Binary.Properties using (toℕ-fromℕ'; fromℕ≡fromℕ')
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl)
open import Linear.Index as I using (⌜_⌝; _⇒ⁱ_; π₁ⁱ; ⟦⟧-π₁; idⁱ)
import Linear.Index.Affine as Af
open import Linear.Index.Affine using (fromⁱ; ⟦⟧-fromⁱ)
open import Signature.Linalg using (module Reference; maxᶜ)
import Linear.Einsum.Base
import Data.Maybe.Base as Mb
import Semantics.Reference
import Syntax.Free Σ as FS

module _ {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

  import AD.Full.Correct Rs ops cops s₀ law as FC
  open import AD.Body.Correct Rs ops s₀ law using (DefS)
  open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (Car; fromℕᵇ; fromℕ)
  private module O = RealOps ops
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (combine)

  lin : ∀ {A C} → A FL.⇒ C → _
  lin = rename (λ g → inj₂ (inj₁ g))

  -- DefS, from its content at s = s₀.
  defS : ∀ {s} e (P : Car s₀ → Set ℓ₂) (x : Car s) → (∀ (q : s ≡ s₀) → P (≡.subst Car q x)) → DefS s e P x
  defS (yes refl) P x h = h refl
  defS (no _)     P x h = lift tt

  module _ where
    open LawfulReal law
    open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
    open OrderedHeytingFieldWithExp withExp using (exp-pos)
    open import Algebra.Ordered.Lemmas field′
    open import Linear.Sum.Ordered field′ using (δ-view; δ-≡; ∑-pos)
    open import Linear.Sum.Base rawSemiring using (δ)

    scatter : ∀ {Z T} → Z ⇒ⁱ T → (I.P Z → Carrier) → I.P T → Carrier
    scatter = Linear.Einsum.Base.scatter rawSemiring

    -- A sum of exponentials over a nonempty fibre is positive.
    exp-fibre-pos : ∀ {Z T} (g : Z ⇒ⁱ T) (u : I.P Z → Carrier) (t : I.P T) (w : I.P Z) →
                    I.⟦ g ⟧ w ≡ t → 0# < scatter g (λ z → O.e^ s₀ (u z)) t
    exp-fibre-pos {Z} {T} g u t w e = ∑-pos ⌜ Z ⌝ _ nonneg w (pos-at w (≡.sym e))
      where
      pos-at : ∀ z → t ≡ I.⟦ g ⟧ z → 0# < δ ⌜ T ⌝ t (I.⟦ g ⟧ z) * O.e^ s₀ (u z)
      pos-at z e′ = <-respʳ-≈ (sym (trans (*-congʳ (δ-≡ ⌜ T ⌝ e′)) (*-identityˡ _))) (exp-pos (u z))

      nonneg : ∀ z → 0# ≤ δ ⌜ T ⌝ t (I.⟦ g ⟧ z) * O.e^ s₀ (u z)
      nonneg z = by (δ-view ⌜ T ⌝ t (I.⟦ g ⟧ z))
        where
        by : δ ⌜ T ⌝ t (I.⟦ g ⟧ z) ≈ 0# ⊎ t ≡ I.⟦ g ⟧ z → _
        by (inj₁ e′) = ≤-respʳ-≈ (sym (trans (*-congʳ e′) (zeroˡ _))) ≤-refl
        by (inj₂ e′) = <⇒≤ (pos-at z e′)

    -- Literals are nonnegative, and positive when nonzero.
    pos2ᵇ : ∀ x → 0# < fromℕᵇ s₀ 2[1+ x ]ᵇ
    pos1ᵇ : ∀ x → 0# < fromℕᵇ s₀ 1+[2 x ]ᵇ
    nonnegᵇ : ∀ x → 0# ≤ fromℕᵇ s₀ x

    nonnegᵇ zeroᵇ     = ≤-refl
    nonnegᵇ 2[1+ x ]ᵇ = <⇒≤ (pos2ᵇ x)
    nonnegᵇ 1+[2 x ]ᵇ = <⇒≤ (pos1ᵇ x)

    pos2ᵇ x = pos+nonneg p (<⇒≤ p)
      where p = pos+nonneg 0<1 (nonnegᵇ x)
    pos1ᵇ x = pos+nonneg 0<1 (nonneg+nonneg (nonnegᵇ x) (nonnegᵇ x))

    posᵇ : ∀ x {n} → toℕ x ≡ suc n → 0# < fromℕᵇ s₀ x
    posᵇ zeroᵇ     ()
    posᵇ 2[1+ x ]ᵇ _ = pos2ᵇ x
    posᵇ 1+[2 x ]ᵇ _ = pos1ᵇ x

    posℕ : ∀ n → 0# < fromℕ s₀ (suc n)
    posℕ n = posᵇ (toℕᵇ (suc n)) (≡.trans (≡.cong toℕ (fromℕ≡fromℕ' (suc n))) (toℕ-fromℕ' (suc n)))

  -- The two obligations of the loss, at any scalar type equal to s₀.
  logOK : ∀ {s} (q : s ≡ s₀) {Z T} (g : Z ⇒ⁱ T) (u : I.P Z → Car s) (t : I.P T) (w : I.P Z) →
          I.⟦ g ⟧ w ≡ t →
          LawfulReal._<_ law (FC.Sm.0# s₀)
            (≡.subst Car q (Linear.Einsum.Base.scatter (FC.Sm.rawSemiring s) g (λ z → O.e^ s (u z)) t))
  logOK refl = exp-fibre-pos

  divOK : ∀ {s} (q : s ≡ s₀) {Z T} (g : Z ⇒ⁱ T) (u : I.P Z → Car s) (t : I.P T) (w : I.P Z) →
          I.⟦ g ⟧ w ≡ t →
          LawfulReal._#_ law
            (≡.subst Car q (Linear.Einsum.Base.scatter (FC.Sm.rawSemiring s) g (λ z → O.e^ s (u z)) t))
            (FC.Sm.0# s₀)
  divOK refl g u t w e = pos⇒#0 (exp-fibre-pos g u t w e)
    where open LawfulReal law
          open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
          open import Algebra.Ordered.Lemmas field′

  litOK : ∀ {s} (q : s ≡ s₀) n → LawfulReal._#_ law (≡.subst Car q (fromℕ s (suc n))) (FC.Sm.0# s₀)
  litOK refl n = pos⇒#0 (posℕ n)
    where open LawfulReal law
          open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
          open import Algebra.Ordered.Lemmas field′
          open import Linear.Sum.Ordered field′ using ()

  logDef : ∀ s {Z T} (g : Z ⇒ⁱ T) (u : I.P Z → Car s) (t : I.P T) (w : I.P Z) → I.⟦ g ⟧ w ≡ t →
           DefS s (s ≟ˢ s₀) (λ x → LawfulReal._<_ law (FC.Sm.0# s₀) x)
             (Linear.Einsum.Base.scatter (FC.Sm.rawSemiring s) g (λ z → O.e^ s (u z)) t)
  logDef s g u t w e = defS (s ≟ˢ s₀) _ _ (λ q → logOK q g u t w e)

  divDef : ∀ s {Z T} (g : Z ⇒ⁱ T) (u : I.P Z → Car s) (t : I.P T) (w : I.P Z) → I.⟦ g ⟧ w ≡ t →
           DefS s (s ≟ˢ s₀) (λ y → LawfulReal._#_ law y (FC.Sm.0# s₀))
             (Linear.Einsum.Base.scatter (FC.Sm.rawSemiring s) g (λ z → O.e^ s (u z)) t)
  divDef s g u t w e = defS (s ≟ˢ s₀) _ _ (λ q → divOK q g u t w e)

  litDef : ∀ s n → DefS s (s ≟ˢ s₀) (λ y → LawfulReal._#_ law y (FC.Sm.0# s₀)) (fromℕ s (suc n))
  litDef s n = defS (s ≟ˢ s₀) _ _ (λ q → litOK q n)

  crossEntropy-Def : ∀ s .(fl : True (isFloat s)) b′ m′ (z y : P (ι (suc b′) ⊗ ι (suc m′)) → Car s) →
                     FC.Def (lin (crossEntropy s fl (suc b′) (suc m′))) (z , y)
  crossEntropy-Def s fl b′ m′ z y =
    (((lift tt , lift tt) , lift tt) , ((lift tt , ((lift tt , lift tt) , lift tt)) , ((lift tt , ((((lift tt , (lift tt , lift tt)) , (lift tt , lift tt)) , (λ i1 → ((lift tt , (lift tt , lift tt)) , (((lift tt , lift tt) , lift tt) , ((((lift tt , lift tt) , lift tt) , lift tt) , lift tt))))) , lift tt)) , ((lift tt , ((((lift tt , (lift tt , (lift tt , lift tt))) , ((lift tt , (lift tt , lift tt)) , lift tt)) , (λ i2 → ((lift tt , (lift tt , lift tt)) , (((lift tt , lift tt) , lift tt) , (((lift tt , lift tt) , lift tt) , lift tt))))) , lift tt)) , ((lift tt , (((lift tt , lift tt) , ((lift tt , (lift tt , lift tt)) , (lift tt , lift tt))) , (λ i3 → ((lift tt , ((lift tt , lift tt) , ((lift tt , lift tt) , lift tt))) , ((((lift tt , lift tt) , (lift tt , lift tt)) , (lift tt , lift tt)) , ((((((lift tt , (lift tt , lift tt)) , (logDef s (π₁ⁱ {ι (suc b′)} {ι (suc m′)}) (λ p → (O._−_ s) (z p) (combine s maxᶜ (π₁ⁱ {ι (suc b′)} {ι (suc m′)}) z (proj₁ p))) i3 (i3 , zero) (⟦⟧-π₁ {ι (suc b′)} {ι (suc m′)} i3 zero))) , (lift tt , lift tt)) , lift tt) , lift tt) , lift tt)))))) , (((lift tt , lift tt) , lift tt) , (λ i4 → (lift tt , ((lift tt , lift tt) , ((lift tt , (lift tt , lift tt)) , (litDef s b′)))))))))))

  softmax-Def : ∀ s .(fl : True (isFloat s)) {Z T} (g : Z ⇒ⁱ T) .(d : True (distinct (results g)))
                (x : P Z → Car s) → FC.Def (lin (softmax s fl g d)) x
  softmax-Def s fl {Z} {T} g d x =
    ((lift tt , lift tt) , ((lift tt , (lift tt , lift tt)) , ((lift tt , (((lift tt , lift tt) , (lift tt , lift tt)) , (λ i1 → ((lift tt , (lift tt , lift tt)) , (((lift tt , lift tt) , lift tt) , ((((lift tt , lift tt) , lift tt) , lift tt) , lift tt)))))) , ((lift tt , ((lift tt , lift tt) , lift tt)) , (λ i2 → ((lift tt , (lift tt , lift tt)) , (((lift tt , lift tt) , lift tt) , (((lift tt , lift tt) , lift tt) , (divDef s g (λ p → (O._−_ s) (x (Af.⟦ fromⁱ (idⁱ Z) ⟧ᵃ p)) (combine s maxᶜ g x (Af.⟦ fromⁱ g ⟧ᵃ p))) (Af.⟦ fromⁱ g ⟧ᵃ i2) i2 (≡.sym (⟦⟧-fromⁱ g i2)))))))))))

  ------------------------------------------------------------------
  -- Unconditional correctness of the loss's reverse derivative.

  private module Rf = Semantics.Reference (λ s → Semiring.rawSemiring (Rs s))
  open import Syntax.Free.Universal Σ Rf.RefCC Rf.⟦_⟧ᵀ using (module Interpret)
  open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)
  open import AD.Full using (Rᵒ)

  -- r computes the transpose of the derivative, as a pairing.
  Unc : ∀ {A B} → A FS.⇒ B → A × B FS.⇒ A → Set (c ⊔ ℓ)
  Unc {A} {B} f r = ∀ x b v → Semiring._≈_ (Rs s₀) (FC.dot A (⟦ r ⟧ (x , b)) v)
                                                   (FC.dot B b (FC.T f x v))

  -- Where the domain is everything, Rᵒ is correct outright.
  total-correctᵒ : ∀ {A B} (f : A FS.⇒ B) r → (∀ x → FC.Def f x) → Rᵒ f ≡ Mb.just r → Unc f r
  total-correctᵒ {A} {B} f r dom e x b v = go (Rᵒ f) e (FC.correctᵒ f)
    where go : ∀ m → m ≡ Mb.just r → FC.OK f m →
               Semiring._≈_ (Rs s₀) (FC.dot A (⟦ r ⟧ (x , b)) v) (FC.dot B b (FC.T f x v))
          go .(Mb.just r) refl ok = ok x b v (dom x)

  -- The softmax cross-entropy loss and the softmax have a reverse
  -- derivative, wherever it is defined, correct at every point.
  loss-correctᵒ : ∀ s .(fl : True (isFloat s)) b′ m′ r →
                  Rᵒ (lin (crossEntropy s fl (suc b′) (suc m′))) ≡ Mb.just r →
                  Unc (lin (crossEntropy s fl (suc b′) (suc m′))) r
  loss-correctᵒ s fl b′ m′ r =
    total-correctᵒ (lin (crossEntropy s fl (suc b′) (suc m′))) r (λ { (z , y) → crossEntropy-Def s fl b′ m′ z y })

  softmax-correctᵒ : ∀ s .(fl : True (isFloat s)) {Z T} (g : Z ⇒ⁱ T) .(d : True (distinct (results g))) r →
                     Rᵒ (lin (softmax s fl g d)) ≡ Mb.just r →
                     Unc (lin (softmax s fl g d)) r
  softmax-correctᵒ s fl g d r = total-correctᵒ (lin (softmax s fl g d)) r (softmax-Def s fl g d)
