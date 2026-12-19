{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The emitted reverse derivative Rᵉ is the transpose of T
-- (ADPlan.md, Stage 3b.6): the wrapper theorem.
--
-- AD.Full.Lin.Cotangent proves `ev (cot f)` against `T f`, on tangent
-- *objects* (`lobj (TanO A)`: an integer type has the terminal object,
-- values are related to vectors by `Eq` and `Rel`).  `Rᵉ` (AD.Full.Lin.Emit)
-- wraps it,
--
--   Rᵉ f = fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩,        e = ev (cot f),
--
-- to speak of the types themselves.  This module shows the wrappers
-- preserve the pairing: whenever `ev (cot f) = just e` and the
-- generators of `tan f` are at points of their domains,
--
--   rev-adjoint:  ⟨ ⟦ Rᵉ f ⟧ (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩
--
-- where ⟨ , ⟩ is `M.dot` of AD.Full.Semantics: the product at s₀ (summed
-- over a tensor's positions), 0 at every other scalar type.  This is the
-- statement `AD.Reverse.Correct` proved for `Rᵒ` (its `OK`), so the
-- derivative theorems of AD.Full.Deriv can be restated for `Rᵉ` from it.
-- When `ev (cot f) = nothing`, `Rᵉ f = nothing` and there is nothing to
-- prove.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.EmitCorrect {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (_,_; Σ-syntax) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst)
  renaming (sym to ≡sym)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Unit.Base using () renaming (tt to tt₀)

open import Syntax.Ty
open import Signature.Arith using (isFloat)
open import Signature.Full using (Σ)
open import AD.Tan using (Tan; TanO; TanSig)
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉)
open import AD.Full.Lin
open import AD.Full.Lin.Eval using (ev; lobj)
open import AD.Full.Lin.Emit using (cot; toCot; fromCot; Rᵉ)
open import Syntax.Free Σ using (_⇒_; _∘_; ⟨_,_⟩; π₁; π₂)

open import AD.Full.Lin.Adjoint Rs ops cops s₀ law using (module Sem)
open import AD.Full.Lin.EvalSem Rs ops cops s₀ law using (Eq)
open import AD.Full.Lin.Cotangent Rs ops cops s₀ law using (ev-adjointˢ)
open import AD.Full.Semantics Rs ops cops s₀ law using (module M; dotTE; dotᵗ)
open import AD.Linalg.Lin.Correct Rs ops s₀ law using (Rel; RelS; RelT)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using (fromVec; toVec)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
import AD.Body.Lin.Adjoint Rs ops s₀ law as BA
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; dot)
open CommutativeMonoid K using (_≈_)
open M using (T)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC; Car)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open import AD.Full.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴹ)

open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ)
open import AD.Full.Lin.Emit using (fromCotT; toCotT)
open import AD.Linalg.Lin.Adjoint Rs ops s₀ law using (dotTE-cong)
import AD.Linalg.Lin.Semantics Rs ops s₀ law as LS
open import Linear.Index using (P)
open CommutativeMonoid K using () renaming (refl to ≈refl)

------------------------------------------------------------------------
-- The pairing at the types themselves and at their tangent objects

-- Values as vectors of the tangent object (zero information at an
-- integer type).
toVecT : ∀ t → ⟦ t ⟧ᵀ → Vec (Tan t)
toVecT (scalar s)   = toVec s (scalar s)
toVecT (tensor Z s) = toVec s (tensor Z s)

toVecO : ∀ A → ⟦ A ⟧ₒ → Vec (TanO A)
toVecO 𝟙       _        = tt
toVecO (‵ t)   x        = toVecT t x
toVecO (A × B) (x , y)  = toVecO A x , toVecO B y

-- The pairing of two values related as equal is that of the tangent
-- space (the two are the same function; only the argument differs).
-- The two definitions of the tensor pairing (AD.Full.Semantics and
-- AD.Body.Lin.Adjoint, the latter that of the tangent space) agree.
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
dotTE≡ : ∀ s Z e (a b : P Z → Car s) →
         dotTE s Z e a b ≡ BA.dotTE s Z e a b
dotTE≡ s Z (yes refl) a b = refl
dotTE≡ s Z (no _)     a b = refl

dotF : ∀ t y a (v : ⟦ t ⟧ᵀ) → Rᵗ t y a → M.dot (‵ t) y v ≈ dot ⌈ t ⌉ a v
dotF (scalar s)   y a v e = subst (λ z → M.dot (‵ scalar s) y v ≈ M.dot (‵ scalar s) z v) e ≈refl
dotF (tensor Z s) y a v e =
  subst (λ z → z ≈ _) (≡sym (dotTE≡ s Z (s ≟ˢ s₀) y v)) (dotTE-cong s Z (s ≟ˢ s₀) e (λ _ → refl))

-- Same, in the second argument.
dotF′ : ∀ t b y (u : ⟦ t ⟧ᵀ) → Rᵗ t y u → M.dot (‵ t) b y ≈ dot ⌈ t ⌉ b u
dotF′ (scalar s)   b y u e = subst (λ z → M.dot (‵ scalar s) b y ≈ M.dot (‵ scalar s) b z) e ≈refl
dotF′ (tensor Z s) b y u e =
  subst (λ z → z ≈ _) (≡sym (dotTE≡ s Z (s ≟ˢ s₀) b y)) (dotTE-cong s Z (s ≟ˢ s₀) (λ _ → refl) e)

-- No pairing at a scalar type other than s₀.
fl₀ : True (isFloat s₀)
fl₀ = LawfulReal.isFloatˢ law

notS₀ : ∀ s → ¬ True (isFloat s) → ¬ (s ≡ s₀)
notS₀ s ni p = ni (subst (λ q → True (isFloat q)) (≡sym p) fl₀)

import AD.Body.Semantics Rs ops s₀ law as BS
open Semiring (Rs s₀) using (0#)

dotS-no : ∀ s e → ¬ (s ≡ s₀) → ∀ x y → BS.dotS s e x y ≈ 0#
dotS-no s (yes p) n x y = ⊥-elim (n p)
dotS-no s (no _)  n x y = ≈refl

dotTE-no : ∀ s Z e → ¬ (s ≡ s₀) → ∀ (a b : P Z → Car s) → dotTE s Z e a b ≈ 0#
dotTE-no s Z (yes p) n a b = ⊥-elim (n p)
dotTE-no s Z (no _)  n a b = ≈refl

-- At an integer type the pairing is 0.
dotIˢ : ∀ s → ¬ True (isFloat s) → ∀ x y → M.dot (‵ scalar s) x y ≈ 0#
dotIˢ s ni = dotS-no s (s ≟ˢ s₀) (notS₀ s ni)

dotIᵀ : ∀ s Z → ¬ True (isFloat s) → ∀ a b → M.dot (‵ tensor Z s) a b ≈ 0#
dotIᵀ s Z ni = dotTE-no s Z (s ≟ˢ s₀) (notS₀ s ni)

------------------------------------------------------------------------
-- The wrappers, one base type at a time

open CommutativeMonoid K using (∙-cong; trans; sym) renaming (refl to ≈refl′)

-- The result of `fromCot`: pairs like the vector it stands for.
L1T : ∀ t (y : ⟦ lobj (Tan t) ⟧ₒ) (a : Vec (Tan t)) (v : ⟦ t ⟧ᵀ) → Eq (Tan t) y a →
      M.dot (‵ t) (⟦ fromCotT t ⟧ᴹ y) v ≈ dot (Tan t) a (toVecT t v)
L1T (scalar f32)    y a v e = dotF (scalar f32) y a v e
L1T (scalar f64)    y a v e = dotF (scalar f64) y a v e
L1T (tensor Z f32)  y a v e = dotF (tensor Z f32) y a v e
L1T (tensor Z f64)  y a v e = dotF (tensor Z f64) y a v e
L1T (scalar i1)     y a v e = dotIˢ i1 (λ ()) _ v
L1T (scalar i32)    y a v e = dotIˢ i32 (λ ()) _ v
L1T (scalar i64)    y a v e = dotIˢ i64 (λ ()) _ v
L1T (scalar index)  y a v e = dotIˢ index (λ ()) _ v
L1T (tensor Z i1)   y a v e = dotIᵀ i1 Z (λ ()) _ v
L1T (tensor Z i32)  y a v e = dotIᵀ i32 Z (λ ()) _ v
L1T (tensor Z i64)  y a v e = dotIᵀ i64 Z (λ ()) _ v
L1T (tensor Z index) y a v e = dotIᵀ index Z (λ ()) _ v

-- A value paired with a related tangent.
L2T : ∀ t (b y : ⟦ t ⟧ᵀ) (u : Vec (Tan t)) → RelT t y u →
      M.dot (‵ t) b y ≈ dot (Tan t) (toVecT t b) u
L2T (scalar f32)    b y u r = dotF′ (scalar f32) b y u (r tt₀)
L2T (scalar f64)    b y u r = dotF′ (scalar f64) b y u (r tt₀)
L2T (tensor Z f32)  b y u r = dotF′ (tensor Z f32) b y u (r tt₀)
L2T (tensor Z f64)  b y u r = dotF′ (tensor Z f64) b y u (r tt₀)
L2T (scalar i1)     b y u r = dotIˢ i1 (λ ()) b y
L2T (scalar i32)    b y u r = dotIˢ i32 (λ ()) b y
L2T (scalar i64)    b y u r = dotIˢ i64 (λ ()) b y
L2T (scalar index)  b y u r = dotIˢ index (λ ()) b y
L2T (tensor Z i1)   b y u r = dotIᵀ i1 Z (λ ()) b y
L2T (tensor Z i32)  b y u r = dotIᵀ i32 Z (λ ()) b y
L2T (tensor Z i64)  b y u r = dotIᵀ i64 Z (λ ()) b y
L2T (tensor Z index) b y u r = dotIᵀ index Z (λ ()) b y

relT-self : ∀ t (v : ⟦ t ⟧ᵀ) → RelT t v (toVecT t v)
relT-self (scalar f32)    v = λ _ → refl
relT-self (scalar f64)    v = λ _ → refl
relT-self (tensor Z f32)  v = λ _ _ → refl
relT-self (tensor Z f64)  v = λ _ _ → refl
relT-self (scalar i1)     v = λ ()
relT-self (scalar i32)    v = λ ()
relT-self (scalar i64)    v = λ ()
relT-self (scalar index)  v = λ ()
relT-self (tensor Z i1)   v = λ ()
relT-self (tensor Z i32)  v = λ ()
relT-self (tensor Z i64)  v = λ ()
relT-self (tensor Z index) v = λ ()

toCotT-eq : ∀ t (b : ⟦ t ⟧ᵀ) → Eq (Tan t) (⟦ toCotT t ⟧ᴹ b) (toVecT t b)
toCotT-eq (scalar f32)    b = refl
toCotT-eq (scalar f64)    b = refl
toCotT-eq (tensor Z f32)  b = λ _ → refl
toCotT-eq (tensor Z f64)  b = λ _ → refl
toCotT-eq (scalar i1)     b = tt
toCotT-eq (scalar i32)    b = tt
toCotT-eq (scalar i64)    b = tt
toCotT-eq (scalar index)  b = tt
toCotT-eq (tensor Z i1)   b = tt
toCotT-eq (tensor Z i32)  b = tt
toCotT-eq (tensor Z i64)  b = tt
toCotT-eq (tensor Z index) b = tt

------------------------------------------------------------------------
-- Objects

L1 : ∀ A (y : ⟦ lobj (TanO A) ⟧ₒ) (a : Vec (TanO A)) (v : ⟦ A ⟧ₒ) → Eq (TanO A) y a →
     M.dot A (⟦ fromCot A ⟧ᴹ y) v ≈ dot (TanO A) a (toVecO A v)
L1 𝟙       y a v e = ≈refl
L1 (‵ t)   y a v e = L1T t y a v e
L1 (A × B) (y₁ , y₂) (a₁ , a₂) (v₁ , v₂) (e₁ , e₂) =
  ∙-cong (L1 A y₁ a₁ v₁ e₁) (L1 B y₂ a₂ v₂ e₂)

L2 : ∀ A (b y : ⟦ A ⟧ₒ) (u : Vec (TanO A)) → Rel A y u →
     M.dot A b y ≈ dot (TanO A) (toVecO A b) u
L2 𝟙       b y u r = ≈refl
L2 (‵ t)   b y u r = L2T t b y u r
L2 (A × B) (b₁ , b₂) (y₁ , y₂) (u₁ , u₂) (r₁ , r₂) =
  ∙-cong (L2 A b₁ y₁ u₁ r₁) (L2 B b₂ y₂ u₂ r₂)

rel-self : ∀ A (v : ⟦ A ⟧ₒ) → Rel A v (toVecO A v)
rel-self 𝟙       v        = tt
rel-self (‵ t)   v        = relT-self t v
rel-self (A × B) (v , w)  = rel-self A v , rel-self B w

toCot-eq : ∀ A (b : ⟦ A ⟧ₒ) → Eq (TanO A) (⟦ toCot A ⟧ᴹ b) (toVecO A b)
toCot-eq 𝟙       b        = tt
toCot-eq (‵ t)   b        = toCotT-eq t b
toCot-eq (A × B) (b , c)  = toCot-eq A b , toCot-eq B c

------------------------------------------------------------------------
-- The theorem

-- `Rᵉ f` is the transpose of T f, wherever the linear part of the
-- derivative is defined (the domain condition of AD.Full.Lin.Adjoint):
--   ⟨ r (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩.
rev-adjoint : ∀ {A B} (f : A ⇒ B) {e} → ev (cot f) ≡ just e →
  ∀ x b v → Sem.DefL (tan f) x →
  M.dot A (⟦ fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩ ⟧ᴹ (x , b)) v ≈ M.dot B b (T f x v)
rev-adjoint {A} {B} f {e} eq x b v d =
  go (ev-adjointˢ f eq x (⟦ toCot B ⟧ᴹ b) (toVecO B b) v (toVecO A v) d (toCot-eq B b) (rel-self A v))
  where
    go : (Σ[ a ∈ Vec (TanO A) ] Σ[ u ∈ Vec (TanO B) ]
           (Eq (TanO A) (⟦ e ⟧ᴹ (x , ⟦ toCot B ⟧ᴹ b)) a ∧
            (Rel B (T f x v) u ∧ (dot (TanO A) a (toVecO A v) ≈ dot (TanO B) (toVecO B b) u)))) →
         M.dot A (⟦ fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩ ⟧ᴹ (x , b)) v ≈ M.dot B b (T f x v)
    go (a , u , ea , rb , adj) =
      trans (L1 A (⟦ e ⟧ᴹ (x , ⟦ toCot B ⟧ᴹ b)) a v ea)
            (trans adj (sym (L2 B b (T f x v) u rb)))

-- The same, for `Rᵉ f` itself.
bindInv : ∀ {X Y : Set} (m : Maybe X) (g : X → Y) {r} →
          (m >>= λ e → just (g e)) ≡ just r → Σ[ e ∈ X ] (m ≡ just e ∧ g e ≡ r)
bindInv (just e) g refl = e , refl , refl
bindInv nothing  g ()

rev-adjointᵉ : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r →
  ∀ x b v → Sem.DefL (tan f) x → M.dot A (⟦ r ⟧ᴹ (x , b)) v ≈ M.dot B b (T f x v)
rev-adjointᵉ {A} {B} f {r} eq x b v d = go (bindInv (ev (cot f)) (λ e → fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩) eq)
  where
    go : (Σ[ e ∈ _ ] (ev (cot f) ≡ just e ∧ (fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩) ≡ r)) →
         M.dot A (⟦ r ⟧ᴹ (x , b)) v ≈ M.dot B b (T f x v)
    go (e , ee , refl) = rev-adjoint f ee x b v d
