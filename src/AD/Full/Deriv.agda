{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative T of tensor programs (AD.Full.Semantics) is the
-- true derivative, and so the reverse derivative (Rᵉ, as grad computes
-- it) computes the true gradient, in every lawful model (LawfulReal,
-- LawfulDeriv and LawfulTies at the float type s₀).
--
-- Fix [l, u] with l < u.  A path through the inputs is q : s₀ → ⟦ A ⟧ₒ;
-- its derivative q′ (D A q q′, AD.Body.Deriv) is agda-reals' uniform
-- derivative on [l, u] in every s₀ scalar and every entry of every s₀
-- tensor (componentwise, DT); scalars and tensors of other types are
-- constant on [l, u] (entry by entry).  The domain along a path,
-- DI f q, asks of every generator met, uniformly on [l, u]:
--
--   body generators    AD.Body.Deriv's conditions (div: Apart, log and
--                      sqrt: Pos, max and ge: NoTie)
--   map, mapReduce     the body's condition at every iteration point
--   max reductions     (reduce or mapReduce with maxᶜ, at s₀) every
--                      fibre has an entry, at or above the model's −∞,
--                      that each entry is below throughout [l, u] or
--                      equal to throughout (UniformMax,
--                      AD.Full.Deriv.Max)
--   lt, cast out of s₀ the result (a comparison bit, an integer) is
--                      constant on [l, u]; a cast between floats needs
--                      neither to be s₀ (as for Def, AD.Full.Semantics)
--   others             nothing
--
-- Theorems (A, B objects, f : A ⇒ B of Signature.Full):
--
--   deriv    : D A q q′ → DI f q →
--              D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
--   domain   : DI f q → t ∈ [l, u] → Def f (q t)
--   reverse-deriv : Rᵉ f ≡ just r → deriv, and on [l, u]
--              ⟨ r (q t , b) , q′ t ⟩ ≈ ⟨ b , T f (q t) (q′ t) ⟩
--   gradient¹ : for f : A ⇒ tensor 𝟏 s₀ (a loss) with Rᵉ f ≡ just r,
--              t ↦ ⟦ f ⟧ (q t) has derivative t ↦ ⟨ r (q t , 1) , q′ t ⟩
--   gradient¹-line : the same along x + t·v (every s₀ scalar and
--              tensor entry of x moves; the rest is fixed)
--   (and gradient, gradient-line, for f : A ⇒ scalar s₀)
--
-- Proof.  AD.Model.Deriv reduces deriv to one obligation per
-- generator (composition, pairs and projections are free), and every
-- tensor obligation is one of three lemmas or a composite of them:
--
--   components   D on tensors is componentwise, so reading an input
--                through any map of positions (index map, window,
--                broadcast: gatherAll) is free (Linear.Deriv.der-pull);
--   linear maps  sums over fibres (reduce by sum, mapReduce by sum,
--                scatterᵃ) are linear: Linear.Deriv.der-scatter (the
--                sum rule by induction on the shape);
--   pointwise    map b is AD.Body.Deriv's theorem for b at each
--                iteration point (products, as in contractions, are in
--                the body: the product rule).
--
-- So map = pointwise ∘ components, mapReduce by sum = linear ∘ map, and
-- contractions, convolutions and pooling by sum need nothing more.  The
-- exceptions: max reductions (AD.Full.Deriv.Max: away from ties,
-- the reduction is its maximiser, or shares it with the entries equal to
-- it throughout); constant generators (iota, uitofpᵀ,
-- scalarᵀ, comparisons, casts to integers: derivative 0 of a constant
-- path, constOut); the data-dependent gather, whose index input is
-- integer, hence constant on the path, so that it is a pullback through
-- a fixed map of positions.  Lawless integer operations only meet
-- constant paths (s₀ is a float type, fl₀).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module AD.Full.Deriv {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Level using (_⊔_; lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; i1)
open import Syntax.DecEq using (_≟ˢ_)
import Linear.Prod as LP
import Linear.Index as I
open import Linear.Index using (_⇒ⁱ_; ι; _⊗_)
open import Linear.Index.Affine using (⟦_⟧ᵃ)
open import Signature.Arith using (S; isWord)
open import Signature.Cmp using (lt; cast)
open import Signature.Linalg using (map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ; Maps; []; _∷_; Ins; Args)
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Signature.Iota using (iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape; sliceIx; reshapeIx; concatPick)
open import Signature.Full using (Σ)
import Signature.Real
import Signature.Linalg.Pointwise
import Linear.Deriv
import Linear.Einsum.Base
import Syntax.Free.Universal
import Syntax.Free Signature.Real.Body as B

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import AD.Full.Semantics Rs ops cops s₀ law as FC
open import AD.Share (λ s → Semiring.rawSemiring (Rs s)) ops using (share)
open FC using (Tcast; DefCast)
module Sm = FC.Sm
module BodyR = FC.BodyR
module CmpR = FC.CmpR
module LinR = FC.LinR
import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
open BD using (Const; DS; DT; In; const₁; word≢; wordˡ)
open BD.PR using (Der; derivative-resp-f; derivative-resp-f′)
import AD.Full.Deriv.Max law dlaw ties l u l<u as MX
open MX public using (UniformMax; Equal)
open import AD.Full.Lin.Emit using (Rᵉ)
open import AD.Full.Lin.Domain Rs ops cops s₀ law using (rev-adjoint-Def)
import AD.Model.Deriv {Σ} (Rs s₀) ⟦_⟧ᵀ as RD
open import Syntax.Free Σ using (_⇒_)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)
module PW = Signature.Linalg.Pointwise Raw ops
module LD = Linear.Deriv (Rs s₀) (LawfulReal.isOrderedHeytingField law)
              (LawfulDeriv.isLattice dlaw) (LawfulDeriv.isArchimedean dlaw) l u l<u

private
  module O = RealOps ops
  module C = CmpOps cops
  module Bt = Signature.Real.BitOps (RealOps.bits ops)
  open Semiring (Rs s₀) using (_≈_; 0#; 1#; sym; trans; reflexive; *-identityˡ)

-- The path parameter: the scalars of s₀.
ℝ : Set c
ℝ = Car s₀

------------------------------------------------------------------------
-- Uniform domain conditions

-- A condition that applies at s₀ only.
When : ∀ s → Dec (s ≡ s₀) → Set (c ⊔ ℓ₂) → Set (c ⊔ ℓ₂)
When s (yes _) X = X
When s (no _)  X = ⊤

At : ∀ (F : Scalar → Set c) s → Dec (s ≡ s₀) → ((ℝ → F s₀) → Set (c ⊔ ℓ₂)) → (ℝ → F s) → Set (c ⊔ ℓ₂)
At F s (yes refl) Q x = Q x
At F s (no _)     Q x = ⊤

-- The body's condition at every iteration point.
DIb : ∀ {s Z Ss} → Maps Z Ss → Args Ss s B.⇒ S s → (ℝ → ⟦ Ins Ss s ⟧ₒ) → Set (c ⊔ ℓ₂)
DIb fs b q = ∀ z → BD.DI b (λ τ → LinR.gatherAll fs (q τ) z)

DIᴳ : ∀ {A B} → Σ A B → (ℝ → ⟦ A ⟧ₒ) → Set (c ⊔ ℓ₂)
DIᴳ (inj₁ (inj₁ σ))                      q = BD.DIᴳ σ q
DIᴳ (inj₁ (inj₂ (lt s)))                 q = When s (s ≟ˢ s₀) (Const (λ τ → CmpR.⟦ lt s ⟧ᴳ (q τ)))
DIᴳ (inj₁ (inj₂ (cast s t {p})))         q =
  DefCast (isFloat s ∧ isFloat t) s t ∧ₚ When s (s ≟ˢ s₀) (Const (λ τ → CmpR.⟦ cast s t {p} ⟧ᴳ (q τ)))
DIᴳ (inj₂ (inj₁ (map s fs b)))           q = DIb fs b q
DIᴳ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b))) q = DIb fs b q
DIᴳ (inj₂ (inj₁ (reduce s maxᶜ {Z} g)))  q = At (λ s → LP.P Z → Car s) s (s ≟ˢ s₀) (UniformMax g) q
DIᴳ (inj₂ (inj₁ (mapReduce s maxᶜ {Z} fs g b))) q =
  DIb fs b q ∧ₚ At (λ s → LP.P Z → Car s) s (s ≟ˢ s₀) (UniformMax g)
                   (λ τ z → BodyR.⟦ b ⟧ (LinR.gatherAll fs (q τ) z))
DIᴳ _                                    q = ⊤

module MD = RD.Model FC.⟦_⟧ᴳ FC.dotᵗ FC.Tᴳ FC.Defᴳ
module PD = MD.Paths ℝ In BD.Dᵗ DIᴳ
open PD public using (D; DI)

-- Full's and the body's D agree (the same Dᵗ).
toB : ∀ A {q q′} → D A q q′ → BD.D A q q′
toB 𝟙       _       = tt
toB (‵ t)   d       = d
toB (A × B) (a , b) = toB A a , toB B b

fromB : ∀ A {q q′} → BD.D A q q′ → D A q q′
fromB 𝟙       _       = tt
fromB (‵ t)   d       = d
fromB (A × B) (a , b) = fromB A a , fromB B b

------------------------------------------------------------------------
-- Constant paths

-- A constant path has derivative 0, at any scalar type.
constOut : ∀ s e {f : ℝ → Car s} → Const f → DS s e f (λ _ → Sm.0# s)
constOut s (yes refl) (k , e) = BD.PR.d-constᵉ k e
constOut s (no _)     cf      = cf

-- Away from s₀ a path is constant.
constIn : ∀ s e {q q′ : ℝ → Car s} → ¬ (s ≡ s₀) → DS s e q q′ → Const q
constIn s (yes p) ne _  = ⊥-elim (ne p)
constIn s (no _)  ne cq = cq

notS₀ : ∀ s e {f g : ℝ → Car s} → ¬ (s ≡ s₀) → Const f → DS s e f g
notS₀ s (yes p) ne _  = ⊥-elim (ne p)
notS₀ s (no _)  ne cf = cf

------------------------------------------------------------------------
-- The three lemmas, at every scalar type

-- Components: reading the inputs of a body at an iteration point.
gD : ∀ {s Z Ss} (fs : Maps Z Ss) {q q′ : ℝ → ⟦ Ins Ss s ⟧ₒ} → D (Ins Ss s) q q′ → ∀ z →
     BD.D (Args Ss s) (λ τ → LinR.gatherAll fs (q τ) z) (λ τ → LinR.gatherAll fs (q′ τ) z)
gD []       _          z = tt
gD (f ∷ fs) (dx , dxs) z = dx (⟦ f ⟧ᵃ z) , gD fs dxs z

-- Pointwise: map b is the body's theorem at each iteration point.
mapD : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) q q′ → D (Ins Ss s) q q′ → DIb fs b q →
       DT s (s ≟ˢ s₀) (λ τ z → BodyR.⟦ b ⟧ (LinR.gatherAll fs (q τ) z))
                      (λ τ z → BD.T b (LinR.gatherAll fs (q τ) z) (LinR.gatherAll fs (q′ τ) z))
mapD s fs b q q′ dq di z = BD.deriv b _ _ (gD fs dq z) (di z)

-- Linear: the sum over the fibres of any map of positions.
pushD : ∀ s e {Z T : LP.Prod} (φ : LP.P Z → LP.P T) {q q′ : ℝ → LP.P Z → Car s} → DT s e q q′ →
        DT s e (λ τ → Linear.Einsum.Base.scatterᶠ (Raw s) φ (q τ))
               (λ τ → Linear.Einsum.Base.scatterᶠ (Raw s) φ (q′ τ))
pushD s (yes refl) φ dq = LD.der-scatter φ dq
pushD s (no _) {Z} φ dq o =
  Linear.Einsum.Base.scatterᶠ (Raw s) φ (λ z → proj₁ (dq z)) o ,
  λ τ τ∈ → Linear.Sum.Base.∑-cong≡ (Raw s) LP.⌜ Z ⌝
             (λ z → cong (Semiring._*_ (Rs s) _) (proj₂ (dq z) τ τ∈))
  where import Linear.Sum.Base

-- Max reductions (the exception): away from ties.
maxD : ∀ s e {Z T} (g : Z ⇒ⁱ T) {w w′ : ℝ → LP.P Z → Car s} → DT s e w w′ →
       At (λ s → LP.P Z → Car s) s e (UniformMax g) w →
       DT s e (λ τ → LinR.combine s maxᶜ g (w τ))
              (λ τ → Linear.Einsum.Base.scatter (Raw s) g
                       (λ z → Sm._*_ s (share s g (w τ) (LinR.combine s maxᶜ g (w τ)) z) (w′ τ z)))
maxD s (yes refl) g dw sm = MX.d-maxred g dw sm
maxD s (no _)     g dw _  o =
  LinR.combine s maxᶜ g (λ z → proj₁ (dw z)) o ,
  λ τ τ∈ → PW.combine-resp s maxᶜ g (λ z → proj₂ (dw z) τ τ∈) o

------------------------------------------------------------------------
-- Generators

private
  ltC : ∀ s e (x y : ℝ → Car s) {v w : ℝ → Car s} → DS s e x v → DS s e y w →
        When s e (Const (λ τ → C._<ᶜ_ s (x τ) (y τ))) → Const (λ τ → C._<ᶜ_ s (x τ) (y τ))
  ltC s (yes refl) x y _  _  c = c
  ltC s (no _)     x y dx dy _ = BD.const₂ (C._<ᶜ_ s) dx dy

  castD : ∀ b s t es et (x v : ℝ → Car s) → DS s es x v → DefCast b s t →
          When s es (Const (λ τ → C.castᶜ s t (x τ))) →
          DS t et (λ τ → C.castᶜ s t (x τ)) (λ τ → Tcast b s t (v τ))
  castD true  s t es et x v dx (lift (ns , nt)) _ =
    notS₀ t et nt (const₁ (C.castᶜ s t) (constIn s es ns dx))
  castD false s t es et x v dx _ w = constOut t et (go es dx w)
    where go : ∀ es → DS s es x v → When s es (Const (λ τ → C.castᶜ s t (x τ))) →
               Const (λ τ → C.castᶜ s t (x τ))
          go (yes refl) _  c = c
          go (no _)     dx _ = const₁ (C.castᶜ s t) dx

  gatherD : ∀ s e t et .(w : True (isWord t)) n {Y Z : LP.Prod}
            (x vx : ℝ → LP.P (ι (suc n) ⊗ Z) → Car s) (i vi : ℝ → LP.P Y → Car t) →
            DT s e x vx → DT t et i vi →
            DT s e (λ τ yz → x τ (Bt.clampᵇ t n (i τ (proj₁ yz)) , proj₂ yz))
                   (λ τ yz → vx τ (Bt.clampᵇ t n (i τ (proj₁ yz)) , proj₂ yz))
  gatherD s (yes refl) t et w n x vx i vi dx di (y , z) =
    derivative-resp-f (λ τ τ∈ → reflexive (cong (λ j → x τ (Bt.clampᵇ t n j , z)) (≡.sym (proj₂ k τ τ∈))))
      (derivative-resp-f′ (λ τ τ∈ → reflexive (cong (λ j → vx τ (Bt.clampᵇ t n j , z)) (≡.sym (proj₂ k τ τ∈))))
        (dx (Bt.clampᵇ t n (proj₁ k) , z)))
    where k = constIn t et (word≢ w) (di y)
  gatherD s (no _) t et w n x vx i vi dx di (y , z) =
    proj₁ (dx p) , λ τ τ∈ → ≡.trans (cong (λ j → x τ (Bt.clampᵇ t n j , z)) (proj₂ k τ τ∈)) (proj₂ (dx p) τ τ∈)
    where k = constIn t et (word≢ w) (di y)
          p = (Bt.clampᵇ t n (proj₁ k) , z)

  scatterAddD : ∀ s e t et .(w : True (isWord t)) n {Y Z : LP.Prod}
                (v vv : ℝ → LP.P (Y ⊗ Z) → Car s) (i vi : ℝ → LP.P Y → Car t) →
                DT s e v vv → DT t et i vi →
                DT s e (λ τ → Linear.Einsum.Base.scatterᶠ (Raw s) (λ { (y , z) → Bt.clampᵇ t n (i τ y) , z }) (v τ))
                       (λ τ → Linear.Einsum.Base.scatterᶠ (Raw s) (λ { (y , z) → Bt.clampᵇ t n (i τ y) , z }) (vv τ))
  scatterAddD s (yes refl) t et w n {Y} {Z} v vv i vi dv di k =
    derivative-resp-f (λ τ τ∈ → reflexive (Linear.Sum.Base.∑-cong≡ (Raw s₀) (LP.⌜ Y ⊗ Z ⌝) (λ { (y , z) →
      cong (λ a → Sm._*_ s₀ (Linear.Sum.Base.δ (Raw s₀) (LP.⌜ ι (suc n) ⊗ Z ⌝) k (Bt.clampᵇ t n a , z)) (v τ (y , z)))
           (≡.sym (proj₂ (kᵢ y) τ τ∈)) })))
      (derivative-resp-f′ (λ τ τ∈ → reflexive (Linear.Sum.Base.∑-cong≡ (Raw s₀) (LP.⌜ Y ⊗ Z ⌝) (λ { (y , z) →
        cong (λ a → Sm._*_ s₀ (Linear.Sum.Base.δ (Raw s₀) (LP.⌜ ι (suc n) ⊗ Z ⌝) k (Bt.clampᵇ t n a , z)) (vv τ (y , z)))
             (≡.sym (proj₂ (kᵢ y) τ τ∈)) })))
        (pushD s₀ (yes refl) (λ { (y , z) → Bt.clampᵇ t n (proj₁ (kᵢ y)) , z }) dv k))
    where import Linear.Sum.Base
          kᵢ = λ y → constIn t et (word≢ w) (di y)
  scatterAddD s (no _) t et w n {Y} {Z} v vv i vi dv di k =
    Linear.Einsum.Base.scatterᶠ (Raw s) φ₀ (λ yz → proj₁ (dv yz)) k
    , λ τ τ∈ → Linear.Sum.Base.∑-cong≡ (Raw s) (LP.⌜ Y ⊗ Z ⌝) (λ { (y , z) →
        ≡.cong₂ (λ a b → Sm._*_ s (Linear.Sum.Base.δ (Raw s) (LP.⌜ ι (suc n) ⊗ Z ⌝) k (Bt.clampᵇ t n a , z)) b)
              (proj₂ (kᵢ y) τ τ∈) (proj₂ (dv (y , z)) τ τ∈) })
    where import Linear.Sum.Base
          kᵢ = λ y → constIn t et (word≢ w) (di y)
          φ₀ = λ { (y , z) → Bt.clampᵇ t n (proj₁ (kᵢ y)) , z }

genD : ∀ {A B} (σ : Σ A B) → PD.GD σ
genD {A} {B} (inj₁ (inj₁ σ)) q q′ dq d = fromB B (BD.genD σ q q′ (toB A dq) d)
genD (inj₁ (inj₂ (lt s))) q q′ (dx , dy) d =
  constOut i1 (i1 ≟ˢ s₀) (ltC s (s ≟ˢ s₀) (λ τ → proj₁ (q τ)) (λ τ → proj₂ (q τ)) dx dy d)
genD (inj₁ (inj₂ (cast s t))) q q′ dx (dc , w) =
  castD (isFloat s ∧ isFloat t) s t (s ≟ˢ s₀) (t ≟ˢ s₀) q q′ dx dc w
genD (inj₂ (inj₁ (map s fs b))) q q′ dq di = mapD s fs b q q′ dq di
genD (inj₂ (inj₁ (reduce s sumᶜ g))) q q′ dq _ = pushD s (s ≟ˢ s₀) I.⟦ g ⟧ dq
genD (inj₂ (inj₁ (reduce s maxᶜ g))) q q′ dq sm = maxD s (s ≟ˢ s₀) g dq sm
genD (inj₂ (inj₁ (mapReduce s sumᶜ fs g b))) q q′ dq di =
  pushD s (s ≟ˢ s₀) I.⟦ g ⟧ (mapD s fs b q q′ dq di)
genD (inj₂ (inj₁ (mapReduce s maxᶜ fs g b))) q q′ dq (di , sm) =
  maxD s (s ≟ˢ s₀) g (mapD s fs b q q′ dq di) sm
genD (inj₂ (inj₁ (scatterᵃ s g))) q q′ dq _ = pushD s (s ≟ˢ s₀) ⟦ g ⟧ᵃ dq
genD (inj₂ (inj₂ (iota s n))) q q′ _ _ = λ k → constOut s (s ≟ˢ s₀) (_ , λ τ τ∈ → refl)
genD (inj₂ (inj₂ (uitofpᵀ s t Z {w}))) q q′ dq _ = λ p →
  constOut t (t ≟ˢ s₀) (const₁ (Bt.uitofpᵇ s t) (constIn s (s ≟ˢ s₀) (word≢ (wordˡ s w)) (dq p)))
genD (inj₂ (inj₂ (scalarᵀ s {w}))) q q′ dq _ = λ _ →
  constOut s (s ≟ˢ s₀) (constIn s (s ≟ˢ s₀) (word≢ w) dq)
genD (inj₂ (inj₂ (gather s t n Y Z {w}))) q q′ (dx , di) _ =
  gatherD s (s ≟ˢ s₀) t (t ≟ˢ s₀) w n (λ τ → proj₁ (q τ)) (λ τ → proj₁ (q′ τ))
          (λ τ → proj₂ (q τ)) (λ τ → proj₂ (q′ τ)) dx di
genD (inj₂ (inj₂ (scatterAdd s t n Y Z {w}))) q q′ (dv , di) _ =
  scatterAddD s (s ≟ˢ s₀) t (t ≟ˢ s₀) w n (λ τ → proj₁ (q τ)) (λ τ → proj₁ (q′ τ))
              (λ τ → proj₂ (q τ)) (λ τ → proj₂ (q′ τ)) dv di
genD (inj₂ (inj₂ (slice s lo m hi Z))) q q′ dq _ = λ { (i , z) → dq (sliceIx lo m hi i , z) }
genD (inj₂ (inj₂ (pad s lo m hi Z))) q q′ dq _ = pushD s (s ≟ˢ s₀) (λ { (i , z) → sliceIx lo m hi i , z }) dq
genD (inj₂ (inj₂ (concat s m n Z))) q q′ (dx , dy) _ = λ { (i , z) → pick (splitAt m i) z }
  where
    pick : (s′ : Fin m ⊎ Fin n) (z : LP.P Z) →
           DS s (s ≟ˢ s₀) (λ τ → concatPick (proj₁ (q τ)) (proj₂ (q τ)) s′ z)
                          (λ τ → concatPick (proj₁ (q′ τ)) (proj₂ (q′ τ)) s′ z)
    pick (inj₁ a) z = dx (a , z)
    pick (inj₂ b) z = dy (b , z)
genD (inj₂ (inj₂ (reshape s S T {eq}))) q q′ dq _ = λ t → dq (reshapeIx S T eq t)

open PD.Proof genD public using (deriv)

------------------------------------------------------------------------
-- Domains: the uniform conditions give Def at every point of [l, u].

defᴳ : ∀ {A B} (σ : Σ A B) q → DIᴳ σ q → ∀ t → In t → FC.Defᴳ σ (q t)
defᴳ (inj₁ (inj₁ σ))                          q d         t t∈ = BD.defᴳ σ q d t t∈
defᴳ (inj₁ (inj₂ (lt s)))                     q d         t t∈ = tt
defᴳ (inj₁ (inj₂ (cast s t′)))                q (dc , _)  t t∈ = dc
defᴳ (inj₂ (inj₁ (map s fs b)))               q di        t t∈ = λ z → BD.domain b _ (di z) t t∈
defᴳ (inj₂ (inj₁ (reduce s c g)))             q d         t t∈ = tt
defᴳ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b)))  q di        t t∈ = λ z → BD.domain b _ (di z) t t∈
defᴳ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b)))  q (di , _)  t t∈ = λ z → BD.domain b _ (di z) t t∈
defᴳ (inj₂ (inj₁ (scatterᵃ s g)))             q d         t t∈ = tt
defᴳ (inj₂ (inj₂ σ))                          q d         t t∈ = tt

open PD.Domain defᴳ public using (domain)

------------------------------------------------------------------------
-- Corollaries: the reverse derivative against the true derivative

open FC.M public using (T; Def; dot)

-- Along a path in the domain, T f is the derivative of f, and Rᵉ f (as
-- grad computes it) is its transpose.
reverse-deriv : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
                D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
                ∧ₚ (∀ t → In t → ∀ b → dot A (⟦ r ⟧ (q t , b)) (q′ t) ≈ dot B b (T f (q t) (q′ t)))
reverse-deriv f e q q′ dq di =
  deriv f q q′ dq di , λ t t∈ b → rev-adjoint-Def f e (q t) b (q′ t) (domain f q di t t∈)

private
  -- at s₀ the decision is yes refl
  fin : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → ∀ {g G G′ : ℝ → ℝ} →
        DS s₀ e g G → (∀ t → In t → G′ t ≈ BD.dotS s₀ e 1# (G t)) → Der g G′
  fin .(yes refl) refl dg eq = derivative-resp-f′ (λ t t∈ → sym (trans (eq t t∈) (*-identityˡ _))) dg

  fin¹ : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → ∀ {g G′ : ℝ → ℝ} {H : ℝ → LP.P I.𝟏 → ℝ} →
         DS s₀ e g (λ t → H t ⋆) → (∀ t → In t → G′ t ≈ FC.dotTE s₀ I.𝟏 e (λ _ → 1#) (H t)) → Der g G′
  fin¹ .(yes refl) refl dg eq = derivative-resp-f′ (λ t t∈ → sym (trans (eq t t∈) (*-identityˡ _))) dg

-- The gradient of a scalar-valued program.
gradient : ∀ {A} (f : A ⇒ ‵ scalar s₀) {r} → Rᵉ f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
           Der (λ t → ⟦ f ⟧ (q t)) (λ t → dot A (⟦ r ⟧ (q t , 1#)) (q′ t))
gradient f e q q′ dq di =
  fin (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (proj₁ rd) (λ t t∈ → proj₂ rd t t∈ 1#)
  where rd = reverse-deriv f e q q′ dq di

-- The gradient of a loss (a program into tensor 𝟏 s₀, as NN.Loss):
-- the derivative of t ↦ f (q t) is ⟨ ∇f (q t) , q′ t ⟩, ∇f = r (_ , 1).
gradient¹ : ∀ {A} (f : A ⇒ ‵ tensor I.𝟏 s₀) {r} → Rᵉ f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
            Der (λ t → ⟦ f ⟧ (q t) ⋆) (λ t → dot A (⟦ r ⟧ (q t , λ _ → 1#)) (q′ t))
gradient¹ f e q q′ dq di =
  fin¹ (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (proj₁ rd ⋆) (λ t t∈ → proj₂ rd t t∈ (λ _ → 1#))
  where rd = reverse-deriv f e q q′ dq di

------------------------------------------------------------------------
-- Lines x + t·v (every s₀ scalar and tensor entry; AD.Body.Deriv.line)

open BD public using (line)

line-D : ∀ A x v → D A (line A x v) (λ _ → v)
line-D A x v = fromB A (BD.line-D A x v)

gradient-line : ∀ {A} (f : A ⇒ ‵ scalar s₀) {r} → Rᵉ f ≡ just r → ∀ x v → DI f (line A x v) →
                Der (λ t → ⟦ f ⟧ (line A x v t)) (λ t → dot A (⟦ r ⟧ (line A x v t , 1#)) v)
gradient-line {A} f e x v di = gradient f e (line A x v) (λ _ → v) (line-D A x v) di

-- The directional derivative of a loss along v at x: the derivative of
-- t ↦ f (x + t·v) is ⟨ ∇f (x + t·v) , v ⟩.
gradient¹-line : ∀ {A} (f : A ⇒ ‵ tensor I.𝟏 s₀) {r} → Rᵉ f ≡ just r → ∀ x v → DI f (line A x v) →
                 Der (λ t → ⟦ f ⟧ (line A x v t) ⋆) (λ t → dot A (⟦ r ⟧ (line A x v t , λ _ → 1#)) v)
gradient¹-line {A} f e x v di = gradient¹ f e (line A x v) (λ _ → v) (line-D A x v) di
