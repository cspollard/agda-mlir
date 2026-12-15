{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode through Σ_C L agrees with the bundle functor D for the
-- Linalg generators (ADPlan.md, Stage 2).  Semantics of the linear
-- generators ΛL in any lawful model, and the theorem
--
--   ⟦ D f ⟧ (zip x v)  ≋  zip (⟦ f ⟧ x) (T f x v)        (D-correct)
--   T f x v            ∼  ⟦ tan f ⟧ˡ x u                 (T-rel)
--
-- where tan f is the linear part of D⃗ f (AD.Linalg.Lin.Forward.D⃗≡),
-- ⟦ _ ⟧ˡ evaluates a linear term at a direction u : Vec (TanO A), and
-- v ∼ u relates a tangent v of the bundle functor D to a direction u:
-- entry by entry equal at a float tensor or scalar, no condition at
-- an integer one (whose tangent is the zero object, so u carries
-- nothing).  So D is the emission of D⃗: the primal and the tangent that
-- D computes are f x and the evaluation of the linear part of D⃗ f.
--
-- Tensors are functions and --safe has no extensionality, so the
-- comparison is entry by entry (Signature.Linalg.Pointwise.Rᵗ).  The
-- evaluation of a linear generator is the semantic tangent Tᴳ of
-- AD.Forward.Linalg, which makes each generator's case a computation
-- plus the entries' equality; a tangent of an integer type is read as
-- the zero tensor and written as ().
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Linalg.Lin.Correct {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Data.Unit.Base as U
open import Level using (lift; 0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (isFloat)
open import Signature.Linalg
open import Linear.Index using (P)
import Linear.Index as I
open import Linear.Index.Affine using (⟦_⟧ᵃ)
import Linear.Einsum.Base
open import AD.Tan using (Tan; TanSig; TanO)
open import AD.Linalg.Lin
open import AD.Linalg.Lin.Tangent using (Dᴸ; tan)
open import Syntax.Free Linalg hiding (Δ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
module LR = Signature.Linalg.Reference Raw ops
module BR = Signature.Real.Reference Raw ops
import AD.Forward.Body Rs ops s₀ law as FB
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ; Rᵗ-eq; combine-resp; gen-resp)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K; zeroᵇ)
open Vec K Ty space using (Vec)
import Syntax.Lin.Model Linalg ΛLSig K space ⟦_⟧ᵀ as Mod
import AD.Forward.Linalg Rs ops s₀ law as AFL
open AFL using (Tᴳ; ⟦_⟧ᵖ; resp-ᵖ; Dᴳ; D-correct)
import AD.Forward Linalg AFL.Σ′ as Fwd
import AD.Forward.CorrectRel {Linalg} {AFL.Σ′} ⟦_⟧ᵀ Rᵗ Rᵗ-eq as FR

module Sm s = Semiring (Rs s)
module O = RealOps ops

------------------------------------------------------------------------
-- Tangent vectors of a float type are the type, of an integer type
-- nothing: read one as a value, write a value as one.

fromVec : ∀ s t → Vec (TanSig s t) → ⟦ t ⟧ᵀ
fromVec f32   t v = v
fromVec f64   t v = v
fromVec i1    t _ = zeroᵇ t
fromVec i32   t _ = zeroᵇ t
fromVec i64   t _ = zeroᵇ t
fromVec index t _ = zeroᵇ t

toVec : ∀ s t → ⟦ t ⟧ᵀ → Vec (TanSig s t)
toVec f32   t w = w
toVec f64   t w = w
toVec i1    t _ = tt
toVec i32   t _ = tt
toVec i64   t _ = tt
toVec index t _ = tt

fromVec-toVec : ∀ s t .(fl : True (isFloat s)) (w : ⟦ t ⟧ᵀ) → fromVec s t (toVec s t w) ≡ w
fromVec-toVec f32   t _ w = refl
fromVec-toVec f64   t _ w = refl
fromVec-toVec i1    t ()
fromVec-toVec i32   t ()
fromVec-toVec i64   t ()
fromVec-toVec index t ()

-- At one entry of a tensor.
fvt : ∀ s Q .(fl : True (isFloat s)) (w : ⟦ tensor Q s ⟧ᵀ) (z : P Q) →
      fromVec s (tensor Q s) (toVec s (tensor Q s) w) z ≡ w z
fvt s Q fl w z = cong (λ f → f z) (fromVec-toVec s (tensor Q s) fl w)

-- The entries of the direction's inputs at an iteration point.
gatherT : ∀ s {Z Ss} → Maps Z Ss → Vec (TanO (Ins Ss s)) → P Z → LR.⟦ Args Ss s ⟧ₒ
gatherT s []       _       z = lift U.tt
gatherT s (f ∷ fs) (v , u) z = fromVec s _ v (⟦ f ⟧ᵃ z) , gatherT s fs u z

------------------------------------------------------------------------
-- The semantics of the linear generators: Tᴳ of AD.Forward.Linalg

⟦_⟧ᴸ : ∀ {A X Y} → ΛL A X Y → LR.⟦ A ⟧ₒ → Vec X → Vec Y
⟦ lmap s {Z} fs b ⟧ᴸ xs u =
  toVec s (tensor Z s) (λ z → FB.T b (LR.gatherAll fs xs z) (gatherT s fs u z))
⟦ lreduce s {Z} {T} g ⟧ᴸ _ u =
  toVec s (tensor T s) (LR.combine s sumᶜ g (fromVec s (tensor Z s) u))
⟦ lscatter s {Z} {T} g ⟧ᴸ _ u =
  toVec s (tensor T s) (Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ (fromVec s (tensor Z s) u))
⟦ lmask s {Z} {T} g ⟧ᴸ (x , y) u =
  toVec s (tensor Z s) (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (y (I.⟦ g ⟧ z))) (fromVec s (tensor Z s) u z))

-- No generator has a domain.
Defᴸ : ∀ {A X Y} → ΛL A X Y → LR.⟦ A ⟧ₒ → Set
Defᴸ _ _ = ⊤

module Sem = Mod.Semantics LR.⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ

------------------------------------------------------------------------
-- The relation between a tangent of D and a direction

RelS : ∀ s t → ⟦ t ⟧ᵀ → Vec (TanSig s t) → Set c
RelS s t w u = .(fl : True (isFloat s)) → Rᵗ t w (fromVec s t u)

RelT : ∀ t → ⟦ t ⟧ᵀ → Vec (Tan t) → Set c
RelT (scalar s)   = RelS s (scalar s)
RelT (tensor Q s) = RelS s (tensor Q s)

Rel : ∀ A → LR.⟦ A ⟧ₒ → Vec (TanO A) → Set c
Rel 𝟙       _        _        = ⊤
Rel (‵ t)   w        u        = RelT t w u
Rel (A × B) (w₁ , w₂) (u₁ , u₂) = Rel A w₁ u₁ ∧ Rel B w₂ u₂

-- Related inputs have equal entries at every iteration point.
gather-rel : ∀ s .(fl : True (isFloat s)) {Z Ss} (fs : Maps Z Ss)
             (vs : LR.⟦ Ins Ss s ⟧ₒ) (us : Vec (TanO (Ins Ss s))) →
             Rel (Ins Ss s) vs us → ∀ z → LR.gatherAll fs vs z ≡ gatherT s fs us z
gather-rel s fl []       vs       us       r        z = refl
gather-rel s fl (f ∷ fs) (v , vs) (u , us) (r , rs) z =
  cong₂ _,_ (r fl (⟦ f ⟧ᵃ z)) (gather-rel s fl fs vs us rs z)

------------------------------------------------------------------------
-- The generators

Tᴳ-rel : ∀ {A B} (σ : Linalg A B) (x : LR.⟦ A ⟧ₒ) (v : LR.⟦ A ⟧ₒ) (u : Vec (TanO A)) →
         Rel A v u → Rel B (Tᴳ σ x v) (Sem.⟦ Dᴸ σ ⟧ˡ x u)
Tᴳ-rel (map s {Z} fs b) xs vs us r = λ fl z →
  trans (cong (FB.T b (LR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
        (sym (fvt s Z fl _ z))
Tᴳ-rel (reduce s sumᶜ {Z} {T} g) x v u r = λ fl t →
  trans (combine-resp s sumᶜ g (r fl) t) (sym (fvt s T fl _ t))
Tᴳ-rel (reduce s maxᶜ {Z} {T} g {w}) x v u r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (cong (Sm._*_ s _) (r fl z)) (sym (fvt s Z fl _ z))) t)
        (sym (fvt s T fl _ t))
Tᴳ-rel (mapReduce s sumᶜ {Z} {Ss} {T} fs g b) xs vs us r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (cong (FB.T b (LR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
                        (sym (fvt s Z fl _ z))) t)
        (sym (fvt s T fl _ t))
Tᴳ-rel (mapReduce s maxᶜ {Z} {Ss} {T} fs g b {w}) xs vs us r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (cong (Sm._*_ s _)
                           (trans (cong (FB.T b (LR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
                                  (sym (fvt s Z fl _ z))))
                        (sym (fvt s Z fl _ z))) t)
        (sym (fvt s T fl _ t))
Tᴳ-rel (scatterᵃ s {Z} {T} g) x v u r = λ fl t →
  trans (gen-resp (scatterᵃ s g) (r fl) t) (sym (fvt s T fl _ t))

------------------------------------------------------------------------
-- Every morphism

open FR.Model LR.⟦_⟧ᴳ ⟦_⟧ᵖ resp-ᵖ Tᴳ Dᴳ using (T; zip; ⟦_⟧) renaming (⟦_⟧′ to ⟦_⟧ᵈ; Eq to Eqᵈ)

T-rel : ∀ {A B} (f : A ⇒ B) (x : LR.⟦ A ⟧ₒ) (v : LR.⟦ A ⟧ₒ) (u : Vec (TanO A)) →
        Rel A v u → Rel B (T f x v) (Sem.⟦ tan f ⟧ˡ x u)
T-rel id          x v u r = r
T-rel (_∘_ {C = C} g f) x v u r =
  subst (Rel C _) (sym (Sem.reindex-sem f (tan g) x (Sem.⟦ tan f ⟧ˡ x u)))
        (T-rel g (⟦ f ⟧ x) (T f x v) (Sem.⟦ tan f ⟧ˡ x u) (T-rel f x v u r))
T-rel (gen σ)     x v u r = Tᴳ-rel σ x v u r
T-rel !           x v u r = tt
T-rel π₁          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₁
T-rel π₂          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₂
T-rel ⟨ f , g ⟩   x v u r = T-rel f x v u r , T-rel g x v u r

-- D computes the primal and a tangent related to the evaluation of the
-- linear part of D⃗.
D≡E : ∀ {A B} (f : A ⇒ B) x v u → Rel A v u →
      Eqᵈ (Fwd.Bun B) (⟦ AFL.D f ⟧ᵈ (zip A x v)) (zip B (⟦ f ⟧ x) (T f x v))
      ∧ Rel B (T f x v) (Sem.⟦ tan f ⟧ˡ x u)
D≡E f x v u r = D-correct f x v , T-rel f x v u r
