{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative T of a scalar body (the one the Linalg
-- generator `lmap` is read with, AD.Linalg.Lin.Semantics) is the
-- semantics of its linear part `tan`, at a float type (ADPlan.md,
-- Stage 3: the link between the derivative the maps use and the linear
-- term the transposes are taken of):
--
--   T f x v  ∼  ⟦ tan f ⟧ˡ x u          (T-link)
--
-- where v ∼ u relates a tangent of the bundle functor to a direction:
-- equal at a float scalar (through `fromVec`), nothing at an integer
-- one (whose tangent is the zero object), nothing at a tensor (absent
-- from bodies).  Every generator splits on its scalar type, after
-- which both sides compute to the same term, as in AD.Body.Lin.Correct.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Body.Lin.Link {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (S; add; mul; const; isFloat; isWord)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body hiding (Δ)
open import AD.Tan using (Tan; TanSig; TanO)
open import AD.Body.Lin
open import AD.Body.Lin.Tangent using (Dᴸ; tan)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ; ⟦_⟧ₒ; ⟦_⟧)
import AD.Forward.Body Rs ops s₀ law as FB
open import AD.Body.Semantics Rs ops s₀ law using (Tᴳ; mask)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K; module Sem)
open Vec K Ty space using (Vec; zeroV)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using (fromVec)

module Sm s = Semiring (Rs s)
module O = RealOps ops

------------------------------------------------------------------------
-- The relation

RelS : ∀ s → ⟦ scalar s ⟧ᵀ → Vec (TanSig s (scalar s)) → Set c
RelS s v u = .(fl : True (isFloat s)) → v ≡ fromVec s (scalar s) u

Rel : ∀ A → ⟦ A ⟧ₒ → Vec (TanO A) → Set c
Rel 𝟙                 _        _        = ⊤
Rel (‵ scalar s)      v        u        = RelS s v u
Rel (‵ tensor _ _)    _        _        = ⊤
Rel (A × B)           (v , w)  (u , u′) = Rel A v u ∧ₚ Rel B w u′

------------------------------------------------------------------------
-- Splitting on the scalar type (as in AD.Body.Lin.Correct)

byScalar : (P : Scalar → Set c) → P f32 → P f64 → P i1 → P i32 → P i64 → P index →
           ∀ s → P s
byScalar P a b c d e f f32   = a
byScalar P a b c d e f f64   = b
byScalar P a b c d e f i1    = c
byScalar P a b c d e f i32   = d
byScalar P a b c d e f i64   = e
byScalar P a b c d e f index = f

byFloat : (P : (s : Scalar) → .(True (isFloat s)) → Set c) →
          (.(fl : True (isFloat f32)) → P f32 fl) →
          (.(fl : True (isFloat f64)) → P f64 fl) →
          ∀ s .(fl : True (isFloat s)) → P s fl
byFloat P a b f32   fl = a fl
byFloat P a b f64   fl = b fl
byFloat P a b i1    ()
byFloat P a b i32   ()
byFloat P a b i64   ()
byFloat P a b index ()

byWord : (P : (s : Scalar) → .(True (isWord s)) → Set c) →
         (.(w : True (isWord i32)) → P i32 w) →
         (.(w : True (isWord i64)) → P i64 w) →
         ∀ s .(w : True (isWord s)) → P s w
byWord P a b i32   w = a w
byWord P a b i64   w = b w
byWord P a b i1    ()
byWord P a b f32   ()
byWord P a b f64   ()
byWord P a b index ()

byWF : (P : (s t : Scalar) → .(True (isWord s ∧ isFloat t)) → Set c) →
       (.(w : True (isWord i32 ∧ isFloat f32)) → P i32 f32 w) →
       (.(w : True (isWord i32 ∧ isFloat f64)) → P i32 f64 w) →
       (.(w : True (isWord i64 ∧ isFloat f32)) → P i64 f32 w) →
       (.(w : True (isWord i64 ∧ isFloat f64)) → P i64 f64 w) →
       ∀ s t .(w : True (isWord s ∧ isFloat t)) → P s t w
byWF P a b c d i32   f32   w = a w
byWF P a b c d i32   f64   w = b w
byWF P a b c d i64   f32   w = c w
byWF P a b c d i64   f64   w = d w
byWF P a b c d i32   i1    ()
byWF P a b c d i32   i32   ()
byWF P a b c d i32   i64   ()
byWF P a b c d i32   index ()
byWF P a b c d i64   i1    ()
byWF P a b c d i64   i32   ()
byWF P a b c d i64   i64   ()
byWF P a b c d i64   index ()
byWF P a b c d i1    t     ()
byWF P a b c d f32   t     ()
byWF P a b c d f64   t     ()
byWF P a b c d index t     ()

------------------------------------------------------------------------
-- The generators

Ok : ∀ {A B} → Body A B → Set c
Ok {A} {B} σ = ∀ x v u → Rel A v u → Rel B (Tᴳ σ x v) (Sem.⟦ Dᴸ σ ⟧ˡ x u)

-- The zero tangent is related to the zero of Tᴳ.
zeroR : ∀ s → RelS s (Sm.0# s) (zeroV (TanSig s (scalar s)))
zeroR f32   = λ _ → refl
zeroR f64   = λ _ → refl
zeroR i1    = λ ()
zeroR i32   = λ ()
zeroR i64   = λ ()
zeroR index = λ ()

linkΣ : ∀ {A B} (σ : Body A B) → Ok σ
linkΣ (inj₁ (add s)) = byScalar (λ s → Ok (inj₁ (add s)))
  (λ x (v , w) (u , u′) (r , r′) fl → cong₂ (Sm._+_ f32) (r fl) (r′ fl))
  (λ x (v , w) (u , u′) (r , r′) fl → cong₂ (Sm._+_ f64) (r fl) (r′ fl))
  (λ x v u r ()) (λ x v u r ()) (λ x v u r ()) (λ x v u r ()) s
linkΣ (inj₁ (mul s)) = byScalar (λ s → Ok (inj₁ (mul s)))
  (λ { (x , y) (v , w) (u , u′) (r , r′) fl →
       cong₂ (Sm._+_ f32) (cong (λ a → Sm._*_ f32 a y) (r fl)) (cong (Sm._*_ f32 x) (r′ fl)) })
  (λ { (x , y) (v , w) (u , u′) (r , r′) fl →
       cong₂ (Sm._+_ f64) (cong (λ a → Sm._*_ f64 a y) (r fl)) (cong (Sm._*_ f64 x) (r′ fl)) })
  (λ x v u r ()) (λ x v u r ()) (λ x v u r ()) (λ x v u r ()) s
linkΣ (inj₁ (const s n)) = λ x v u r → zeroR s
linkΣ (inj₂ (sub s {fl})) = byFloat (λ s .fl → Ok (inj₂ (sub s {fl})))
  (λ _ x (v , w) (u , u′) (r , r′) fl′ → cong₂ (O._−_ f32) (r fl′) (r′ fl′))
  (λ _ x (v , w) (u , u′) (r , r′) fl′ → cong₂ (O._−_ f64) (r fl′) (r′ fl′)) s fl
linkΣ (inj₂ (div s {fl})) = byFloat (λ s .fl → Ok (inj₂ (div s {fl})))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (O._−_ f32) (cong (λ a → O._÷_ f32 a y) (r fl′))
       (cong (λ a → Sm._*_ f32 (O._÷_ f32 x y) (O._÷_ f32 a y)) (r′ fl′)))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (O._−_ f64) (cong (λ a → O._÷_ f64 a y) (r fl′))
       (cong (λ a → Sm._*_ f64 (O._÷_ f64 x y) (O._÷_ f64 a y)) (r′ fl′))) s fl
linkΣ (inj₂ (max s {fl})) = byFloat (λ s .fl → Ok (inj₂ (max s {fl})))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (Sm._+_ f32) (cong (Sm._*_ f32 (O._≥ᶜ_ f32 x y)) (r fl′))
       (cong₂ (O._−_ f32) (r′ fl′) (cong (Sm._*_ f32 (O._≥ᶜ_ f32 x y)) (r′ fl′))))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (Sm._+_ f64) (cong (Sm._*_ f64 (O._≥ᶜ_ f64 x y)) (r fl′))
       (cong₂ (O._−_ f64) (r′ fl′) (cong (Sm._*_ f64 (O._≥ᶜ_ f64 x y)) (r′ fl′)))) s fl
linkΣ (inj₂ (ge s)) = λ x v u r → zeroR s
linkΣ (inj₂ (exp s {fl})) = byFloat (λ s .fl → Ok (inj₂ (exp s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 (O.e^ f32 x)) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 (O.e^ f64 x)) (r fl′)) s fl
linkΣ (inj₂ (log s {fl})) = byFloat (λ s .fl → Ok (inj₂ (log s {fl})))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f32 a x) (r fl′))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f64 a x) (r fl′)) s fl
linkΣ (inj₂ (sqrt s {fl})) = byFloat (λ s .fl → Ok (inj₂ (sqrt s {fl})))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f32 a (Sm._+_ f32 (O.√ f32 x) (O.√ f32 x))) (r fl′))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f64 a (Sm._+_ f64 (O.√ f64 x) (O.√ f64 x))) (r fl′)) s fl
linkΣ (inj₂ (sin s {fl})) = byFloat (λ s .fl → Ok (inj₂ (sin s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 (O.cosine f32 x)) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 (O.cosine f64 x)) (r fl′)) s fl
linkΣ (inj₂ (cos s {fl})) = byFloat (λ s .fl → Ok (inj₂ (cos s {fl})))
  (λ _ x v u r fl′ → cong (λ a → O._−_ f32 (Sm.0# f32) (Sm._*_ f32 (O.sine f32 x) a)) (r fl′))
  (λ _ x v u r fl′ → cong (λ a → O._−_ f64 (Sm.0# f64) (Sm._*_ f64 (O.sine f64 x) a)) (r fl′)) s fl
linkΣ (inj₂ (tanh s {fl})) = byFloat (λ s .fl → Ok (inj₂ (tanh s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 _) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 _) (r fl′)) s fl
linkΣ (inj₂ (log1p s {fl})) = byFloat (λ s .fl → Ok (inj₂ (log1p s {fl})))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f32 a _) (r fl′))
  (λ _ x v u r fl′ → cong (λ a → O._÷_ f64 a _) (r fl′)) s fl
linkΣ (inj₂ (expm1 s {fl})) = byFloat (λ s .fl → Ok (inj₂ (expm1 s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 (O.e^ f32 x)) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 (O.e^ f64 x)) (r fl′)) s fl
linkΣ (inj₂ (absf s {fl})) = byFloat (λ s .fl → Ok (inj₂ (absf s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 _) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 _) (r fl′)) s fl
linkΣ (inj₂ (erf s {fl})) = byFloat (λ s .fl → Ok (inj₂ (erf s {fl})))
  (λ _ x v u r fl′ → cong (Sm._*_ f32 _) (r fl′))
  (λ _ x v u r fl′ → cong (Sm._*_ f64 _) (r fl′)) s fl
linkΣ (inj₂ (floor s)) = λ x v u r → zeroR s
linkΣ (inj₂ (ceil s))  = λ x v u r → zeroR s
linkΣ (inj₂ (powf s {fl})) = byFloat (λ s .fl → Ok (inj₂ (powf s {fl})))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (Sm._+_ f32)
       (cong (λ a → O._÷_ f32 (Sm._*_ f32 (Sm._*_ f32 (O.powᶜ f32 x y) y) a) x) (r fl′))
       (cong (Sm._*_ f32 (Sm._*_ f32 (O.powᶜ f32 x y) (O.ln f32 x))) (r′ fl′)))
  (λ _ (x , y) (v , w) (u , u′) (r , r′) fl′ →
     cong₂ (Sm._+_ f64)
       (cong (λ a → O._÷_ f64 (Sm._*_ f64 (Sm._*_ f64 (O.powᶜ f64 x y) y) a) x) (r fl′))
       (cong (Sm._*_ f64 (Sm._*_ f64 (O.powᶜ f64 x y) (O.ln f64 x))) (r′ fl′))) s fl
linkΣ (inj₂ (atan2 s {fl})) = byFloat (λ s .fl → Ok (inj₂ (atan2 s {fl})))
  (λ _ (y , x) (dy , dx) (u , u′) (r , r′) fl′ →
     cong (λ a → O._÷_ f32 a (Sm._+_ f32 (Sm._*_ f32 x x) (Sm._*_ f32 y y)))
       (cong₂ (O._−_ f32) (cong (Sm._*_ f32 x) (r fl′)) (cong (Sm._*_ f32 y) (r′ fl′))))
  (λ _ (y , x) (dy , dx) (u , u′) (r , r′) fl′ →
     cong (λ a → O._÷_ f64 a (Sm._+_ f64 (Sm._*_ f64 x x) (Sm._*_ f64 y y)))
       (cong₂ (O._−_ f64) (cong (Sm._*_ f64 x) (r fl′)) (cong (Sm._*_ f64 y) (r′ fl′)))) s fl
linkΣ (inj₂ (xori s))  = λ x v u r → zeroR s
linkΣ (inj₂ (shrui s)) = λ x v u r → zeroR s
linkΣ (inj₂ (shli s))  = λ x v u r → zeroR s
linkΣ (inj₂ (remui s)) = λ x v u r → zeroR s
linkΣ (inj₂ (uitofp s t)) = λ x v u r → zeroR t
linkΣ (inj₂ (select s {fl})) = byFloat (λ s .fl → Ok (inj₂ (select s {fl})))
  (λ _ (c , _) (_ , (v , w)) (_ , (u , u′)) (_ , (r , r′)) fl′ →
     cong₂ (Sm._+_ f32) (cong (Sm._*_ f32 (mask f32 c)) (r fl′))
       (cong₂ (O._−_ f32) (r′ fl′) (cong (Sm._*_ f32 (mask f32 c)) (r′ fl′))))
  (λ _ (c , _) (_ , (v , w)) (_ , (u , u′)) (_ , (r , r′)) fl′ →
     cong₂ (Sm._+_ f64) (cong (Sm._*_ f64 (mask f64 c)) (r fl′))
       (cong₂ (O._−_ f64) (r′ fl′) (cong (Sm._*_ f64 (mask f64 c)) (r′ fl′)))) s fl

------------------------------------------------------------------------
-- Every body

T-link : ∀ {A B} (f : A ⇒ B) x v u → Rel A v u → Rel B (FB.T f x v) (Sem.⟦ tan f ⟧ˡ x u)
T-link id          x v u r = r
T-link (_∘_ {C = C} g f) x v u r =
  subst (Rel C _) (sym (Sem.reindex-sem f (tan g) x (Sem.⟦ tan f ⟧ˡ x u)))
        (T-link g (⟦ f ⟧ x) (FB.T f x v) (Sem.⟦ tan f ⟧ˡ x u) (T-link f x v u r))
T-link (gen σ)     x v u r = linkΣ σ x v u r
T-link !           x v u r = tt
T-link π₁          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₁
T-link π₂          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₂
T-link ⟨ f , g ⟩   x v u r = T-link f x v u r , T-link g x v u r
