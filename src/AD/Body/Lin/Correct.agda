{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode through Σ_C L agrees with the bundle functor D
-- (ADPlan.md, Stage 2, scalar Body): for every f : A ⇒ B,
--
--   ⟦ D f ⟧ (zip x v)  ≡  zip (⟦ f ⟧ x) (⟦ ev (tan f) ⟧ (x , v))
--
-- where tan f is the linear part of D⃗ f (AD.Body.Lin.Forward.D⃗≡), `ev`
-- evaluates a linear term at a direction as a morphism of Body, and
-- `zip` pairs a value with its tangent into a bundle (the literal 0 at
-- an integer type, whose tangent is the zero object).  So `D` is the
-- emission of `D⃗`: E ∘ D⃗ = D up to zip.  No law of the scalars is used:
-- every case is by computation, after splitting on the scalar type.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty
open import Signature.Real using (Body; RealOps)
import Syntax.Free Body as FB

module AD.Body.Lin.Correct {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R)
  -- Tensors do not occur in Body: their zero is the tensor signature's
  -- (Stage 4); here a parameter, only ever evaluated at integer tensor
  -- types, which no body has.
  (zeroTen : ∀ P s → 𝟙 FB.⇒ ‵ tensor P s) where

open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)

open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Signature.Arith using (S; add; mul; const; isFloat; isWord)
open import Signature.Real using (module Reference; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body as F hiding (Δ)
import AD.Forward Body Body as Fwd
open import AD.Forward.Body.Syntax using (Dᴳ; bodyD)
open import AD.Tan using (Tan; TanO)
open import AD.Body.Lin
open import AD.Body.Lin.Tangent using (Dᴸ; tan)
open import Syntax.Lin.Core Body ΛBSig
open Reference R ops using (⟦_⟧; ⟦_⟧ᴳ; ⟦_⟧ₒ)
open import Semantics.Reference R using (⟦_⟧ᵀ)

private
  variable
    Γ Θ A B : Obj
    X Y : LObj Ty

------------------------------------------------------------------------
-- Evaluating a linear term at a direction

lobj : LObj Ty → Obj
lobj 𝟘         = 𝟙
lobj ⌈ t ⌉     = ‵ t
lobj (X ⊕ˡ Y)  = lobj X × lobj Y

private
  b₀ : ∀ s {A} → A ⇒ S s
  b₀ s = gen (inj₁ (const s 0)) ∘ !

  addB : ∀ s → S s × S s ⇒ S s
  addB s = gen (inj₁ (add s))

zeroO : ∀ Y {A} → A ⇒ lobj Y
zeroO 𝟘                 = !
zeroO ⌈ scalar s ⌉      = b₀ s
zeroO ⌈ tensor P s ⌉    = zeroTen P s ∘ !
zeroO (X ⊕ˡ Y)          = ⟨ zeroO X , zeroO Y ⟩

-- The sum on lobj Y (tensors do not occur: the left argument stands in).
plusO : ∀ Y → lobj Y × lobj Y ⇒ lobj Y
plusO 𝟘                 = !
plusO ⌈ scalar s ⌉      = addB s
plusO ⌈ tensor P s ⌉    = π₁
plusO (X ⊕ˡ Y)          = ⟨ plusO X ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , plusO Y ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

evΛ : ∀ {P X Y Γ} → ΛB P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛ (mulL s)      p = gen (inj₁ (mul s)) ∘ ⟨ p ∘ π₁ , π₂ ⟩
evΛ (mulR s)      p = gen (inj₁ (mul s)) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (divR s {fl}) p = gen (inj₂ (div s {fl})) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (negl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ b₀ s , π₂ ⟩
evΛ (subl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩

ev : Lin Γ X Y → Γ × lobj X ⇒ lobj Y
ev idˡ           = π₂
ev (g ∘ˡ f)      = ev g ∘ ⟨ π₁ , ev f ⟩
ev 0ˡ            = zeroO _ ∘ !
ev (f +ˡ g)      = plusO _ ∘ ⟨ ev f , ev g ⟩
ev π₁ˡ           = π₁ ∘ π₂
ev π₂ˡ           = π₂ ∘ π₂
ev ⟨ f , g ⟩ˡ    = ⟨ ev f , ev g ⟩
ev [ f , g ]ˡ    = plusO _ ∘ ⟨ ev f ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , ev g ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩
ev (lgen l p)    = evΛ l p

-- Evaluation at a direction commutes with reindexing.
ev-reindex : ∀ {Γ Θ X Y} (h : Γ ⇒ Θ) (t : Lin Θ X Y) (x : ⟦ Γ ⟧ₒ) (v : ⟦ lobj X ⟧ₒ) →
             ⟦ ev (reindex h t) ⟧ (x , v) ≡ ⟦ ev t ⟧ (⟦ h ⟧ x , v)
ev-reindex h idˡ         x v = refl
ev-reindex h (g ∘ˡ f)    x v =
  trans (ev-reindex h g x _) (cong (λ w → ⟦ ev g ⟧ (⟦ h ⟧ x , w)) (ev-reindex h f x v))
ev-reindex h 0ˡ          x v = refl
ev-reindex {Y = Y} h (f +ˡ g) x v =
  cong₂ (λ a b → ⟦ plusO Y ⟧ (a , b)) (ev-reindex h f x v) (ev-reindex h g x v)
ev-reindex h π₁ˡ         x v = refl
ev-reindex h π₂ˡ         x v = refl
ev-reindex h ⟨ f , g ⟩ˡ  x v = cong₂ _,_ (ev-reindex h f x v) (ev-reindex h g x v)
ev-reindex {Y = Y} h [ f , g ]ˡ x v =
  cong₂ (λ a b → ⟦ plusO Y ⟧ (a , b)) (ev-reindex h f x (proj₁ v)) (ev-reindex h g x (proj₂ v))
ev-reindex h (lgen l p)  x v = ev-lgen l
  where
    ev-lgen : ∀ {P X Y} (l : ΛB P X Y) {p : _ ⇒ P} {v} →
              ⟦ evΛ l (p ∘ h) ⟧ (x , v) ≡ ⟦ evΛ l p ⟧ (⟦ h ⟧ x , v)
    ev-lgen (mulL s)   = refl
    ev-lgen (mulR s)   = refl
    ev-lgen (divR s)   = refl
    ev-lgen (negl s)   = refl
    ev-lgen (subl s)   = refl

------------------------------------------------------------------------
-- Bundles: zip

-- A value and its tangent as a bundle; at an integer type the tangent
-- is the literal 0.
zipT : ∀ t → ⟦ t ⟧ᵀ → ⟦ lobj (Tan t) ⟧ₒ → ⟦ Fwd.V t ⟧ₒ
zipT (scalar f32)    x v = x , v
zipT (scalar f64)    x v = x , v
zipT (scalar i1)     x _ = x , ⟦ inj₁ (const i1 0) ⟧ᴳ tt
zipT (scalar i32)    x _ = x , ⟦ inj₁ (const i32 0) ⟧ᴳ tt
zipT (scalar i64)    x _ = x , ⟦ inj₁ (const i64 0) ⟧ᴳ tt
zipT (scalar index)  x _ = x , ⟦ inj₁ (const index 0) ⟧ᴳ tt
zipT (tensor P f32)  x v = x , v
zipT (tensor P f64)  x v = x , v
zipT (tensor P i1)   x _ = x , ⟦ zeroTen P i1 ⟧ tt
zipT (tensor P i32)  x _ = x , ⟦ zeroTen P i32 ⟧ tt
zipT (tensor P i64)  x _ = x , ⟦ zeroTen P i64 ⟧ tt
zipT (tensor P index) x _ = x , ⟦ zeroTen P index ⟧ tt

zip : ∀ A → ⟦ A ⟧ₒ → ⟦ lobj (TanO A) ⟧ₒ → ⟦ Fwd.Bun A ⟧ₒ
zip 𝟙       x v = tt
zip (‵ t)   x v = zipT t x v
zip (A × B) x v = zip A (proj₁ x) (proj₁ v) , zip B (proj₂ x) (proj₂ v)

------------------------------------------------------------------------
-- The generators: the bundle rule agrees with the linear rule.  Each
-- case splits on the scalar type (the tangent is stuck at a variable
-- one), after which both sides compute to the same term.

Ok : ∀ {A B} → Body A B → Set c
Ok {A} {B} σ = ∀ x v → ⟦ Dᴳ σ ⟧ (zip A x v) ≡ zip B (⟦ σ ⟧ᴳ x) (⟦ ev (Dᴸ σ) ⟧ (x , v))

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

Dᴳ-ok : ∀ {A B} (σ : Body A B) → Ok σ
Dᴳ-ok (inj₁ (add s)) =
  byScalar (λ s → Ok (inj₁ (add s))) (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl)
           (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) s
Dᴳ-ok (inj₁ (mul s)) =
  byScalar (λ s → Ok (inj₁ (mul s))) (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl)
           (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) s
Dᴳ-ok (inj₁ (const s n)) =
  byScalar (λ s → Ok (inj₁ (const s n))) (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl)
           (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) s
Dᴳ-ok (inj₂ (sub s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (sub s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (div s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (div s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (max s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (max s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (ge s {fl}))   = byFloat (λ s .fl → Ok (inj₂ (ge s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (exp s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (exp s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (log s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (log s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (sqrt s {fl})) = byFloat (λ s .fl → Ok (inj₂ (sqrt s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (sin s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (sin s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (cos s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (cos s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (tanh s {fl})) = byFloat (λ s .fl → Ok (inj₂ (tanh s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (log1p s {fl})) = byFloat (λ s .fl → Ok (inj₂ (log1p s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (expm1 s {fl})) = byFloat (λ s .fl → Ok (inj₂ (expm1 s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (absf s {fl})) = byFloat (λ s .fl → Ok (inj₂ (absf s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (erf s {fl}))  = byFloat (λ s .fl → Ok (inj₂ (erf s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (floor s {fl})) = byFloat (λ s .fl → Ok (inj₂ (floor s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (ceil s {fl})) = byFloat (λ s .fl → Ok (inj₂ (ceil s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (powf s {fl})) = byFloat (λ s .fl → Ok (inj₂ (powf s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (atan2 s {fl})) = byFloat (λ s .fl → Ok (inj₂ (atan2 s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl
Dᴳ-ok (inj₂ (xori s {w}))  = byWord (λ s .w → Ok (inj₂ (xori s {w}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s w
Dᴳ-ok (inj₂ (shrui s {w})) = byWord (λ s .w → Ok (inj₂ (shrui s {w}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s w
Dᴳ-ok (inj₂ (shli s {w}))  = byWord (λ s .w → Ok (inj₂ (shli s {w}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s w
Dᴳ-ok (inj₂ (remui s {w})) = byWord (λ s .w → Ok (inj₂ (remui s {w}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s w
Dᴳ-ok (inj₂ (uitofp s t {w})) =
  byWF (λ s t .w → Ok (inj₂ (uitofp s t {w})))
       (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ → refl) s t w
Dᴳ-ok (inj₂ (select s {fl})) =
  byFloat (λ s .fl → Ok (inj₂ (select s {fl}))) (λ _ _ _ → refl) (λ _ _ _ → refl) s fl

------------------------------------------------------------------------
-- The theorem: E ∘ D⃗ agrees with D up to zip.

D≡E : ∀ {A B} (f : A ⇒ B) (x : ⟦ A ⟧ₒ) (v : ⟦ lobj (TanO A) ⟧ₒ) →
      ⟦ bodyD f ⟧ (zip A x v) ≡ zip B (⟦ f ⟧ x) (⟦ ev (tan f) ⟧ (x , v))
D≡E id          x v = refl
D≡E (_∘_ {B = M} {C = C′} g f) x v =
  trans (cong ⟦ bodyD g ⟧ (D≡E f x v))
  (trans (D≡E g (⟦ f ⟧ x) _)
         (cong (λ w → zip C′ (⟦ g ⟧ (⟦ f ⟧ x)) w)
               (sym (ev-reindex f (tan g) x (⟦ ev (tan f) ⟧ (x , v))))))
D≡E (gen σ)     x v = Dᴳ-ok σ x v
D≡E !           x v = refl
D≡E π₁          x v = refl
D≡E π₂          x v = refl
D≡E ⟨ f , g ⟩   x v = cong₂ _,_ (D≡E f x v) (D≡E g x v)
