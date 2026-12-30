{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Terms of the Body linear language whose objects are all scalar
-- (ADPlan.md, Stage 3b.2).  `AD.Body.Lin.Eval.ev` reads a direction at
-- a tensor object as the terminal object, so it is only right on terms
-- that never use one at a zero, a sum or a copairing.  `okT t` says so
-- for a term (a Bool, so that the case for each generator, at a
-- concrete scalar type, is `tt`); it is preserved by `reindex`, by the
-- transpose, and holds for `tan f` and `(tan f)ᵀ` of every Body
-- morphism `f` whose source is scalar (every object of such an `f` is).
------------------------------------------------------------------------

module AD.Body.Lin.Scalar where

open import Data.Bool.Base using (Bool; true; false; _∧_) renaming (T to True)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Signature.Arith using (isFloat; isWord)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body as F hiding (Δ)
open import AD.Tan
open import AD.Body.Lin
open import AD.Body.Lin.Tangent using (Dᴸ; tan)
open import Syntax.Lin.Core Body ΛBSig
import Syntax.Lin.Dagger Body ΛBSig as D
open D.Transpose Λᵀ using (_ᵀ)

private
  variable
    Γ Θ : Obj
    X Y : LObj Ty

------------------------------------------------------------------------
-- Booleans

infixr 6 _&_
_&_ : Bool → Bool → Bool
_&_ = _∧_

&-intro : ∀ {a b} → True a → True b → True (a & b)
&-intro {true} {true} _ _ = tt

&-fst : ∀ {a b} → True (a & b) → True a
&-fst {true} _ = tt

&-snd : ∀ {a b} → True (a & b) → True b
&-snd {true} t = t

------------------------------------------------------------------------
-- Scalar objects

sc : LObj Ty → Bool
sc 𝟘                 = true
sc ⌈ scalar s ⌉      = true
sc ⌈ tensor P s ⌉    = false
sc (X ⊕ˡ Y)          = sc X & sc Y

scO : Obj → Bool
scO 𝟙                = true
scO (‵ scalar s)     = true
scO (‵ tensor P s)   = false
scO (A × B)          = scO A & scO B

-- The tangent of a scalar object is scalar (at a variable scalar type
-- the tangent is stuck: split).
sc-tan : ∀ A → True (scO A) → True (sc (TanO A))
sc-tan 𝟙 _ = tt
sc-tan (‵ scalar f32)   _ = tt
sc-tan (‵ scalar f64)   _ = tt
sc-tan (‵ scalar i1)    _ = tt
sc-tan (‵ scalar i32)   _ = tt
sc-tan (‵ scalar i64)   _ = tt
sc-tan (‵ scalar index) _ = tt
sc-tan (‵ tensor P s) ()
sc-tan (A × B) t = &-intro (sc-tan A (&-fst {scO A} t)) (sc-tan B (&-snd {scO A} t))

-- Every Body generator reads and writes scalars.
scGen : ∀ {A B} → Body A B → True (scO A) → True (scO B)
scGen (inj₁ (add s))     _ = tt
scGen (inj₁ (mul s))     _ = tt
scGen (inj₁ (const s n)) _ = tt
scGen (inj₂ (sub s))     _ = tt
scGen (inj₂ (div s))     _ = tt
scGen (inj₂ (max s))     _ = tt
scGen (inj₂ (ge s))      _ = tt
scGen (inj₂ (exp s))     _ = tt
scGen (inj₂ (log s))     _ = tt
scGen (inj₂ (sqrt s))    _ = tt
scGen (inj₂ (sin s))     _ = tt
scGen (inj₂ (cos s))     _ = tt
scGen (inj₂ (tanh s))    _ = tt
scGen (inj₂ (log1p s))   _ = tt
scGen (inj₂ (expm1 s))   _ = tt
scGen (inj₂ (absf s))    _ = tt
scGen (inj₂ (erf s))     _ = tt
scGen (inj₂ (floor s))   _ = tt
scGen (inj₂ (ceil s))    _ = tt
scGen (inj₂ (powf s))    _ = tt
scGen (inj₂ (atan2 s))   _ = tt
scGen (inj₂ (xori s))    _ = tt
scGen (inj₂ (shrui s))   _ = tt
scGen (inj₂ (shli s))    _ = tt
scGen (inj₂ (remui s))   _ = tt
scGen (inj₂ (uitofp s t)) _ = tt
scGen (inj₂ (select s))  _ = tt

-- So do all the objects of a morphism with a scalar source.
scTgt : ∀ {A B} → A ⇒ B → True (scO A) → True (scO B)
scTgt id          a = a
scTgt (g ∘ f)     a = scTgt g (scTgt f a)
scTgt (gen σ)     a = scGen σ a
scTgt !           a = tt
scTgt (π₁ {A} {B}) a = &-fst {scO A} a
scTgt (π₂ {A} {B}) a = &-snd {scO A} a
scTgt ⟨ f , g ⟩   a = &-intro (scTgt f a) (scTgt g a)

------------------------------------------------------------------------
-- The predicate on terms

okS : Lin Γ X Y → Bool
okT : Lin Γ X Y → Bool

okT {X = X} {Y} f = sc X & (sc Y & okS f)

okS idˡ                 = true
okS (g ∘ˡ f)            = okT g & okT f
okS 0ˡ                  = true
okS (f +ˡ g)            = okT f & okT g
okS π₁ˡ                 = true
okS π₂ˡ                 = true
okS ⟨ f , g ⟩ˡ          = okT f & okT g
okS [ f , g ]ˡ          = okT f & okT g
okS (lgen l p)          = true

okT-reindex : ∀ (h : Γ ⇒ Θ) (t : Lin Θ X Y) → True (okT t) → True (okT (reindex h t))
okS-reindex : ∀ (h : Γ ⇒ Θ) (t : Lin Θ X Y) → True (okS t) → True (okS (reindex h t))

okT-reindex {X = X} {Y} h t o =
  &-intro (&-fst {sc X} o) (&-intro (&-fst {sc Y} (&-snd {sc X} o))
    (okS-reindex h t (&-snd {sc Y} (&-snd {sc X} o))))

okS-reindex h idˡ         _ = tt
okS-reindex h (g ∘ˡ f)    o = &-intro (okT-reindex h g (&-fst {okT g} o)) (okT-reindex h f (&-snd {okT g} o))
okS-reindex h 0ˡ          _ = tt
okS-reindex h (f +ˡ g)    o = &-intro (okT-reindex h f (&-fst {okT f} o)) (okT-reindex h g (&-snd {okT f} o))
okS-reindex h π₁ˡ         _ = tt
okS-reindex h π₂ˡ         _ = tt
okS-reindex h ⟨ f , g ⟩ˡ  o = &-intro (okT-reindex h f (&-fst {okT f} o)) (okT-reindex h g (&-snd {okT f} o))
okS-reindex h [ f , g ]ˡ  o = &-intro (okT-reindex h f (&-fst {okT f} o)) (okT-reindex h g (&-snd {okT f} o))
okS-reindex h (lgen l p)  _ = tt

------------------------------------------------------------------------
-- The transpose preserves it

okSΛ : ∀ {P X Y} (l : ΛB P X Y) → True (okS (Λᵀ l))
okSΛ (mulL s) = tt
okSΛ (mulR s) = tt
okSΛ (divR s) = tt
okSΛ (negl s) = tt
okSΛ (subl s) = tt

-- The parts of okT.
okT-src : ∀ (t : Lin Γ X Y) → True (okT t) → True (sc X)
okT-src {X = X} t o = &-fst {sc X} o

okT-tgt : ∀ (t : Lin Γ X Y) → True (okT t) → True (sc Y)
okT-tgt {X = X} {Y} t o = &-fst {sc Y} (&-snd {sc X} o)

okT-str : ∀ (t : Lin Γ X Y) → True (okT t) → True (okS t)
okT-str {X = X} {Y} t o = &-snd {sc Y} (&-snd {sc X} o)

mkT : ∀ (t : Lin Γ X Y) → True (sc X) → True (sc Y) → True (okS t) → True (okT t)
mkT t x y s = &-intro x (&-intro y s)

okS-ᵀ : ∀ (t : Lin Γ X Y) → True (okT t) → True (okS (t ᵀ))
okT-ᵀ : ∀ (t : Lin Γ X Y) → True (okT t) → True (okT (t ᵀ))

okT-ᵀ t o = mkT (t ᵀ) (okT-tgt t o) (okT-src t o) (okS-ᵀ t o)

okS-ᵀ idˡ _ = tt
okS-ᵀ (g ∘ˡ f) o =
  &-intro (okT-ᵀ f (&-snd {okT g} s)) (okT-ᵀ g (&-fst {okT g} s))
  where s = okT-str (g ∘ˡ f) o
okS-ᵀ 0ˡ _ = tt
okS-ᵀ (f +ˡ g) o =
  &-intro (okT-ᵀ f (&-fst {okT f} s)) (okT-ᵀ g (&-snd {okT f} s))
  where s = okT-str (f +ˡ g) o
okS-ᵀ {Γ = Γ} {X = A ⊕ˡ B} {Y = A} π₁ˡ o =
  &-intro (mkT {Γ = Γ} {X = A} {Y = A} idˡ (&-fst {sc A} x) (&-fst {sc A} x) tt)
          (mkT {Γ = Γ} {X = A} {Y = B} 0ˡ (&-fst {sc A} x) (&-snd {sc A} x) tt)
  where x = okT-src (π₁ˡ {Γ = Γ} {X = A} {Y = B}) o
okS-ᵀ {Γ = Γ} {X = A ⊕ˡ B} {Y = B} π₂ˡ o =
  &-intro (mkT {Γ = Γ} {X = B} {Y = A} 0ˡ (&-snd {sc A} x) (&-fst {sc A} x) tt)
          (mkT {Γ = Γ} {X = B} {Y = B} idˡ (&-snd {sc A} x) (&-snd {sc A} x) tt)
  where x = okT-src (π₂ˡ {Γ = Γ} {X = A} {Y = B}) o
okS-ᵀ ⟨ f , g ⟩ˡ o =
  &-intro (okT-ᵀ f (&-fst {okT f} s)) (okT-ᵀ g (&-snd {okT f} s))
  where s = okT-str ⟨ f , g ⟩ˡ o
okS-ᵀ [ f , g ]ˡ o =
  &-intro (okT-ᵀ f (&-fst {okT f} s)) (okT-ᵀ g (&-snd {okT f} s))
  where s = okT-str [ f , g ]ˡ o
okS-ᵀ (lgen l p) o = okS-reindex p (Λᵀ l) (okSΛ l)

------------------------------------------------------------------------
-- The linear derivative of each generator, and of every morphism

byS : (P : Scalar → Bool) → True (P f32) → True (P f64) → True (P i1) →
      True (P i32) → True (P i64) → True (P index) → ∀ s → True (P s)
byS P a b c d e f f32   = a
byS P a b c d e f f64   = b
byS P a b c d e f i1    = c
byS P a b c d e f i32   = d
byS P a b c d e f i64   = e
byS P a b c d e f index = f

byFloat : (P : (s : Scalar) → .(True (isFloat s)) → Bool) →
          True (P f32 tt) → True (P f64 tt) →
          ∀ s .(fl : True (isFloat s)) → True (P s fl)
byFloat P a b f32   fl = a
byFloat P a b f64   fl = b
byFloat P a b i1    ()
byFloat P a b i32   ()
byFloat P a b i64   ()
byFloat P a b index ()

-- A zero map between scalar objects.
zeroOk : ∀ A B → True (scO A) → True (scO B) → True (okT (0ˡ {Γ = A} {X = TanO A} {Y = TanO B}))
zeroOk A B a b = mkT (0ˡ {Γ = A} {X = TanO A} {Y = TanO B}) (sc-tan A a) (sc-tan B b) tt

byWord : (P : (s : Scalar) → .(True (isWord s)) → Bool) →
         True (P i32 tt) → True (P i64 tt) →
         ∀ s .(w : True (isWord s)) → True (P s w)
byWord P a b i32   w = a
byWord P a b i64   w = b
byWord P a b i1    ()
byWord P a b f32   ()
byWord P a b f64   ()
byWord P a b index ()

okD : ∀ {A B} (σ : Body A B) → True (okT (Dᴸ σ))
okD (inj₁ (add s))     = byS (λ s → okT (Dᴸ (inj₁ (add s)))) tt tt tt tt tt tt s
okD (inj₁ (mul s))     = byS (λ s → okT (Dᴸ (inj₁ (mul s)))) tt tt tt tt tt tt s
okD (inj₁ (const s n)) = byS (λ s → okT (Dᴸ (inj₁ (const s n)))) tt tt tt tt tt tt s
okD (inj₂ (sub s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (sub s {fl})))) tt tt s fl
okD (inj₂ (div s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (div s {fl})))) tt tt s fl
okD (inj₂ (max s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (max s {fl})))) tt tt s fl
okD (inj₂ (ge s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (ge s {fl})))) tt tt s fl
okD (inj₂ (exp s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (exp s {fl})))) tt tt s fl
okD (inj₂ (log s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (log s {fl})))) tt tt s fl
okD (inj₂ (sqrt s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (sqrt s {fl})))) tt tt s fl
okD (inj₂ (sin s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (sin s {fl})))) tt tt s fl
okD (inj₂ (cos s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (cos s {fl})))) tt tt s fl
okD (inj₂ (tanh s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (tanh s {fl})))) tt tt s fl
okD (inj₂ (log1p s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (log1p s {fl})))) tt tt s fl
okD (inj₂ (expm1 s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (expm1 s {fl})))) tt tt s fl
okD (inj₂ (absf s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (absf s {fl})))) tt tt s fl
okD (inj₂ (erf s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (erf s {fl})))) tt tt s fl
okD (inj₂ (floor s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (floor s {fl})))) tt tt s fl
okD (inj₂ (ceil s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (ceil s {fl})))) tt tt s fl
okD (inj₂ (powf s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (powf s {fl})))) tt tt s fl
okD (inj₂ (atan2 s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (atan2 s {fl})))) tt tt s fl
okD (inj₂ (xori s {w})) = byWord (λ s .w → okT (Dᴸ (inj₂ (xori s {w})))) tt tt s w
okD (inj₂ (shrui s {w})) = byWord (λ s .w → okT (Dᴸ (inj₂ (shrui s {w})))) tt tt s w
okD (inj₂ (shli s {w})) = byWord (λ s .w → okT (Dᴸ (inj₂ (shli s {w})))) tt tt s w
okD (inj₂ (remui s {w})) = byWord (λ s .w → okT (Dᴸ (inj₂ (remui s {w})))) tt tt s w
okD (inj₂ (uitofp s t {w})) = zeroOk (S s) (S t) tt tt
okD (inj₂ (select s {fl})) = byFloat (λ s .fl → okT (Dᴸ (inj₂ (select s {fl})))) tt tt s fl

okT-tan : ∀ {A B} (f : A ⇒ B) → True (scO A) → True (okT (tan f))
okS-tan : ∀ {A B} (f : A ⇒ B) → True (scO A) → True (okS (tan f))

okT-tan {A} {B} f a =
  mkT (tan f) (sc-tan A a) (sc-tan B (scTgt f a)) (okS-tan f a)

okS-tan id        a = tt
okS-tan (g ∘ f)   a =
  &-intro (okT-reindex f (tan g) (okT-tan g (scTgt f a))) (okT-tan f a)
okS-tan (gen σ)   a = okT-str (Dᴸ σ) (okD σ)
okS-tan !         a = tt
okS-tan π₁        a = tt
okS-tan π₂        a = tt
okS-tan ⟨ f , g ⟩ a = &-intro (okT-tan f a) (okT-tan g a)

-- And so does the transpose of the linear part.
okT-tanᵀ : ∀ {A B} (f : A ⇒ B) → True (scO A) → True (okT ((tan f) ᵀ))
okT-tanᵀ f a = okT-ᵀ (tan f) (okT-tan f a)
