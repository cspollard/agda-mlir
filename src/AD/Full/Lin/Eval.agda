{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Evaluating a linear term at a direction, as a program over
-- Signature.Full (ADPlan.md, Stage 3b.2): for a term t of the linear
-- language over Full,
--
--   ev t : Γ × lobj X ⇒ lobj Y        (Maybe: see below)
--
-- is the morphism that reads the primal point and a direction and
-- returns the image.  This is what the emission E^op of a reverse
-- derivative is made of: `ev ((tan f)ᵀ)`.  The direction's object is
-- the tangent object itself (`lobj`): a float scalar or tensor is its
-- own tangent, an integer type has the terminal object.
--
-- Each linear generator is a program in the primal generators:
--
--   Body             as AD.Body.Lin.Eval, over the embedded generators
--   lext, ltrunc     the cast
--   lreduce, lscatter  scatterᵃ (through fromⁱ g for lreduce, not
--                    `reduce`: that needs the evidence validReduce)
--   lgather g        map with one input and the body π₁
--   lmask            the number n of entries reaching the max y (a map
--                    into a scatter), then a map over (x, y through g, v,
--                    n through g), body [x ≥ y] / (n ⊔ 1) · v
--   lmap             one map over the inputs and their tangents, the
--                    body `ev (tan b)` (AD.Body.Lin.Eval)
--   ltrans           for each input fᵢ, scatterᵃ fᵢ of a map over the
--                    inputs and the cotangent, the body the i-th
--                    component of `ev ((tan b)ᵀˢ)`
--   lgatherIx        gather of the tangent through the primal index
--
-- Three things are not total.  A generator at an integer scalar type
-- has the zero object as direction and is `!`.  `lscatterIx` (the
-- transpose of gather) has no primal generator to evaluate to (a
-- scatter-add through a data-dependent index is not in Full), so `ev`
-- is Maybe-valued: `nothing` exactly for terms that
-- mention it.
------------------------------------------------------------------------

module AD.Full.Lin.Eval where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; _++_; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Base using (suc; _+_)
open import Data.Nat.Properties using (+-identityʳ)
open import Relation.Binary.PropositionalEquality.Core using (subst)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import AD.Tan using (TanSig; TanO)
open import Signature.Arith using (S; add; mul; const; isFloat; isWord)
open import Signature.Real using (Body; sub; div)
open import Signature.Cmp using (cast)
open import Signature.Linalg
open import Signature.Iota using (gather; scatterAdd; slice; pad; concat; reshape)
open import Signature.Full using (Σ)
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; L; R)
open import Linear.Index using (_⇒ⁱ_; ι; _⊗_)
open import Linear.Index.Affine using (fromⁱ; idᵃ)
open import AD.Forward.Linalg.Syntax using (maskᴮ; geᴮ)

import Syntax.Free Body as B
open import Syntax.Free Σ hiding (Δ)
import Syntax.Free.Subst Body Σ as Sub

import AD.Body.Lin as BL
import AD.Body.Lin.Eval as BE
import AD.Body.Lin.Tangent as BT
import AD.Linalg.Lin as LL
import Syntax.Lin.Dagger Body BL.ΛBSig as BD
import Syntax.Lin.Simplify Body BL.ΛBSig as BS
open BS.Transposeˢ BL.Λᵀ using (_ᵀˢ)
open import AD.Full.Lin
open import Syntax.Lin.Core Σ ΛFSig

private
  variable
    Γ : Obj
    X Y : LObj Ty

lobj : LObj Ty → Obj
lobj 𝟘          = 𝟙
lobj ⌈ t ⌉      = ‵ t
lobj (X ⊕ˡ Y)   = lobj X × lobj Y

------------------------------------------------------------------------
-- Zero and sum at every object (the left-additive structure; every
-- type has both)

embedB : ∀ {A C} → A B.⇒ C → A ⇒ C
embedB = Sub.⟪ (λ g → hB g) ⟫

zeroT : ∀ t {A} → A ⇒ ‵ t
zeroT (scalar s)   = embedB (BE.b₀ s)
zeroT (tensor Z s) = hL (map s [] (B.gen (inj₁ (const s 0)))) ∘ !

plusT : ∀ t → ‵ t × ‵ t ⇒ ‵ t
plusT (scalar s)   = embedB (BE.addB s)
plusT (tensor Z s) =
  hL (map s (idᵃ Z ∷ idᵃ Z ∷ []) (B.gen (inj₁ (add s)) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩))
  ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

zeroO : ∀ Y {A} → A ⇒ lobj Y
zeroO 𝟘          = !
zeroO ⌈ t ⌉      = zeroT t
zeroO (X ⊕ˡ Y)   = ⟨ zeroO X , zeroO Y ⟩

plusO : ∀ Y → lobj Y × lobj Y ⇒ lobj Y
plusO 𝟘          = !
plusO ⌈ t ⌉      = plusT t
plusO (X ⊕ˡ Y)   = ⟨ plusO X ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , plusO Y ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

------------------------------------------------------------------------
-- A float's tangent is itself: conversions, by cases on the scalar type
-- (the tangent object is stuck at a variable type)

fromTanSc : ∀ s t .(fl : True (isFloat s)) → lobj (TanSig s t) ⇒ ‵ t
fromTanSc f32   t _ = id
fromTanSc f64   t _ = id
fromTanSc i1    t ()
fromTanSc i32   t ()
fromTanSc i64   t ()
fromTanSc index t ()

toTanSc : ∀ s t .(fl : True (isFloat s)) → ‵ t ⇒ lobj (TanSig s t)
toTanSc f32   t _ = id
toTanSc f64   t _ = id
toTanSc i1    t ()
toTanSc i32   t ()
toTanSc i64   t ()
toTanSc index t ()

-- The same on tuples of tensors (Ins) ...
fromTanI : ∀ s Ss .(fl : True (isFloat s)) → lobj (TanO (Ins Ss s)) ⇒ Ins Ss s
fromTanI s []       fl = id
fromTanI s (Q ∷ Ss) fl = ⟨ fromTanSc s (tensor Q s) fl ∘ π₁ , fromTanI s Ss fl ∘ π₂ ⟩

toTanI : ∀ s Ss .(fl : True (isFloat s)) → Ins Ss s ⇒ lobj (TanO (Ins Ss s))
toTanI s []       fl = id
toTanI s (Q ∷ Ss) fl = ⟨ toTanSc s (tensor Q s) fl ∘ π₁ , toTanI s Ss fl ∘ π₂ ⟩

-- ... and, in Body, on scalar arguments.
fromTanB : ∀ s .(fl : True (isFloat s)) → BE.lobj (TanSig s (scalar s)) B.⇒ S s
fromTanB f32   _ = B.id
fromTanB f64   _ = B.id
fromTanB i1    ()
fromTanB i32   ()
fromTanB i64   ()
fromTanB index ()

toTanB : ∀ s .(fl : True (isFloat s)) → S s B.⇒ BE.lobj (TanSig s (scalar s))
toTanB f32   _ = B.id
toTanB f64   _ = B.id
toTanB i1    ()
toTanB i32   ()
toTanB i64   ()
toTanB index ()

fromTanA : ∀ s Ss .(fl : True (isFloat s)) → BE.lobj (TanO (Args Ss s)) B.⇒ Args Ss s
fromTanA s []       fl = B.id
fromTanA s (_ ∷ Ss) fl = B.⟨ fromTanB s fl B.∘ B.π₁ , fromTanA s Ss fl B.∘ B.π₂ ⟩

toTanA : ∀ s Ss .(fl : True (isFloat s)) → Args Ss s B.⇒ BE.lobj (TanO (Args Ss s))
toTanA s []       fl = B.id
toTanA s (_ ∷ Ss) fl = B.⟨ toTanB s fl B.∘ B.π₁ , toTanA s Ss fl B.∘ B.π₂ ⟩

------------------------------------------------------------------------
-- The bodies of the maps

-- The tangent of a body at (arguments, tangent of the arguments).
tdBody : ∀ s Ss .(fl : True (isFloat s)) → Args Ss s B.⇒ S s → Args Ss s × Args Ss s B.⇒ S s
tdBody s Ss fl b =
  fromTanB s fl B.∘ BE.ev (BT.tan b) B.∘ B.⟨ B.π₁ , toTanA s Ss fl B.∘ B.π₂ ⟩

-- The cotangent of the arguments at (arguments, cotangent of the value).
cotBody : ∀ s Ss .(fl : True (isFloat s)) → Args Ss s B.⇒ S s → Args Ss s × S s B.⇒ Args Ss s
cotBody s Ss fl b =
  fromTanA s Ss fl B.∘ BE.ev ((BT.tan b) ᵀˢ) B.∘ B.⟨ B.π₁ , toTanB s fl B.∘ B.π₂ ⟩

appendF : ∀ s Gs Fs → Ins Gs s × Ins Fs s ⇒ Ins (Gs ++ Fs) s
appendF s []       Fs = π₂
appendF s (G ∷ Gs) Fs = ⟨ π₁ ∘ π₁ , appendF s Gs Fs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

------------------------------------------------------------------------
-- The Linalg generators at a float type

evMap : ∀ s .(fl : True (isFloat s)) {Z Ss} → Maps Z Ss → (Args Ss s B.⇒ S s) →
        Γ ⇒ Ins Ss s → Γ × lobj (TanO (Ins Ss s)) ⇒ lobj (TanO (Tsr Z s))
evMap s fl {Z} {Ss} fs b p =
  toTanSc s (tensor Z s) fl
  ∘ (hL (map s (fs ++ᵐ fs) (tdBody s Ss fl b B.∘ B.⟨ L s Ss Ss , R s Ss Ss ⟩))
     ∘ (appendF s Ss Ss ∘ ⟨ p ∘ π₁ , fromTanI s Ss fl ∘ π₂ ⟩))

-- The inputs of the weighted scatter: the primal ones, and the
-- cotangent as one more.
transInputs : ∀ s .(fl : True (isFloat s)) {Γ Z Ss} → Γ ⇒ Ins Ss s →
              Γ × lobj (TanO (Tsr Z s)) ⇒ Ins (Ss ++ (Z ∷ [])) s
transInputs s fl {Γ} {Z} {Ss} p =
  appendF s Ss (Z ∷ []) ∘ ⟨ p ∘ π₁ , ⟨ fromTanSc s (tensor Z s) fl ∘ π₂ , ! ⟩ ⟩

-- The contribution of the body at an iteration point to every input.
transContrib : ∀ s .(fl : True (isFloat s)) {Z Ss} → (Args Ss s B.⇒ S s) →
               Args (Ss ++ (Z ∷ [])) s B.⇒ Args Ss s
transContrib s fl {Z} {Ss} b = cotBody s Ss fl b B.∘ B.⟨ L s Ss (Z ∷ []) , B.π₁ B.∘ R s Ss (Z ∷ []) ⟩

-- The cotangent of the inputs Ss′, each the scatter through its map of
-- the selected component of the contribution.
transGo : ∀ s .(fl : True (isFloat s)) {Γ Z Ss Ss′} → Maps Z Ss → (Args Ss s B.⇒ S s) →
          Γ ⇒ Ins Ss s → Maps Z Ss′ → Args Ss s B.⇒ Args Ss′ s →
          Γ × lobj (TanO (Tsr Z s)) ⇒ Ins Ss′ s
transGo s fl fs b p []         sel = !
transGo s fl {Z = Z} fs b p (f ∷ fs′) sel =
  ⟨ hL (scatterᵃ s f) ∘ (hL (map s (fs ++ᵐ (idᵃ Z ∷ [])) (B.π₁ B.∘ sel B.∘ transContrib s fl b)) ∘ transInputs s fl p)
  , transGo s fl fs b p fs′ (B.π₂ B.∘ sel) ⟩

evTrans : ∀ s .(fl : True (isFloat s)) {Z Ss} → Maps Z Ss → (Args Ss s B.⇒ S s) →
          Γ ⇒ Ins Ss s → Γ × lobj (TanO (Tsr Z s)) ⇒ lobj (TanO (Ins Ss s))
evTrans s fl {Z} {Ss} fs b p = toTanI s Ss fl ∘ transGo s fl fs b p fs B.id

evMask : ∀ s .(fl : True (isFloat s)) {Z T} → Z ⇒ⁱ T →
         Γ ⇒ Tsr Z s × Tsr T s → Γ × lobj (TanO (Tsr Z s)) ⇒ lobj (TanO (Tsr Z s))
evMask s fl {Z} {T} g p =
  toTanSc s (tensor Z s) fl
  ∘ (hL (map s (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ fromⁱ g ∷ []) (maskᴮ s {Z} {T} {fl = fl}))
     ∘ ⟨ x , ⟨ y , ⟨ fromTanSc s (tensor Z s) fl ∘ π₂ , ⟨ n , ! ⟩ ⟩ ⟩ ⟩)
  where
  x = π₁ ∘ (p ∘ π₁)
  y = π₂ ∘ (p ∘ π₁)
  -- the number of entries of each fibre that reach the max (AD.Share)
  n = hL (scatterᵃ s (fromⁱ g))
      ∘ (hL (map s (idᵃ Z ∷ fromⁱ g ∷ []) (geᴮ s {Z} {T} {fl = fl})) ∘ ⟨ x , ⟨ y , ! ⟩ ⟩)

-- A linear map of tensors given by one Linalg generator g applied to
-- the direction: the direction is read as a tensor and the result
-- written as a tangent.
viaT : ∀ s t₁ t₂ .(fl : True (isFloat s)) {Γ} → ‵ t₁ ⇒ ‵ t₂ →
       Γ × lobj (TanSig s t₁) ⇒ lobj (TanSig s t₂)
viaT s t₁ t₂ fl h = toTanSc s t₂ fl ∘ (h ∘ (fromTanSc s t₁ fl ∘ π₂))

------------------------------------------------------------------------
-- Every generator

evΛB : ∀ {P X Y Γ} → BL.ΛB P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛB (BL.mulL s)      p = hB (inj₁ (mul s)) ∘ ⟨ p ∘ π₁ , π₂ ⟩
evΛB (BL.mulR s)      p = hB (inj₁ (mul s)) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛB (BL.divR s {fl}) p = hB (inj₂ (div s {fl})) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛB (BL.negl s {fl}) p = hB (inj₂ (sub s {fl})) ∘ ⟨ embedB (BE.b₀ s) ∘ ! , π₂ ⟩
evΛB (BL.subl s {fl}) p = hB (inj₂ (sub s {fl})) ∘ ⟨ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩

evΛL : ∀ {P X Y Γ} → LL.ΛL P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛL (LL.lmap f32 fs b)    p = evMap f32 _ fs b p
evΛL (LL.lmap f64 fs b)    p = evMap f64 _ fs b p
evΛL (LL.lmap i1 fs b)     p = !
evΛL (LL.lmap i32 fs b)    p = !
evΛL (LL.lmap i64 fs b)    p = !
evΛL (LL.lmap index fs b)  p = !
evΛL (LL.ltrans f32 fs b)  p = evTrans f32 _ fs b p
evΛL (LL.ltrans f64 fs b)  p = evTrans f64 _ fs b p
evΛL (LL.ltrans i1 {Ss = Ss} fs b)   p = zeroO (TanO (Ins Ss i1)) ∘ !
evΛL (LL.ltrans i32 {Ss = Ss} fs b)  p = zeroO (TanO (Ins Ss i32)) ∘ !
evΛL (LL.ltrans i64 {Ss = Ss} fs b)  p = zeroO (TanO (Ins Ss i64)) ∘ !
evΛL (LL.ltrans index {Ss = Ss} fs b) p = zeroO (TanO (Ins Ss index)) ∘ !
evΛL (LL.lmask f32 g)      p = evMask f32 _ g p
evΛL (LL.lmask f64 g)      p = evMask f64 _ g p
evΛL (LL.lmask i1 g)       p = !
evΛL (LL.lmask i32 g)      p = !
evΛL (LL.lmask i64 g)      p = !
evΛL (LL.lmask index g)    p = !
evΛL (LL.lreduce f32 {Z} {T} g)  p = viaT f32 (tensor Z f32) (tensor T f32) _ (hL (scatterᵃ f32 (fromⁱ g)))
evΛL (LL.lreduce f64 {Z} {T} g)  p = viaT f64 (tensor Z f64) (tensor T f64) _ (hL (scatterᵃ f64 (fromⁱ g)))
evΛL (LL.lreduce i1 g)     p = !
evΛL (LL.lreduce i32 g)    p = !
evΛL (LL.lreduce i64 g)    p = !
evΛL (LL.lreduce index g)  p = !
evΛL (LL.lscatter f32 {Z} {T} g) p = viaT f32 (tensor Z f32) (tensor T f32) _ (hL (scatterᵃ f32 g))
evΛL (LL.lscatter f64 {Z} {T} g) p = viaT f64 (tensor Z f64) (tensor T f64) _ (hL (scatterᵃ f64 g))
evΛL (LL.lscatter i1 g)    p = !
evΛL (LL.lscatter i32 g)   p = !
evΛL (LL.lscatter i64 g)   p = !
evΛL (LL.lscatter index g) p = !
evΛL (LL.lgather f32 {Z} {T} g)  p = viaT f32 (tensor T f32) (tensor Z f32) _ (hL (map f32 (g ∷ []) B.π₁) ∘ ⟨ id , ! ⟩)
evΛL (LL.lgather f64 {Z} {T} g)  p = viaT f64 (tensor T f64) (tensor Z f64) _ (hL (map f64 (g ∷ []) B.π₁) ∘ ⟨ id , ! ⟩)
evΛL (LL.lgather i1 g)     p = !
evΛL (LL.lgather i32 g)    p = !
evΛL (LL.lgather i64 g)    p = !
evΛL (LL.lgather index g)  p = !

evΛC : ∀ {P X Y Γ} → ΛC P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛC lext   p = gen (inj₁ (inj₂ (cast f32 f64))) ∘ π₂
evΛC ltrunc p = gen (inj₁ (inj₂ (cast f64 f32))) ∘ π₂

-- The tangent of a gather: the same gather of the data's tangent,
-- through the primal index (the index's own tangent is the zero object,
-- which is never read).  `lscatterIx` has no primal generator.
evGather : ∀ s .(fl : True (isFloat s)) t n Y Z .(w : True (isWord t)) {Γ} → Γ ⇒ GP s t n Y Z →
           Γ × lobj (TanO (GP s t n Y Z)) ⇒ lobj (TanO (Tsr (Y ⊗ Z) s))
evGather s fl t n Y Z w p =
  toTanSc s (tensor (Y ⊗ Z) s) fl
  ∘ (gen (inj₂ (inj₂ (gather s t n Y Z {w})))
     ∘ ⟨ fromTanSc s (tensor (ι (suc n) ⊗ Z) s) fl ∘ (π₁ ∘ π₂) , π₂ ∘ (p ∘ π₁) ⟩)

evScatterAdd : ∀ s .(fl : True (isFloat s)) t n Y Z .(w : True (isWord t)) {Γ} → Γ ⇒ GP s t n Y Z →
               Γ × lobj (TanO (Tsr (Y ⊗ Z) s)) ⇒ lobj (TanO (GP s t n Y Z))
evScatterAdd s fl t n Y Z w p =
  ⟨ toTanSc s (tensor (ι (suc n) ⊗ Z) s) fl
    ∘ (gen (inj₂ (inj₂ (scatterAdd s t n Y Z {w})))
       ∘ ⟨ fromTanSc s (tensor (Y ⊗ Z) s) fl ∘ π₂ , π₂ ∘ (p ∘ π₁) ⟩)
  , zeroO (TanO (Tsr Y t)) ∘ ! ⟩

evΛI : ∀ {P X Y Γ} → ΛI P X Y → Γ ⇒ P → Maybe (Γ × lobj X ⇒ lobj Y)
evΛI (lgatherIx f32 t n Y Z {w})    p = just (evGather f32 _ t n Y Z w p)
evΛI (lgatherIx f64 t n Y Z {w})    p = just (evGather f64 _ t n Y Z w p)
evΛI (lgatherIx i1 t n Y Z)         p = just !
evΛI (lgatherIx i32 t n Y Z)        p = just !
evΛI (lgatherIx i64 t n Y Z)        p = just !
evΛI (lgatherIx index t n Y Z)      p = just !
evΛI (lscatterIx f32 t n Y Z {w})   p = just (evScatterAdd f32 _ t n Y Z w p)
evΛI (lscatterIx f64 t n Y Z {w})   p = just (evScatterAdd f64 _ t n Y Z w p)
evΛI (lscatterIx i1 t n Y Z)        p = just (zeroO (TanO (GP i1 t n Y Z)) ∘ !)
evΛI (lscatterIx i32 t n Y Z)       p = just (zeroO (TanO (GP i32 t n Y Z)) ∘ !)
evΛI (lscatterIx i64 t n Y Z)       p = just (zeroO (TanO (GP i64 t n Y Z)) ∘ !)
evΛI (lscatterIx index t n Y Z)     p = just (zeroO (TanO (GP index t n Y Z)) ∘ !)
evΛI (lslice f32 lo m hi Z)         p = just (viaT f32 _ _ _ (gen (inj₂ (inj₂ (slice f32 lo m hi Z)))))
evΛI (lslice f64 lo m hi Z)         p = just (viaT f64 _ _ _ (gen (inj₂ (inj₂ (slice f64 lo m hi Z)))))
evΛI (lslice i1 lo m hi Z)          p = just !
evΛI (lslice i32 lo m hi Z)         p = just !
evΛI (lslice i64 lo m hi Z)         p = just !
evΛI (lslice index lo m hi Z)       p = just !
evΛI (lpad f32 lo m hi Z)           p = just (viaT f32 _ _ _ (gen (inj₂ (inj₂ (pad f32 lo m hi Z)))))
evΛI (lpad f64 lo m hi Z)           p = just (viaT f64 _ _ _ (gen (inj₂ (inj₂ (pad f64 lo m hi Z)))))
evΛI (lpad i1 lo m hi Z)            p = just !
evΛI (lpad i32 lo m hi Z)           p = just !
evΛI (lpad i64 lo m hi Z)           p = just !
evΛI (lpad index lo m hi Z)         p = just !
evΛI (lconcat f32 m n Z)            p = just (gen (inj₂ (inj₂ (concat f32 m n Z))) ∘ π₂)
evΛI (lconcat f64 m n Z)            p = just (gen (inj₂ (inj₂ (concat f64 m n Z))) ∘ π₂)
evΛI (lconcat i1 m n Z)             p = just !
evΛI (lconcat i32 m n Z)            p = just !
evΛI (lconcat i64 m n Z)            p = just !
evΛI (lconcat index m n Z)          p = just !
evΛI (lsplit f32 m n Z)             p =
  just ⟨ gen (inj₂ (inj₂ (slice f32 0 m n Z))) ∘ π₂
       , subst (λ k → Tsr (ι (m + k) ⊗ Z) f32 ⇒ Tsr (ι n ⊗ Z) f32) (+-identityʳ n)
               (gen (inj₂ (inj₂ (slice f32 m n 0 Z)))) ∘ π₂ ⟩
evΛI (lsplit f64 m n Z)             p =
  just ⟨ gen (inj₂ (inj₂ (slice f64 0 m n Z))) ∘ π₂
       , subst (λ k → Tsr (ι (m + k) ⊗ Z) f64 ⇒ Tsr (ι n ⊗ Z) f64) (+-identityʳ n)
               (gen (inj₂ (inj₂ (slice f64 m n 0 Z)))) ∘ π₂ ⟩
evΛI (lsplit i1 m n Z)              p = just (zeroO _ ∘ !)
evΛI (lsplit i32 m n Z)             p = just (zeroO _ ∘ !)
evΛI (lsplit i64 m n Z)             p = just (zeroO _ ∘ !)
evΛI (lsplit index m n Z)           p = just (zeroO _ ∘ !)
evΛI (lreshape f32 S T {eq})        p = just (viaT f32 _ _ _ (gen (inj₂ (inj₂ (reshape f32 S T {eq})))))
evΛI (lreshape f64 S T {eq})        p = just (viaT f64 _ _ _ (gen (inj₂ (inj₂ (reshape f64 S T {eq})))))
evΛI (lreshape i1 S T)              p = just !
evΛI (lreshape i32 S T)             p = just !
evΛI (lreshape i64 S T)             p = just !
evΛI (lreshape index S T)           p = just !

evΛ : ∀ {P X Y Γ} → ΛF P X Y → Γ ⇒ P → Maybe (Γ × lobj X ⇒ lobj Y)
evΛ (inj₁ (inj₁ l)) p = just (evΛB l p)
evΛ (inj₁ (inj₂ l)) p = just (evΛC l p)
evΛ (inj₂ (inj₁ l)) p = just (evΛL l p)
evΛ (inj₂ (inj₂ l)) p = evΛI l p

ev : Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y)
ev idˡ           = just π₂
ev (g ∘ˡ f)      = ev f >>= λ f′ → ev g >>= λ g′ → just (g′ ∘ ⟨ π₁ , f′ ⟩)
ev 0ˡ            = just (zeroO _ ∘ !)
ev (f +ˡ g)      = ev f >>= λ f′ → ev g >>= λ g′ → just (plusO _ ∘ ⟨ f′ , g′ ⟩)
ev π₁ˡ           = just (π₁ ∘ π₂)
ev π₂ˡ           = just (π₂ ∘ π₂)
ev ⟨ f , g ⟩ˡ    = ev f >>= λ f′ → ev g >>= λ g′ → just ⟨ f′ , g′ ⟩
ev [ f , g ]ˡ    = ev f >>= λ f′ → ev g >>= λ g′ →
                   just (plusO _ ∘ ⟨ f′ ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , g′ ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩)
ev (lgen l p)    = evΛ l p
