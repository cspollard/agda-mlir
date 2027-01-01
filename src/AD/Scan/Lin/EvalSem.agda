{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- `ev` computes the semantics of every linear term over `Σˢ = Full ⊕ Scan`:
--
--   Eq X v′ v → Eq Y (⟦ e ⟧ˢ (x , v′)) (Sem.⟦ t ⟧ˡ x v)       (EvSem)
--
-- `Full` linear generators delegate to `AD.Full.Lin.EvalSem`;
-- `lscanRev n step` proves by induction on `n` that `scanRevTape n r`
-- (with `FullEmit.Rᵉ step ≡ just r`) computes `scanRevV n step` up to `Eq`.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.EvalSem {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Fin.Base as Fin using (Fin; zero; suc; fromℕ; inject₁)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; f32; f64; i1; i32; i64; index)
open import Linear.Index using (P; ι; _⊗_)
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import AD.Tan using (TanO)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; TapeTy; embedFull; module Reference)
import Syntax.Free Σ as F
open import Syntax.Free Σˢ hiding (Δ)
import AD.Full.Lin as FL
import AD.Full.Lin.Eval as FE
import AD.Full.Lin.Emit as FEm
open import AD.Scan.Lin
open import Syntax.Lin.Core Σˢ ΛΣˢSig
open import AD.Scan.Lin.Eval using (ev; evΛ; lobj)
open import AD.Scan.Semantics Rs ops cops s₀ law
  using (⟦_⟧ᴳ; zeroO; plusO; atTape; atTapeT; mkTape; mkTapeT; tailTape; headLastTape;
         snocFin; snocTape; addLastT; addLastO; scanTape; scanRevTape)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
import AD.Full.Lin.Adjoint Rs ops cops s₀ law as FullAdj
import AD.Full.Lin.EvalSem Rs ops cops s₀ law as FullES
import AD.Full.Lin.EmitCorrect Rs ops cops s₀ law as FEC
open FullES public using (Eq)
open import AD.Scan.Lin.Adjoint Rs ops cops s₀ law using (⟦_⟧ᴸ; Defᴸ; scanRevV; module Sem)
open import AD.Scan.Lin.TapeVec Rs ops s₀ law
  using (atVec; mkVec; tailVec; headLastVec; snocVec; addLastVec; addLastVecT; snocF)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; zeroV; plusV)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ as UF
import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ as Uˢ
open UF using (⟦_⟧ₒ)
open UF.Interpret FullSem.⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᶠ)
open Uˢ.Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ˢ)
module ScanRef = Reference Raw ops cops
open ScanRef using () renaming (⟦_⟧ᴳᶠ to ⟦_⟧ᴿᴳ)
open UF.Interpret ⟦_⟧ᴿᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴿᶠ)
module Sm s = Semiring (Rs s)

private
  ref-eqᴳ : ∀ {A B} (g : Σ A B) x → ⟦ g ⟧ᴿᴳ x ≡ FullSem.⟦ g ⟧ᴳ x
  ref-eqᴳ (inj₁ (inj₁ _)) _ = refl
  ref-eqᴳ (inj₁ (inj₂ _)) _ = refl
  ref-eqᴳ (inj₂ (inj₁ _)) _ = refl
  ref-eqᴳ (inj₂ (inj₂ _)) _ = refl

  ref-eq : ∀ {A B} (f : A F.⇒ B) x → ⟦ f ⟧ᴿᶠ x ≡ ⟦ f ⟧ᶠ x
  ref-eq F.id          x = refl
  ref-eq (g F.∘ f)     x = trans (ref-eq g _) (cong ⟦ g ⟧ᶠ (ref-eq f x))
  ref-eq (F.gen σ)     x = ref-eqᴳ σ x
  ref-eq F.!           x = refl
  ref-eq F.π₁          x = refl
  ref-eq F.π₂          x = refl
  ref-eq (F.⟨ f , g ⟩) x = cong₂ _,_ (ref-eq f x) (ref-eq g x)

------------------------------------------------------------------------
-- Embedding lemma: ⟦ embedFull f ⟧ˢ x ≡ ⟦ f ⟧ᶠ x

embedFull-sem : ∀ {A B} (f : A F.⇒ B) (x : ⟦ A ⟧ₒ) → ⟦ embedFull f ⟧ˢ x ≡ ⟦ f ⟧ᶠ x
embedFull-sem F.id          x = refl
embedFull-sem (g F.∘ f)     x = trans (embedFull-sem g _) (cong ⟦ g ⟧ᶠ (embedFull-sem f x))
embedFull-sem (F.gen σ)     x = refl
embedFull-sem F.!           x = refl
embedFull-sem F.π₁          x = refl
embedFull-sem F.π₂          x = refl
embedFull-sem (F.⟨ f , g ⟩) x = cong₂ _,_ (embedFull-sem f x) (embedFull-sem g x)

------------------------------------------------------------------------
-- The statement

EvSem : ∀ {Γ X Y} → Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y) → Set c
EvSem t nothing  = ⊤
EvSem {X = X} {Y} t (just e) =
  ∀ x v′ v → Eq X v′ v → Eq Y (⟦ e ⟧ˢ (x , v′)) (Sem.⟦ t ⟧ˡ x v)

------------------------------------------------------------------------
-- Tape / toCot / fromCot helpers for Eq

private
  snocFin-inject₁ : ∀ {a} {B : Set a} {m} (f : Fin m → B) (x : B) (j : Fin m) →
                    snocFin f x (inject₁ j) ≡ f j
  snocFin-inject₁ {m = suc _} f x Fin.zero    = refl
  snocFin-inject₁ {m = suc _} f x (Fin.suc j) = snocFin-inject₁ (λ k → f (Fin.suc k)) x j

  atTape-tail : ∀ {m} A (t : ⟦ Tape (suc m) A ⟧ₒ) (j : Fin m) →
                atTape A (tailTape A t) j ≡ atTape A t (inject₁ j)
  atTape-tail 𝟙               _         _ = refl
  atTape-tail (‵ scalar s)    _         _ = refl
  atTape-tail (‵ tensor Z s)  _         _ = refl
  atTape-tail (A × B)         (t₁ , t₂) j =
    cong₂ _,_ (atTape-tail A t₁ j) (atTape-tail B t₂ j)

  atTape-snoc-inject₁ : ∀ {m} A (t : ⟦ Tape m A ⟧ₒ) (x : ⟦ A ⟧ₒ) (j : Fin m) →
                        atTape A (snocTape A t x) (inject₁ j) ≡ atTape A t j
  atTape-snoc-inject₁ 𝟙               _         _         _ = refl
  atTape-snoc-inject₁ (‵ scalar s)    t′        x         j = snocFin-inject₁ t′ x j
  atTape-snoc-inject₁ (‵ tensor Z s)  t′        x         j = snocFin-inject₁ (atTapeT (tensor Z s) t′) x j
  atTape-snoc-inject₁ (A × B)         (t₁ , t₂) (x₁ , x₂) j =
    cong₂ _,_ (atTape-snoc-inject₁ A t₁ x₁ j) (atTape-snoc-inject₁ B t₂ x₂ j)

  eq-toCot-zero : ∀ A → Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ (zeroO A)) (zeroV (TanO A))
  eq-toCot-zero 𝟙                   = tt
  eq-toCot-zero (‵ scalar f32)      = refl
  eq-toCot-zero (‵ scalar f64)      = refl
  eq-toCot-zero (‵ scalar i1)       = tt
  eq-toCot-zero (‵ scalar i32)      = tt
  eq-toCot-zero (‵ scalar i64)      = tt
  eq-toCot-zero (‵ scalar index)    = tt
  eq-toCot-zero (‵ tensor Z f32)    = λ _ → refl
  eq-toCot-zero (‵ tensor Z f64)    = λ _ → refl
  eq-toCot-zero (‵ tensor Z i1)     = tt
  eq-toCot-zero (‵ tensor Z i32)    = tt
  eq-toCot-zero (‵ tensor Z i64)    = tt
  eq-toCot-zero (‵ tensor Z index)  = tt
  eq-toCot-zero (A × B)             = eq-toCot-zero A , eq-toCot-zero B

  eq-toCot-plus : ∀ A {a b : ⟦ A ⟧ₒ} {u v : Vec (TanO A)} →
                  Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ a) u →
                  Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ b) v →
                  Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ (plusO A a b)) (plusV (TanO A) u v)
  eq-toCot-plus 𝟙                   _         _         = tt
  eq-toCot-plus (‵ scalar f32)      ea        eb        = cong₂ (Sm._+_ f32) ea eb
  eq-toCot-plus (‵ scalar f64)      ea        eb        = cong₂ (Sm._+_ f64) ea eb
  eq-toCot-plus (‵ scalar i1)       _         _         = tt
  eq-toCot-plus (‵ scalar i32)      _         _         = tt
  eq-toCot-plus (‵ scalar i64)      _         _         = tt
  eq-toCot-plus (‵ scalar index)    _         _         = tt
  eq-toCot-plus (‵ tensor Z f32)    ea        eb        = λ z → cong₂ (Sm._+_ f32) (ea z) (eb z)
  eq-toCot-plus (‵ tensor Z f64)    ea        eb        = λ z → cong₂ (Sm._+_ f64) (ea z) (eb z)
  eq-toCot-plus (‵ tensor Z i1)     _         _         = tt
  eq-toCot-plus (‵ tensor Z i32)    _         _         = tt
  eq-toCot-plus (‵ tensor Z i64)    _         _         = tt
  eq-toCot-plus (‵ tensor Z index)  _         _         = tt
  eq-toCot-plus (A × B)             (e₁ , e₂) (e₁′ , e₂′) =
    eq-toCot-plus A e₁ e₁′ , eq-toCot-plus B e₂ e₂′

  eq-toCot-fromCot : ∀ A (x : ⟦ lobj (TanO A) ⟧ₒ) (v : Vec (TanO A)) →
                     Eq (TanO A) x v →
                     Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ (⟦ FEm.fromCot A ⟧ᶠ x)) v
  eq-toCot-fromCot 𝟙                   _         _         _         = tt
  eq-toCot-fromCot (‵ scalar f32)      _         _         e         = e
  eq-toCot-fromCot (‵ scalar f64)      _         _         e         = e
  eq-toCot-fromCot (‵ scalar i1)       _         _         _         = tt
  eq-toCot-fromCot (‵ scalar i32)      _         _         _         = tt
  eq-toCot-fromCot (‵ scalar i64)      _         _         _         = tt
  eq-toCot-fromCot (‵ scalar index)    _         _         _         = tt
  eq-toCot-fromCot (‵ tensor Z f32)    _         _         e         = e
  eq-toCot-fromCot (‵ tensor Z f64)    _         _         e         = e
  eq-toCot-fromCot (‵ tensor Z i1)     _         _         _         = tt
  eq-toCot-fromCot (‵ tensor Z i32)    _         _         _         = tt
  eq-toCot-fromCot (‵ tensor Z i64)    _         _         _         = tt
  eq-toCot-fromCot (‵ tensor Z index)  _         _         _         = tt
  eq-toCot-fromCot (A × B)             (x₁ , x₂) (v₁ , v₂) (e₁ , e₂) =
    eq-toCot-fromCot A x₁ v₁ e₁ , eq-toCot-fromCot B x₂ v₂ e₂

  eq-toCot-at : ∀ {n} A {t : ⟦ Tape n A ⟧ₒ} {v : Vec (TanO (Tape n A))} →
                Eq (TanO (Tape n A)) (⟦ FEm.toCot (Tape n A) ⟧ᶠ t) v →
                ∀ i → Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ (atTape A t i)) (atVec A v i)
  eq-toCot-at 𝟙                   _         _ = tt
  eq-toCot-at (‵ scalar f32)      e         i = e i
  eq-toCot-at (‵ scalar f64)      e         i = e i
  eq-toCot-at (‵ scalar i1)       _         _ = tt
  eq-toCot-at (‵ scalar i32)      _         _ = tt
  eq-toCot-at (‵ scalar i64)      _         _ = tt
  eq-toCot-at (‵ scalar index)    _         _ = tt
  eq-toCot-at (‵ tensor Z f32)    e         i = λ z → e (i , z)
  eq-toCot-at (‵ tensor Z f64)    e         i = λ z → e (i , z)
  eq-toCot-at (‵ tensor Z i1)     _         _ = tt
  eq-toCot-at (‵ tensor Z i32)    _         _ = tt
  eq-toCot-at (‵ tensor Z i64)    _         _ = tt
  eq-toCot-at (‵ tensor Z index)  _         _ = tt
  eq-toCot-at (A × B)             (e₁ , e₂) i = eq-toCot-at A e₁ i , eq-toCot-at B e₂ i

  eq-toCot-tail : ∀ {m} A {t : ⟦ Tape (suc m) A ⟧ₒ} {v : Vec (TanO (Tape (suc m) A))} →
                  Eq (TanO (Tape (suc m) A)) (⟦ FEm.toCot (Tape (suc m) A) ⟧ᶠ t) v →
                  Eq (TanO (Tape m A)) (⟦ FEm.toCot (Tape m A) ⟧ᶠ (tailTape A t)) (tailVec A v)
  eq-toCot-tail 𝟙                   _         = tt
  eq-toCot-tail (‵ scalar f32)      e         = λ j → e (inject₁ j)
  eq-toCot-tail (‵ scalar f64)      e         = λ j → e (inject₁ j)
  eq-toCot-tail (‵ scalar i1)       _         = tt
  eq-toCot-tail (‵ scalar i32)      _         = tt
  eq-toCot-tail (‵ scalar i64)      _         = tt
  eq-toCot-tail (‵ scalar index)    _         = tt
  eq-toCot-tail (‵ tensor Z f32)    e         = λ { (j , z) → e (inject₁ j , z) }
  eq-toCot-tail (‵ tensor Z f64)    e         = λ { (j , z) → e (inject₁ j , z) }
  eq-toCot-tail (‵ tensor Z i1)     _         = tt
  eq-toCot-tail (‵ tensor Z i32)    _         = tt
  eq-toCot-tail (‵ tensor Z i64)    _         = tt
  eq-toCot-tail (‵ tensor Z index)  _         = tt
  eq-toCot-tail (A × B)             (e₁ , e₂) = eq-toCot-tail A e₁ , eq-toCot-tail B e₂

  eq-toCot-empty : ∀ A → Eq (TanO (Tape zero A)) (⟦ FEm.toCot (Tape zero A) ⟧ᶠ (mkTape A (λ ()))) (mkVec A (λ ()))
  eq-toCot-empty 𝟙                   = tt
  eq-toCot-empty (‵ scalar f32)      = λ ()
  eq-toCot-empty (‵ scalar f64)      = λ ()
  eq-toCot-empty (‵ scalar i1)       = tt
  eq-toCot-empty (‵ scalar i32)      = tt
  eq-toCot-empty (‵ scalar i64)      = tt
  eq-toCot-empty (‵ scalar index)    = tt
  eq-toCot-empty (‵ tensor Z f32)    = λ { (() , _) }
  eq-toCot-empty (‵ tensor Z f64)    = λ { (() , _) }
  eq-toCot-empty (‵ tensor Z i1)     = tt
  eq-toCot-empty (‵ tensor Z i32)    = tt
  eq-toCot-empty (‵ tensor Z i64)    = tt
  eq-toCot-empty (‵ tensor Z index)  = tt
  eq-toCot-empty (A × B)             = eq-toCot-empty A , eq-toCot-empty B

  snocFin-eq : ∀ {a} {B : Set a} {m} {f g : Fin m → B} {x y : B} →
               (∀ j → f j ≡ g j) → x ≡ y → ∀ i → snocFin f x i ≡ snocF g y i
  snocFin-eq {m = zero}  _  ex Fin.zero    = ex
  snocFin-eq {m = suc _} ef _  Fin.zero    = ef Fin.zero
  snocFin-eq {m = suc _} ef ex (Fin.suc i) = snocFin-eq (λ j → ef (Fin.suc j)) ex i

  snocFin-eqZ : ∀ {a b} {Z : Set a} {B : Set b} {m} {f g : Fin m → Z → B} {x y : Z → B} →
                (∀ j z → f j z ≡ g j z) → (∀ z → x z ≡ y z) → ∀ i z → snocFin f x i z ≡ snocF g y i z
  snocFin-eqZ {m = zero}  _  ex Fin.zero    z = ex z
  snocFin-eqZ {m = suc _} ef _  Fin.zero    z = ef Fin.zero z
  snocFin-eqZ {m = suc _} ef ex (Fin.suc i) z = snocFin-eqZ (λ j z′ → ef (Fin.suc j) z′) ex i z

  eq-toCot-snoc : ∀ {m} A {t : ⟦ Tape m A ⟧ₒ} {u : Vec (TanO (Tape m A))} {x : ⟦ A ⟧ₒ} {y : Vec (TanO A)} →
                  Eq (TanO (Tape m A)) (⟦ FEm.toCot (Tape m A) ⟧ᶠ t) u →
                  Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ x) y →
                  Eq (TanO (Tape (suc m) A)) (⟦ FEm.toCot (Tape (suc m) A) ⟧ᶠ (snocTape A t x)) (snocVec A u y)
  eq-toCot-snoc 𝟙                   _         _         = tt
  eq-toCot-snoc (‵ scalar f32)      et        ex        = snocFin-eq et ex
  eq-toCot-snoc (‵ scalar f64)      et        ex        = snocFin-eq et ex
  eq-toCot-snoc (‵ scalar i1)       _         _         = tt
  eq-toCot-snoc (‵ scalar i32)      _         _         = tt
  eq-toCot-snoc (‵ scalar i64)      _         _         = tt
  eq-toCot-snoc (‵ scalar index)    _         _         = tt
  eq-toCot-snoc (‵ tensor Z f32)    et        ex        = λ { (i , z) → snocFin-eqZ (λ j z′ → et (j , z′)) ex i z }
  eq-toCot-snoc (‵ tensor Z f64)    et        ex        = λ { (i , z) → snocFin-eqZ (λ j z′ → et (j , z′)) ex i z }
  eq-toCot-snoc (‵ tensor Z i1)     _         _         = tt
  eq-toCot-snoc (‵ tensor Z i32)    _         _         = tt
  eq-toCot-snoc (‵ tensor Z i64)    _         _         = tt
  eq-toCot-snoc (‵ tensor Z index)  _         _         = tt
  eq-toCot-snoc (A × B)             (e₁ , e₂) (x₁ , x₂) = eq-toCot-snoc A e₁ x₁ , eq-toCot-snoc B e₂ x₂

  addLast-f32 : ∀ {m} {t u : Fin (suc m) → Car f32} {d e : Car f32} →
                (∀ i → t i ≡ u i) → d ≡ e →
                ∀ i → addLastT (scalar f32) t d i ≡ addLastVecT (scalar f32) u e i
  addLast-f32 {zero}  et ed Fin.zero    = cong₂ (Sm._+_ f32) (et Fin.zero) ed
  addLast-f32 {suc m} et ed Fin.zero    = et Fin.zero
  addLast-f32 {suc m} et ed (Fin.suc j) = addLast-f32 {m} (λ k → et (Fin.suc k)) ed j

  addLast-f64 : ∀ {m} {t u : Fin (suc m) → Car f64} {d e : Car f64} →
                (∀ i → t i ≡ u i) → d ≡ e →
                ∀ i → addLastT (scalar f64) t d i ≡ addLastVecT (scalar f64) u e i
  addLast-f64 {zero}  et ed Fin.zero    = cong₂ (Sm._+_ f64) (et Fin.zero) ed
  addLast-f64 {suc m} et ed Fin.zero    = et Fin.zero
  addLast-f64 {suc m} et ed (Fin.suc j) = addLast-f64 {m} (λ k → et (Fin.suc k)) ed j

  addLastZ-f32 : ∀ {m Z} {t u : P (ι (suc m) ⊗ Z) → Car f32} {d e : P Z → Car f32} →
                 (∀ p → t p ≡ u p) → (∀ z → d z ≡ e z) →
                 ∀ p → addLastT (tensor Z f32) t d p ≡ addLastVecT (tensor Z f32) u e p
  addLastZ-f32 {zero}  et ed (Fin.zero  , z) = cong₂ (Sm._+_ f32) (et (Fin.zero , z)) (ed z)
  addLastZ-f32 {suc m} et ed (Fin.zero  , z) = et (Fin.zero , z)
  addLastZ-f32 {suc m} et ed (Fin.suc j , z) = addLastZ-f32 {m} (λ { (k , z′) → et (Fin.suc k , z′) }) ed (j , z)

  addLastZ-f64 : ∀ {m Z} {t u : P (ι (suc m) ⊗ Z) → Car f64} {d e : P Z → Car f64} →
                 (∀ p → t p ≡ u p) → (∀ z → d z ≡ e z) →
                 ∀ p → addLastT (tensor Z f64) t d p ≡ addLastVecT (tensor Z f64) u e p
  addLastZ-f64 {zero}  et ed (Fin.zero  , z) = cong₂ (Sm._+_ f64) (et (Fin.zero , z)) (ed z)
  addLastZ-f64 {suc m} et ed (Fin.zero  , z) = et (Fin.zero , z)
  addLastZ-f64 {suc m} et ed (Fin.suc j , z) = addLastZ-f64 {m} (λ { (k , z′) → et (Fin.suc k , z′) }) ed (j , z)

  eq-toCot-addLast : ∀ {m} A {t : ⟦ Tape (suc m) A ⟧ₒ} {u : Vec (TanO (Tape (suc m) A))}
                     {d : ⟦ A ⟧ₒ} {e : Vec (TanO A)} →
                     Eq (TanO (Tape (suc m) A)) (⟦ FEm.toCot (Tape (suc m) A) ⟧ᶠ t) u →
                     Eq (TanO A) (⟦ FEm.toCot A ⟧ᶠ d) e →
                     Eq (TanO (Tape (suc m) A)) (⟦ FEm.toCot (Tape (suc m) A) ⟧ᶠ (addLastO A t d)) (addLastVec A u e)
  eq-toCot-addLast 𝟙                   _         _         = tt
  eq-toCot-addLast (‵ scalar f32)      et        ed        = addLast-f32 et ed
  eq-toCot-addLast (‵ scalar f64)      et        ed        = addLast-f64 et ed
  eq-toCot-addLast (‵ scalar i1)       _         _         = tt
  eq-toCot-addLast (‵ scalar i32)      _         _         = tt
  eq-toCot-addLast (‵ scalar i64)      _         _         = tt
  eq-toCot-addLast (‵ scalar index)    _         _         = tt
  eq-toCot-addLast (‵ tensor Z f32)    et        ed        = addLastZ-f32 et ed
  eq-toCot-addLast (‵ tensor Z f64)    et        ed        = addLastZ-f64 et ed
  eq-toCot-addLast (‵ tensor Z i1)     _         _         = tt
  eq-toCot-addLast (‵ tensor Z i32)    _         _         = tt
  eq-toCot-addLast (‵ tensor Z i64)    _         _         = tt
  eq-toCot-addLast (‵ tensor Z index)  _         _         = tt
  eq-toCot-addLast (A × B)             (e₁ , e₂) (d₁ , d₂) =
    eq-toCot-addLast A e₁ d₁ , eq-toCot-addLast B e₂ d₂

  -- Reverse scan evaluation soundness, generalized over any tape matching scanTape pointwise.
  scanRev-ev-sem : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S)
                   {e : (Q × (X × S)) × lobj (TanO S) F.⇒ lobj (TanO (Q × (X × S)))} →
                   FE.ev (FEm.cot step) ≡ just e →
                   let r = FEm.fromCot (Q × (X × S)) F.∘ e F.∘ F.⟨ F.π₁ , FEm.toCot S F.∘ F.π₂ ⟩ in
                   ∀ p xs s₀ (tape : ⟦ Tape (suc n) S ⟧ₒ) →
                   (∀ i → atTape S tape i ≡ atTape S (scanTape n step (p , xs , s₀)) i) →
                   ∀ dtape (v : Vec (TanO (Tape (suc n) S))) →
                   Eq (TanO (Tape (suc n) S)) (⟦ FEm.toCot (Tape (suc n) S) ⟧ᶠ dtape) v →
                   Eq (TanO (Q × (Tape n X × S)))
                      (⟦ FEm.toCot (Q × (Tape n X × S)) ⟧ᶠ (scanRevTape n r ((p , xs , tape) , dtape)))
                      (scanRevV n step (p , xs , s₀) v)
  scanRev-ev-sem {Q} {X} {S} zero step eq p xs s₀ tape _ dtape v ed =
    eq-toCot-zero Q , eq-toCot-empty X , eq-toCot-at S ed Fin.zero
  scanRev-ev-sem {Q} {X} {S} (suc m) step {e} eq p xs s₀ tape ok dtape v ed =
    let r      = FEm.fromCot (Q × (X × S)) F.∘ e F.∘ F.⟨ F.π₁ , FEm.toCot S F.∘ F.π₂ ⟩
        prevP  = scanTape m step (p , tailTape X xs , s₀)
        sₘ-t   = atTape S tape (inject₁ (fromℕ m))
        sₘ     = headLastTape S prevP
        sₘ≡    = trans (ok (inject₁ (fromℕ m))) (atTape-snoc-inject₁ S prevP _ (fromℕ m))
        xₘ     = headLastTape X xs
        bLast  = headLastTape S dtape
        bLastV = headLastVec S v
        bLastEq = eq-toCot-at S ed (fromℕ (suc m))
        eSem   = subst (FullES.EvSem (FEm.cot step)) eq (FullES.ev-sem (FEm.cot step))
                   (p , (xₘ , sₘ)) (⟦ FEm.toCot S ⟧ᶠ bLast) bLastV bLastEq
        stepEq0 : Eq (TanO (Q × (X × S)))
                     (⟦ FEm.toCot (Q × (X × S)) ⟧ᶠ (⟦ r ⟧ᶠ ((p , (xₘ , sₘ)) , bLast)))
                     (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV)
        stepEq0 = eq-toCot-fromCot (Q × (X × S)) _ _ eSem
        stepEq1 : Eq (TanO (Q × (X × S)))
                     (⟦ FEm.toCot (Q × (X × S)) ⟧ᶠ (⟦ r ⟧ᶠ ((p , (xₘ , sₘ-t)) , bLast)))
                     (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV)
        stepEq1 = subst (λ s′ → Eq (TanO (Q × (X × S)))
                                   (⟦ FEm.toCot (Q × (X × S)) ⟧ᶠ (⟦ r ⟧ᶠ ((p , (xₘ , s′)) , bLast)))
                                   (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV))
                        (sym sₘ≡) stepEq0
        stepEq : Eq (TanO (Q × (X × S)))
                    (⟦ FEm.toCot (Q × (X × S)) ⟧ᶠ (⟦ r ⟧ᴿᶠ ((p , (xₘ , sₘ-t)) , bLast)))
                    (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV)
        stepEq = subst (λ y → Eq (TanO (Q × (X × S)))
                                 (⟦ FEm.toCot (Q × (X × S)) ⟧ᶠ y)
                                 (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV))
                       (sym (ref-eq r ((p , (xₘ , sₘ-t)) , bLast))) stepEq1
        res    = ⟦ r ⟧ᴿᶠ ((p , (xₘ , sₘ-t)) , bLast)
        dtape′ = addLastO S (tailTape S dtape) (proj₂ (proj₂ res))
        v′     = addLastVec S (tailVec S v) (proj₂ (proj₂ (FullAdj.Sem.⟦ FEm.cot step ⟧ˡ (p , (xₘ , sₘ)) bLastV)))
        ed′    = eq-toCot-addLast S (eq-toCot-tail S ed) (proj₂ (proj₂ stepEq))
        ok′    = λ j → trans (atTape-tail S tape j) (trans (ok (inject₁ j)) (atTape-snoc-inject₁ S prevP _ j))
        ih     = scanRev-ev-sem m step eq p (tailTape X xs) s₀ (tailTape S tape) ok′ dtape′ v′ ed′
    in eq-toCot-plus Q (proj₁ ih) (proj₁ stepEq)
     , eq-toCot-snoc X (proj₁ (proj₂ ih)) (proj₁ (proj₂ stepEq))
     , proj₂ (proj₂ ih)

------------------------------------------------------------------------
-- Evaluation soundness for all generators and terms

private
  ev-bind : ∀ {Γ X Y} (t : Lin Γ X Y) {a} {A : Set a}
            (m : Maybe A) (k : A → Maybe (Γ × lobj X ⇒ lobj Y)) →
            (∀ x → m ≡ just x → EvSem t (k x)) → EvSem t (m >>= k)
  ev-bind t nothing  k _  = tt
  ev-bind t (just x) k pk = pk x refl

evΛ-sem : ∀ {P X Y Γ} (l : ΛΣˢ P X Y) (p : Γ ⇒ P) → EvSem (lgen l p) (evΛ l p)
evΛ-sem {Y = Y} (inj₁ l) p =
  ev-bind (lgen (inj₁ l) p) (FE.evΛ l F.id) (λ e → just (embedFull e ∘ ⟨ p ∘ π₁ , π₂ ⟩)) λ e eq x v′ v ev′ →
    subst (λ y → Eq Y y (FullAdj.⟦ l ⟧ᴸ (⟦ p ⟧ˢ x) v))
          (sym (embedFull-sem e (⟦ p ⟧ˢ x , v′)))
          (subst (FullES.EvSem (FLC.lgen l F.id)) eq (FullES.evΛ-sem l F.id)
                 (⟦ p ⟧ˢ x) v′ v ev′)
  where import Syntax.Lin.Core Σ FL.ΛFSig as FLC
evΛ-sem (inj₂ (lscanFwd n step)) p = tt
evΛ-sem (inj₂ (lscanRev n {Q} {X} {S} step)) p =
  ev-bind (lgen (inj₂ (lscanRev n step)) p) (FEm.Rᵉ step) _ λ r eqR x v′ v ev′ →
    let inv = FEC.bindInv (FE.ev (FEm.cot step))
                (λ e → FEm.fromCot (Q × (X × S)) F.∘ e F.∘ F.⟨ F.π₁ , FEm.toCot S F.∘ F.π₂ ⟩) eqR
        e   = proj₁ inv
        eqE = proj₁ (proj₂ inv)
        eqr = proj₂ (proj₂ inv)
        px  = ⟦ p ⟧ˢ x
        p′  = proj₁ px
        xs  = proj₁ (proj₂ px)
        s₀′ = proj₂ (proj₂ px)
        dtape = ⟦ embedFull (FEm.fromCot (Tape (suc n) S)) ⟧ˢ v′
        dtEq  = subst (λ y → Eq (TanO (Tape (suc n) S)) (⟦ FEm.toCot (Tape (suc n) S) ⟧ᶠ y) v)
                      (sym (embedFull-sem (FEm.fromCot (Tape (suc n) S)) v′))
                      (eq-toCot-fromCot (Tape (suc n) S) v′ v ev′)
        revOut = scanRevTape n r ((p′ , xs , scanTape n step px) , dtape)
    in subst (λ y → Eq (TanO (Q × (Tape n X × S))) y (scanRevV n step px v))
             (sym (embedFull-sem (FEm.toCot (Q × (Tape n X × S))) revOut))
             (subst (λ r′ → Eq (TanO (Q × (Tape n X × S)))
                               (⟦ FEm.toCot (Q × (Tape n X × S)) ⟧ᶠ (scanRevTape n r′ ((p′ , xs , scanTape n step px) , dtape)))
                               (scanRevV n step px v))
                    eqr
                    (scanRev-ev-sem n step eqE p′ xs s₀′ (scanTape n step px) (λ _ → refl) dtape v dtEq))

ev-sem : ∀ {Γ X Y} (t : Lin Γ X Y) → EvSem t (ev t)
ev-sem idˡ        x v′ v ev′ = ev′
ev-sem (g ∘ˡ f)   =
  ev-bind (g ∘ˡ f) (ev f) _ λ f′ eqf →
  ev-bind (g ∘ˡ f) (ev g) _ λ g′ eqg x v′ v ev′ →
    subst (EvSem g) eqg (ev-sem g) x (⟦ f′ ⟧ˢ (x , v′)) (Sem.⟦ f ⟧ˡ x v)
          (subst (EvSem f) eqf (ev-sem f) x v′ v ev′)
ev-sem {Y = Y} 0ˡ x v′ v ev′ =
  subst (λ y → Eq Y y (zeroV Y)) (sym (embedFull-sem (FE.zeroO Y) tt)) (FullES.eq-zero Y tt)
ev-sem {Y = Y} (f +ˡ g) =
  ev-bind (f +ˡ g) (ev f) _ λ f′ eqf →
  ev-bind (f +ˡ g) (ev g) _ λ g′ eqg x v′ v ev′ →
    subst (λ y → Eq Y y (plusV Y (Sem.⟦ f ⟧ˡ x v) (Sem.⟦ g ⟧ˡ x v)))
          (sym (embedFull-sem (FE.plusO Y) (⟦ f′ ⟧ˢ (x , v′) , ⟦ g′ ⟧ˢ (x , v′))))
          (FullES.eq-plus Y (subst (EvSem f) eqf (ev-sem f) x v′ v ev′)
                            (subst (EvSem g) eqg (ev-sem g) x v′ v ev′))
ev-sem π₁ˡ        x (v₁′ , _) (v₁ , _) (e₁ , _) = e₁
ev-sem π₂ˡ        x (_ , v₂′) (_ , v₂) (_ , e₂) = e₂
ev-sem ⟨ f , g ⟩ˡ =
  ev-bind ⟨ f , g ⟩ˡ (ev f) _ λ f′ eqf →
  ev-bind ⟨ f , g ⟩ˡ (ev g) _ λ g′ eqg x v′ v ev′ →
    subst (EvSem f) eqf (ev-sem f) x v′ v ev′ , subst (EvSem g) eqg (ev-sem g) x v′ v ev′
ev-sem {Y = Y} [ f , g ]ˡ =
  ev-bind [ f , g ]ˡ (ev f) _ λ f′ eqf →
  ev-bind [ f , g ]ˡ (ev g) _ λ g′ eqg x (v₁′ , v₂′) (v₁ , v₂) (e₁ , e₂) →
    subst (λ y → Eq Y y (plusV Y (Sem.⟦ f ⟧ˡ x v₁) (Sem.⟦ g ⟧ˡ x v₂)))
          (sym (embedFull-sem (FE.plusO Y) (⟦ f′ ⟧ˢ (x , v₁′) , ⟦ g′ ⟧ˢ (x , v₂′))))
          (FullES.eq-plus Y (subst (EvSem f) eqf (ev-sem f) x v₁′ v₁ e₁)
                            (subst (EvSem g) eqg (ev-sem g) x v₂′ v₂ e₂))
ev-sem (lgen l p) = evΛ-sem l p
