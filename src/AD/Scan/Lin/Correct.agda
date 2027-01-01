{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode through `AD.Scan.Lin` agrees with the semantic
-- derivative `T` of `AD.Scan.Semantics`:
--
--   T-rel : Rel A v u → Rel B (T f x v) (Sem.⟦ tan f ⟧ˡ x u)
--
-- `Full` generators delegate to `AD.Full.Lin.Correct` via
-- `Syntax.Lin.SubstSem`; `scan` is proved by induction on `n`.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.Correct {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Fin.Base as Fin using (Fin; zero; suc; inject₁; fromℕ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; cong)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; f32; f64; i1; i32; i64; index)
open import AD.Tan using (TanO)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; TapeTy)
import Syntax.Free Σ as F
open import Syntax.Free Σˢ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
import AD.Full.Lin as FL
open import AD.Scan.Lin
open import AD.Scan.Semantics Rs ops cops s₀ law
  using (⟦_⟧ᴳ; Tᴳ; Tscan; zeroO; atTape; mkTape; tailTape; headLastTape; snocTape; snocFin; scanTape; module M)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
import AD.Full.Lin.Adjoint Rs ops cops s₀ law as FullAdj
import AD.Full.Lin.Correct Rs ops cops s₀ law as FullCorr
open import AD.Scan.Lin.Adjoint Rs ops cops s₀ law using (⟦_⟧ᴸ; Defᴸ; scanFwdV; module Sem)
open import AD.Scan.Lin.TapeVec Rs ops s₀ law
  using (atVec; mkVec; tailVec; headLastVec; snocVec; snocF)
open import AD.Linalg.Lin.Correct Rs ops s₀ law using (Rel)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; zeroV)
open M using (T)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴹ)
import Syntax.Lin.SubstSem Σ Σˢ FL.ΛF ΛΣˢ Emb.hF Emb.kF K space ⟦_⟧ᵀ as SF

------------------------------------------------------------------------
-- Rel compatibility with zeroO and Tape operations

private
  rel-zero : ∀ A → Rel A (zeroO A) (zeroV (TanO A))
  rel-zero 𝟙                   = tt
  rel-zero (‵ scalar f32)      = λ _ → refl
  rel-zero (‵ scalar f64)      = λ _ → refl
  rel-zero (‵ scalar i1)       = λ ()
  rel-zero (‵ scalar i32)      = λ ()
  rel-zero (‵ scalar i64)      = λ ()
  rel-zero (‵ scalar index)    = λ ()
  rel-zero (‵ tensor Z f32)    = λ _ _ → refl
  rel-zero (‵ tensor Z f64)    = λ _ _ → refl
  rel-zero (‵ tensor Z i1)     = λ ()
  rel-zero (‵ tensor Z i32)    = λ ()
  rel-zero (‵ tensor Z i64)    = λ ()
  rel-zero (‵ tensor Z index)  = λ ()
  rel-zero (A × B)             = rel-zero A , rel-zero B

  rel-atTape : ∀ {n} A {x u} → Rel (Tape n A) x u → ∀ i → Rel A (atTape A x i) (atVec A u i)
  rel-atTape 𝟙                   _         _ = tt
  rel-atTape (‵ scalar f32)      r         i = λ fl → r fl i
  rel-atTape (‵ scalar f64)      r         i = λ fl → r fl i
  rel-atTape (‵ scalar i1)       _         _ = λ ()
  rel-atTape (‵ scalar i32)      _         _ = λ ()
  rel-atTape (‵ scalar i64)      _         _ = λ ()
  rel-atTape (‵ scalar index)    _         _ = λ ()
  rel-atTape (‵ tensor Z f32)    r         i = λ fl z → r fl (i , z)
  rel-atTape (‵ tensor Z f64)    r         i = λ fl z → r fl (i , z)
  rel-atTape (‵ tensor Z i1)     _         _ = λ ()
  rel-atTape (‵ tensor Z i32)    _         _ = λ ()
  rel-atTape (‵ tensor Z i64)    _         _ = λ ()
  rel-atTape (‵ tensor Z index)  _         _ = λ ()
  rel-atTape (A × B)             (r₁ , r₂) i = rel-atTape A r₁ i , rel-atTape B r₂ i

  rel-tail : ∀ {m} A {x u} → Rel (Tape (suc m) A) x u → Rel (Tape m A) (tailTape A x) (tailVec A u)
  rel-tail 𝟙                   _         = tt
  rel-tail (‵ scalar f32)      r         = λ fl j → r fl (inject₁ j)
  rel-tail (‵ scalar f64)      r         = λ fl j → r fl (inject₁ j)
  rel-tail (‵ scalar i1)       _         = λ ()
  rel-tail (‵ scalar i32)      _         = λ ()
  rel-tail (‵ scalar i64)      _         = λ ()
  rel-tail (‵ scalar index)    _         = λ ()
  rel-tail (‵ tensor Z f32)    r         = λ fl → λ { (j , z) → r fl (inject₁ j , z) }
  rel-tail (‵ tensor Z f64)    r         = λ fl → λ { (j , z) → r fl (inject₁ j , z) }
  rel-tail (‵ tensor Z i1)     _         = λ ()
  rel-tail (‵ tensor Z i32)    _         = λ ()
  rel-tail (‵ tensor Z i64)    _         = λ ()
  rel-tail (‵ tensor Z index)  _         = λ ()
  rel-tail (A × B)             (r₁ , r₂) = rel-tail A r₁ , rel-tail B r₂

  snocFin-cong : ∀ {a} {B : Set a} {m} {f g : Fin m → B} {x y : B} →
                 (∀ i → f i ≡ g i) → x ≡ y → ∀ i → snocFin f x i ≡ snocF g y i
  snocFin-cong {m = zero}  _  ex Fin.zero    = ex
  snocFin-cong {m = suc _} ef _  Fin.zero    = ef Fin.zero
  snocFin-cong {m = suc _} ef ex (Fin.suc i) = snocFin-cong (λ j → ef (Fin.suc j)) ex i

  snocFin-congZ : ∀ {a b} {Z : Set a} {B : Set b} {m}
                  {f g : Fin m → Z → B} {x y : Z → B} →
                  (∀ j z → f j z ≡ g j z) → (∀ z → x z ≡ y z) →
                  ∀ i z → snocFin f x i z ≡ snocF g y i z
  snocFin-congZ {m = zero}  _  ex Fin.zero    z = ex z
  snocFin-congZ {m = suc _} ef _  Fin.zero    z = ef Fin.zero z
  snocFin-congZ {m = suc _} ef ex (Fin.suc i) z =
    snocFin-congZ (λ j z′ → ef (Fin.suc j) z′) ex i z

  rel-snoc : ∀ {m} A {t u x y} → Rel (Tape m A) t u → Rel A x y →
             Rel (Tape (suc m) A) (snocTape A t x) (snocVec A u y)
  rel-snoc 𝟙                   _         _         = tt
  rel-snoc (‵ scalar f32)      rt        rx        = λ fl i → snocFin-cong (rt fl) (rx fl) i
  rel-snoc (‵ scalar f64)      rt        rx        = λ fl i → snocFin-cong (rt fl) (rx fl) i
  rel-snoc (‵ scalar i1)       _         _         = λ ()
  rel-snoc (‵ scalar i32)      _         _         = λ ()
  rel-snoc (‵ scalar i64)      _         _         = λ ()
  rel-snoc (‵ scalar index)    _         _         = λ ()
  rel-snoc (‵ tensor Z f32)    rt        rx        = λ fl → λ { (i , z) →
    snocFin-congZ (λ j z′ → rt fl (j , z′)) (rx fl) i z }
  rel-snoc (‵ tensor Z f64)    rt        rx        = λ fl → λ { (i , z) →
    snocFin-congZ (λ j z′ → rt fl (j , z′)) (rx fl) i z }
  rel-snoc (‵ tensor Z i1)     _         _         = λ ()
  rel-snoc (‵ tensor Z i32)    _         _         = λ ()
  rel-snoc (‵ tensor Z i64)    _         _         = λ ()
  rel-snoc (‵ tensor Z index)  _         _         = λ ()
  rel-snoc (A × B)             (rt₁ , rt₂) (rx₁ , rx₂) = rel-snoc A rt₁ rx₁ , rel-snoc B rt₂ rx₂

  rel-mkSingle : ∀ A {x y} → Rel A x y →
                 Rel (Tape (suc zero) A) (mkTape A (λ _ → x)) (snocVec A (mkVec A (λ ())) y)
  rel-mkSingle 𝟙                   _         = tt
  rel-mkSingle (‵ scalar f32)      r         = λ fl → λ { Fin.zero → r fl }
  rel-mkSingle (‵ scalar f64)      r         = λ fl → λ { Fin.zero → r fl }
  rel-mkSingle (‵ scalar i1)       _         = λ ()
  rel-mkSingle (‵ scalar i32)      _         = λ ()
  rel-mkSingle (‵ scalar i64)      _         = λ ()
  rel-mkSingle (‵ scalar index)    _         = λ ()
  rel-mkSingle (‵ tensor Z f32)    r         = λ fl → λ { (Fin.zero , z) → r fl z }
  rel-mkSingle (‵ tensor Z f64)    r         = λ fl → λ { (Fin.zero , z) → r fl z }
  rel-mkSingle (‵ tensor Z i1)     _         = λ ()
  rel-mkSingle (‵ tensor Z i32)    _         = λ ()
  rel-mkSingle (‵ tensor Z i64)    _         = λ ()
  rel-mkSingle (‵ tensor Z index)  _         = λ ()
  rel-mkSingle (A × B)             (r₁ , r₂) = rel-mkSingle A r₁ , rel-mkSingle B r₂

  Tscan-rel : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) x v u →
              Rel (Q × (Tape n X × S)) v u →
              Rel (Tape (suc n) S) (Tscan n step x v) (scanFwdV n step x u)
  Tscan-rel {S = S} zero step _ (_ , _ , ds₀) (_ , _ , u₀) (_ , _ , r₀) =
    rel-mkSingle S r₀
  Tscan-rel {X = X} {S = S} (suc m) step (p , xs , s₀) (dp , dxs , ds₀) (up , uxs , us₀) (rp , rxs , rs₀) =
    let ih    = Tscan-rel m step (p , tailTape X xs , s₀) (dp , tailTape X dxs , ds₀)
                          (up , tailVec X uxs , us₀) (rp , rel-tail X rxs , rs₀)
        rLast = FullCorr.T-rel step _ _ _ (rp , rel-atTape X rxs (fromℕ m) , rel-atTape S ih (fromℕ m))
    in rel-snoc S ih rLast

------------------------------------------------------------------------
-- Every generator and morphism of Σˢ

Tᴳ-rel : ∀ {A B} (σ : Σˢ A B) (x v : ⟦ A ⟧ₒ) (u : Vec (TanO A)) →
         Rel A v u → Rel B (Tᴳ σ x v) (Sem.⟦ Dᴸ σ ⟧ˡ x u)
Tᴳ-rel {B = B} (inj₁ σ) x v u r =
  subst (Rel B _)
    (sym (SF.embL-sem FullSem.⟦_⟧ᴳ FullAdj.⟦_⟧ᴸ FullAdj.Defᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ
            (λ _ _ → refl) (λ _ _ _ → refl) (FL.Dᴸ σ) x u))
    (FullCorr.Tᴳ-rel σ x v u r)
Tᴳ-rel (inj₂ (scan n step)) x v u r = Tscan-rel n step x v u r
Tᴳ-rel (inj₂ (scanRev n {Q} {X} {S} r′)) _ _ _ _ = rel-zero (Q × (Tape n X × S))

T-rel : ∀ {A B} (f : A ⇒ B) (x v : ⟦ A ⟧ₒ) (u : Vec (TanO A)) →
        Rel A v u → Rel B (T f x v) (Sem.⟦ tan f ⟧ˡ x u)
T-rel id                x v u r = r
T-rel (_∘_ {C = C} g f) x v u r =
  subst (Rel C _) (sym (Sem.reindex-sem f (tan g) x (Sem.⟦ tan f ⟧ˡ x u)))
        (T-rel g (⟦ f ⟧ᴹ x) (T f x v) (Sem.⟦ tan f ⟧ˡ x u) (T-rel f x v u r))
T-rel (gen σ)           x v u r = Tᴳ-rel σ x v u r
T-rel !                 x v u r = tt
T-rel π₁                x (v₁ , _) (u₁ , _) (r₁ , _) = r₁
T-rel π₂                x (_ , v₂) (_ , u₂) (_ , r₂) = r₂
T-rel ⟨ f , g ⟩         x v u r = T-rel f x v u r , T-rel g x v u r
