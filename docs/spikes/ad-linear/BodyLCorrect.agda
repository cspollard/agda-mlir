{-# OPTIONS --without-K --safe #-}

-- Spike 0c, semantic part: for every f over scalar Body,
--   ⟦ D f ⟧ (zip x v)  ≡  zip (⟦ f ⟧ x) (⟦ ev (tan f) ⟧ (x , v)),
-- by induction on f, given the per-generator case.
open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty
open import Signature.Real using (Body; RealOps)
import Syntax.Free Body as FB

module BodyLCorrect {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R)
  (zeroTen : ∀ P s → 𝟙 FB.⇒ ‵ tensor P s) where

open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)

open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (module Reference; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Syntax.Free Body as F hiding (Δ)
import AD.Forward Body Body as Fwd
open import AD.Forward.Body.Syntax using (Dᴳ; bodyD)
open import LObj
open import BodyL R ops zeroTen
open Reference R ops using (⟦_⟧; ⟦_⟧ᴳ; ⟦_⟧ₒ)

private
  variable
    Γ Θ A B : Obj
    X Y : LObj Ty

zip : ∀ A → ⟦ A ⟧ₒ → ⟦ lobj (Tan A) ⟧ₒ → ⟦ Fwd.Bun A ⟧ₒ
zip 𝟙       x v = tt
zip (‵ t)   x v = x , v
zip (A × B) x v = zip A (proj₁ x) (proj₁ v) , zip B (proj₂ x) (proj₂ v)

-- Evaluation at a direction commutes with reindexing.
ev-reindex : ∀ {Γ Θ X Y} (h : Γ ⇒ Θ) (t : Lin Θ X Y) (x : ⟦ Γ ⟧ₒ) (v : ⟦ lobj X ⟧ₒ) →
             ⟦ ev (reindex h t) ⟧ (x , v) ≡ ⟦ ev t ⟧ (⟦ h ⟧ x , v)
ev-reindex h idˡ         x v = refl
ev-reindex h (g ∘ˡ f)    x v =
  trans (ev-reindex h g x _) (cong (λ w → ⟦ ev g ⟧ (⟦ h ⟧ x , w)) (ev-reindex h f x v))
ev-reindex h 0ˡ          x v = refl
ev-reindex {Y = Y} h (f +ˡ g)    x v =
  cong₂ (λ a b → ⟦ plusO Y ⟧ (a , b)) (ev-reindex h f x v) (ev-reindex h g x v)
ev-reindex h π₁ˡ         x v = refl
ev-reindex h π₂ˡ         x v = refl
ev-reindex h ⟨ f , g ⟩ˡ  x v = cong₂ _,_ (ev-reindex h f x v) (ev-reindex h g x v)
ev-reindex {Y = Y} h [ f , g ]ˡ  x v =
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

-- The generators: the bundle rule agrees with the linear rule.
Dᴳ-ok : ∀ {A B} (σ : Body A B) (x : ⟦ A ⟧ₒ) (v : ⟦ lobj (Tan A) ⟧ₒ) →
        ⟦ Dᴳ σ ⟧ (zip A x v) ≡ zip B (⟦ σ ⟧ᴳ x) (⟦ ev (Dᴸ σ) ⟧ (x , v))
Dᴳ-ok (inj₁ (add s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (const s n)) x       v       = refl
Dᴳ-ok (inj₂ (sub s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (div s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (max s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (ge s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (exp s))     x       v       = refl
Dᴳ-ok (inj₂ (log s))     x       v       = refl
Dᴳ-ok (inj₂ (sqrt s))    x       v       = refl
Dᴳ-ok (inj₂ (sin s))     x       v       = refl
Dᴳ-ok (inj₂ (cos s))     x       v       = refl
Dᴳ-ok (inj₂ (xori s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shrui s))   (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shli s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (remui s))   (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (uitofp s t)) x      v       = refl

-- The theorem: E ∘ D⃗ agrees with D up to zip.
D≡E : ∀ {A B} (f : A ⇒ B) (x : ⟦ A ⟧ₒ) (v : ⟦ lobj (Tan A) ⟧ₒ) →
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
