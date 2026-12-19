{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The scalar fragment (AD.Body.Lin.Scalar) is closed under the smart
-- constructors of Syntax.Lin.Simplify and under the simplifying
-- dagger `_ᵀˢ`: every rule rebuilds a term from objects the term it
-- replaces already had, so `okT` survives.  The lemmas follow the
-- structure of the constructors case by case.
------------------------------------------------------------------------

module AD.Body.Lin.ScalarS where

open import Data.Bool.Base using (Bool; true; false) renaming (T to True)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Signature.Real using (Body)
open import AD.Body.Lin
open import AD.Body.Lin.Scalar
open import Syntax.Lin.Core Body ΛBSig
import Syntax.Lin.Simplify Body ΛBSig as Simp
open Simp using (Zero?; zero; nonzero; zero?; IsPair; pair; nopair; isPair?; isAtom; isCheap;
                 plusZ; plusN; plusP; plusA; compZ; compN; compR; compRC; injP; compC; projN₁; projN₂; injN; copN; copA;
                 projC₁; projC₂; atomC₁; atomC₂; pairZ; copairZ)
open Simp.Transposeˢ Λᵀ using (_ᵀˢ)

private
  variable
    Γ Θ : Obj
    X Y Z W : LObj Ty

-- A record, so that the term is recovered from a proof by unification.
record Ok (t : Lin Γ X Y) : Set where
  constructor ok
  field un : True (okT t)

srcOk : (t : Lin Γ X Y) → Ok t → True (sc X)
srcOk t (ok o) = okT-src t o

tgtOk : (t : Lin Γ X Y) → Ok t → True (sc Y)
tgtOk t (ok o) = okT-tgt t o

strOk : (t : Lin Γ X Y) → Ok t → True (okS t)
strOk t (ok o) = okT-str t o

------------------------------------------------------------------------
-- Building and taking apart

mk : (t : Lin Γ X Y) → True (sc X) → True (sc Y) → True (okS t) → Ok t
mk t x y s = ok (mkT t x y s)

ok-id : True (sc X) → Ok (idˡ {Γ = Γ} {X = X})
ok-id x = mk idˡ x x tt

ok-zero : True (sc X) → True (sc Y) → Ok (0ˡ {Γ = Γ} {X = X} {Y = Y})
ok-zero x y = mk 0ˡ x y tt

ok-π₁ : True (sc (X ⊕ˡ Y)) → Ok (π₁ˡ {Γ = Γ} {X = X} {Y = Y})
ok-π₁ {X = X} s = mk π₁ˡ s (&-fst {sc X} s) tt

ok-π₂ : True (sc (X ⊕ˡ Y)) → Ok (π₂ˡ {Γ = Γ} {X = X} {Y = Y})
ok-π₂ {X = X} s = mk π₂ˡ s (&-snd {sc X} s) tt

ok-comp : (f : Lin Γ Y Z) (g : Lin Γ X Y) → Ok f → Ok g → Ok (f ∘ˡ g)
ok-comp f g of og = mk (f ∘ˡ g) (srcOk g og) (tgtOk f of) (&-intro (Ok.un of) (Ok.un og))

ok-plus : (f g : Lin Γ X Y) → Ok f → Ok g → Ok (f +ˡ g)
ok-plus f g of og = mk (f +ˡ g) (srcOk f of) (tgtOk f of) (&-intro (Ok.un of) (Ok.un og))

ok-pair : (f : Lin Γ X Y) (g : Lin Γ X Z) → Ok f → Ok g → Ok ⟨ f , g ⟩ˡ
ok-pair f g of og =
  mk ⟨ f , g ⟩ˡ (srcOk f of) (&-intro (tgtOk f of) (tgtOk g og)) (&-intro (Ok.un of) (Ok.un og))

ok-copair : (f : Lin Γ X Z) (g : Lin Γ Y Z) → Ok f → Ok g → Ok [ f , g ]ˡ
ok-copair f g of og =
  mk [ f , g ]ˡ (&-intro (srcOk f of) (srcOk g og)) (tgtOk f of) (&-intro (Ok.un of) (Ok.un og))

comp-fst : (f : Lin Γ Y Z) (g : Lin Γ X Y) → Ok (f ∘ˡ g) → Ok f
comp-fst f g o = ok (&-fst {okT f} (strOk (f ∘ˡ g) o))

comp-snd : (f : Lin Γ Y Z) (g : Lin Γ X Y) → Ok (f ∘ˡ g) → Ok g
comp-snd f g o = ok (&-snd {okT f} (strOk (f ∘ˡ g) o))

pair-fst : (f : Lin Γ X Y) (g : Lin Γ X Z) → Ok ⟨ f , g ⟩ˡ → Ok f
pair-fst f g o = ok (&-fst {okT f} (strOk ⟨ f , g ⟩ˡ o))

pair-snd : (f : Lin Γ X Y) (g : Lin Γ X Z) → Ok ⟨ f , g ⟩ˡ → Ok g
pair-snd f g o = ok (&-snd {okT f} (strOk ⟨ f , g ⟩ˡ o))

plus-fst : (f g : Lin Γ X Y) → Ok (f +ˡ g) → Ok f
plus-fst f g o = ok (&-fst {okT f} (strOk (f +ˡ g) o))

plus-snd : (f g : Lin Γ X Y) → Ok (f +ˡ g) → Ok g
plus-snd f g o = ok (&-snd {okT f} (strOk (f +ˡ g) o))

copair-fst : (f : Lin Γ X Z) (g : Lin Γ Y Z) → Ok [ f , g ]ˡ → Ok f
copair-fst f g o = ok (&-fst {okT f} (strOk [ f , g ]ˡ o))

copair-snd : (f : Lin Γ X Z) (g : Lin Γ Y Z) → Ok [ f , g ]ˡ → Ok g
copair-snd f g o = ok (&-snd {okT f} (strOk [ f , g ]ˡ o))

pair-tgt₁ : (f : Lin Γ X Y) (g : Lin Γ X Z) → Ok ⟨ f , g ⟩ˡ → True (sc Y)
pair-tgt₁ f g o = tgtOk f (pair-fst f g o)

pair-tgt₂ : (f : Lin Γ X Y) (g : Lin Γ X Z) → Ok ⟨ f , g ⟩ˡ → True (sc Z)
pair-tgt₂ f g o = tgtOk g (pair-snd f g o)

------------------------------------------------------------------------
-- The smart constructors

mutual
  ok-plusZ : {f g : Lin Γ X Y} (vf : Zero? f) (vg : Zero? g) → Ok f → Ok g → Ok (plusZ vf vg)
  ok-plusZ (zero refl) _            of og = og
  ok-plusZ nonzero     (zero refl)  of og = of
  ok-plusZ {f = f} {g} nonzero nonzero of og = ok-plusN f g of og

  ok-plusN : (f g : Lin Γ X Y) → Ok f → Ok g → Ok (plusN f g)
  ok-plusN idˡ         g of og = ok-plus _ g of og
  ok-plusN (f ∘ˡ h)    g of og = ok-plus _ g of og
  ok-plusN 0ˡ          g of og = ok-plus _ g of og
  ok-plusN (f +ˡ h)    g of og = ok-plus _ g of og
  ok-plusN π₁ˡ         g of og = ok-plus _ g of og
  ok-plusN π₂ˡ         g of og = ok-plus _ g of og
  ok-plusN ⟨ a , b ⟩ˡ  g of og = ok-plusP a b g (isPair? g) of og
  ok-plusN [ f , h ]ˡ  g of og = ok-plus _ g of og
  ok-plusN (lgen l p)  g of og = ok-plus _ g of og

  ok-plusP : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ˡ Z)) (v : IsPair g) →
             Ok ⟨ a , b ⟩ˡ → Ok g → Ok (plusP a b g v)
  ok-plusP a b g (pair c d refl) oab ocd =
    ok-pair _ _ (ok-plusZ (zero? a) (zero? c) (pair-fst a b oab) (pair-fst c d ocd))
                (ok-plusZ (zero? b) (zero? d) (pair-snd a b oab) (pair-snd c d ocd))
  ok-plusP a b g nopair oab og = ok-plusA a b g (isCheap g) oab og

  ok-plusA : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ˡ Z)) (t : Bool) →
             Ok ⟨ a , b ⟩ˡ → Ok g → Ok (plusA a b g t)
  ok-plusA a b g true oab og =
    ok-pair _ _ (ok-plusZ (zero? a) (zero? (π₁ˡ ∘ˡ g)) (pair-fst a b oab) o₁)
                (ok-plusZ (zero? b) (zero? (π₂ˡ ∘ˡ g)) (pair-snd a b oab) o₂)
    where
      s = tgtOk g og
      o₁ = ok-comp π₁ˡ g (ok-π₁ s) og
      o₂ = ok-comp π₂ˡ g (ok-π₂ s) og
  ok-plusA a b g false oab og = ok-plus _ g oab og

mutual
  ok-compN : (f : Lin Γ Y Z) (g : Lin Γ X Y) → Ok f → Ok g → Ok (compN f g)
  ok-compN idˡ         g of og = og
  ok-compN π₁ˡ         g of og = ok-projN₁ g (isPair? g) og
  ok-compN π₂ˡ         g of og = ok-projN₂ g (isPair? g) og
  ok-compN ⟨ a , b ⟩ˡ  g of og = ok-injN a b g (zero? a) (zero? b) of og
  ok-compN [ a , b ]ˡ  g of og = ok-copN a b g (isPair? g) of og
  ok-compN (f ∘ˡ h)    g of og = ok-compC f h g of og
  ok-compN 0ˡ          g of og = ok-comp _ g of og
  ok-compN (f +ˡ h)    g of og = ok-comp _ g of og
  ok-compN (lgen l p)  g of og = ok-comp _ g of og

  ok-projN₁ : (g : Lin Γ X (Y ⊕ˡ Z)) (v : IsPair g) → Ok g → Ok (projN₁ g v)
  ok-projN₁ g (pair a b refl) og = pair-fst a b og
  ok-projN₁ g nopair          og = ok-comp π₁ˡ g (ok-π₁ (tgtOk g og)) og

  ok-projN₂ : (g : Lin Γ X (Y ⊕ˡ Z)) (v : IsPair g) → Ok g → Ok (projN₂ g v)
  ok-projN₂ g (pair a b refl) og = pair-snd a b og
  ok-projN₂ g nopair          og = ok-comp π₂ˡ g (ok-π₂ (tgtOk g og)) og

  ok-injN : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) (va : Zero? a) (vb : Zero? b) →
            Ok ⟨ a , b ⟩ˡ → Ok g → Ok (injN a b g va vb)
  ok-injN a b g va (zero refl) oab og =
    ok-pair _ _ (ok-compN a g (pair-fst a _ oab) og) (ok-zero (srcOk g og) (pair-tgt₂ a _ oab))
  ok-injN a b g (zero refl) nonzero oab og =
    ok-pair _ _ (ok-zero (srcOk g og) (pair-tgt₁ _ b oab)) (ok-compN b g (pair-snd _ b oab) og)
  ok-injN a b g nonzero nonzero oab og = ok-injP a b g (isCheap g) oab og

  ok-injP : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) (t : Bool) →
            Ok ⟨ a , b ⟩ˡ → Ok g → Ok (injP a b g t)
  ok-injP a b g true  oab og =
    ok-pair _ _ (ok-compN a g (pair-fst a b oab) og) (ok-compN b g (pair-snd a b oab) og)
  ok-injP a b g false oab og = ok-comp ⟨ a , b ⟩ˡ g oab og

  ok-copN : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ˡ W)) (v : IsPair g) →
            Ok [ a , b ]ˡ → Ok g → Ok (copN a b g v)
  ok-copN a b g (pair c d refl) oab ocd =
    ok-plusZ (zero? (compN a c)) (zero? (compN b d))
             (ok-compN a c (copair-fst a b oab) (pair-fst c d ocd))
             (ok-compN b d (copair-snd a b oab) (pair-snd c d ocd))
  ok-copN a b g nopair oab og = ok-copA a b g (isCheap g) oab og

  ok-copA : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ˡ W)) (t : Bool) →
            Ok [ a , b ]ˡ → Ok g → Ok (copA a b g t)
  ok-copA a b g true oab og =
    ok-plusZ (zero? (compN a (π₁ˡ ∘ˡ g))) (zero? (compN b (π₂ˡ ∘ˡ g)))
             (ok-compN a (π₁ˡ ∘ˡ g) (copair-fst a b oab) (ok-comp π₁ˡ g (ok-π₁ s) og))
             (ok-compN b (π₂ˡ ∘ˡ g) (copair-snd a b oab) (ok-comp π₂ˡ g (ok-π₂ s) og))
    where s = tgtOk g og
  ok-copA a b g false oab og = ok-comp _ g oab og

  ok-compC : (f : Lin Γ Y Z) (h : Lin Γ W Y) (g : Lin Γ X W) →
             Ok (f ∘ˡ h) → Ok g → Ok (compC f h g)
  ok-compC f idˡ         g ofh og = ok-comp _ g ofh og
  ok-compC f (h ∘ˡ h′)   g ofh og = ok-comp _ g ofh og
  ok-compC f 0ˡ          g ofh og = ok-comp _ g ofh og
  ok-compC f (h +ˡ h′)   g ofh og = ok-comp _ g ofh og
  ok-compC f π₁ˡ         g ofh og = ok-projC₁ f g (isPair? g) ofh og
  ok-compC f π₂ˡ         g ofh og = ok-projC₂ f g (isPair? g) ofh og
  ok-compC f ⟨ a , b ⟩ˡ  g ofh og = ok-comp _ g ofh og
  ok-compC f [ a , b ]ˡ  g ofh og = ok-comp _ g ofh og
  ok-compC f (lgen l p)  g ofh og = ok-comp _ g ofh og

  ok-projC₁ : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ˡ W)) (v : IsPair g) →
              Ok (f ∘ˡ π₁ˡ) → Ok g → Ok (projC₁ f g v)
  ok-projC₁ f g (pair a b refl) ofh og = ok-compN f a (comp-fst f π₁ˡ ofh) (pair-fst a b og)
  ok-projC₁ f g nopair          ofh og = ok-atomC₁ f g (isCheap g) ofh og

  ok-atomC₁ : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ˡ W)) (t : Bool) →
              Ok (f ∘ˡ π₁ˡ) → Ok g → Ok (atomC₁ f g t)
  ok-atomC₁ f g true  ofh og =
    ok-compN f (π₁ˡ ∘ˡ g) (comp-fst f π₁ˡ ofh) (ok-comp π₁ˡ g (comp-snd f π₁ˡ ofh) og)
  ok-atomC₁ f g false ofh og = ok-comp _ g ofh og

  ok-projC₂ : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ˡ W)) (v : IsPair g) →
              Ok (f ∘ˡ π₂ˡ) → Ok g → Ok (projC₂ f g v)
  ok-projC₂ f g (pair a b refl) ofh og = ok-compN f b (comp-fst f π₂ˡ ofh) (pair-snd a b og)
  ok-projC₂ f g nopair          ofh og = ok-atomC₂ f g (isCheap g) ofh og

  ok-atomC₂ : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ˡ W)) (t : Bool) →
              Ok (f ∘ˡ π₂ˡ) → Ok g → Ok (atomC₂ f g t)
  ok-atomC₂ f g true  ofh og =
    ok-compN f (π₂ˡ ∘ˡ g) (comp-fst f π₂ˡ ofh) (ok-comp π₂ˡ g (comp-snd f π₂ˡ ofh) og)
  ok-atomC₂ f g false ofh og = ok-comp _ g ofh og

mutual
  ok-compR : (f : Lin Γ Y Z) (g : Lin Γ X Y) → Ok f → Ok g → Ok (compR f g)
  ok-compR f idˡ         of og = of
  ok-compR f 0ˡ          of og = ok-compN f 0ˡ of og
  ok-compR f (g +ˡ g′)   of og = ok-compN f (g +ˡ g′) of og
  ok-compR f π₁ˡ         of og = ok-compN f π₁ˡ of og
  ok-compR f π₂ˡ         of og = ok-compN f π₂ˡ of og
  ok-compR f ⟨ a , b ⟩ˡ  of og = ok-compN f ⟨ a , b ⟩ˡ of og
  ok-compR f [ a , b ]ˡ  of og = ok-compN f [ a , b ]ˡ of og
  ok-compR f (lgen l p)  of og = ok-compN f (lgen l p) of og
  ok-compR f (h ∘ˡ r)    of og = ok-compRC f h r (isAtom (h ∘ˡ r)) of og

  ok-compRC : (f : Lin Γ Y Z) (h : Lin Γ W Y) (r : Lin Γ X W) (t : Bool) →
              Ok f → Ok (h ∘ˡ r) → Ok (compRC f h r t)
  ok-compRC f h r true  of ohr = ok-compN f (h ∘ˡ r) of ohr
  ok-compRC f h r false of ohr =
    ok-compR (compR f h) r (ok-compR f h of (comp-fst h r ohr)) (comp-snd h r ohr)

ok-compZ : {f : Lin Γ Y Z} {g : Lin Γ X Y} (vf : Zero? f) (vg : Zero? g) →
           Ok f → Ok g → Ok (compZ vf vg)
ok-compZ {f = f} {g} (zero _) _ of og = ok-zero (srcOk g og) (tgtOk f of)
ok-compZ {f = f} {g} nonzero (zero _) of og = ok-zero (srcOk g og) (tgtOk f of)
ok-compZ {f = f} {g} nonzero nonzero of og = ok-compR f g of og

ok-pairZ : {f : Lin Γ X Y} {g : Lin Γ X Z} (vf : Zero? f) (vg : Zero? g) →
           Ok f → Ok g → Ok (pairZ vf vg)
ok-pairZ {f = f} {g} (zero _) (zero _) of og =
  ok-zero (srcOk f of) (&-intro (tgtOk f of) (tgtOk g og))
ok-pairZ {f = f} {g} (zero _) nonzero of og = ok-pair f g of og
ok-pairZ {f = f} {g} nonzero  _       of og = ok-pair f g of og

ok-copairZ : {f : Lin Γ X Z} {g : Lin Γ Y Z} (vf : Zero? f) (vg : Zero? g) →
             Ok f → Ok g → Ok (copairZ vf vg)
ok-copairZ {f = f} {g} (zero _) (zero _) of og =
  ok-zero (&-intro (srcOk f of) (srcOk g og)) (tgtOk f of)
ok-copairZ {f = f} {g} (zero _) nonzero of og =
  ok-comp g π₂ˡ og (ok-π₂ (&-intro (srcOk f of) (srcOk g og)))
ok-copairZ {f = f} {g} nonzero (zero _) of og =
  ok-comp f π₁ˡ of (ok-π₁ (&-intro (srcOk f of) (srcOk g og)))
ok-copairZ {f = f} {g} nonzero nonzero of og = ok-copair f g of og

------------------------------------------------------------------------
-- The simplifying dagger

ok-ᵀˢ : (t : Lin Γ X Y) → Ok t → Ok (t ᵀˢ)
ok-ᵀˢ idˡ o = ok-id (srcOk idˡ o)
ok-ᵀˢ (g ∘ˡ f) o =
  ok-compZ (zero? (f ᵀˢ)) (zero? (g ᵀˢ)) (ok-ᵀˢ f (comp-snd g f o)) (ok-ᵀˢ g (comp-fst g f o))
ok-ᵀˢ 0ˡ o = ok-zero (tgtOk 0ˡ o) (srcOk 0ˡ o)
ok-ᵀˢ (f +ˡ g) o =
  ok-plusZ (zero? (f ᵀˢ)) (zero? (g ᵀˢ)) (ok-ᵀˢ f (plus-fst f g o)) (ok-ᵀˢ g (plus-snd f g o))
ok-ᵀˢ {Γ = Γ} {X = A ⊕ˡ B} {Y = A} π₁ˡ o =
  ok-pair idˡ 0ˡ (ok-id (&-fst {sc A} x)) (ok-zero (&-fst {sc A} x) (&-snd {sc A} x))
  where x = srcOk (π₁ˡ {Γ = Γ} {X = A} {Y = B}) o
ok-ᵀˢ {Γ = Γ} {X = A ⊕ˡ B} {Y = B} π₂ˡ o =
  ok-pair 0ˡ idˡ (ok-zero (&-snd {sc A} x) (&-fst {sc A} x)) (ok-id (&-snd {sc A} x))
  where x = srcOk (π₂ˡ {Γ = Γ} {X = A} {Y = B}) o
ok-ᵀˢ ⟨ f , g ⟩ˡ o =
  ok-copairZ (zero? (f ᵀˢ)) (zero? (g ᵀˢ)) (ok-ᵀˢ f (pair-fst f g o)) (ok-ᵀˢ g (pair-snd f g o))
ok-ᵀˢ [ f , g ]ˡ o =
  ok-pairZ (zero? (f ᵀˢ)) (zero? (g ᵀˢ)) (ok-ᵀˢ f (copair-fst f g o)) (ok-ᵀˢ g (copair-snd f g o))
ok-ᵀˢ (lgen l p) o =
  ok (okT-reindex p (Λᵀ l) (mkT (Λᵀ l) (tgtOk (lgen l p) o) (srcOk (lgen l p) o) (okSΛ l)))

okT-ᵀˢ : (t : Lin Γ X Y) → True (okT t) → True (okT (t ᵀˢ))
okT-ᵀˢ t o = Ok.un (ok-ᵀˢ t (ok o))
