{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Symbolic zeros (ADPlan.md, Stage 3b.3): a transpose that drops the
-- zero terms the plain dagger (Syntax.Lin.Dagger) leaves behind.  The
-- main source is the transpose of a projection, ι₁ˡ = ⟨ idˡ , 0ˡ ⟩ˡ,
-- which a chain rule composes after the transposes of everything before
-- it.
--
-- The rules are listed, with a worked example and the proof map, in
-- docs/SIMPLIFY.md.
--
-- Smart constructors check their arguments for the literal 0ˡ:
--
--   0ˡ ∘ˢ f = f ∘ˢ 0ˡ = 0ˡ     0ˡ +ˢ f = f      f +ˢ 0ˡ = f
--   ⟨ 0ˡ , 0ˡ ⟩ˢ = 0ˡ          [ 0ˡ , 0ˡ ]ˢ = 0ˡ
--
-- On two non-zero arguments they also fuse what the dagger leaves next
-- to each other (injections, projections, sums of injections, a
-- copairing with a zero branch): see docs/SIMPLIFY.md.  And
-- `_ᵀˢ` is the dagger built from them.  Only the literal 0ˡ is
-- recognised (no normalisation modulo ≈ˡ), so the result is a plain
-- syntactic function, and each step is a law of ≈ˡ:
--
--   f ᵀˢ ≈ˡ f ᵀ                                  (ᵀˢ≈ᵀ)
--
-- Semantically a step is not an equation of Sets-functions (the
-- model has neither linear generators nor the monoid laws of plusZ),
-- so the semantic statement is the transpose theorem itself, for `_ᵀˢ`
-- (Syntax.Lin.Model, `adjointˢ`).
--
-- The zero test is a view (`Zero?`) so that proofs by cases on it see
-- the result of the constructors reduce.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Lin.Obj

module Syntax.Lin.Simplify (Σ : Sig) (L : LinSig) where

open LinSig L
open import Syntax.Ty using (Obj)
open import Syntax.Free Σ
open import Syntax.Lin.Core Σ L
open import Syntax.Lin.Quotient Σ L
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤ᵇ_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
import Syntax.Lin.Dagger Σ L as Dagger

private
  variable
    Γ Θ P : Obj
    X Y Z W : LObj Base

------------------------------------------------------------------------
-- The view

data Zero? {Γ X Y} (f : Lin Γ X Y) : Set where
  zero    : f ≡ 0ˡ → Zero? f
  nonzero : Zero? f

zero? : (f : Lin Γ X Y) → Zero? f
zero? idˡ         = nonzero
zero? (f ∘ˡ g)    = nonzero
zero? 0ˡ          = zero refl
zero? (f +ˡ g)    = nonzero
zero? π₁ˡ         = nonzero
zero? π₂ˡ         = nonzero
zero? ⟨ f , g ⟩ˡ  = nonzero
zero? [ f , g ]ˡ  = nonzero
zero? (lgen l p)  = nonzero

------------------------------------------------------------------------
-- Two more views, for the fusion rules

data IsPair {Γ X Y Z} (g : Lin Γ X (Y ⊕ Z)) : Set where
  pair   : (a : Lin Γ X Y) (b : Lin Γ X Z) → g ≡ ⟨ a , b ⟩ˡ → IsPair g
  nopair : IsPair g

isPair? : (g : Lin Γ X (Y ⊕ Z)) → IsPair g
isPair? ⟨ a , b ⟩ˡ = pair _ _ refl
isPair? g          = nopair

-- A term cheap enough to name twice: a generator, under projections.
-- A pairing that meets one is eta-expanded, g = ⟨ π₁ ∘ g , π₂ ∘ g ⟩.
isAtom : Lin Γ X Y → Bool
isAtom (lgen l p)    = true
isAtom (π₁ˡ ∘ˡ g)    = isAtom g
isAtom (π₂ˡ ∘ˡ g)    = isAtom g
isAtom g             = false

-- A term small enough to copy: the pairing that meets it is
-- eta-expanded too (a copy of at most `cheapSize` nodes; the result is
-- larger, so the copies do not compound along a chain).
size : Lin Γ X Y → ℕ
size idˡ         = 1
size (f ∘ˡ g)    = suc (size f + size g)
size 0ˡ          = 1
size (f +ˡ g)    = suc (size f + size g)
size π₁ˡ         = 1
size π₂ˡ         = 1
size ⟨ f , g ⟩ˡ  = suc (size f + size g)
size [ f , g ]ˡ  = suc (size f + size g)
size (lgen l p)  = 1

cheapSize : ℕ
cheapSize = 32

isCheap : Lin Γ X Y → Bool
isCheap g = size g ≤ᵇ cheapSize

------------------------------------------------------------------------
-- The smart constructors, by the views of the arguments
--
-- On two non-zero arguments they fuse what the dagger leaves next to
-- each other (every rule is a law of the biproduct):
--
--   ι ∘ g           ⟨ a , 0ˡ ⟩ ∘ g = ⟨ a ∘ g , 0ˡ ⟩   (and the mirror)
--   π ∘ ⟨ a , b ⟩  = a, b          [ a , b ] ∘ ⟨ c , d ⟩ = a ∘ c + b ∘ d
--   ⟨ a , b ⟩ + ⟨ c , d ⟩ = ⟨ a + c , b + d ⟩
--   [ f , 0ˡ ] = f ∘ π₁            [ 0ˡ , g ] = g ∘ π₂
--
-- A pairing is pushed into its argument only if the argument is cheap
-- (at most `cheapSize` nodes, so the copy is bounded) or a component is
-- zero.  `compN` and
-- `plusN` (the non-zero cases) never drop a zero by themselves; the
-- zero views are checked first.

infixl 6 _+ˢ_

mutual
  plusZ : {f g : Lin Γ X Y} → Zero? f → Zero? g → Lin Γ X Y
  plusZ {f = f} {g} (zero _) _        = g
  plusZ {f = f} {g} nonzero  (zero _) = f
  plusZ {f = f} {g} nonzero  nonzero  = plusN f g

  plusN : Lin Γ X Y → Lin Γ X Y → Lin Γ X Y
  plusN ⟨ a , b ⟩ˡ g = plusP a b g (isPair? g)
  plusN f          g = f +ˡ g

  plusP : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z)) → IsPair g → Lin Γ X (Y ⊕ Z)
  plusP a b g (pair c d _) = ⟨ plusZ (zero? a) (zero? c) , plusZ (zero? b) (zero? d) ⟩ˡ
  plusP a b g nopair       = plusA a b g (isCheap g)

  plusA : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z)) → Bool → Lin Γ X (Y ⊕ Z)
  plusA a b g true  = ⟨ plusZ (zero? a) (zero? (π₁ˡ ∘ˡ g)) , plusZ (zero? b) (zero? (π₂ˡ ∘ˡ g)) ⟩ˡ
  plusA a b g false = ⟨ a , b ⟩ˡ +ˡ g

_+ˢ_ : Lin Γ X Y → Lin Γ X Y → Lin Γ X Y
f +ˢ g = plusZ (zero? f) (zero? g)

mutual
  compN : Lin Γ Y Z → Lin Γ X Y → Lin Γ X Z
  compN idˡ         g = g
  compN π₁ˡ         g = projN₁ g (isPair? g)
  compN π₂ˡ         g = projN₂ g (isPair? g)
  compN ⟨ a , b ⟩ˡ  g = injN a b g (zero? a) (zero? b)
  compN [ a , b ]ˡ  g = copN a b g (isPair? g)
  compN (f ∘ˡ h)    g = compC f h g
  compN f           g = f ∘ˡ g

  -- (f ∘ π) ∘ ⟨ a , b ⟩ = f ∘ a (or b): the form `[ f , 0ˡ ]` takes
  compC : (f : Lin Γ Y Z) (h : Lin Γ W Y) (g : Lin Γ X W) → Lin Γ X Z
  compC f π₁ˡ g = projC₁ f g (isPair? g)
  compC f π₂ˡ g = projC₂ f g (isPair? g)
  compC f h   g = (f ∘ˡ h) ∘ˡ g

  projC₁ : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) → IsPair g → Lin Γ X Z
  projC₁ f g (pair a b _) = compN f a
  projC₁ f g nopair       = atomC₁ f g (isCheap g)

  atomC₁ : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) → Bool → Lin Γ X Z
  atomC₁ f g true  = compN f (π₁ˡ ∘ˡ g)
  atomC₁ f g false = (f ∘ˡ π₁ˡ) ∘ˡ g

  projC₂ : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) → IsPair g → Lin Γ X Z
  projC₂ f g (pair a b _) = compN f b
  projC₂ f g nopair       = atomC₂ f g (isCheap g)

  atomC₂ : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) → Bool → Lin Γ X Z
  atomC₂ f g true  = compN f (π₂ˡ ∘ˡ g)
  atomC₂ f g false = (f ∘ˡ π₂ˡ) ∘ˡ g

  projN₁ : (g : Lin Γ X (Y ⊕ Z)) → IsPair g → Lin Γ X Y
  projN₁ g (pair a b _) = a
  projN₁ g nopair       = π₁ˡ ∘ˡ g

  projN₂ : (g : Lin Γ X (Y ⊕ Z)) → IsPair g → Lin Γ X Z
  projN₂ g (pair a b _) = b
  projN₂ g nopair       = π₂ˡ ∘ˡ g

  injN : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) → Zero? a → Zero? b → Lin Γ X (Z ⊕ W)
  injN a b g _          (zero _) = ⟨ compN a g , 0ˡ ⟩ˡ
  injN a b g (zero _)   nonzero  = ⟨ 0ˡ , compN b g ⟩ˡ
  injN a b g nonzero    nonzero  = injP a b g (isCheap g)

  -- ⟨ a , b ⟩ ∘ g: a cheap g is pushed in (a copy of at most `cheapSize`
  -- nodes), so that the result stays a literal pair, which the sum rule
  -- (⟨ a , b ⟩ + ⟨ c , d ⟩) then merges without a zero.
  injP : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) → Bool → Lin Γ X (Z ⊕ W)
  injP a b g true  = ⟨ compN a g , compN b g ⟩ˡ
  injP a b g false = ⟨ a , b ⟩ˡ ∘ˡ g

  copN : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) → IsPair g → Lin Γ X Z
  copN a b g (pair c d _) = compN a c +ˢ compN b d
  copN a b g nopair       = copA a b g (isCheap g)

  copA : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) → Bool → Lin Γ X Z
  copA a b g true  = compN a (π₁ˡ ∘ˡ g) +ˢ compN b (π₂ˡ ∘ˡ g)
  copA a b g false = [ a , b ]ˡ ∘ˡ g

-- Reassociate a composite right operand to the left:
--   f ∘ (h ∘ r) = (f ∘ h) ∘ r        (not for an atom: π ∘ atom is one)
-- so that `f ∘ h` is simplified first.  This is the sound direction: the
-- simplified `f ∘ h` is applied last, to the genuine value of `r`.
mutual
  compR : Lin Γ Y Z → Lin Γ X Y → Lin Γ X Z
  compR f idˡ         = f
  compR f 0ˡ          = compN f 0ˡ
  compR f (g +ˡ g′)   = compN f (g +ˡ g′)
  compR f π₁ˡ         = compN f π₁ˡ
  compR f π₂ˡ         = compN f π₂ˡ
  compR f ⟨ a , b ⟩ˡ  = compN f ⟨ a , b ⟩ˡ
  compR f [ a , b ]ˡ  = compN f [ a , b ]ˡ
  compR f (lgen l p)  = compN f (lgen l p)
  compR f (h ∘ˡ r)    = compRC f h r (isAtom (h ∘ˡ r))

  compRC : (f : Lin Γ Y Z) (h : Lin Γ W Y) (r : Lin Γ X W) → Bool → Lin Γ X Z
  compRC f h r true  = compN f (h ∘ˡ r)
  compRC f h r false = compR (compR f h) r

compZ : {f : Lin Γ Y Z} {g : Lin Γ X Y} → Zero? f → Zero? g → Lin Γ X Z
compZ {f = f} {g} (zero _)  _          = 0ˡ
compZ {f = f} {g} nonzero   (zero _)   = 0ˡ
compZ {f = f} {g} nonzero   nonzero    = compR f g

pairZ : {f : Lin Γ X Y} {g : Lin Γ X Z} → Zero? f → Zero? g → Lin Γ X (Y ⊕ Z)
pairZ {f = f} {g} (zero _) (zero _) = 0ˡ
pairZ {f = f} {g} (zero _) nonzero  = ⟨ f , g ⟩ˡ
pairZ {f = f} {g} nonzero  _        = ⟨ f , g ⟩ˡ

copairZ : {f : Lin Γ X Z} {g : Lin Γ Y Z} → Zero? f → Zero? g → Lin Γ (X ⊕ Y) Z
copairZ {f = f} {g} (zero _) (zero _) = 0ˡ
copairZ {f = f} {g} (zero _) nonzero  = g ∘ˡ π₂ˡ
copairZ {f = f} {g} nonzero  (zero _) = f ∘ˡ π₁ˡ
copairZ {f = f} {g} nonzero  nonzero  = [ f , g ]ˡ

infixr 9 _∘ˢ_

_∘ˢ_ : Lin Γ Y Z → Lin Γ X Y → Lin Γ X Z
f ∘ˢ g = compZ (zero? f) (zero? g)

⟨_,_⟩ˢ : Lin Γ X Y → Lin Γ X Z → Lin Γ X (Y ⊕ Z)
⟨ f , g ⟩ˢ = pairZ (zero? f) (zero? g)

[_,_]ˢ : Lin Γ X Z → Lin Γ Y Z → Lin Γ (X ⊕ Y) Z
[ f , g ]ˢ = copairZ (zero? f) (zero? g)

------------------------------------------------------------------------
-- Each is a law of ≈ˡ

-- the biproduct laws the rules use
pair≈sum : (c : Lin Γ X Y) (d : Lin Γ X Z) → ⟨ c , d ⟩ˡ ≈ˡ ι₁ˡ ∘ˡ c +ˡ ι₂ˡ ∘ˡ d
pair≈sum c d = pair-uniq e₁ e₂
  where
    -- π ∘ (ι₁ c + ι₂ d) is c + 0 and 0 + d
    e₁ : π₁ˡ ∘ˡ (ι₁ˡ ∘ˡ c +ˡ ι₂ˡ ∘ˡ d) ≈ˡ c
    e₁ = ≈ˡ-trans dist-l
         (≈ˡ-trans (+-resp (≈ˡ-trans (≈ˡ-sym assocˡ) (≈ˡ-trans (∘-resp proj₁ˡ ≈ˡ-refl) idl))
                           (≈ˡ-trans (≈ˡ-sym assocˡ) (≈ˡ-trans (∘-resp proj₁ˡ ≈ˡ-refl) zero-r)))
                   (≈ˡ-trans +-comm +-unit))
    e₂ : π₂ˡ ∘ˡ (ι₁ˡ ∘ˡ c +ˡ ι₂ˡ ∘ˡ d) ≈ˡ d
    e₂ = ≈ˡ-trans dist-l
         (≈ˡ-trans (+-resp (≈ˡ-trans (≈ˡ-sym assocˡ) (≈ˡ-trans (∘-resp proj₂ˡ ≈ˡ-refl) zero-r))
                           (≈ˡ-trans (≈ˡ-sym assocˡ) (≈ˡ-trans (∘-resp proj₂ˡ ≈ˡ-refl) idl)))
                   +-unit)

copair-pair : (a : Lin Γ Y Z) (b : Lin Γ W Z) (c : Lin Γ X Y) (d : Lin Γ X W) →
              [ a , b ]ˡ ∘ˡ ⟨ c , d ⟩ˡ ≈ˡ a ∘ˡ c +ˡ b ∘ˡ d
copair-pair a b c d =
  ≈ˡ-trans (∘-resp ≈ˡ-refl (pair≈sum c d))
  (≈ˡ-trans dist-l
  (+-resp (≈ˡ-trans (≈ˡ-sym assocˡ) (∘-resp inj₁ˡ ≈ˡ-refl))
          (≈ˡ-trans (≈ˡ-sym assocˡ) (∘-resp inj₂ˡ ≈ˡ-refl))))

pair-plus : (a c : Lin Γ X Y) (b d : Lin Γ X Z) →
            ⟨ a +ˡ c , b +ˡ d ⟩ˡ ≈ˡ ⟨ a , b ⟩ˡ +ˡ ⟨ c , d ⟩ˡ
pair-plus a c b d = pair-uniq
  (≈ˡ-trans dist-l (+-resp proj₁ˡ proj₁ˡ))
  (≈ˡ-trans dist-l (+-resp proj₂ˡ proj₂ˡ))

-- [ f , 0ˡ ] = f ∘ π₁ and [ 0ˡ , g ] = g ∘ π₂
copair-zero₂ : (f : Lin Γ X Z) → [ f , 0ˡ {X = Y} ]ˡ ≈ˡ f ∘ˡ π₁ˡ
copair-zero₂ f = copair-uniq
  (≈ˡ-trans assocˡ (≈ˡ-trans (∘-resp ≈ˡ-refl proj₁ˡ) idr))
  (≈ˡ-trans assocˡ (≈ˡ-trans (∘-resp ≈ˡ-refl proj₁ˡ) zero-l))

copair-zero₁ : (g : Lin Γ Y Z) → [ 0ˡ {X = X} , g ]ˡ ≈ˡ g ∘ˡ π₂ˡ
copair-zero₁ g = copair-uniq
  (≈ˡ-trans assocˡ (≈ˡ-trans (∘-resp ≈ˡ-refl proj₂ˡ) zero-l))
  (≈ˡ-trans assocˡ (≈ˡ-trans (∘-resp ≈ˡ-refl proj₂ˡ) idr))

pair-eta : (g : Lin Γ X (Y ⊕ Z)) → g ≈ˡ ⟨ π₁ˡ ∘ˡ g , π₂ˡ ∘ˡ g ⟩ˡ
pair-eta g = ≈ˡ-sym (pair-uniq ≈ˡ-refl ≈ˡ-refl)

pair-nat : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) →
           ⟨ a ∘ˡ g , b ∘ˡ g ⟩ˡ ≈ˡ ⟨ a , b ⟩ˡ ∘ˡ g
pair-nat a b g = pair-uniq
  (≈ˡ-trans (≈ˡ-sym assocˡ) (∘-resp proj₁ˡ ≈ˡ-refl))
  (≈ˡ-trans (≈ˡ-sym assocˡ) (∘-resp proj₂ˡ ≈ˡ-refl))

mutual
  +ˢ-sound : (f g : Lin Γ X Y) → f +ˢ g ≈ˡ f +ˡ g
  +ˢ-sound f g = go (zero? f) (zero? g)
    where
      go : (vf : Zero? f) (vg : Zero? g) → plusZ vf vg ≈ˡ f +ˡ g
      go (zero refl) _            = ≈ˡ-sym +-unit
      go nonzero     (zero refl)  = ≈ˡ-sym (≈ˡ-trans +-comm +-unit)
      go nonzero     nonzero      = plusN-sound f g

  plusN-sound : (f g : Lin Γ X Y) → plusN f g ≈ˡ f +ˡ g
  plusN-sound idˡ         g = ≈ˡ-refl
  plusN-sound (f ∘ˡ h)    g = ≈ˡ-refl
  plusN-sound 0ˡ          g = ≈ˡ-refl
  plusN-sound (f +ˡ h)    g = ≈ˡ-refl
  plusN-sound π₁ˡ         g = ≈ˡ-refl
  plusN-sound π₂ˡ         g = ≈ˡ-refl
  plusN-sound ⟨ a , b ⟩ˡ  g = plusP-sound a b g (isPair? g)
  plusN-sound [ f , h ]ˡ  g = ≈ˡ-refl
  plusN-sound (lgen l p)  g = ≈ˡ-refl

  plusP-sound : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z)) (v : IsPair g) →
                plusP a b g v ≈ˡ ⟨ a , b ⟩ˡ +ˡ g
  plusP-sound a b g (pair c d refl) =
    ≈ˡ-trans (⟨⟩-resp (+ˢ-sound a c) (+ˢ-sound b d)) (pair-plus a c b d)
  plusP-sound a b g nopair = plusA-sound a b g (isCheap g)

  plusA-sound : (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z)) (t : Bool) →
                plusA a b g t ≈ˡ ⟨ a , b ⟩ˡ +ˡ g
  plusA-sound a b g true =
    ≈ˡ-trans (⟨⟩-resp (+ˢ-sound a (π₁ˡ ∘ˡ g)) (+ˢ-sound b (π₂ˡ ∘ˡ g)))
    (≈ˡ-trans (pair-plus a (π₁ˡ ∘ˡ g) b (π₂ˡ ∘ˡ g))
              (+-resp ≈ˡ-refl (≈ˡ-sym (pair-eta g))))
  plusA-sound a b g false = ≈ˡ-refl

mutual
  compN-sound : (f : Lin Γ Y Z) (g : Lin Γ X Y) → compN f g ≈ˡ f ∘ˡ g
  compN-sound idˡ         g = ≈ˡ-sym idl
  compN-sound π₁ˡ         g = projN₁-sound g (isPair? g)
  compN-sound π₂ˡ         g = projN₂-sound g (isPair? g)
  compN-sound ⟨ a , b ⟩ˡ  g = injN-sound a b g (zero? a) (zero? b)
  compN-sound [ a , b ]ˡ  g = copN-sound a b g (isPair? g)
  compN-sound (f ∘ˡ h)    g = compC-sound f h g
  compN-sound 0ˡ          g = ≈ˡ-refl
  compN-sound (f +ˡ h)    g = ≈ˡ-refl
  compN-sound (lgen l p)  g = ≈ˡ-refl

  compC-sound : (f : Lin Γ Y Z) (h : Lin Γ W Y) (g : Lin Γ X W) → compC f h g ≈ˡ (f ∘ˡ h) ∘ˡ g
  compC-sound f idˡ         g = ≈ˡ-refl
  compC-sound f (h ∘ˡ h′)   g = ≈ˡ-refl
  compC-sound f 0ˡ          g = ≈ˡ-refl
  compC-sound f (h +ˡ h′)   g = ≈ˡ-refl
  compC-sound f π₁ˡ         g = projC₁-sound f g (isPair? g)
  compC-sound f π₂ˡ         g = projC₂-sound f g (isPair? g)
  compC-sound f ⟨ a , b ⟩ˡ  g = ≈ˡ-refl
  compC-sound f [ a , b ]ˡ  g = ≈ˡ-refl
  compC-sound f (lgen l p)  g = ≈ˡ-refl

  projC₁-sound : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) (v : IsPair g) →
                 projC₁ f g v ≈ˡ (f ∘ˡ π₁ˡ) ∘ˡ g
  projC₁-sound f g (pair a b refl) =
    ≈ˡ-trans (compN-sound f a) (≈ˡ-trans (∘-resp ≈ˡ-refl (≈ˡ-sym proj₁ˡ)) (≈ˡ-sym assocˡ))
  projC₁-sound f g nopair = atomC₁-sound f g (isCheap g)

  atomC₁-sound : (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) → atomC₁ f g t ≈ˡ (f ∘ˡ π₁ˡ) ∘ˡ g
  atomC₁-sound f g true  = ≈ˡ-trans (compN-sound f (π₁ˡ ∘ˡ g)) (≈ˡ-sym assocˡ)
  atomC₁-sound f g false = ≈ˡ-refl

  projC₂-sound : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (v : IsPair g) →
                 projC₂ f g v ≈ˡ (f ∘ˡ π₂ˡ) ∘ˡ g
  projC₂-sound f g (pair a b refl) =
    ≈ˡ-trans (compN-sound f b) (≈ˡ-trans (∘-resp ≈ˡ-refl (≈ˡ-sym proj₂ˡ)) (≈ˡ-sym assocˡ))
  projC₂-sound f g nopair = atomC₂-sound f g (isCheap g)

  atomC₂-sound : (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) → atomC₂ f g t ≈ˡ (f ∘ˡ π₂ˡ) ∘ˡ g
  atomC₂-sound f g true  = ≈ˡ-trans (compN-sound f (π₂ˡ ∘ˡ g)) (≈ˡ-sym assocˡ)
  atomC₂-sound f g false = ≈ˡ-refl

  projN₁-sound : (g : Lin Γ X (Y ⊕ Z)) (v : IsPair g) → projN₁ g v ≈ˡ π₁ˡ ∘ˡ g
  projN₁-sound g (pair a b refl) = ≈ˡ-sym proj₁ˡ
  projN₁-sound g nopair          = ≈ˡ-refl

  projN₂-sound : (g : Lin Γ X (Y ⊕ Z)) (v : IsPair g) → projN₂ g v ≈ˡ π₂ˡ ∘ˡ g
  projN₂-sound g (pair a b refl) = ≈ˡ-sym proj₂ˡ
  projN₂-sound g nopair          = ≈ˡ-refl

  injN-sound : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) (va : Zero? a) (vb : Zero? b) →
               injN a b g va vb ≈ˡ ⟨ a , b ⟩ˡ ∘ˡ g
  injN-sound a b g va (zero refl) =
    ≈ˡ-trans (⟨⟩-resp (compN-sound a g) (≈ˡ-sym zero-r)) (pair-nat a 0ˡ g)
  injN-sound a b g (zero refl) nonzero =
    ≈ˡ-trans (⟨⟩-resp (≈ˡ-sym zero-r) (compN-sound b g)) (pair-nat 0ˡ b g)
  injN-sound a b g nonzero nonzero = injP-sound a b g (isCheap g)

  injP-sound : (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) (t : Bool) →
               injP a b g t ≈ˡ ⟨ a , b ⟩ˡ ∘ˡ g
  injP-sound a b g true  = ≈ˡ-trans (⟨⟩-resp (compN-sound a g) (compN-sound b g)) (pair-nat a b g)
  injP-sound a b g false = ≈ˡ-refl

  copN-sound : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (v : IsPair g) →
               copN a b g v ≈ˡ [ a , b ]ˡ ∘ˡ g
  copN-sound a b g (pair c d refl) =
    ≈ˡ-trans (≈ˡ-trans (+ˢ-sound _ _) (+-resp (compN-sound a c) (compN-sound b d)))
             (≈ˡ-sym (copair-pair a b c d))
  copN-sound a b g nopair = copA-sound a b g (isCheap g)

  copA-sound : (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) →
               copA a b g t ≈ˡ [ a , b ]ˡ ∘ˡ g
  copA-sound a b g true =
    ≈ˡ-trans (≈ˡ-trans (+ˢ-sound _ _) (+-resp (compN-sound a (π₁ˡ ∘ˡ g)) (compN-sound b (π₂ˡ ∘ˡ g))))
    (≈ˡ-trans (≈ˡ-sym (copair-pair a b (π₁ˡ ∘ˡ g) (π₂ˡ ∘ˡ g)))
              (∘-resp ≈ˡ-refl (≈ˡ-sym (pair-eta g))))
  copA-sound a b g false = ≈ˡ-refl

mutual
  compR-sound : (f : Lin Γ Y Z) (g : Lin Γ X Y) → compR f g ≈ˡ f ∘ˡ g
  compR-sound f idˡ         = ≈ˡ-sym idr
  compR-sound f 0ˡ          = compN-sound f 0ˡ
  compR-sound f (g +ˡ g′)   = compN-sound f (g +ˡ g′)
  compR-sound f π₁ˡ         = compN-sound f π₁ˡ
  compR-sound f π₂ˡ         = compN-sound f π₂ˡ
  compR-sound f ⟨ a , b ⟩ˡ  = compN-sound f ⟨ a , b ⟩ˡ
  compR-sound f [ a , b ]ˡ  = compN-sound f [ a , b ]ˡ
  compR-sound f (lgen l p)  = compN-sound f (lgen l p)
  compR-sound f (h ∘ˡ r)    = compRC-sound f h r (isAtom (h ∘ˡ r))

  compRC-sound : (f : Lin Γ Y Z) (h : Lin Γ W Y) (r : Lin Γ X W) (t : Bool) →
                 compRC f h r t ≈ˡ f ∘ˡ (h ∘ˡ r)
  compRC-sound f h r true  = compN-sound f (h ∘ˡ r)
  compRC-sound f h r false =
    ≈ˡ-trans (compR-sound (compR f h) r)
             (≈ˡ-trans (∘-resp (compR-sound f h) ≈ˡ-refl) assocˡ)

∘ˢ-sound : (f : Lin Γ Y Z) (g : Lin Γ X Y) → f ∘ˢ g ≈ˡ f ∘ˡ g
∘ˢ-sound f g = go (zero? f) (zero? g)
  where
    go : (vf : Zero? f) (vg : Zero? g) → compZ vf vg ≈ˡ f ∘ˡ g
    go (zero refl) _            = ≈ˡ-sym zero-r
    go nonzero     (zero refl)  = ≈ˡ-sym zero-l
    go nonzero     nonzero      = compR-sound f g

⟨⟩ˢ-sound : (f : Lin Γ X Y) (g : Lin Γ X Z) → ⟨ f , g ⟩ˢ ≈ˡ ⟨ f , g ⟩ˡ
⟨⟩ˢ-sound f g = go (zero? f) (zero? g)
  where
    go : (vf : Zero? f) (vg : Zero? g) → pairZ vf vg ≈ˡ ⟨ f , g ⟩ˡ
    go (zero refl) (zero refl) = ≈ˡ-sym (pair-uniq zero-l zero-l)
    go (zero refl) nonzero     = ≈ˡ-refl
    go nonzero     _           = ≈ˡ-refl

[]ˢ-sound : (f : Lin Γ X Z) (g : Lin Γ Y Z) → [ f , g ]ˢ ≈ˡ [ f , g ]ˡ
[]ˢ-sound f g = go (zero? f) (zero? g)
  where
    go : (vf : Zero? f) (vg : Zero? g) → copairZ vf vg ≈ˡ [ f , g ]ˡ
    go (zero refl) (zero refl) = ≈ˡ-sym (copair-uniq zero-r zero-r)
    go (zero refl) nonzero     = ≈ˡ-sym (copair-zero₁ g)
    go nonzero     (zero refl) = ≈ˡ-sym (copair-zero₂ f)
    go nonzero     nonzero     = ≈ˡ-refl

------------------------------------------------------------------------
-- The simplifying dagger

module Transposeˢ (Λᵀ : ∀ {P X Y} → Λ P X Y → Lin P Y X) where

  open Dagger.Transpose Λᵀ using (_ᵀ)

  infix 10 _ᵀˢ
  _ᵀˢ : Lin Γ X Y → Lin Γ Y X
  idˡ ᵀˢ         = idˡ
  (f ∘ˡ g) ᵀˢ    = g ᵀˢ ∘ˢ f ᵀˢ
  0ˡ ᵀˢ          = 0ˡ
  (f +ˡ g) ᵀˢ    = f ᵀˢ +ˢ g ᵀˢ
  π₁ˡ ᵀˢ         = ι₁ˡ
  π₂ˡ ᵀˢ         = ι₂ˡ
  ⟨ f , g ⟩ˡ ᵀˢ  = [ f ᵀˢ , g ᵀˢ ]ˢ
  [ f , g ]ˡ ᵀˢ  = ⟨ f ᵀˢ , g ᵀˢ ⟩ˢ
  lgen l p ᵀˢ    = reindex p (Λᵀ l)

  ᵀˢ≈ᵀ : (f : Lin Γ X Y) → f ᵀˢ ≈ˡ f ᵀ
  ᵀˢ≈ᵀ idˡ         = ≈ˡ-refl
  ᵀˢ≈ᵀ (f ∘ˡ g)    = ≈ˡ-trans (∘ˢ-sound _ _) (∘-resp (ᵀˢ≈ᵀ g) (ᵀˢ≈ᵀ f))
  ᵀˢ≈ᵀ 0ˡ          = ≈ˡ-refl
  ᵀˢ≈ᵀ (f +ˡ g)    = ≈ˡ-trans (+ˢ-sound _ _) (+-resp (ᵀˢ≈ᵀ f) (ᵀˢ≈ᵀ g))
  ᵀˢ≈ᵀ π₁ˡ         = ≈ˡ-refl
  ᵀˢ≈ᵀ π₂ˡ         = ≈ˡ-refl
  ᵀˢ≈ᵀ ⟨ f , g ⟩ˡ  = ≈ˡ-trans ([]ˢ-sound _ _) ([]-resp (ᵀˢ≈ᵀ f) (ᵀˢ≈ᵀ g))
  ᵀˢ≈ᵀ [ f , g ]ˡ  = ≈ˡ-trans (⟨⟩ˢ-sound _ _) (⟨⟩-resp (ᵀˢ≈ᵀ f) (ᵀˢ≈ᵀ g))
  ᵀˢ≈ᵀ (lgen l p)  = ≈ˡ-refl
