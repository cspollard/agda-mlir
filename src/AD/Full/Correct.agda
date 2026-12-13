{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Correctness of reverse-mode AD for the full signature (Signature.Full:
-- scalar bodies, comparisons and casts, linalg, iota), in every lawful
-- model (Semantics.Lawful.LawfulReal at a float type s₀).
--
-- The instance of AD.Reverse.Correct, with the reference semantics of
-- Signature.Full (without the oracle's memoisation).  As in
-- AD.Body.Correct, the inner product of two s₀ values is their product
-- and every other scalar type is constant (inner product 0); on a
-- tensor of s₀ it is the sum over positions of the products.
--
-- Derivatives (the specification T), at x along v:
--   Body generators    those of AD.Body.Correct
--   lt                 0
--   cast s t           cast v between floats, else 0
--   iota, uitofpᵀ      0
--   scalarᵀ            0 (integers only)
--   gather             the same gather of the tangent (no reverse rule,
--                      so nothing to prove)
--   map fs b           z ↦ T b (args z) (tangent args z)
--   reduce sum g       the same reduction of the tangent
--   mapReduce sum      the same reduction of the body's tangent
--   scatterᵃ g         the same scatter (sum over the fibres of the
--                      affine map g) of the tangent
--   max reductions     the sum over the fibre of g of [b(args z) ≥ y(g z)]
--                      times the (body's) tangent, y the max: the choice
--                      at ties made by the rule (every maximiser)
-- Domains (Def): linalg map and mapReduce need the body's domain at every
-- iteration point (a divisor apart from 0, ...); a cast between two
-- floats needs that neither be s₀ (see below); else trivial.
--
-- The theorem (correct): for every f : A ⇒ B of Signature.Full with a
-- reverse derivative R f,
--     Def f x → ⟨ R f (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩,
-- and the same for Rᵒ (symbolic zeros, used by grad): correctᵒ.
-- Every generator is covered: linalg map, reduce, mapReduce with sum
-- and max combiners (no restriction on ties or on distinctness) and the
-- window scatter scatterᵃ, via
--   * the adjointness of gather and scatter (Linear.Einsum.Adjoint),
--   * AD.Body.Correct's theorem for the body, pointwise at each
--     iteration point (it is the generic theorem's `genOK` for the body).
-- An input read through any affine map f (a window, as in a
-- convolution's input or a pooling window, for every stride and window
-- extent: it is not restricted to what Signature.Linalg.Conv builds) has
-- as cotangent either a mapReduce through f (when f is an index map) or
-- the scatter, through f, of the body's contributions (cotAuxOK, the
-- two branches of AD.Full.Cot.cotAux); in both the pairing with a
-- tangent v is Σ_z (contribution z) · v (f z), by adjointness (adjʳ or
-- adjʳᶠ, the latter for any function).
--
-- Restriction: a cast between two different float types has no tangent
-- in a model with a single inner product (at s₀), so such a cast (and
-- no other generator) needs both its types ≠ s₀ in `Def`: programs that
-- cast between f32 and f64 are covered only away from the float s₀.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring; CommutativeRing)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Correct {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_) renaming (T to True)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Level; Lift; lift; _⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; i1)
open import Syntax.DecEq using (_≟ˢ_)
open import Syntax.Sig using (Sig)
import Linear.Index as I
import Linear.Index.Affine as Af
open import Linear.Index using (Prod; P; ⌜_⌝; _⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; ⟦_⟧ᵃ; fromⁱ; idᵃ; ⟦⟧-fromⁱ)
open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Signature.Cmp using (Cmp; lt; cast; castable)
open import Signature.Linalg
  using (Linalg; map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ; Maps; []; _∷_; Ins; Args; Tsr; validMapReduce)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather)
open import Signature.Full using (Σ)
import Syntax.Free Body as A
open import Syntax.Free Σ hiding (Δ; _≈_)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import Signature.Real
import Signature.Cmp
import Signature.Linalg
import Signature.Iota
module BodyR = Signature.Real.Reference Raw ops
module CmpR  = Signature.Cmp.Reference Raw cops
module LinR  = Signature.Linalg.Reference Raw ops
module IotaR = Signature.Iota.Reference Raw (RealOps.bits ops)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ; module Interpret)
import Linear.Einsum.Base

import AD.Body.Correct Rs ops s₀ law as BC
open import AD.Full using (zeroᵗ; plusᵗ; Rᴳ; Zᴳ; embed; L; check; toⁱ; mulᴮ; zeroᴮ; _++ᵐ_; catIns; splitArgs; module Cot)
import AD.Full as AF
import AD.Body as RB

module Sm s = Semiring (Rs s)
module O = RealOps ops

------------------------------------------------------------------------
-- Reference semantics of Signature.Full

⟦_⟧ᴳ : Gens
⟦ inj₁ (inj₁ g) ⟧ᴳ = BodyR.⟦ g ⟧ᴳ
⟦ inj₁ (inj₂ g) ⟧ᴳ = CmpR.⟦ g ⟧ᴳ
⟦ inj₂ (inj₁ g) ⟧ᴳ = LinR.⟦ g ⟧ᴳ
⟦ inj₂ (inj₂ g) ⟧ᴳ = IotaR.⟦ g ⟧ᴳ

open Interpret ⟦_⟧ᴳ renaming (⟦_⟧ to ⟦_⟧ᶠ) using ()
open LinR using (gatherAll)

------------------------------------------------------------------------
-- Algebra at s₀

private
  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing (LawfulReal.isOrderedHeytingField law) }
    where open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open CommutativeRing CR
  using (Carrier; _≈_; _+_; _*_; 0#; 1#; sym; trans; setoid;
         +-cong; +-congˡ; +-congʳ; *-cong; *-congˡ; *-congʳ; *-assoc; *-comm; *-identityʳ;
         distribˡ; distribʳ; zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; reflexive)
  renaming (refl to ≈refl)
open import Linear.Sum (Rs s₀)
  using (∑; ∑-cong; ∑-0; ∑-zero; ∑-+)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open SetoidReasoning setoid
import Linear.Einsum.Adjoint (Rs s₀) *-comm as Adj

------------------------------------------------------------------------
-- Inner products

-- The inner product at s₀ of two tensors of s (zero for other s).
dotTE : ∀ s Z → Dec (s ≡ s₀) → (P Z → Car s) → (P Z → Car s) → Carrier
dotTE s Z (yes refl) a b = ∑ ⌜ Z ⌝ (λ p → a p * b p)
dotTE s Z (no _)     a b = 0#

dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Carrier
dotᵗ (scalar s)   = BC.dotᵗ (scalar s)
dotᵗ (tensor Z s) = dotTE s Z (s ≟ˢ s₀)

-- The same on the arguments of a body and on several tensors, for a
-- given decision e (so that the recursion matches AD.Reverse.Correct.dot).
dotAE : ∀ s Ss → Dec (s ≡ s₀) → ⟦ Args Ss s ⟧ₒ → ⟦ Args Ss s ⟧ₒ → Carrier
dotAE s []       e _        _        = 0#
dotAE s (_ ∷ Ss) e (x , xs) (y , ys) = BC.dotS s e x y + dotAE s Ss e xs ys

dotIE : ∀ s Ss → Dec (s ≡ s₀) → ⟦ Ins Ss s ⟧ₒ → ⟦ Ins Ss s ⟧ₒ → Carrier
dotIE s []       e _        _        = 0#
dotIE s (Z ∷ Ss) e (x , xs) (y , ys) = dotTE s Z e x y + dotIE s Ss e xs ys

------------------------------------------------------------------------
-- Derivatives and domains

-- A cast between floats casts the tangent; others are constant.
Tcast : Bool → ∀ s t → Car s → Car t
Tcast true  s t v = CmpOps.castᶜ cops s t v
Tcast false s t v = Sm.0# t

-- Between two floats, neither may be s₀ (the inner product lives at s₀).
DefCast : Bool → Scalar → Scalar → Set ℓ₂
DefCast true  s t = Lift ℓ₂ ((¬ s ≡ s₀) ∧ₚ (¬ t ≡ s₀))
DefCast false s t = ⊤

Tᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
Tᴳ (inj₁ (inj₁ g))                       = BC.Tᴳ g
Tᴳ (inj₁ (inj₂ (lt s)))                  _ _ = Sm.0# i1
Tᴳ (inj₁ (inj₂ (cast s t)))              _ v = Tcast (isFloat s ∧ isFloat t) s t v
Tᴳ (inj₂ (inj₁ (map s fs b)))            xs vs z =
  BC.T b (gatherAll fs xs z) (gatherAll fs vs z)
Tᴳ (inj₂ (inj₁ (scatterᵃ s g)))          _ v =
  Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ v
Tᴳ (inj₂ (inj₁ (reduce s sumᶜ g)))       _ v =
  Linear.Einsum.Base.scatter (Raw s) g v
Tᴳ (inj₂ (inj₁ (reduce s maxᶜ g {v})))   x vt =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (LinR.⟦ reduce s maxᶜ g {v} ⟧ᴳ x (I.⟦ g ⟧ z))) (vt z))
Tᴳ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b))) xs vs =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → BC.T b (gatherAll fs xs z) (gatherAll fs vs z))
Tᴳ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b {v}))) xs vs =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → Sm._*_ s (O._≥ᶜ_ s (BodyR.⟦ b ⟧ (gatherAll fs xs z))
                             (LinR.⟦ mapReduce s maxᶜ fs g b {v} ⟧ᴳ xs (I.⟦ g ⟧ z)))
                    (BC.T b (gatherAll fs xs z) (gatherAll fs vs z)))
Tᴳ (inj₂ (inj₂ (iota s n)))              _ _ _ = Sm.0# s
Tᴳ (inj₂ (inj₂ (uitofpᵀ s t Z)))         _ _ _ = Sm.0# t
Tᴳ (inj₂ (inj₂ (scalarᵀ s)))             _ _ _ = Sm.0# s
Tᴳ (inj₂ (inj₂ (gather s t n Y Z)))      (_ , i) (vx , _) (y , z) =
  vx (Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n (i y) , z)

Defᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → Set ℓ₂
Defᴳ (inj₁ (inj₁ g))                       = BC.Defᴳ g
Defᴳ (inj₁ (inj₂ (cast s t)))              _ = DefCast (isFloat s ∧ isFloat t) s t
Defᴳ (inj₂ (inj₁ (map s fs b)))            xs = ∀ z → BC.Def b (gatherAll fs xs z)
Defᴳ (inj₂ (inj₁ (mapReduce s c fs g b)))  xs = ∀ z → BC.Def b (gatherAll fs xs z)
Defᴳ _                                     _ = ⊤

import AD.Reverse.Correct zeroᵗ plusᵗ Rᴳ Zᴳ (Rs s₀) ⟦_⟧ᵀ as RC
module M = RC.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ

------------------------------------------------------------------------
-- Maybe-valued obligations

-- Q holds of a rule that exists; vacuous when there is none.
AllM : ∀ {a q} {A : Set a} (Q : A → Set q) → Maybe A → Set q
AllM {q = q} Q nothing  = ⊤ {q}
AllM         Q (just a) = Q a

allM : ∀ {a q} {A : Set a} {Q : A → Set q} → (∀ a → Q a) → ∀ m → AllM Q m
allM h nothing  = tt
allM h (just a) = h a

bindM : ∀ {a b q p} {A : Set a} {B : Set b} {Q : A → Set q} (P : Maybe B → Set p) → P nothing →
        (m : Maybe A) → AllM Q m → (k : A → Maybe B) → (∀ a → Q a → P (k a)) → P (m >>= k)
bindM P Pn nothing  _ k h = Pn
bindM P Pn (just a) q k h = h a q

-- Quantifying over an environment outside or inside.
swapM : ∀ {a e q} {A : Set a} {E : Set e} {Q : E → A → Set q} →
        (m : Maybe A) → (∀ ρ → AllM (Q ρ) m) → AllM (λ a → ∀ ρ → Q ρ a) m
swapM nothing  h = tt
swapM (just a) h = λ ρ → h ρ

-- A check that succeeds.
allCheck : ∀ b → AllM {A = True b} (λ _ → ⊤ {ℓ₂}) (check b)
allCheck true  = tt
allCheck false = tt

ifM : ∀ {a q} {A : Set a} {Q : A → Set q} (b : Bool) {x y : Maybe A} →
      AllM Q x → AllM Q y → AllM Q (if b then x else y)
ifM true  x y = x
ifM false x y = y

-- What genOK asks, for one generator.
Qσ : ∀ {A B} → Σ A B → (A × B ⇒ A) → Set (c ⊔ ℓ ⊔ ℓ₂)
Qσ {A} {B} σ r = ∀ x b v → Defᴳ σ x → M.dot A (⟦ r ⟧ᶠ (x , b)) v ≈ M.dot B b (Tᴳ σ x v)

fromAll : ∀ {A B} (σ : Σ A B) (m : Maybe (A × B ⇒ A)) → AllM (Qσ σ) m → M.OK (gen σ) m
fromAll σ nothing  _ = tt
fromAll σ (just r) q = q

------------------------------------------------------------------------
-- Small facts about dot products

dotS-zeroˡ : ∀ s e (v : Car s) → BC.dotS s e (Sm.0# s) v ≈ 0#
dotS-zeroˡ s (yes refl) v = zeroˡ v
dotS-zeroˡ s (no _)     v = ≈refl

dotS-zeroʳ : ∀ s e (b : Car s) → BC.dotS s e b (Sm.0# s) ≈ 0#
dotS-zeroʳ s (yes refl) b = zeroʳ b
dotS-zeroʳ s (no _)     b = ≈refl

dotS-no : ∀ s e → ¬ (s ≡ s₀) → ∀ (x y : Car s) → BC.dotS s e x y ≈ 0#
dotS-no s (yes p) n x y = ⊥-elim (n p)
dotS-no s (no _)  n x y = ≈refl

dotTE-zeroˡ : ∀ s Z e (v : P Z → Car s) → dotTE s Z e (λ _ → Sm.0# s) v ≈ 0#
dotTE-zeroˡ s Z (yes refl) v = ∑-zero ⌜ Z ⌝ (λ p → zeroˡ (v p))
dotTE-zeroˡ s Z (no _)     v = ≈refl

dotTE-zeroʳ : ∀ s Z e (b : P Z → Car s) → dotTE s Z e b (λ _ → Sm.0# s) ≈ 0#
dotTE-zeroʳ s Z (yes refl) b = ∑-zero ⌜ Z ⌝ (λ p → zeroʳ (b p))
dotTE-zeroʳ s Z (no _)     b = ≈refl

idᵃ-sem : ∀ Z (z : P Z) → ⟦ idᵃ Z ⟧ᵃ z ≡ z
idᵃ-sem Z z = ≡.trans (⟦⟧-fromⁱ (I.idⁱ Z) z) (I.⟦⟧-id Z z)

plusT : ∀ s Z e (a a′ v : P Z → Car s) →
        dotTE s Z e (λ z → Sm._+_ s (a (⟦ idᵃ Z ⟧ᵃ z)) (a′ (⟦ idᵃ Z ⟧ᵃ z))) v
          ≈ dotTE s Z e a v + dotTE s Z e a′ v
plusT s Z (yes refl) a a′ v =
  trans (∑-cong ⌜ Z ⌝ pt) (∑-+ ⌜ Z ⌝ _ _)
  where pt : ∀ z → (a (⟦ idᵃ Z ⟧ᵃ z) + a′ (⟦ idᵃ Z ⟧ᵃ z)) * v z ≈ a z * v z + a′ z * v z
        pt z = trans (*-congʳ (+-cong (reflexive (cong a (idᵃ-sem Z z))) (reflexive (cong a′ (idᵃ-sem Z z)))))
                     (distribʳ (v z) (a z) (a′ z))
plusT s Z (no _)     a a′ v = sym (+-identityˡ 0#)

------------------------------------------------------------------------
-- Zero and plus

zeroOK : ∀ t → M.ZOK (‵ t) (zeroᵗ t)
zeroOK (scalar s)   = BC.zeroOK (scalar s)
zeroOK (tensor Z s) = λ v → dotTE-zeroˡ s Z (s ≟ˢ s₀) v

plusOK : ∀ t → M.POK (‵ t) (plusᵗ t)
plusOK (scalar s)   = BC.plusOK (scalar s)
plusOK (tensor Z s) = λ a a′ v → plusT s Z (s ≟ˢ s₀) a a′ v

monoM : ∀ {a q q′} {A : Set a} {Q : A → Set q} {Q′ : A → Set q′} →
        (∀ a → Q a → Q′ a) → ∀ m → AllM Q m → AllM Q′ m
monoM h nothing  _ = tt
monoM h (just a) q = h a q

------------------------------------------------------------------------
-- Comparisons and casts

ltAll : ∀ s → AllM (Qσ (inj₁ (inj₂ (lt s)))) (AF.Rᶜ (lt s))
ltAll s = λ { (x , y) b (v , w) _ →
  trans (+-cong (dotS-zeroˡ s (s ≟ˢ s₀) v) (dotS-zeroˡ s (s ≟ˢ s₀) w))
        (trans (+-identityˡ 0#) (sym (dotS-zeroʳ i1 (i1 ≟ˢ s₀) b))) }

castBack′ : ∀ s t → Maybe (S s × S t ⇒ S s)
castBack′ s t = check (castable t s) >>= λ ok → just (gen (inj₁ (inj₂ (cast t s {ok}))) ∘ π₂)

QC : Bool → ∀ s t → (S s × S t ⇒ S s) → Set (c ⊔ ℓ ⊔ ℓ₂)
QC b s t r = ∀ (x : Car s) (y : Car t) (v : Car s) → DefCast b s t →
             BC.dotS s (s ≟ˢ s₀) (⟦ r ⟧ᶠ (x , y)) v ≈ BC.dotS t (t ≟ˢ s₀) y (Tcast b s t v)

castAll : ∀ s t b → AllM (QC b s t) (if b then castBack′ s t else just (embed (zeroᴮ s)))
castAll s t false = λ x y v _ → trans (dotS-zeroˡ s (s ≟ˢ s₀) v) (sym (dotS-zeroʳ t (t ≟ˢ s₀) y))
castAll s t true  =
  bindM {Q = λ _ → ⊤ {ℓ₂}} (AllM (QC true s t)) tt (check (castable t s)) (allCheck (castable t s))
    (λ ok → just (gen (inj₁ (inj₂ (cast t s {ok}))) ∘ π₂))
    (λ ok _ x y v d → castTrue s t x y v d ok)
  where
    castTrue : ∀ s t (x : Car s) (y : Car t) (v : Car s) → DefCast true s t → (ok : True (castable t s)) →
               BC.dotS s (s ≟ˢ s₀) (⟦ gen (inj₁ (inj₂ (cast t s {ok}))) ∘ π₂ {S s} {S t} ⟧ᶠ (x , y)) v
                 ≈ BC.dotS t (t ≟ˢ s₀) y (Tcast true s t v)
    castTrue s t x y v (lift (ns , nt)) ok =
      trans (dotS-no s (s ≟ˢ s₀) ns _ _) (sym (dotS-no t (t ≟ˢ s₀) nt _ _))

------------------------------------------------------------------------
-- Embedded scalar bodies

embed-sem : ∀ {A B} (f : A A.⇒ B) x → ⟦ embed f ⟧ᶠ x ≡ BodyR.⟦ f ⟧ x
embed-sem A.id        x = refl
embed-sem (g A.∘ f)   x = ≡.trans (cong ⟦ embed g ⟧ᶠ (embed-sem f x)) (embed-sem g (BodyR.⟦ f ⟧ x))
embed-sem (A.gen g)   x = refl
embed-sem A.!         x = refl
embed-sem A.π₁        x = refl
embed-sem A.π₂        x = refl
embed-sem A.⟨ f , g ⟩ x = cong₂ _,_ (embed-sem f x) (embed-sem g x)

-- Body generators only have scalar objects, where the two inner
-- products (here and AD.Body.Correct) agree.
private
  d1 : ∀ s (x y : Car s) → M.dot (S s) x y ≡ BC.dot (S s) x y
  d1 s x y = refl
  d2 : ∀ s (x y : ⟦ S s × S s ⟧ₒ) → M.dot (S s × S s) x y ≡ BC.dot (S s × S s) x y
  d2 s (x , x′) (y , y′) = refl

bodyDot : ∀ {A B} (σ : Body A B) →
          (∀ x y → M.dot A x y ≡ BC.dot A x y) ∧ₚ (∀ x y → M.dot B x y ≡ BC.dot B x y)
bodyDot (inj₁ (add s))     = d2 s , d1 s
bodyDot (inj₁ (mul s))     = d2 s , d1 s
bodyDot (inj₁ (const s n)) = (λ _ _ → refl) , d1 s
bodyDot (inj₂ (sub s))     = d2 s , d1 s
bodyDot (inj₂ (div s))     = d2 s , d1 s
bodyDot (inj₂ (max s))     = d2 s , d1 s
bodyDot (inj₂ (ge s))      = d2 s , d1 s
bodyDot (inj₂ (exp s))     = d1 s , d1 s
bodyDot (inj₂ (log s))     = d1 s , d1 s
bodyDot (inj₂ (sqrt s))    = d1 s , d1 s
bodyDot (inj₂ (sin s))     = d1 s , d1 s
bodyDot (inj₂ (cos s))     = d1 s , d1 s
bodyDot (inj₂ (xori s))    = d2 s , d1 s
bodyDot (inj₂ (shrui s))   = d2 s , d1 s
bodyDot (inj₂ (shli s))    = d2 s , d1 s
bodyDot (inj₂ (remui s))   = d2 s , d1 s
bodyDot (inj₂ (uitofp s t)) = d1 s , d1 t

bodyAll : ∀ {A B} (σ : Body A B) (m : Maybe (A × B A.⇒ A)) → BC.OK (A.gen σ) m →
          AllM (Qσ (inj₁ (inj₁ σ))) (m >>= λ r → just (embed r))
bodyAll σ nothing  _  = tt
bodyAll {A} {B} σ (just r) ok = λ x b v d →
  ≈-trans′ (reflexive (≡.trans (proj₁ (bodyDot σ) _ v) (cong (λ y → BC.dot A y v) (embed-sem r (x , b)))))
           (≈-trans′ (ok x b v d) (reflexive (≡.sym (proj₂ (bodyDot σ) b _))))
  where ≈-trans′ = trans

------------------------------------------------------------------------
-- Iota

iotaAll : ∀ s n → AllM (Qσ (inj₂ (inj₂ (iota s n)))) (AF.Rᴵ (iota s n))
iotaAll s n = λ x b v _ → sym (dotTE-zeroʳ s (I.ι n) (s ≟ˢ s₀) b)

uitofpAll : ∀ s t Z .{w} → AllM (Qσ (inj₂ (inj₂ (uitofpᵀ s t Z {w})))) (AF.Rᴵ (uitofpᵀ s t Z {w}))
uitofpAll s t Z = λ x b v _ →
  trans (dotTE-zeroˡ s Z (s ≟ˢ s₀) v) (sym (dotTE-zeroʳ t Z (t ≟ˢ s₀) b))

scalarAll : ∀ s .{w} → AllM (Qσ (inj₂ (inj₂ (scalarᵀ s {w})))) (AF.Rᴵ (scalarᵀ s {w}))
scalarAll s = λ x b v _ →
  trans (dotS-zeroˡ s (s ≟ˢ s₀) v) (sym (dotTE-zeroʳ s I.𝟏 (s ≟ˢ s₀) b))

------------------------------------------------------------------------
-- Linalg: the cotangents of the inputs (AD.Full.Cot)
--
-- Notation: at s₀ (the only scalar with a non-trivial inner product),
-- for an op with iteration space Z, inputs Ss read through `all`, and an
-- environment ρ,
--   qv z   the arguments of the body at z
--   pv z   the extra arguments (the output cotangent, the max)
--   cv z   the cotangent of the body's output at z
--   Rz z   the body's reverse derivative at (qv z, cv z)
-- The input i has cotangent  p ↦ Σ_{z : fᵢ z = p} (Rz z)ᵢ  (a scatter),
-- and its pairing with a tangent vᵢ is Σ_z (Rz z)ᵢ · vᵢ(fᵢ z) by
-- adjointness; the sum over inputs is Σ_z ⟨ Rz z , args of v at z ⟩.

Y₀ : Dec (s₀ ≡ s₀)
Y₀ = yes refl

bridgeI : ∀ s Ss (a v : ⟦ Ins Ss s ⟧ₒ) → M.dot (Ins Ss s) a v ≡ dotIE s Ss (s ≟ˢ s₀) a v
bridgeI s []       a        v        = refl
bridgeI s (Z ∷ Ss) (a , as) (v , vs) =
  cong (λ u → dotTE s Z (s ≟ˢ s₀) a v + u) (bridgeI s Ss as vs)

bridgeA : ∀ s Ss (a v : ⟦ Args Ss s ⟧ₒ) → BC.dot (Args Ss s) a v ≡ dotAE s Ss (s ≟ˢ s₀) a v
bridgeA s []       a        v        = refl
bridgeA s (Z ∷ Ss) (a , as) (v , vs) =
  cong (λ u → BC.dotS s (s ≟ˢ s₀) a v + u) (bridgeA s Ss as vs)

dotIE-no : ∀ s Ss (n : ¬ s ≡ s₀) (a v : ⟦ Ins Ss s ⟧ₒ) → dotIE s Ss (no n) a v ≈ 0#
dotIE-no s []       n a        v        = ≈refl
dotIE-no s (Z ∷ Ss) n (a , as) (v , vs) = trans (+-cong ≈refl (dotIE-no s Ss n as vs)) (+-identityˡ 0#)

-- Concatenating the extra inputs and the op's own.
catV : ∀ {s Z Ps Ss} → Maps Z Ps → ⟦ Ins Ps s ⟧ₒ → ⟦ Ins Ss s ⟧ₒ → ⟦ Ins (Ps ++ Ss) s ⟧ₒ
catV []       a        b = b
catV (_ ∷ fs) (x , xs) b = x , catV fs xs b

insEq : ∀ {s Z Ps Ss X} (pre : Maps Z Ps) (a : X ⇒ Ins Ps s) (b : X ⇒ Ins Ss s) (ρ : ⟦ X ⟧ₒ) →
        ⟦ catIns pre a b ⟧ᶠ ρ ≡ catV pre (⟦ a ⟧ᶠ ρ) (⟦ b ⟧ᶠ ρ)
insEq []       a b ρ = refl
insEq (_ ∷ fs) a b ρ = cong (λ u → proj₁ (⟦ a ⟧ᶠ ρ) , u) (insEq fs (π₂ ∘ a) b ρ)

splitG : ∀ {s Z Ps Ss} (pre : Maps Z Ps) (all : Maps Z Ss) (p : ⟦ Ins Ps s ⟧ₒ) (q : ⟦ Ins Ss s ⟧ₒ) (z : P Z) →
         BodyR.⟦ splitArgs {s} {Z} {Ps} {Ss} pre ⟧ (gatherAll (pre ++ᵐ all) (catV pre p q) z)
           ≡ (gatherAll pre p z , gatherAll all q z)
splitG []       all p        q z = refl
splitG (f ∷ fs) all (x , xs) q z =
  cong (λ u → (x (⟦ f ⟧ᵃ z) , proj₁ u) , proj₂ u) (splitG fs all xs q z)

-- toⁱ computes the same map.
toⁱ-ok : ∀ {Z W} (f : Z ⇒ᵃ W) → AllM (λ g → ∀ z → I.⟦ g ⟧ z ≡ ⟦ f ⟧ᵃ z) (toⁱ f)
toⁱ-ok Af.unit         = λ z → refl
toⁱ-ok (Af.ax a)       = λ z → refl
toⁱ-ok (Af.win _ _ _)  = tt
toⁱ-ok (f Af., g)      =
  bindM (AllM (λ h → ∀ z → I.⟦ h ⟧ z ≡ ⟦ f Af., g ⟧ᵃ z)) tt (toⁱ f) (toⁱ-ok f) _ (λ f′ qf →
  bindM (AllM (λ h → ∀ z → I.⟦ h ⟧ z ≡ ⟦ f Af., g ⟧ᵃ z)) tt (toⁱ g) (toⁱ-ok g) _ (λ g′ qg →
  λ z → cong₂ _,_ (qf z) (qg z)))

module Core {Z : Prod} {Ps Ss : List Prod} {X : Obj}
  (all : Maps Z Ss) (pre : Maps Z Ps) (preIns : X ⇒ Ins Ps s₀) (xs : X ⇒ Ins Ss s₀)
  (cB : Args Ps s₀ × Args Ss s₀ A.⇒ S s₀) (Rb : Args Ss s₀ × S s₀ A.⇒ Args Ss s₀)
  (ρ : ⟦ X ⟧ₒ) where

  module C = Cot {s₀} {Z} {Ps} {Ss} {X} all pre preIns xs cB Rb

  qv : P Z → ⟦ Args Ss s₀ ⟧ₒ
  qv z = gatherAll {s₀} all (⟦ xs ⟧ᶠ ρ) z

  pv : P Z → ⟦ Args Ps s₀ ⟧ₒ
  pv z = gatherAll {s₀} pre (⟦ preIns ⟧ᶠ ρ) z

  cv : P Z → Carrier
  cv z = BodyR.⟦ cB ⟧ (pv z , qv z)

  Rz : P Z → ⟦ Args Ss s₀ ⟧ₒ
  Rz z = BodyR.⟦ Rb ⟧ (qv z , cv z)

  -- The body at an iteration point of the new op is the reverse
  -- derivative of the original body.
  bodyEq : ∀ {Ss′} (sel : Args Ss s₀ A.⇒ Args Ss′ s₀) z →
           BodyR.⟦ C.body sel ⟧ (gatherAll (pre ++ᵐ all) (⟦ C.ins ⟧ᶠ ρ) z) ≡ BodyR.⟦ sel ⟧ (Rz z)
  bodyEq sel z = cong (λ u → BodyR.⟦ sel ⟧ (BodyR.⟦ Rb ⟧ (proj₂ u , BodyR.⟦ cB ⟧ u))) eq
    where
      eq : BodyR.⟦ splitArgs pre ⟧ (gatherAll (pre ++ᵐ all) (⟦ C.ins ⟧ᶠ ρ) z) ≡ (pv z , qv z)
      eq = ≡.trans
             (cong (λ w → BodyR.⟦ splitArgs pre ⟧ (gatherAll (pre ++ᵐ all) w z)) (insEq pre preIns xs ρ))
             (splitG pre all (⟦ preIns ⟧ᶠ ρ) (⟦ xs ⟧ᶠ ρ) z)

  -- What the cotangents of the remaining inputs fs satisfy, for the
  -- selection sel of the body's reverse derivative.
  GoJ : ∀ {Ss′} → Maps Z Ss′ → (Args Ss s₀ A.⇒ Args Ss′ s₀) → (X ⇒ Ins Ss′ s₀) → Set (c ⊔ ℓ)
  GoJ {Ss′} fs sel r =
    ∀ vs → dotIE s₀ Ss′ Y₀ (⟦ r ⟧ᶠ ρ) vs
           ≈ ∑ ⌜ Z ⌝ (λ z → dotAE s₀ Ss′ Y₀ (BodyR.⟦ sel ⟧ (Rz z)) (gatherAll {s₀} fs vs z))

  -- The same for the cotangent of one input, read through f.
  CJ : ∀ {W Ss′} → Z ⇒ᵃ W → (Args Ss s₀ A.⇒ Args (W ∷ Ss′) s₀) → (X ⇒ Tsr W s₀) → Set (c ⊔ ℓ)
  CJ {W} f sel r =
    ∀ v₁ → dotTE s₀ W Y₀ (⟦ r ⟧ᶠ ρ) v₁
           ≈ ∑ ⌜ Z ⌝ (λ z → proj₁ (BodyR.⟦ sel ⟧ (Rz z)) * v₁ (⟦ f ⟧ᵃ z))

  -- The scalar contribution of the body at z (what the new map computes).
  w : ∀ {W Ss′} → (Args Ss s₀ A.⇒ Args (W ∷ Ss′) s₀) → P Z → Carrier
  w {W} {Ss′} sel z =
    proj₁ (BodyR.⟦ C.body {W ∷ Ss′} sel ⟧ (gatherAll (pre ++ᵐ all) (⟦ C.ins ⟧ᶠ ρ) z))

  -- The cotangent of an input: by adjointness of gathering through f
  -- (an index map: toⁱ, through the mapReduce; a window: the scatter).
  cotAuxOK : ∀ {W Ss′} (f : Z ⇒ᵃ W) (m : Maybe (Z ⇒ⁱ W)) (sel : Args Ss s₀ A.⇒ Args (W ∷ Ss′) s₀) →
             AllM (λ g → ∀ z → I.⟦ g ⟧ z ≡ ⟦ f ⟧ᵃ z) m → AllM (CJ f sel) (C.cotAux f m sel)
  cotAuxOK {W} {Ss′} f (just g) sel e =
    bindM (AllM (CJ f sel)) tt
          (check (validMapReduce s₀ sumᶜ (pre ++ᵐ all) g)) (allCheck (validMapReduce s₀ sumᶜ (pre ++ᵐ all) g)) _ (λ ok _ →
    λ v₁ → trans (Adj.adjʳ g (w {W} {Ss′} sel) v₁)
                 (∑-cong ⌜ Z ⌝ (λ z → *-cong (reflexive (cong proj₁ (bodyEq {W ∷ Ss′} sel z)))
                                             (reflexive (cong v₁ (e z))))))
  cotAuxOK {W} {Ss′} f nothing sel _ =
    λ v₁ → trans (Adj.adjʳᶠ ⟦ f ⟧ᵃ (w {W} {Ss′} sel) v₁)
                 (∑-cong ⌜ Z ⌝ (λ z → *-congʳ (reflexive (cong proj₁ (bodyEq {W ∷ Ss′} sel z)))))

  step : ∀ {W Ss′} (f : Z ⇒ᵃ W) (fs : Maps Z Ss′) (sel : Args Ss s₀ A.⇒ Args (W ∷ Ss′) s₀)
         (c : X ⇒ Tsr W s₀) (rest : X ⇒ Ins Ss′ s₀) → CJ f sel c → GoJ fs (A.π₂ A.∘ sel) rest →
         GoJ (f Signature.Linalg.∷ fs) sel ⟨ c , rest ⟩
  step {W} {Ss′} f fs sel c rest cj ih (v₁ , vs) = begin
    dotTE s₀ W Y₀ (⟦ c ⟧ᶠ ρ) v₁ + dotIE s₀ Ss′ Y₀ (⟦ rest ⟧ᶠ ρ) vs
      ≈⟨ +-cong (cj v₁) (ih vs) ⟩
    ∑ ⌜ Z ⌝ (λ z → proj₁ (BodyR.⟦ sel ⟧ (Rz z)) * v₁ (⟦ f ⟧ᵃ z))
      + ∑ ⌜ Z ⌝ (λ z → dotAE s₀ Ss′ Y₀ (proj₂ (BodyR.⟦ sel ⟧ (Rz z))) (gatherAll {s₀} fs vs z))
      ≈⟨ sym (∑-+ ⌜ Z ⌝ _ _) ⟩
    ∑ ⌜ Z ⌝ (λ z → proj₁ (BodyR.⟦ sel ⟧ (Rz z)) * v₁ (⟦ f ⟧ᵃ z)
                   + dotAE s₀ Ss′ Y₀ (proj₂ (BodyR.⟦ sel ⟧ (Rz z))) (gatherAll {s₀} fs vs z))  ∎

  goOK : ∀ {Ss′} (fs : Maps Z Ss′) (sel : Args Ss s₀ A.⇒ Args Ss′ s₀) → AllM (GoJ fs sel) (C.go fs sel)
  goOK []       sel = λ vs → sym (∑-0 ⌜ Z ⌝)
  goOK (f Signature.Linalg.∷ fs) sel =
    bindM (AllM (GoJ (f Signature.Linalg.∷ fs) sel)) tt (C.cot f sel) (cotAuxOK f (toⁱ f) sel (toⁱ-ok f)) _ (λ c cj →
    bindM (AllM (GoJ (f Signature.Linalg.∷ fs) sel)) tt
          (C.go fs (A.π₂ A.∘ sel)) (goOK fs (A.π₂ A.∘ sel)) _ (λ rest ih →
    step f fs sel c rest cj ih))

  -- Given the body's own correctness (at each iteration point), the
  -- cotangents' pairing is Σ_z cv z · (the body's tangent at z).
  module Body (b : Args Ss s₀ A.⇒ S s₀)
    (bh : ∀ q c vq → BC.Def b q →
          dotAE s₀ Ss Y₀ (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ c * BC.T b q vq) where

    core : ∀ r → GoJ all A.id r → ∀ vs → (∀ z → BC.Def b (qv z)) →
           dotIE s₀ Ss Y₀ (⟦ r ⟧ᶠ ρ) vs
             ≈ ∑ ⌜ Z ⌝ (λ z → cv z * BC.T b (qv z) (gatherAll {s₀} all vs z))
    core r gj vs d =
      trans (gj vs) (∑-cong ⌜ Z ⌝ (λ z → bh (qv z) (cv z) (gatherAll {s₀} all vs z) (d z)))

------------------------------------------------------------------------
-- map

mapYes : ∀ {Z Ss} (fs : Maps Z Ss) (b : Args Ss s₀ A.⇒ S s₀)
         (Rb : Args Ss s₀ × S s₀ A.⇒ Args Ss s₀) →
         (∀ q c vq → BC.Def b q → dotAE s₀ Ss Y₀ (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ c * BC.T b q vq) →
         AllM (λ r → ∀ (ρ : ⟦ Ins Ss s₀ × Tsr Z s₀ ⟧ₒ) vv →
                 (∀ z → BC.Def b (gatherAll {s₀} fs (proj₁ ρ) z)) →
                 dotIE s₀ Ss Y₀ (⟦ r ⟧ᶠ ρ) vv
                   ≈ dotTE s₀ Z Y₀ (proj₂ ρ)
                       (λ z → BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z)))
              (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
mapYes {Z} {Ss} fs b Rb bh =
  swapM (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb) (λ ρ →
    monoM (λ r gj vv d →
             trans (Core.Body.core fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb ρ b bh r gj vv d)
                   (∑-cong ⌜ Z ⌝ (λ z → *-congʳ (reflexive (cong (proj₂ ρ) (idᵃ-sem Z z))))))
          (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
          (Core.goOK {X = Ins Ss s₀ × Tsr Z s₀} fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb ρ fs A.id))

------------------------------------------------------------------------
-- mapReduce, sum combiner

msumYes : ∀ {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s₀ A.⇒ S s₀)
          (Rb : Args Ss s₀ × S s₀ A.⇒ Args Ss s₀) →
          (∀ q c vq → BC.Def b q → dotAE s₀ Ss Y₀ (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ c * BC.T b q vq) →
          AllM (λ r → ∀ (ρ : ⟦ Ins Ss s₀ × Tsr W s₀ ⟧ₒ) vv →
                  (∀ z → BC.Def b (gatherAll {s₀} fs (proj₁ ρ) z)) →
                  dotIE s₀ Ss Y₀ (⟦ r ⟧ᶠ ρ) vv
                    ≈ dotTE s₀ W Y₀ (proj₂ ρ)
                        (Linear.Einsum.Base.scatter (Raw s₀) g
                          (λ z → BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z))))
               (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
msumYes {Z} {Ss} {W} fs g b Rb bh =
  swapM (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb) (λ ρ →
    monoM (λ r gj vv d →
             trans (Core.Body.core fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb ρ b bh r gj vv d)
             (trans (∑-cong ⌜ Z ⌝ (λ z → *-congʳ (reflexive (cong (proj₂ ρ) (⟦⟧-fromⁱ g z)))))
                    (sym (Adj.adjˡ g (proj₂ ρ)
                            (λ z → BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z))))))
          (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
          (Core.goOK {X = Ins Ss s₀ × Tsr W s₀} fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb ρ fs A.id))

------------------------------------------------------------------------
-- mapReduce, max combiner

mmaxYes : ∀ {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s₀ A.⇒ S s₀)
          .{v : True (validMapReduce s₀ maxᶜ fs g)} (fl : True (isFloat s₀))
          (Rb : Args Ss s₀ × S s₀ A.⇒ Args Ss s₀) →
          (∀ q c vq → BC.Def b q → dotAE s₀ Ss Y₀ (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ c * BC.T b q vq) →
          AllM (λ r → ∀ (ρ : ⟦ Ins Ss s₀ × Tsr W s₀ ⟧ₒ) vv →
                  (∀ z → BC.Def b (gatherAll {s₀} fs (proj₁ ρ) z)) →
                  dotIE s₀ Ss Y₀ (⟦ r ⟧ᶠ ρ) vv
                    ≈ dotTE s₀ W Y₀ (proj₂ ρ)
                        (Linear.Einsum.Base.scatter (Raw s₀) g
                          (λ z → O._≥ᶜ_ s₀ (BodyR.⟦ b ⟧ (gatherAll {s₀} fs (proj₁ ρ) z))
                                           (LinR.⟦ mapReduce s₀ maxᶜ fs g b {v} ⟧ᴳ (proj₁ ρ) (I.⟦ g ⟧ z))
                                 * BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z))))
               (Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
                  ⟨ π₂ , ⟨ L (mapReduce s₀ maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁
                  (mulᴮ s₀ (A.π₁ A.∘ A.π₁)
                     (A.gen (inj₂ (ge s₀ {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩))
                  Rb)
mmaxYes {Z} {Ss} {W} fs g b {v} fl Rb bh =
  swapM cots (λ ρ →
    monoM (λ r gj vv d →
             trans (Core.Body.core fs (fromⁱ g ∷ fromⁱ g ∷ [])
                      ⟨ π₂ , ⟨ L (mapReduce s₀ maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁ cB Rb ρ b bh r gj vv d)
             (trans (∑-cong ⌜ Z ⌝ (λ z → pt ρ vv z))
                    (sym (Adj.adjˡ g (proj₂ ρ) (w ρ vv)))))
          cots
          (Core.goOK {X = Ins Ss s₀ × Tsr W s₀} fs (fromⁱ g ∷ fromⁱ g ∷ [])
             ⟨ π₂ , ⟨ L (mapReduce s₀ maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁ cB Rb ρ fs A.id))
  where
    cB = mulᴮ s₀ (A.π₁ A.∘ A.π₁)
           (A.gen (inj₂ (ge s₀ {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩)
    cots = Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
             ⟨ π₂ , ⟨ L (mapReduce s₀ maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁ cB Rb
    w : ∀ (ρ : ⟦ Ins Ss s₀ × Tsr W s₀ ⟧ₒ) vv → P Z → Carrier
    w ρ vv z = O._≥ᶜ_ s₀ (BodyR.⟦ b ⟧ (gatherAll {s₀} fs (proj₁ ρ) z))
                         (LinR.⟦ mapReduce s₀ maxᶜ fs g b {v} ⟧ᴳ (proj₁ ρ) (I.⟦ g ⟧ z))
               * BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z)
    pt : ∀ ρ vv z →
         (proj₂ ρ (⟦ fromⁱ g ⟧ᵃ z)
            * O._≥ᶜ_ s₀ (BodyR.⟦ b ⟧ (gatherAll {s₀} fs (proj₁ ρ) z))
                         (LinR.⟦ mapReduce s₀ maxᶜ fs g b {v} ⟧ᴳ (proj₁ ρ) (⟦ fromⁱ g ⟧ᵃ z)))
           * BC.T b (gatherAll {s₀} fs (proj₁ ρ) z) (gatherAll {s₀} fs vv z)
         ≈ proj₂ ρ (I.⟦ g ⟧ z) * w ρ vv z
    pt ρ vv z =
      trans (*-congʳ (reflexive (cong (λ u → proj₂ ρ u
                 * O._≥ᶜ_ s₀ (BodyR.⟦ b ⟧ (gatherAll {s₀} fs (proj₁ ρ) z))
                              (LinR.⟦ mapReduce s₀ maxᶜ fs g b {v} ⟧ᴳ (proj₁ ρ) u)) (⟦⟧-fromⁱ g z))))
            (*-assoc _ _ _)

------------------------------------------------------------------------
-- reduce

redSumE : ∀ s e {Z W} (g : Z ⇒ⁱ W) (ȳ : P W → Car s) (v : P Z → Car s) →
          dotTE s Z e (λ z → ȳ (⟦ fromⁱ g ⟧ᵃ z)) v
            ≈ dotTE s W e ȳ (Linear.Einsum.Base.scatter (Raw s) g v)
redSumE s (yes refl) {Z} g ȳ v =
  trans (∑-cong ⌜ Z ⌝ (λ z → *-congʳ (reflexive (cong ȳ (⟦⟧-fromⁱ g z)))))
        (sym (Adj.adjˡ g ȳ v))
redSumE s (no _) g ȳ v = ≈refl

redMaxE : ∀ s e {Z W} (g : Z ⇒ⁱ W) (ȳ : P W → Car s) (x vt : P Z → Car s) (Y : P W → Car s) →
          dotTE s Z e (λ z → Sm._*_ s (ȳ (⟦ fromⁱ g ⟧ᵃ z))
                                      (O._≥ᶜ_ s (x (⟦ idᵃ Z ⟧ᵃ z)) (Y (⟦ fromⁱ g ⟧ᵃ z)))) vt
            ≈ dotTE s W e ȳ (Linear.Einsum.Base.scatter (Raw s) g
                (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (Y (I.⟦ g ⟧ z))) (vt z)))
redMaxE s (yes refl) {Z} g ȳ x vt Y =
  trans (∑-cong ⌜ Z ⌝ (λ z →
          trans (*-congʳ (reflexive (cong₂ (λ u w → ȳ u * O._≥ᶜ_ s₀ (x w) (Y u))
                                           (⟦⟧-fromⁱ g z) (idᵃ-sem Z z))))
                (*-assoc _ _ _)))
        (sym (Adj.adjˡ g ȳ (λ z → O._≥ᶜ_ s₀ (x z) (Y (I.⟦ g ⟧ z)) * vt z)))
redMaxE s (no _) g ȳ x vt Y = ≈refl

redSumAll : ∀ s {Z W} (g : Z ⇒ⁱ W) .{p : True (Signature.Linalg.validReduce s sumᶜ g)} →
            AllM (Qσ (inj₂ (inj₁ (reduce s sumᶜ g {p})))) (AF.Rᴸ (reduce s sumᶜ g {p}))
redSumAll s g = λ x ȳ v _ → redSumE s (s ≟ˢ s₀) g ȳ v

redMaxAll : ∀ s {Z W} (g : Z ⇒ⁱ W) .{p : True (Signature.Linalg.validReduce s maxᶜ g)} →
            AllM (Qσ (inj₂ (inj₁ (reduce s maxᶜ g {p})))) (AF.Rᴸ (reduce s maxᶜ g {p}))
redMaxAll s {Z} {W} g {p} =
  bindM {Q = λ _ → ⊤ {ℓ₂}} (AllM (Qσ (inj₂ (inj₁ (reduce s maxᶜ g {p})))))
        tt (check (isFloat s)) (allCheck (isFloat s))
        (λ fl → just (L (map s (fromⁱ g ∷ idᵃ Z ∷ fromⁱ g ∷ [])
             (mulᴮ s A.π₁ (A.gen (inj₂ (ge s {fl})) A.∘
                           A.⟨ A.π₁ A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₂ ⟩)))
        ∘ ⟨ π₂ , ⟨ π₁ , ⟨ L (reduce s maxᶜ g {p}) ∘ π₁ , ! ⟩ ⟩ ⟩))
        (λ fl _ x ȳ v _ → redMaxE s (s ≟ˢ s₀) g ȳ x v (LinR.⟦ reduce s maxᶜ g {p} ⟧ᴳ x))

------------------------------------------------------------------------
-- The linalg generators with a body

fromOKB : ∀ {A B} (f : A A.⇒ B) (m : Maybe (A × B A.⇒ A)) → BC.OK f m →
          AllM (λ r → ∀ x b v → BC.Def f x →
                  BC.dot A (BodyR.⟦ r ⟧ (x , b)) v ≈ BC.dot B b (BC.T f x v)) m
fromOKB f nothing  _  = tt
fromOKB f (just r) ok = ok

-- The body's correctness, with the decision e made explicit.
bhE : ∀ s {Ss} (b : Args Ss s A.⇒ S s) (Rb : Args Ss s × S s A.⇒ Args Ss s) →
      (∀ x c v → BC.Def b x → BC.dot (Args Ss s) (BodyR.⟦ Rb ⟧ (x , c)) v
                              ≈ BC.dot (S s) c (BC.T b x v)) →
      ∀ q c vq → BC.Def b q →
      dotAE s Ss (s ≟ˢ s₀) (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ BC.dotS s (s ≟ˢ s₀) c (BC.T b q vq)
bhE s {Ss} b Rb ok q c vq d = trans (reflexive (≡.sym (bridgeA s Ss _ vq))) (ok q c vq d)

-- map
mapE : ∀ s e {Z Ss} (fs : Maps Z Ss) (b : Args Ss s A.⇒ S s)
       (Rb : Args Ss s × S s A.⇒ Args Ss s) →
       (∀ q c vq → BC.Def b q → dotAE s Ss e (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ BC.dotS s e c (BC.T b q vq)) →
       AllM (λ r → ∀ (ρ : ⟦ Ins Ss s × Tsr Z s ⟧ₒ) vv →
               (∀ z → BC.Def b (gatherAll fs (proj₁ ρ) z)) →
               dotIE s Ss e (⟦ r ⟧ᶠ ρ) vv
                 ≈ dotTE s Z e (proj₂ ρ)
                     (λ z → BC.T b (gatherAll fs (proj₁ ρ) z) (gatherAll fs vv z)))
            (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
mapE s (yes refl) fs b Rb bh = mapYes fs b Rb bh
mapE s (no n) {Z} {Ss} fs b Rb bh =
  allM (λ r ρ vv d → dotIE-no s Ss n (⟦ r ⟧ᶠ ρ) vv) (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)

mapAll : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s A.⇒ S s) →
         AllM (Qσ (inj₂ (inj₁ (map s fs b)))) (AF.Rᴸ (map s fs b))
mapAll s {Z} {Ss} fs b =
  bindM (AllM (Qσ (inj₂ (inj₁ (map s fs b))))) tt (RB.Rᵒ b)
        (fromOKB b (RB.Rᵒ b) (BC.correctᵒ b)) _ (λ Rb ok →
    monoM (λ r h x ȳ v d → trans (reflexive (bridgeI s Ss _ v)) (h (x , ȳ) v d))
          (Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
          (mapE s (s ≟ˢ s₀) fs b Rb (bhE s b Rb ok)))

-- mapReduce, sum
msumE : ∀ s e {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s A.⇒ S s)
        (Rb : Args Ss s × S s A.⇒ Args Ss s) →
        (∀ q c vq → BC.Def b q → dotAE s Ss e (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ BC.dotS s e c (BC.T b q vq)) →
        AllM (λ r → ∀ (ρ : ⟦ Ins Ss s × Tsr W s ⟧ₒ) vv →
                (∀ z → BC.Def b (gatherAll fs (proj₁ ρ) z)) →
                dotIE s Ss e (⟦ r ⟧ᶠ ρ) vv
                  ≈ dotTE s W e (proj₂ ρ)
                      (Linear.Einsum.Base.scatter (Raw s) g
                        (λ z → BC.T b (gatherAll fs (proj₁ ρ) z) (gatherAll fs vv z))))
             (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
msumE s (yes refl) fs g b Rb bh = msumYes fs g b Rb bh
msumE s (no n) {Z} {Ss} fs g b Rb bh =
  allM (λ r ρ vv d → dotIE-no s Ss n (⟦ r ⟧ᶠ ρ) vv) (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)

msumAll : ∀ s {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s A.⇒ S s)
          .{v : True (validMapReduce s sumᶜ fs g)} →
          AllM (Qσ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b {v}))))
               (AF.Rᴸ (mapReduce s sumᶜ fs g b {v}))
msumAll s {Z} {Ss} fs g b {v} =
  bindM (AllM (Qσ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b {v}))))) tt (RB.Rᵒ b)
        (fromOKB b (RB.Rᵒ b) (BC.correctᵒ b)) _ (λ Rb ok →
    monoM (λ r h x ȳ vt d → trans (reflexive (bridgeI s Ss _ vt)) (h (x , ȳ) vt d))
          (Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb)
          (msumE s (s ≟ˢ s₀) fs g b Rb (bhE s b Rb ok)))

-- mapReduce, max
mmaxE : ∀ s e {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s A.⇒ S s)
        .{v : True (validMapReduce s maxᶜ fs g)} (fl : True (isFloat s))
        (Rb : Args Ss s × S s A.⇒ Args Ss s) →
        (∀ q c vq → BC.Def b q → dotAE s Ss e (BodyR.⟦ Rb ⟧ (q , c)) vq ≈ BC.dotS s e c (BC.T b q vq)) →
        AllM (λ r → ∀ (ρ : ⟦ Ins Ss s × Tsr W s ⟧ₒ) vv →
                (∀ z → BC.Def b (gatherAll fs (proj₁ ρ) z)) →
                dotIE s Ss e (⟦ r ⟧ᶠ ρ) vv
                  ≈ dotTE s W e (proj₂ ρ)
                      (Linear.Einsum.Base.scatter (Raw s) g
                        (λ z → Sm._*_ s (O._≥ᶜ_ s (BodyR.⟦ b ⟧ (gatherAll fs (proj₁ ρ) z))
                                                  (LinR.⟦ mapReduce s maxᶜ fs g b {v} ⟧ᴳ (proj₁ ρ) (I.⟦ g ⟧ z)))
                                        (BC.T b (gatherAll fs (proj₁ ρ) z) (gatherAll fs vv z)))))
             (Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
                ⟨ π₂ , ⟨ L (mapReduce s maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁
                (mulᴮ s (A.π₁ A.∘ A.π₁)
                   (A.gen (inj₂ (ge s {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩))
                Rb)
mmaxE s (yes refl) fs g b {v} fl Rb bh = mmaxYes fs g b {v} fl Rb bh
mmaxE s (no n) {Z} {Ss} fs g b {v} fl Rb bh =
  allM (λ r ρ vv d → dotIE-no s Ss n (⟦ r ⟧ᶠ ρ) vv)
       (Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
          ⟨ π₂ , ⟨ L (mapReduce s maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁
          (mulᴮ s (A.π₁ A.∘ A.π₁)
             (A.gen (inj₂ (ge s {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩))
          Rb)

mmaxAll : ∀ s {Z Ss W} (fs : Maps Z Ss) (g : Z ⇒ⁱ W) (b : Args Ss s A.⇒ S s)
          .{v : True (validMapReduce s maxᶜ fs g)} →
          AllM (Qσ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b {v}))))
               (AF.Rᴸ (mapReduce s maxᶜ fs g b {v}))
mmaxAll s {Z} {Ss} fs g b {v} =
  bindM (AllM (Qσ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b {v}))))) tt (RB.Rᵒ b)
        (fromOKB b (RB.Rᵒ b) (BC.correctᵒ b)) _ (λ Rb ok →
  bindM {Q = λ _ → ⊤ {ℓ₂}} (AllM (Qσ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b {v}))))) tt
        (check (isFloat s)) (allCheck (isFloat s)) _ (λ fl _ →
    monoM (λ r h x ȳ vt d → trans (reflexive (bridgeI s Ss _ vt)) (h (x , ȳ) vt d))
          (Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
             ⟨ π₂ , ⟨ L (mapReduce s maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁
             (mulᴮ s (A.π₁ A.∘ A.π₁)
                (A.gen (inj₂ (ge s {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩))
             Rb)
          (mmaxE s (s ≟ˢ s₀) fs g b {v} fl Rb (bhE s b Rb ok))))

-- scatterᵃ: the cotangent is the gather through g (adjointness).
scatE : ∀ s e {Z W} (g : Z ⇒ᵃ W) (ȳ : P W → Car s) (v : P Z → Car s) →
        dotTE s Z e (λ z → ȳ (⟦ g ⟧ᵃ z)) v
          ≈ dotTE s W e ȳ (Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ v)
scatE s (yes refl) g ȳ v = sym (Adj.adjˡᶠ ⟦ g ⟧ᵃ ȳ v)
scatE s (no _)     g ȳ v = ≈refl

scatAll : ∀ s {Z W} (g : Z ⇒ᵃ W) →
          AllM (Qσ (inj₂ (inj₁ (scatterᵃ s g)))) (AF.Rᴸ (scatterᵃ s g))
scatAll s g = λ x ȳ v _ → scatE s (s ≟ˢ s₀) g ȳ v

linAll : ∀ {A B} (σ : Linalg A B) → AllM (Qσ (inj₂ (inj₁ σ))) (AF.Rᴸ σ)
linAll (map s fs b)                    = mapAll s fs b
linAll (scatterᵃ s g)                  = scatAll s g
linAll (reduce s sumᶜ g {p})           = redSumAll s g {p}
linAll (reduce s maxᶜ g {p})           = redMaxAll s g {p}
linAll (mapReduce s sumᶜ fs g b {v})   = msumAll s fs g b {v}
linAll (mapReduce s maxᶜ fs g b {v})   = mmaxAll s fs g b {v}

------------------------------------------------------------------------
-- The theorem

genOK : ∀ {A B} (σ : Σ A B) → M.OK (gen σ) (Rᴳ σ)
genOK σ@(inj₁ (inj₁ σ′))               = fromAll σ (Rᴳ σ) (bodyAll σ′ (RB.Rᴳ σ′) (BC.genOK σ′))
genOK σ@(inj₁ (inj₂ (lt s)))           = fromAll σ (Rᴳ σ) (ltAll s)
genOK σ@(inj₁ (inj₂ (cast s t {p})))   = fromAll σ (Rᴳ σ) (castAll s t (isFloat s ∧ isFloat t))
genOK σ@(inj₂ (inj₁ σ′))               = fromAll σ (Rᴳ σ) (linAll σ′)
genOK σ@(inj₂ (inj₂ (iota s n)))       = fromAll σ (Rᴳ σ) (iotaAll s n)
genOK σ@(inj₂ (inj₂ (uitofpᵀ s t Z {w}))) = fromAll σ (Rᴳ σ) (uitofpAll s t Z {w})
genOK σ@(inj₂ (inj₂ (scalarᵀ s {w})))      = fromAll σ (Rᴳ σ) (scalarAll s {w})
genOK σ@(inj₂ (inj₂ (gather s t n Y Z)))   = fromAll σ (Rᴳ σ) tt

-- Generators flagged by Zᴳ have null derivatives.
zgOK : ∀ {A B} (σ : Σ A B) → M.ZT (Zᴳ σ) σ
zgOK (inj₁ (inj₁ (inj₁ (add s))))     = tt
zgOK (inj₁ (inj₁ (inj₁ (mul s))))     = tt
zgOK (inj₁ (inj₁ (inj₁ (const s n)))) = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (sub s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (div s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (max s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (ge s))))      = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (exp s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (log s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (sqrt s))))    = tt
zgOK (inj₁ (inj₁ (inj₂ (sin s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (cos s))))     = tt
zgOK (inj₁ (inj₁ (inj₂ (xori s))))    = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (shrui s))))   = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (shli s))))    = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (remui s))))   = λ _ _ b → dotS-zeroʳ s (s ≟ˢ s₀) b
zgOK (inj₁ (inj₁ (inj₂ (uitofp s t)))) = λ _ _ b → dotS-zeroʳ t (t ≟ˢ s₀) b
zgOK (inj₁ (inj₂ (lt s)))             = λ _ _ b → dotS-zeroʳ i1 (i1 ≟ˢ s₀) b
zgOK (inj₁ (inj₂ (cast s t)))         = tt
zgOK (inj₂ (inj₁ σ))                  = tt
zgOK (inj₂ (inj₂ (iota s n)))         = λ _ _ b → dotTE-zeroʳ s _ (s ≟ˢ s₀) b
zgOK (inj₂ (inj₂ (uitofpᵀ s t Z)))    = λ _ _ b → dotTE-zeroʳ t Z (t ≟ˢ s₀) b
zgOK (inj₂ (inj₂ (scalarᵀ s)))        = λ _ _ b → dotTE-zeroʳ s I.𝟏 (s ≟ˢ s₀) b
zgOK (inj₂ (inj₂ (gather s t n Y Z))) = tt

open M.Proof zeroOK plusOK genOK zgOK public using (correct; correct-just; correctᵒ)
open M public using (T; Def; dot; OK)
