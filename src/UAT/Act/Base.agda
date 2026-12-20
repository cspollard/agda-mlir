{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- General activations: the statements (UAT.md, phase 7, step 1).
--
-- Phase 0's statements are about relu.  Here the activation is a
-- parameter σ : A → A, with no property assumed:
--
--   Shallow-UAT σ d l u    shallow σ-networks are universal for the
--                          uniformly continuous targets on the box
--                          (ReLU-UAT d l u is Shallow-UAT relu d l u)
--   DeepUAT σ d D l u      σ-networks of depth D are universal
--                          (DeepReLU-UAT d D l u is the case relu)
--   ⟦ N ⟧ᵈ⟨ σ ⟩            the semantics of a deep network (UAT.Net.Deep's
--                          Deep) with every hidden activation σ;
--                          ⟦⟧ᵈ⟨relu⟩ shows that ⟦ N ⟧ᵈ is the instance
--                          σ = relu, so phase 3 is untouched
--
-- Conversions between depth one and shallow:
--
--   toShallow, ⟦toShallow⟧   a network of depth 1 as a Shallow one
--   Shallow-UAT⇒DeepUAT, DeepUAT⇒Shallow-UAT
--
-- Hypotheses on σ used by the later steps:
--
--   ApproxReLU σ     for every R and n some shallow σ-network is within
--                    1/[1+ n ] of relu on [−R, R] (UAT.Act.Transfer)
--   NonPoly σ        for every k there are x₀ and h with Δₕᵏσ(x₀) # 0:
--                    "σ is not a polynomial", stated positively
--                    (step 8, UAT.Act.Leshno)
--
-- Forward differences, Δ h f x = f (x + h) − f x and Δ[ k ] h its k-th
-- iterate, with the algebra the later steps use.  A function needs to
-- respect ≈ (Cong) for Δ to commute with translation.
--
--   Δ-cong, Δ[]-cong             pointwise-equal functions have equal differences
--   Δ[]-resp                     Δ[ k ] h f respects ≈ when f does
--   Δ[]-+, Δ[]-*, Δ[]-neg        linearity
--   Δ[]-translate, Δ[]-dilate    Δ[ k ] h (f (s + ·)) x ≈ Δ[ k ] h f (s + x), and
--                                Δ[ k ] h (f (c · ·)) x ≈ Δ[ k ] (c h) f (c x)
--   Δ[]-const                    Δ[ suc k ] h (const c) ≈ 0
--
-- The remaining facts of step 1 in UAT.md (a polynomial of degree < k
-- has Δᵏ = 0; the coefficients of Δₕᵏ have total size 2ᵏ) are only used
-- by step 8 and are proved there, with the binomial expansion they need.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Archimedean F using (fromℕ)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu; ReLU-UAT)
open import UAT.Net.Deep F L
  using (Affine; aff; Deep; out; hid; ⟦_⟧ᵈ; DeepReLU-UAT; fromShallow)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The statements

Shallow-UAT : (σ : Op₁ A) (d : ℕ) (l u : Point) → Set _
Shallow-UAT σ d l u =
  Universal d Shallow (λ N → ⟦ N ⟧ˢ d σ) l u (IsUniformlyContinuousᴮ d l u)

-- Deep networks with one activation σ throughout.
⟦_⟧ᵈ⟨_⟩ : ∀ {m D n} → Deep m D n → Op₁ A → Point → Point
⟦ out A   ⟧ᵈ⟨ σ ⟩ x = aff A x
⟦ hid A N ⟧ᵈ⟨ σ ⟩ x = ⟦ N ⟧ᵈ⟨ σ ⟩ (λ j → σ (aff A x j))

DeepUAT : (σ : Op₁ A) (d D : ℕ) (l u : Point) → Set _
DeepUAT σ d D l u =
  Universal d (Deep d D 1) (λ N x → ⟦ N ⟧ᵈ⟨ σ ⟩ x 0) l u (IsUniformlyContinuousᴮ d l u)

------------------------------------------------------------------------
-- ReLU is the instance σ = relu

⟦⟧ᵈ⟨relu⟩ : ∀ {m D n} (N : Deep m D n) x → ⟦ N ⟧ᵈ⟨ relu ⟩ x ≡ ⟦ N ⟧ᵈ x
⟦⟧ᵈ⟨relu⟩ (out A)   x = ≡.refl
⟦⟧ᵈ⟨relu⟩ (hid A N) x = ⟦⟧ᵈ⟨relu⟩ N (λ j → relu (aff A x j))

-- ReLU-UAT d is Shallow-UAT relu d by definition; for deep networks:
DeepReLU⇒DeepUAT : ∀ {d D l u} → DeepReLU-UAT d D l u → DeepUAT relu d D l u
DeepReLU⇒DeepUAT U f uc n =
  proj₁ (U f uc n) ,
  λ x x∈ → ≡.subst (λ v → ∣ f x - v ∣ ≤ 1/[1+ n ])
                   (≡.sym (≡.cong (λ g → g 0) (⟦⟧ᵈ⟨relu⟩ (proj₁ (U f uc n)) x)))
                   (proj₂ (U f uc n) x x∈)

DeepUAT⇒DeepReLU : ∀ {d D l u} → DeepUAT relu d D l u → DeepReLU-UAT d D l u
DeepUAT⇒DeepReLU U f uc n =
  proj₁ (U f uc n) ,
  λ x x∈ → ≡.subst (λ v → ∣ f x - v ∣ ≤ 1/[1+ n ])
                   (≡.cong (λ g → g 0) (⟦⟧ᵈ⟨relu⟩ (proj₁ (U f uc n)) x))
                   (proj₂ (U f uc n) x x∈)

------------------------------------------------------------------------
-- Depth one is shallow

⟦fromShallow⟧ : ∀ σ d N x → ⟦ fromShallow d N ⟧ᵈ⟨ σ ⟩ x 0 ≈ ⟦ N ⟧ˢ d σ x
⟦fromShallow⟧ σ d N x = +-comm _ _

toShallow : ∀ {d} → Deep d 1 1 → Shallow
toShallow (hid {k} A (out B)) = record
  { h = k ; w = Affine.W A ; b = Affine.b A
  ; c = λ j → Affine.W B 0 j ; c₀ = Affine.b B 0 }

⟦toShallow⟧ : ∀ σ {d} (N : Deep d 1 1) x → ⟦ toShallow N ⟧ˢ d σ x ≈ ⟦ N ⟧ᵈ⟨ σ ⟩ x 0
⟦toShallow⟧ σ (hid A (out B)) x = +-comm _ _

Shallow-UAT⇒DeepUAT : ∀ {σ d l u} → Shallow-UAT σ d l u → DeepUAT σ d 1 l u
Shallow-UAT⇒DeepUAT {σ} {d} {l} {u} U f uc n =
  fromShallow d (proj₁ (U f uc n)) ,
  λ x x∈ → ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⟦fromShallow⟧ σ d (proj₁ (U f uc n)) x))))
                      (proj₂ (U f uc n) x x∈)

DeepUAT⇒Shallow-UAT : ∀ {σ d l u} → DeepUAT σ d 1 l u → Shallow-UAT σ d l u
DeepUAT⇒Shallow-UAT {σ} {d} U f uc n =
  toShallow (proj₁ (U f uc n)) ,
  λ x x∈ → ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⟦toShallow⟧ σ (proj₁ (U f uc n)) x))))
                      (proj₂ (U f uc n) x x∈)

------------------------------------------------------------------------
-- Hypotheses on the activation

-- Shallow σ-networks approximate relu on every [−R, R].
ApproxReLU : Op₁ A → Set _
ApproxReLU σ =
  ∀ (R n : ℕ) → Σ[ N ∈ Shallow ]
    (∀ t → ∣ t ∣ ≤ fromℕ R → ∣ relu t - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])

------------------------------------------------------------------------
-- Forward differences

Fun : Set a
Fun = A → A

Cong : Fun → Set _
Cong f = ∀ {x y} → x ≈ y → f x ≈ f y

-- pointwise equality of functions
_≐_ : Fun → Fun → Set _
f ≐ g = ∀ x → f x ≈ g x

Δ : A → Fun → Fun
Δ h f x = f (x + h) - f x

Δ[_] : ℕ → A → Fun → Fun
Δ[ zero ]  h f = f
Δ[ suc k ] h f = Δ h (Δ[ k ] h f)

Δ-cong : ∀ h {f g} → f ≐ g → Δ h f ≐ Δ h g
Δ-cong h e x = +-cong (e (x + h)) (-‿cong (e x))

Δ[]-cong : ∀ k h {f g} → f ≐ g → Δ[ k ] h f ≐ Δ[ k ] h g
Δ[]-cong zero    h e = e
Δ[]-cong (suc k) h e = Δ-cong h (Δ[]-cong k h e)

Δ-resp : ∀ h {f} → Cong f → Cong (Δ h f)
Δ-resp h cf e = +-cong (cf (+-cong e refl)) (-‿cong (cf e))

Δ[]-resp : ∀ k h {f} → Cong f → Cong (Δ[ k ] h f)
Δ[]-resp zero    h cf = cf
Δ[]-resp (suc k) h cf = Δ-resp h (Δ[]-resp k h cf)

-- A function of the form (f + g) etc. is written out, to avoid lambdas
-- in the statements.
Δ-+ : ∀ h f g → Δ h (λ x → f x + g x) ≐ (λ x → Δ h f x + Δ h g x)
Δ-+ h f g x = solve 4 (λ a b c d → (a :+ c) :- (b :+ d) := (a :- b) :+ (c :- d))
                    refl (f (x + h)) (f x) (g (x + h)) (g x)

Δ[]-+ : ∀ k h f g → Δ[ k ] h (λ x → f x + g x) ≐ (λ x → Δ[ k ] h f x + Δ[ k ] h g x)
Δ[]-+ zero    h f g x = refl
Δ[]-+ (suc k) h f g x =
  trans (Δ-cong h (Δ[]-+ k h f g) x) (Δ-+ h (Δ[ k ] h f) (Δ[ k ] h g) x)

Δ-* : ∀ h c f → Δ h (λ x → c * f x) ≐ (λ x → c * Δ h f x)
Δ-* h c f x = solve 3 (λ c a b → c :* a :- c :* b := c :* (a :- b)) refl c (f (x + h)) (f x)

Δ[]-* : ∀ k h c f → Δ[ k ] h (λ x → c * f x) ≐ (λ x → c * Δ[ k ] h f x)
Δ[]-* zero    h c f x = refl
Δ[]-* (suc k) h c f x =
  trans (Δ-cong h (Δ[]-* k h c f) x) (Δ-* h c (Δ[ k ] h f) x)

Δ-neg : ∀ h f → Δ h (λ x → - f x) ≐ (λ x → - Δ h f x)
Δ-neg h f x = solve 2 (λ a b → :- a :- (:- b) := :- (a :- b)) refl (f (x + h)) (f x)

Δ[]-neg : ∀ k h f → Δ[ k ] h (λ x → - f x) ≐ (λ x → - Δ[ k ] h f x)
Δ[]-neg zero    h f x = refl
Δ[]-neg (suc k) h f x =
  trans (Δ-cong h (Δ[]-neg k h f) x) (Δ-neg h (Δ[ k ] h f) x)

-- A constant has first difference 0, so every higher one too.
Δ-const : ∀ h c → Δ h (λ _ → c) ≐ (λ _ → 0#)
Δ-const h c x = -‿inverseʳ c

Δ[]-const : ∀ k h c → Δ[ suc k ] h (λ _ → c) ≐ (λ _ → 0#)
Δ[]-const zero    h c x = -‿inverseʳ c
Δ[]-const (suc k) h c x = trans (Δ-cong h (Δ[]-const k h c) x) (-‿inverseʳ 0#)

-- Translation: Δ[ k ] h (f (s + ·)) at x is Δ[ k ] h f at s + x.
Δ[]-translate : ∀ k h s {f} → Cong f → ∀ x → Δ[ k ] h (λ y → f (s + y)) x ≈ Δ[ k ] h f (s + x)
Δ[]-translate zero    h s cf x = refl
Δ[]-translate (suc k) h s {f} cf x =
  +-cong (trans (Δ[]-translate k h s cf (x + h))
                (Δ[]-resp k h cf (sym (+-assoc s x h))))
         (-‿cong (Δ[]-translate k h s cf x))

-- Dilation: Δ[ k ] h (f (c ·)) at x is Δ[ k ] (c h) f at c x.
Δ[]-dilate : ∀ k h c {f} → Cong f → ∀ x → Δ[ k ] h (λ y → f (c * y)) x ≈ Δ[ k ] (c * h) f (c * x)
Δ[]-dilate zero    h c cf x = refl
Δ[]-dilate (suc k) h c {f} cf x =
  +-cong (trans (Δ[]-dilate k h c cf (x + h))
                (Δ[]-resp k (c * h) cf (distribˡ c x h)))
         (-‿cong (Δ[]-dilate k h c cf x))

------------------------------------------------------------------------
-- Not a polynomial

-- For every k, some k-th forward difference of σ is apart from 0.
-- For continuous σ this is classically equivalent to "σ is not a
-- polynomial of degree < k, for every k".
NonPoly : Fun → Set _
NonPoly σ = ∀ k → Σ[ x₀ ∈ A ] Σ[ h ∈ A ] (Δ[ k ] h σ x₀ # 0#)
