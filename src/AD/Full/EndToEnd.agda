{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One statement about the compiled gradient: the SSA block the compiler
-- prints for `grad` of a loss computes the loss's true gradient.
--
-- For a loss f : A ⇒ tensor 𝟏 s₀, a seed `one` whose value is 1, and
-- grad one f ≡ just g, let `computes g x` be the block
-- cseC (emit g), evaluated on x by dataflow.  Then along every path q
-- in f's domain (AD.Full.Deriv),
--
--   compiled-gradient : t ↦ f (q t)  has derivative
--                       t ↦ ⟨ computes g (q t) , q′ t ⟩
--   compiled-gradient-line : the same along x + t·v
--
-- It composes reverse-deriv (Rᵉ is the transpose of the true
-- derivative), dot-fuseˢ (fusion keeps the pairing) and cse-correct
-- (the block computes the program's value).  What lies beyond the
-- block, printing it as MLIR and everything after, is not proven
-- (docs/TRUST.md).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module AD.Full.EndToEnd {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Maybe.Base using (Maybe; just; _>>=_) renaming (map to mapᴹ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes)

open import Syntax.Ty using (Obj; 𝟙; ‵_; tensor)
open import Syntax.DecEq using (_≟ˢ_)
import Linear.Prod as LP
import Linear.Index as I
open import Signature.Full using (Σ; eqΣ)
open import Signature.Full.Theory using (fuseˢ)
open import Syntax.Free Σ using (_⇒_; id; _∘_; !; ⟨_,_⟩)
open import AD.Full.Lin.Emit using (Rᵉ)
open import AD.Full.Lin.Domain Rs ops cops s₀ law using (rev-adjoint-Def)
open import AD.Select using (grad)
open import Codegen.Functor Σ using (emit)
open import Codegen.CSE Σ eqΣ using (cseC; module Correct)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
import AD.Full.Semantics Rs ops cops s₀ law as FC
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret FC.⟦_⟧ᴳ using (⟦_⟧)
import Codegen.Correct Σ ⟦_⟧ᵀ as Code
open Code.Correct FC.⟦_⟧ᴳ using (Sem)
open Correct ⟦_⟧ᵀ using (cse-correct)
open import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
open BD.PR using (Der; derivative-resp-f′)
open import AD.Full.Theory Rs ops cops s₀ law using (dot-fuseˢ)
open Semiring (Rs s₀) using (_≈_; 1#; _*_; *-congʳ; sym; trans; reflexive)

-- What the block generated for g (after CSE) computes, by dataflow.
computes : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
computes {A} g x = Code.toS (Sem (cseC (emit g)) (Code.fromS A x))

computes-≡ : ∀ {A B} (g : A ⇒ B) x → computes g x ≡ ⟦ g ⟧ x
computes-≡ {A} g x =
  ≡.trans
    (cse-correct FC.⟦_⟧ᴳ g (Code.fromS A x))
    (cong ⟦ g ⟧ (Code.toS-fromS A x))

private
  -- A seed whose one entry is 1 pairs as the constant 1.
  pair-one : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → (b H : LP.P I.𝟏 → Semiring.Carrier (Rs s₀)) →
             b ⋆ ≈ 1# → FC.dotTE s₀ I.𝟏 e b H ≈ FC.dotTE s₀ I.𝟏 e (λ _ → 1#) H
  pair-one .(yes refl) refl b H p = *-congʳ p

-- The compiled gradient pairs with a direction as the unfused reverse
-- derivative seeded with 1 does.
compiled-pairs : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {r} {g : A ⇒ A} →
                 Rᵉ f ≡ just r → g ≡ fuseˢ (r ∘ ⟨ id , one ∘ ! ⟩) → ⟦ one ⟧ _ ⋆ ≈ 1# →
                 ∀ x v → FC.M.Def f x →
                 dot A (computes g x) v ≈ dot A (⟦ r ⟧ (x , λ _ → 1#)) v
compiled-pairs {A} one f {r} e refl one≈ x v d =
  trans (reflexive (cong (λ y → dot A y v) (computes-≡ (fuseˢ (r ∘ ⟨ id , one ∘ ! ⟩)) x)))
    (trans (dot-fuseˢ (r ∘ ⟨ id , one ∘ ! ⟩) x v)
      (trans (rev-adjoint x (⟦ one ⟧ _) v d)
        (trans (pair-one (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (⟦ one ⟧ _) (T f x v) one≈)
               (sym (rev-adjoint x (λ _ → 1#) v d)))))
  where rev-adjoint = λ x b v d → rev-adjoint-Def f e x b v d

private
  -- what a mapped bind returns, when it returns
  just-inv : ∀ {a b c′} {X : Set a} {Y : Set b} {Z : Set c′} (h : Y → Z) (m : Maybe X) (k : X → Y) {z} →
             mapᴹ h (m >>= λ x → just (k x)) ≡ just z → ∃ λ x → m ≡ just x ∧ₚ z ≡ h (k x)
  just-inv h (just x) k refl = x , refl , refl

-- Along q, g computes the gradient of f: t ↦ f (q t) has derivative
-- t ↦ ⟨ computes g (q t) , q′ t ⟩.  Named so that a theorem about a
-- large f can state this without Agda unfolding f to check it.
IsGradient : ∀ {A} → A ⇒ ‵ tensor I.𝟏 s₀ → A ⇒ A → (q q′ : _ → ⟦ A ⟧ₒ) → Set _
IsGradient {A} f g q q′ = Der (λ t → ⟦ f ⟧ (q t) ⋆) (λ t → dot A (computes g (q t)) (q′ t))

-- The compiled gradient of a loss is its true gradient.
compiled-gradient : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {g} →
                    grad one f ≡ just g → ⟦ one ⟧ _ ⋆ ≈ 1# →
                    ∀ q q′ → D A q q′ → DI f q → IsGradient f g q q′
compiled-gradient {A} one f {g} eg one≈ q q′ dq di =
  derivative-resp-f′ (λ t t∈ → sym (compiled-pairs one f (proj₁ (proj₂ found)) (proj₂ (proj₂ found))
                                      one≈ (q t) (q′ t) (domain f q di t t∈)))
                     (gradient¹ f (proj₁ (proj₂ found)) q q′ dq di)
  where found = just-inv fuseˢ (Rᵉ f) (λ r → r ∘ ⟨ id , one ∘ ! ⟩) eg

-- the same along x + t·v
compiled-gradient-line : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {g} →
                         grad one f ≡ just g → ⟦ one ⟧ _ ⋆ ≈ 1# →
                         ∀ x v → DI f (line A x v) →
                         Der (λ t → ⟦ f ⟧ (line A x v t) ⋆) (λ t → dot A (computes g (line A x v t)) v)
compiled-gradient-line {A} one f eg one≈ x v di =
  compiled-gradient one f eg one≈ (line A x v) (λ _ → v) (line-D A x v) di
