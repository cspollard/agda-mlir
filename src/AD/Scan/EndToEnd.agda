{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- End-to-end compiled gradient theorem over `Σˢ = Full ⊕ Scan`
-- (PLAN.md §4.1; mirrors `AD.Full.EndToEnd`).
--
-- For ANY scalar loss `f : A ⇒Σˢ Tsr 𝟏 s₀` (including composed
-- pipelines such as `loss ∘ scan ∘ prep`), a seed `one` whose value
-- is 1, and `gradᵉ one f ≡ just g`:
--
--   compiled-gradient      : t ↦ ⟦ f ⟧ˢ (q t) has derivative
--                            t ↦ ⟨ computes g (q t) , q′ t ⟩
--   compiled-gradient-line : the same along x + t·v
--
-- where `computes g x` is the CSE'd SSA block `cseC (emit g)` evaluated
-- by dataflow (`Codegen.Correct Σˢ` + `Codegen.CSE Σˢ eqΣˢ`).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module AD.Scan.EndToEnd {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Maybe.Base using (Maybe; just; _>>=_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes)

open import Syntax.Ty using (Obj; 𝟙; ‵_; tensor)
open import Syntax.DecEq using (_≟ˢ_)
import Linear.Prod as LP
import Linear.Index as I
open import Signature.Scan using (Σˢ; eqΣˢ)
open import Syntax.Free Σˢ using (_⇒_; id; _∘_; !; ⟨_,_⟩)
open import AD.Scan.Lin.Emit using (Rᵉ; gradᵉ)
open import AD.Scan.Lin.Domain Rs ops cops s₀ law using (rev-adjoint-Def)
open import Codegen.Functor Σˢ using (emit)
open import Codegen.CSE Σˢ eqΣˢ using (cseC; module Correct)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
import AD.Scan.Semantics Rs ops cops s₀ law as ScanSem
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ScanSem.⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ˢ)
import Codegen.Correct Σˢ ⟦_⟧ᵀ as Code
open Code.Correct ScanSem.⟦_⟧ᴳ using (Sem)
open Correct ⟦_⟧ᵀ using (cse-correct)
open import AD.Scan.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
open BD.PR using (Der; derivative-resp-f′)
open Semiring (Rs s₀) using (_≈_; 1#; _*_; *-congʳ; sym; trans; reflexive)

computes : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
computes {A} g x = Code.toS (Sem (cseC (emit g)) (Code.fromS A x))

computes-≡ : ∀ {A B} (g : A ⇒ B) x → computes g x ≡ ⟦ g ⟧ˢ x
computes-≡ {A} g x =
  ≡.trans
    (cse-correct ScanSem.⟦_⟧ᴳ g (Code.fromS A x))
    (cong ⟦ g ⟧ˢ (Code.toS-fromS A x))

private
  pair-one : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → (b H : LP.P I.𝟏 → Semiring.Carrier (Rs s₀)) →
             b ⋆ ≈ 1# → FullSem.dotTE s₀ I.𝟏 e b H ≈ FullSem.dotTE s₀ I.𝟏 e (λ _ → 1#) H
  pair-one .(yes refl) refl b H p = *-congʳ p

  bind-inv : ∀ {a b} {X : Set a} {Y : Set b} (m : Maybe X) (k : X → Y) {z} →
             (m >>= λ x → just (k x)) ≡ just z → ∃ λ x → m ≡ just x ∧ₚ z ≡ k x
  bind-inv (just x) k refl = x , refl , refl

compiled-pairs : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {r} {g : A ⇒ A} →
                 Rᵉ f ≡ just r → g ≡ r ∘ ⟨ id , one ∘ ! ⟩ → ⟦ one ⟧ˢ _ ⋆ ≈ 1# →
                 ∀ x v → ScanSem.M.Def f x →
                 ScanSem.M.dot A (computes g x) v ≈ ScanSem.M.dot A (⟦ r ⟧ˢ (x , λ _ → 1#)) v
compiled-pairs {A} one f {r} e refl one≈ x v d =
  trans (reflexive (cong (λ y → ScanSem.M.dot A y v) (computes-≡ (r ∘ ⟨ id , one ∘ ! ⟩) x)))
    (trans (rev-adjoint x (⟦ one ⟧ˢ _) v d)
      (trans (pair-one (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (⟦ one ⟧ˢ _) (ScanSem.M.T f x v) one≈)
             (sym (rev-adjoint x (λ _ → 1#) v d))))
  where rev-adjoint = λ x b v d → rev-adjoint-Def f e x b v d

IsGradient : ∀ {A} → A ⇒ ‵ tensor I.𝟏 s₀ → A ⇒ A → (q q′ : _ → ⟦ A ⟧ₒ) → Set _
IsGradient {A} f g q q′ = Der (λ t → ⟦ f ⟧ˢ (q t) ⋆) (λ t → ScanSem.M.dot A (computes g (q t)) (q′ t))

compiled-gradient : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {g} →
                    gradᵉ one f ≡ just g → ⟦ one ⟧ˢ _ ⋆ ≈ 1# →
                    ∀ q q′ → D A q q′ → DI f q → IsGradient f g q q′
compiled-gradient {A} one f {g} eg one≈ q q′ dq di =
  let found = bind-inv (Rᵉ f) (λ r → r ∘ ⟨ id , one ∘ ! ⟩) eg
  in derivative-resp-f′
       (λ t t∈ → sym (compiled-pairs one f (proj₁ (proj₂ found)) (proj₂ (proj₂ found))
                                     one≈ (q t) (q′ t) (domain f q di t t∈)))
       (gradient¹ f (proj₁ (proj₂ found)) q q′ dq di)

compiled-gradient-line : ∀ {A} (one : 𝟙 ⇒ ‵ tensor I.𝟏 s₀) (f : A ⇒ ‵ tensor I.𝟏 s₀) {g} →
                         gradᵉ one f ≡ just g → ⟦ one ⟧ˢ _ ⋆ ≈ 1# →
                         ∀ x v → DI f (line A x v) →
                         Der (λ t → ⟦ f ⟧ˢ (line A x v t) ⋆) (λ t → ScanSem.M.dot A (computes g (line A x v t)) v)
compiled-gradient-line {A} one f eg one≈ x v di =
  compiled-gradient one f eg one≈ (line A x v) (λ _ → v) (line-D A x v) di
