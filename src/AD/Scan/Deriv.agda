{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivative soundness for `Σˢ = Full ⊕ Scan` over abstract reals
-- (PLAN.md §4.1).
--
-- Proves that along any path `q` on `[l, u]` in the uniform domain
-- `DI f q` of ANY morphism `f : A ⇒Σˢ B` (including composed pipelines
-- such as `loss ∘ scan ∘ prep` and sequential scans):
--
--   - `domain`        : `DI f q` implies `M.Def f (q t)` pointwise
--   - `deriv`         : `T f` is the true uniform derivative of `⟦ f ⟧ˢ`
--   - `reverse-deriv` : combines `deriv` with `AD.Scan.Lin.Domain.rev-adjoint-Def`
--   - `gradient¹`     : for any scalar loss `f : A ⇒Σˢ Tsr 𝟏 s₀`,
--                       `Rᵉ f` seeded with 1 computes the true gradient
--   - `gradient¹-line`: directional derivative along `x + t·v`
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module AD.Scan.Deriv {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin; zero; suc; fromℕ; inject₁)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using () renaming (tt to ⋆)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (_⊔_; Lift; lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong; cong₂; subst)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_)
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index using (Prod; P; ι; _⊗_; 𝟏)
open import Signature.Linalg using (Tsr)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; TapeTy)
import Syntax.Free Σ as F
open import Syntax.Free Σˢ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import AD.Scan.Lin.Emit using (Rᵉ)

import AD.Body.Deriv Rs ops s₀ law dlaw fl₀ l u l<u as BD
open BD public using (DS; DT; In; line)
open BD.PR using (Der; derivative-resp-f; derivative-resp-f′)
import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u as FD
open FD public using (D; line-D)
import AD.Full.Semantics Rs ops cops s₀ law as FS
open import AD.Scan.Semantics Rs ops cops s₀ law
  using (⟦_⟧ᴳ; Tᴳ; Defᴳ; Tscan; DefScan; atTape; mkTape; tailTape; headLastTape;
         snocFin; snocTape; scanTape; module M)
open import AD.Scan.Lin.Domain Rs ops cops s₀ law using (rev-adjoint-Def)
open M using (T; Def; dot)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
open import Signature.Scan using (module Reference)
import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ as UF
import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ as Uˢ
open UF using (⟦_⟧ₒ)
open UF.Interpret FS.⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᶠ)
open Uˢ.Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ˢ)
module ScanRef = Reference Raw ops cops
open UF.Interpret ScanRef.⟦_⟧ᴳᶠ using () renaming (⟦_⟧ to ⟦_⟧ᴿᶠ)
open Semiring (Rs s₀) using (Carrier; _≈_; 1#; sym; trans; *-identityˡ; reflexive)

ℝ : Set c
ℝ = Car s₀

------------------------------------------------------------------------
-- Uniform domain condition DI over Σˢ

DIScan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
         (ℝ → ⟦ Q × (Tape n X × S) ⟧ₒ) → Set (c ⊔ ℓ₂)
DIScan zero    step _ = ⊤
DIScan {X = X} {S = S} (suc m) step q =
  let qTail = λ τ → proj₁ (q τ) , tailTape X (proj₁ (proj₂ (q τ))) , proj₂ (proj₂ (q τ))
      prevP = λ τ → scanTape m step (qTail τ)
  in DIScan m step qTail
     ∧ₚ FD.DI step (λ τ → proj₁ (q τ) , (headLastTape X (proj₁ (proj₂ (q τ))) , headLastTape S (prevP τ)))

DIᴳ : ∀ {A B} → Σˢ A B → (ℝ → ⟦ A ⟧ₒ) → Set (c ⊔ ℓ₂)
DIᴳ (inj₁ g)              q = FD.DI (F.gen g) q
DIᴳ (inj₂ (scan n step))  q = DIScan n step q
DIᴳ (inj₂ (scanRev n r))  _ = Lift (c ⊔ ℓ₂) ⊥

DI : ∀ {A B} → A ⇒ B → (ℝ → ⟦ A ⟧ₒ) → Set (c ⊔ ℓ₂)
DI id        _ = ⊤
DI (g ∘ f)   q = DI f q ∧ₚ DI g (λ t → ⟦ f ⟧ˢ (q t))
DI (gen σ)   q = DIᴳ σ q
DI !         _ = ⊤
DI π₁        _ = ⊤
DI π₂        _ = ⊤
DI ⟨ f , g ⟩ q = DI f q ∧ₚ DI g q

------------------------------------------------------------------------
-- Pointwise domain from uniform domain

private
  domain-scan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S)
                (q : ℝ → ⟦ Q × (Tape n X × S) ⟧ₒ) →
                DIScan n step q → ∀ t → In t → DefScan n step (q t)
  domain-scan zero    step q _          t t∈ = tt
  domain-scan {X = X} (suc m) step q (diM , di) t t∈ =
    domain-scan m step (λ τ → proj₁ (q τ) , tailTape X (proj₁ (proj₂ (q τ))) , proj₂ (proj₂ (q τ))) diM t t∈
    , FD.domain step _ di t t∈

domainᴳ : ∀ {A B} (σ : Σˢ A B) (q : ℝ → ⟦ A ⟧ₒ) → DIᴳ σ q → ∀ t → In t → Defᴳ σ (q t)
domainᴳ (inj₁ g)             q di       t t∈ = FD.domain (F.gen g) q di t t∈
domainᴳ (inj₂ (scan n step)) q di       t t∈ = domain-scan n step q di t t∈
domainᴳ (inj₂ (scanRev n r)) q (lift p) t t∈ = ⊥-elim p

domain : ∀ {A B} (f : A ⇒ B) (q : ℝ → ⟦ A ⟧ₒ) → DI f q → ∀ t → In t → Def f (q t)
domain id        q _          t t∈ = tt
domain (g ∘ f)   q (df , dg)  t t∈ = domain f q df t t∈ , domain g (λ τ → ⟦ f ⟧ˢ (q τ)) dg t t∈
domain (gen σ)   q di         t t∈ = domainᴳ σ q di t t∈
domain !         q _          t t∈ = tt
domain π₁        q _          t t∈ = tt
domain π₂        q _          t t∈ = tt
domain ⟨ f , g ⟩ q (df , dg)  t t∈ = domain f q df t t∈ , domain g q dg t t∈

------------------------------------------------------------------------
-- Tape helpers for D (uniform derivative of an object-valued path)

private
  D-atTape : ∀ {n} A {q q′ : ℝ → ⟦ Tape n A ⟧ₒ} →
             D (Tape n A) q q′ → ∀ i →
             D A (λ τ → atTape A (q τ) i) (λ τ → atTape A (q′ τ) i)
  D-atTape 𝟙               _         _ = tt
  D-atTape (‵ scalar s)    d         i = d i
  D-atTape (‵ tensor Z s)  d         i = λ z → d (i , z)
  D-atTape (A × B)         (d₁ , d₂) i = D-atTape A d₁ i , D-atTape B d₂ i

  D-tailTape : ∀ {m} A {q q′ : ℝ → ⟦ Tape (suc m) A ⟧ₒ} →
               D (Tape (suc m) A) q q′ →
               D (Tape m A) (λ τ → tailTape A (q τ)) (λ τ → tailTape A (q′ τ))
  D-tailTape 𝟙               _         = tt
  D-tailTape (‵ scalar s)    d         = λ j → d (inject₁ j)
  D-tailTape (‵ tensor Z s)  d         = λ { (j , z) → d (inject₁ j , z) }
  D-tailTape (A × B)         (d₁ , d₂) = D-tailTape A d₁ , D-tailTape B d₂

  D-snocFin : ∀ {m} s {f f′ : ℝ → Fin m → Car s} {x x′ : ℝ → Car s} →
              (∀ j → DS s (s ≟ˢ s₀) (λ τ → f τ j) (λ τ → f′ τ j)) →
              DS s (s ≟ˢ s₀) x x′ →
              ∀ i → DS s (s ≟ˢ s₀) (λ τ → snocFin (f τ) (x τ) i) (λ τ → snocFin (f′ τ) (x′ τ) i)
  D-snocFin {zero}  s _  dx Fin.zero    = dx
  D-snocFin {suc m} s df _  Fin.zero    = df Fin.zero
  D-snocFin {suc m} s df dx (Fin.suc i) =
    D-snocFin {m} s (λ j → df (Fin.suc j)) dx i

  D-snocFinZ : ∀ {m Z} s {f f′ : ℝ → Fin m → P Z → Car s} {x x′ : ℝ → P Z → Car s} →
               (∀ j z → DS s (s ≟ˢ s₀) (λ τ → f τ j z) (λ τ → f′ τ j z)) →
               (∀ z → DS s (s ≟ˢ s₀) (λ τ → x τ z) (λ τ → x′ τ z)) →
               ∀ i z → DS s (s ≟ˢ s₀) (λ τ → snocFin (f τ) (x τ) i z) (λ τ → snocFin (f′ τ) (x′ τ) i z)
  D-snocFinZ {zero}  s _  dx Fin.zero    z = dx z
  D-snocFinZ {suc m} s df _  Fin.zero    z = df Fin.zero z
  D-snocFinZ {suc m} s df dx (Fin.suc i) z =
    D-snocFinZ {m} s (λ j z′ → df (Fin.suc j) z′) dx i z

  D-snocTape : ∀ {m} A {t t′ : ℝ → ⟦ Tape m A ⟧ₒ} {x x′ : ℝ → ⟦ A ⟧ₒ} →
               D (Tape m A) t t′ → D A x x′ →
               D (Tape (suc m) A) (λ τ → snocTape A (t τ) (x τ)) (λ τ → snocTape A (t′ τ) (x′ τ))
  D-snocTape 𝟙               _         _         = tt
  D-snocTape (‵ scalar s)    dt        dx        = D-snocFin s dt dx
  D-snocTape (‵ tensor Z s)  dt        dx        = λ { (i , z) → D-snocFinZ s (λ j z′ → dt (j , z′)) dx i z }
  D-snocTape (A × B)         (dt₁ , dt₂) (dx₁ , dx₂) = D-snocTape A dt₁ dx₁ , D-snocTape B dt₂ dx₂

  D-mkSingle : ∀ A {x x′ : ℝ → ⟦ A ⟧ₒ} → D A x x′ →
               D (Tape (suc zero) A) (λ τ → mkTape A (λ _ → x τ)) (λ τ → mkTape A (λ _ → x′ τ))
  D-mkSingle 𝟙               _         = tt
  D-mkSingle (‵ scalar s)    dx        = λ _ → dx
  D-mkSingle (‵ tensor Z s)  dx        = λ { (_ , z) → dx z }
  D-mkSingle (A × B)         (d₁ , d₂) = D-mkSingle A d₁ , D-mkSingle B d₂

  ref-eqᴳ : ∀ {A B} (g : Σ A B) x → ScanRef.⟦ g ⟧ᴳᶠ x ≡ FS.⟦ g ⟧ᴳ x
  ref-eqᴳ (inj₁ (inj₁ _)) _ = refl
  ref-eqᴳ (inj₁ (inj₂ _)) _ = refl
  ref-eqᴳ (inj₂ (inj₁ _)) _ = refl
  ref-eqᴳ (inj₂ (inj₂ _)) _ = refl

  ref-eq : ∀ {A B} (f : A F.⇒ B) x → ⟦ f ⟧ᴿᶠ x ≡ ⟦ f ⟧ᶠ x
  ref-eq F.id          x = refl
  ref-eq (g F.∘ f)     x = ≡.trans (ref-eq g _) (cong ⟦ g ⟧ᶠ (ref-eq f x))
  ref-eq (F.gen σ)     x = ref-eqᴳ σ x
  ref-eq F.!           x = refl
  ref-eq F.π₁          x = refl
  ref-eq F.π₂          x = refl
  ref-eq (F.⟨ f , g ⟩) x = cong₂ _,_ (ref-eq f x) (ref-eq g x)

  DS-resp-≡ : ∀ s (e : Dec (s ≡ s₀)) {f g f′ : ℝ → Car s} →
              (∀ τ → f τ ≡ g τ) → DS s e f f′ → DS s e g f′
  DS-resp-≡ s (yes refl) eq d = derivative-resp-f (λ τ _ → reflexive (eq τ)) d
  DS-resp-≡ s (no _)     eq (c , p) = c , (λ τ τ∈ → ≡.trans (≡.sym (eq τ)) (p τ τ∈))

  D-resp-≡ : ∀ A {f g f′ : ℝ → ⟦ A ⟧ₒ} → (∀ τ → f τ ≡ g τ) → D A f f′ → D A g f′
  D-resp-≡ 𝟙              _  _         = tt
  D-resp-≡ (‵ scalar s)   eq d         = DS-resp-≡ s (s ≟ˢ s₀) eq d
  D-resp-≡ (‵ tensor Z s) eq d         = λ z → DS-resp-≡ s (s ≟ˢ s₀) (λ τ → cong (λ h → h z) (eq τ)) (d z)
  D-resp-≡ (A × B)        eq (d₁ , d₂) =
    D-resp-≡ A (λ τ → cong proj₁ (eq τ)) d₁ , D-resp-≡ B (λ τ → cong proj₂ (eq τ)) d₂

  deriv-scan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S)
               (q q′ : ℝ → ⟦ Q × (Tape n X × S) ⟧ₒ) →
               D (Q × (Tape n X × S)) q q′ →
               DIScan n step q →
               D (Tape (suc n) S) (λ τ → scanTape n step (q τ)) (λ τ → Tscan n step (q τ) (q′ τ))
  deriv-scan {S = S} zero step q q′ (_ , _ , ds₀) _ = D-mkSingle S ds₀
  deriv-scan {X = X} {S = S} (suc m) step q q′ (dqP , dqX , dqS) (diM , diLast) =
    let qTail  = λ τ → proj₁ (q τ) , tailTape X (proj₁ (proj₂ (q τ))) , proj₂ (proj₂ (q τ))
        qTail′ = λ τ → proj₁ (q′ τ) , tailTape X (proj₁ (proj₂ (q′ τ))) , proj₂ (proj₂ (q′ τ))
        ih     = deriv-scan m step qTail qTail′ (dqP , D-tailTape X dqX , dqS) diM
        dLast0 = FD.deriv step
                   (λ τ → proj₁ (q τ) , (headLastTape X (proj₁ (proj₂ (q τ))) , headLastTape S (scanTape m step (qTail τ))))
                   (λ τ → proj₁ (q′ τ) , (headLastTape X (proj₁ (proj₂ (q′ τ))) , headLastTape S (Tscan m step (qTail τ) (qTail′ τ))))
                   (dqP , D-atTape X dqX (fromℕ m) , D-atTape S ih (fromℕ m))
                   diLast
        dLast  = D-resp-≡ S (λ τ → ≡.sym (ref-eq step _)) dLast0
    in D-snocTape S ih dLast

------------------------------------------------------------------------
-- Headline Derivative Theorems over Σˢ

derivᴳ : ∀ {A B} (σ : Σˢ A B) (q q′ : ℝ → ⟦ A ⟧ₒ) →
         D A q q′ → DIᴳ σ q →
         D B (λ t → ⟦ σ ⟧ᴳ (q t)) (λ t → Tᴳ σ (q t) (q′ t))
derivᴳ (inj₁ g)             q q′ dq di       = FD.deriv (F.gen g) q q′ dq di
derivᴳ (inj₂ (scan n step)) q q′ dq di       = deriv-scan n step q q′ dq di
derivᴳ (inj₂ (scanRev n r)) q q′ dq (lift p) = ⊥-elim p

deriv : ∀ {A B} (f : A ⇒ B) (q q′ : ℝ → ⟦ A ⟧ₒ) →
        D A q q′ → DI f q →
        D B (λ t → ⟦ f ⟧ˢ (q t)) (λ t → T f (q t) (q′ t))
deriv id        q q′ dq _         = dq
deriv (g ∘ f)   q q′ dq (df , dg) =
  deriv g (λ t → ⟦ f ⟧ˢ (q t)) (λ t → T f (q t) (q′ t)) (deriv f q q′ dq df) dg
deriv (gen σ)   q q′ dq di        = derivᴳ σ q q′ dq di
deriv !         q q′ dq _         = tt
deriv π₁        q q′ (d₁ , _) _   = d₁
deriv π₂        q q′ (_ , d₂) _   = d₂
deriv ⟨ f , g ⟩ q q′ dq (df , dg) = deriv f q q′ dq df , deriv g q q′ dq dg

reverse-deriv : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r →
                (q q′ : ℝ → ⟦ A ⟧ₒ) → D A q q′ → DI f q →
                D B (λ t → ⟦ f ⟧ˢ (q t)) (λ t → T f (q t) (q′ t))
                ∧ₚ (∀ t → In t → ∀ b →
                      dot A (⟦ r ⟧ˢ (q t , b)) (q′ t) ≈ dot B b (T f (q t) (q′ t)))
reverse-deriv f eq q q′ dq di =
  deriv f q q′ dq di ,
  λ t t∈ b → rev-adjoint-Def f eq (q t) b (q′ t) (domain f q di t t∈)

private
  fin¹ : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → ∀ {g G′ : ℝ → ℝ} {H : ℝ → P 𝟏 → ℝ} →
         DS s₀ e g (λ t → H t ⋆) → (∀ t → In t → G′ t ≈ FS.dotTE s₀ 𝟏 e (λ _ → 1#) (H t)) → Der g G′
  fin¹ .(yes refl) refl dg eq = derivative-resp-f′ (λ t t∈ → sym (trans (eq t t∈) (*-identityˡ _))) dg

gradient¹ : ∀ {A} (f : A ⇒ Tsr 𝟏 s₀) {r} → Rᵉ f ≡ just r →
            (q q′ : ℝ → ⟦ A ⟧ₒ) → D A q q′ → DI f q →
            Der (λ t → ⟦ f ⟧ˢ (q t) ⋆) (λ t → dot A (⟦ r ⟧ˢ (q t , λ _ → 1#)) (q′ t))
gradient¹ f eq q q′ dq di =
  let (dF , adjF) = reverse-deriv f eq q q′ dq di
  in fin¹ (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (dF ⋆) (λ t t∈ → adjF t t∈ (λ _ → 1#))

gradient¹-line : ∀ {A} (f : A ⇒ Tsr 𝟏 s₀) {r} → Rᵉ f ≡ just r →
                 (x v : ⟦ A ⟧ₒ) → DI f (line A x v) →
                 Der (λ t → ⟦ f ⟧ˢ (line A x v t) ⋆) (λ t → dot A (⟦ r ⟧ˢ (line A x v t , λ _ → 1#)) v)
gradient¹-line {A} f eq x v di =
  gradient¹ f eq (line A x v) (λ _ → v) (line-D A x v) di
