{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative T of scalar bodies (AD.Body.Correct) is the
-- true derivative, and so the reverse derivative computes the true
-- gradient, in every lawful model with the analytic laws of
-- Semantics.Lawful.LawfulDeriv, at a float type s₀.
--
-- Fix an interval [l, u] of s₀ scalars with l < u.  A path through the
-- inputs of a body is q : s₀ → ⟦ A ⟧ₒ.  Its derivative q′ (D A q q′) is
-- agda-reals' uniform derivative on [l, u] (Derivative.Base: with a
-- modulus) in every s₀ component; components of other scalar types,
-- must be constant on [l, u] (they are treated as constants, as by
-- the inner product of AD.Body.Correct); a tensor path has a
-- derivative componentwise (DT: every entry, at its scalar type, as
-- above), which bodies never use but AD.Full.Deriv does.  The domain
-- of a body along a path (DI f q, AD.Reverse.Deriv) asks, uniformly on
-- [l, u], of every generator met:
--
--   div        the divisor bounded away from 0: 1/(1+K) ≤ ∣ y ∣  (Apart)
--   log, sqrt  the argument bounded below: 0 < a ≤ x            (Pos)
--   max, ge    no tie: x < y throughout, or y < x throughout    (NoTie)
--
-- (AD.Body.Deriv.Prim says why uniform.)  Theorems:
--
--   deriv    : D A q q′ → DI f q →
--              D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
--   domain   : DI f q → t ∈ [l, u] → Def f (q t)
--   reverse-deriv : for Rᵒ f ≡ just r (reverse-derivᴿ: R f), deriv and
--              ⟨ r (q t , b) , q′ t ⟩ ≈ ⟨ b , T f (q t) (q′ t) ⟩ on [l, u]
--   gradient : for f : A ⇒ s₀ with Rᵒ f ≡ just r (as grad computes),
--              t ↦ ⟦ f ⟧ (q t) has derivative t ↦ ⟨ r (q t , 1) , q′ t ⟩
--   gradient-line : the same along the line x + t·v (in every s₀
--              component of x, tensor entries included; other
--              components fixed): the derivative
--              of t ↦ f (x + t·v) is ⟨ ∇f (x + t·v) , v ⟩, ∇f = r (_, 1).
--
-- Ties: max and ge are differentiable only away from ties, so NoTie is
-- required wherever they occur; at a tie the rule's choice ([x ≥ y]) is
-- not claimed to be a derivative.  Integer bit operations and uitofp
-- only see constant (integer) paths: s₀ is a float type (fl₀), so their
-- arguments are never s₀ values.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True; _∧_ to _∧ᵇ_)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv)

module AD.Body.Deriv {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; subst)
  renaming (sym to ≡sym)
open import Relation.Binary.PropositionalEquality using (≡-≟-identity)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; recompute; T?)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
import Linear.Prod as I
open import Signature.Arith using (add; mul; const; isWord)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp; BitOps)
open import AD.Body using (zeroᵗ; plusᵗ; Rᴳ; Zᴳ; R; Rᵒ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ; ⟦_⟧ₒ; ⟦_⟧)
open import AD.Body.Correct Rs ops s₀ law public using (dotS; dotᵗ; DefS; Tᴳ; Defᴳ; T; Def; dot; OK; correct; correctᵒ; onFloat; onFloat-float)
import AD.Body.Deriv.Prim
module PR = AD.Body.Deriv.Prim law dlaw l u l<u
open PR public using (Der; In; Apart; Pos; NoTie)
import AD.Reverse.Deriv zeroᵗ plusᵗ Rᴳ Zᴳ (Rs s₀) ⟦_⟧ᵀ as RD
open import Syntax.Free Body using (_⇒_; gen)

private
  module O = RealOps ops
  module S s = Semiring (Rs s)
  module B = BitOps (RealOps.bits ops)
  open Semiring (Rs s₀) using (_≈_; 0#; 1#; sym; trans; *-identityˡ; reflexive)

------------------------------------------------------------------------
-- Paths and their derivatives

P : Set c
P = Car s₀

-- constant on [l, u]
Const : ∀ {X : Set c} → (P → X) → Set (c ⊔ ℓ₂)
Const {X} q = Σ[ x ∈ X ] (∀ t → In t → q t ≡ x)

DS : ∀ s → Dec (s ≡ s₀) → (P → Car s) → (P → Car s) → Set (c ⊔ ℓ₂)
DS s (yes refl) q q′ = Der q q′
DS s (no _)     q _  = Const q

-- A tensor path: componentwise (AD.Full.Deriv; bodies never look
-- inside tensors).
DT : ∀ s → Dec (s ≡ s₀) → ∀ {Z} → (P → I.P Z → Car s) → (P → I.P Z → Car s) → Set (c ⊔ ℓ₂)
DT s e q q′ = ∀ p → DS s e (λ t → q t p) (λ t → q′ t p)

Dᵗ : ∀ t → (P → ⟦ t ⟧ᵀ) → (P → ⟦ t ⟧ᵀ) → Set (c ⊔ ℓ₂)
Dᵗ (scalar s)   = DS s (s ≟ˢ s₀)
Dᵗ (tensor _ s) = DT s (s ≟ˢ s₀)

-- Uniform domain conditions, vacuous at other scalar types.
DI₁ : ∀ s → Dec (s ≡ s₀) → ((P → Car s₀) → Set (c ⊔ ℓ₂)) → (P → Car s) → Set (c ⊔ ℓ₂)
DI₁ s (yes refl) Q x = Q x
DI₁ s (no _)     Q x = ⊤

DI₂ : ∀ s → Dec (s ≡ s₀) → ((P → Car s₀) → (P → Car s₀) → Set (c ⊔ ℓ₂)) →
      (P → Car s) → (P → Car s) → Set (c ⊔ ℓ₂)
DI₂ s (yes refl) Q x y = Q x y
DI₂ s (no _)     Q x y = ⊤

DIᴳ : ∀ {A B} → Body A B → (P → ⟦ A ⟧ₒ) → Set (c ⊔ ℓ₂)
DIᴳ (inj₂ (div s))  q = DI₁ s (s ≟ˢ s₀) Apart (λ t → proj₂ (q t))
DIᴳ (inj₂ (log s))  q = DI₁ s (s ≟ˢ s₀) Pos q
DIᴳ (inj₂ (sqrt s)) q = DI₁ s (s ≟ˢ s₀) Pos q
DIᴳ (inj₂ (max s))  q = DI₂ s (s ≟ˢ s₀) NoTie (λ t → proj₁ (q t)) (λ t → proj₂ (q t))
DIᴳ (inj₂ (ge s))   q = DI₂ s (s ≟ˢ s₀) NoTie (λ t → proj₁ (q t)) (λ t → proj₂ (q t))
DIᴳ _               q = ⊤

module MD = RD.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ
module PD = MD.Paths P In Dᵗ DIᴳ
open PD public using (D; DI)

------------------------------------------------------------------------
-- Generators

const₁ : ∀ {X Y : Set c} {q : P → X} (h : X → Y) → Const q → Const (λ t → h (q t))
const₁ h (x , e) = h x , λ t t∈ → cong h (e t t∈)

const₂ : ∀ {X Y Z : Set c} {q : P → X} {r : P → Y} (h : X → Y → Z) →
         Const q → Const r → Const (λ t → h (q t) (r t))
const₂ h (x , e) (y , e′) = h x y , λ t t∈ → cong₂ h (e t t∈) (e′ t t∈)

-- s₀ is a float type, so not a word type.
notWord : ∀ s → True (isWord s) → True (isFloat s) → ⊥
notWord i32 _ ()
notWord i64 _ ()

word≢ : ∀ {s} → .(True (isWord s)) → s ≡ s₀ → ⊥
word≢ {s} w refl = notWord s₀ (recompute (T? (isWord s₀)) w) fl₀

-- the source of uitofp is a word type
wordˡ : ∀ s {t} → .(True (isWord s ∧ᵇ isFloat t)) → True (isWord s)
wordˡ s {t} w = go s (recompute (T? (isWord s ∧ᵇ isFloat t)) w)
  where go : ∀ s → True (isWord s ∧ᵇ isFloat t) → True (isWord s)
        go i32 _ = _
        go i64 _ = _

private
  -- the shapes of the obligations, for one and two arguments
  G₁ : ∀ s (f : Car s → Car s) (T₁ : Car s → Car s → Car s) → Set _
  G₁ s f T₁ = ∀ e (x v : P → Car s) → DS s e x v →
              DS s e (λ t → f (x t)) (λ t → T₁ (x t) (v t))

  G₂ : ∀ s (f : Car s → Car s → Car s) (T₂ : Car s → Car s → Car s → Car s → Car s) → Set _
  G₂ s f T₂ = ∀ e (x y v w : P → Car s) → DS s e x v → DS s e y w →
              DS s e (λ t → f (x t) (y t)) (λ t → T₂ (x t) (y t) (v t) (w t))

  bits : ∀ s → .(True (isWord s)) → (f : Car s → Car s → Car s) → G₂ s f (λ _ _ _ _ → S.0# s)
  bits s w f (yes e) x y v w′ _  _  = ⊥-elim (word≢ w e)
  bits s w f (no _)  x y v w′ dx dy = const₂ f dx dy

genD : ∀ {A B} (σ : Body A B) → PD.GD σ
genD (inj₁ (add s)) q q′ (dx , dy) _ = go s (s ≟ˢ s₀) _ _ _ _ dx dy
  where go : ∀ s → G₂ s (S._+_ s) (λ _ _ v w → onFloat s (S._+_ s v w))
        go s (yes refl) x y v w dx dy =
          PR.derivative-resp-f′ (λ t _ → reflexive (≡sym (onFloat-float s₀ fl₀ _))) (PR.d-add dx dy)
        go s (no _)     x y v w dx dy = const₂ (S._+_ s) dx dy
genD (inj₁ (mul s)) q q′ (dx , dy) _ = go s (s ≟ˢ s₀) _ _ _ _ dx dy
  where go : ∀ s → G₂ s (S._*_ s) (λ x y v w → onFloat s (S._+_ s (S._*_ s v y) (S._*_ s x w)))
        go s (yes refl) x y v w dx dy =
          PR.derivative-resp-f′ (λ t _ → reflexive (≡sym (onFloat-float s₀ fl₀ _))) (PR.d-mul dx dy)
        go s (no _)     x y v w dx dy = const₂ (S._*_ s) dx dy
genD (inj₁ (const s n)) q q′ _ _ = go s (s ≟ˢ s₀)
  where go : ∀ s e → DS s e (λ _ → ⟦ inj₁ (const s n) ⟧ᴳ tt) (λ _ → S.0# s)
        go s (yes refl) = PR.d-const _
        go s (no _)     = _ , λ t t∈ → refl
genD (inj₂ (sub s)) q q′ (dx , dy) _ = go s (s ≟ˢ s₀) _ _ _ _ dx dy
  where go : ∀ s → G₂ s (O._−_ s) (λ _ _ v w → O._−_ s v w)
        go s (yes refl) x y v w dx dy = PR.d-sub dx dy
        go s (no _)     x y v w dx dy = const₂ (O._−_ s) dx dy
genD (inj₂ (div s)) q q′ (dx , dy) d = go s (s ≟ˢ s₀) _ _ _ _ dx dy d
  where go : ∀ s e (x y v w : P → Car s) → DS s e x v → DS s e y w → DI₁ s e Apart y →
             DS s e (λ t → O._÷_ s (x t) (y t))
                    (λ t → O._−_ s (O._÷_ s (v t) (y t))
                                   (S._*_ s (O._÷_ s (x t) (y t)) (O._÷_ s (w t) (y t))))
        go s (yes refl) x y v w dx dy ap = PR.d-div ap dx dy
        go s (no _)     x y v w dx dy _  = const₂ (O._÷_ s) dx dy
genD (inj₂ (max s)) q q′ (dx , dy) d = go s (s ≟ˢ s₀) _ _ _ _ dx dy d
  where go : ∀ s e (x y v w : P → Car s) → DS s e x v → DS s e y w → DI₂ s e NoTie x y →
             DS s e (λ t → O._⊔_ s (x t) (y t))
                    (λ t → S._+_ s (S._*_ s (O._≥ᶜ_ s (x t) (y t)) (v t))
                                   (O._−_ s (w t) (S._*_ s (O._≥ᶜ_ s (x t) (y t)) (w t))))
        go s (yes refl) x y v w dx dy nt = PR.d-max nt dx dy
        go s (no _)     x y v w dx dy _  = const₂ (O._⊔_ s) dx dy
genD (inj₂ (ge s)) q q′ (dx , dy) d = go s (s ≟ˢ s₀) _ _ _ _ dx dy d
  where go : ∀ s e (x y v w : P → Car s) → DS s e x v → DS s e y w → DI₂ s e NoTie x y →
             DS s e (λ t → O._≥ᶜ_ s (x t) (y t)) (λ _ → S.0# s)
        go s (yes refl) x y v w dx dy nt = PR.d-ge nt
        go s (no _)     x y v w dx dy _  = const₂ (O._≥ᶜ_ s) dx dy
genD (inj₂ (exp s)) q q′ dx _ = go s (s ≟ˢ s₀) _ _ dx
  where go : ∀ s → G₁ s (O.e^ s) (λ x v → S._*_ s (O.e^ s x) v)
        go s (yes refl) x v dx = PR.d-exp dx
        go s (no _)     x v dx = const₁ (O.e^ s) dx
genD (inj₂ (log s)) q q′ dx d = go s (s ≟ˢ s₀) _ _ dx d
  where go : ∀ s e (x v : P → Car s) → DS s e x v → DI₁ s e Pos x →
             DS s e (λ t → O.ln s (x t)) (λ t → O._÷_ s (v t) (x t))
        go s (yes refl) x v dx ps = PR.d-log ps dx
        go s (no _)     x v dx _  = const₁ (O.ln s) dx
genD (inj₂ (sqrt s)) q q′ dx d = go s (s ≟ˢ s₀) _ _ dx d
  where go : ∀ s e (x v : P → Car s) → DS s e x v → DI₁ s e Pos x →
             DS s e (λ t → O.√ s (x t))
                    (λ t → O._÷_ s (v t) (S._+_ s (O.√ s (x t)) (O.√ s (x t))))
        go s (yes refl) x v dx ps = PR.d-sqrt ps dx
        go s (no _)     x v dx _  = const₁ (O.√ s) dx
genD (inj₂ (sin s)) q q′ dx _ = go s (s ≟ˢ s₀) _ _ dx
  where go : ∀ s → G₁ s (O.sine s) (λ x v → S._*_ s (O.cosine s x) v)
        go s (yes refl) x v dx = PR.d-sin dx
        go s (no _)     x v dx = const₁ (O.sine s) dx
genD (inj₂ (cos s)) q q′ dx _ = go s (s ≟ˢ s₀) _ _ dx
  where go : ∀ s → G₁ s (O.cosine s) (λ x v → O._−_ s (S.0# s) (S._*_ s (O.sine s x) v))
        go s (yes refl) x v dx = PR.d-cos dx
        go s (no _)     x v dx = const₁ (O.cosine s) dx
genD (inj₂ (xori s {w}))  q q′ (dx , dy) _ = bits s w (B.xorᵇ s) (s ≟ˢ s₀) _ _ _ _ dx dy
genD (inj₂ (shrui s {w})) q q′ (dx , dy) _ = bits s w (B.shrᵇ s) (s ≟ˢ s₀) _ _ _ _ dx dy
genD (inj₂ (shli s {w}))  q q′ (dx , dy) _ = bits s w (B.shlᵇ s) (s ≟ˢ s₀) _ _ _ _ dx dy
genD (inj₂ (remui s {w})) q q′ (dx , dy) _ = bits s w (B.remᵇ s) (s ≟ˢ s₀) _ _ _ _ dx dy
genD (inj₂ (uitofp s t {wf})) q q′ dx _ = go (s ≟ˢ s₀) (t ≟ˢ s₀) _ _ dx
  where go : ∀ es et (x v : P → Car s) → DS s es x v →
             DS t et (λ τ → B.uitofpᵇ s t (x τ)) (λ _ → S.0# t)
        go (yes e) et         x v dx = ⊥-elim (word≢ (wordˡ s wf) e)
        go (no _)  (yes refl) x v (k , e) = PR.d-constᵉ (B.uitofpᵇ s s₀ k) (λ τ τ∈ → cong (B.uitofpᵇ s s₀) (e τ τ∈))
        go (no _)  (no _)     x v dx      = const₁ (B.uitofpᵇ s t) dx

open PD.Proof genD public using (deriv)

------------------------------------------------------------------------
-- Domains: the uniform conditions give Def at every point of [l, u].

defᴳ : ∀ {A B} (σ : Body A B) q → DIᴳ σ q → ∀ t → In t → Defᴳ σ (q t)
defᴳ (inj₁ (add s))       q d t t∈ = tt
defᴳ (inj₁ (mul s))       q d t t∈ = tt
defᴳ (inj₁ (const s n))   q d t t∈ = tt
defᴳ (inj₂ (sub s))       q d t t∈ = tt
defᴳ (inj₂ (div s))       q d t t∈ = go s (s ≟ˢ s₀) _ d
  where go : ∀ s e (y : P → Car s) → DI₁ s e Apart y → DefS s e (λ y → LawfulReal._#_ law y 0#) (y t)
        go s (yes refl) y ap = PR.apart⇒#0 ap t t∈
        go s (no _)     y _  = tt
defᴳ (inj₂ (max s))       q d t t∈ = tt
defᴳ (inj₂ (ge s))        q d t t∈ = tt
defᴳ (inj₂ (exp s))       q d t t∈ = tt
defᴳ (inj₂ (log s))       q d t t∈ = go s (s ≟ˢ s₀) _ d
  where go : ∀ s e (x : P → Car s) → DI₁ s e Pos x → DefS s e (λ x → LawfulReal._<_ law 0# x) (x t)
        go s (yes refl) x ps = PR.pos⇒0< ps t t∈
        go s (no _)     x _  = tt
defᴳ (inj₂ (sqrt s))      q d t t∈ = go s (s ≟ˢ s₀) _ d
  where go : ∀ s e (x : P → Car s) → DI₁ s e Pos x → DefS s e (λ x → LawfulReal._<_ law 0# x) (x t)
        go s (yes refl) x ps = PR.pos⇒0< ps t t∈
        go s (no _)     x _  = tt
defᴳ (inj₂ (sin s))       q d t t∈ = tt
defᴳ (inj₂ (cos s))       q d t t∈ = tt
defᴳ (inj₂ (xori s))      q d t t∈ = tt
defᴳ (inj₂ (shrui s))     q d t t∈ = tt
defᴳ (inj₂ (shli s))      q d t t∈ = tt
defᴳ (inj₂ (remui s))     q d t t∈ = tt
defᴳ (inj₂ (uitofp s t′)) q d t t∈ = tt

open PD.Domain defᴳ public using (domain)

------------------------------------------------------------------------
-- Corollaries: the reverse derivative against the true derivative

-- Along a path in the domain, T f is the derivative of f, and R f
-- (with symbolic zeros, as grad computes it) is its transpose.
reverse-deriv : ∀ {A B} (f : A ⇒ B) {r} → Rᵒ f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
                D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
                ∧ (∀ t → In t → ∀ b → dot A (⟦ r ⟧ (q t , b)) (q′ t) ≈ dot B b (T f (q t) (q′ t)))
reverse-deriv f e q q′ dq di =
  deriv f q q′ dq di , λ t t∈ b → subst (OK f) e (correctᵒ f) (q t) b (q′ t) (domain f q di t t∈)

-- The same for R (explicit zeros).
reverse-derivᴿ : ∀ {A B} (f : A ⇒ B) {r} → R f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
                 D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
                 ∧ (∀ t → In t → ∀ b → dot A (⟦ r ⟧ (q t , b)) (q′ t) ≈ dot B b (T f (q t) (q′ t)))
reverse-derivᴿ f e q q′ dq di =
  deriv f q q′ dq di , λ t t∈ b → subst (OK f) e (correct f) (q t) b (q′ t) (domain f q di t t∈)

private
  -- at s₀ the decision is yes refl
  fin : ∀ (e : Dec (s₀ ≡ s₀)) → e ≡ yes refl → ∀ {g G G′ : P → P} →
        DS s₀ e g G → (∀ t → In t → G′ t ≈ dotS s₀ e 1# (G t)) → Der g G′
  fin .(yes refl) refl dg eq = PR.derivative-resp-f′ (λ t t∈ → sym (trans (eq t t∈) (*-identityˡ _))) dg

-- The gradient: for a scalar-valued body f with Rᵒ f ≡ just r, the
-- derivative of t ↦ f (q t) is the gradient r (q t , 1) paired with q′ t.
gradient : ∀ {A} (f : A ⇒ ‵ scalar s₀) {r} → Rᵒ f ≡ just r → ∀ q q′ → D A q q′ → DI f q →
           Der (λ t → ⟦ f ⟧ (q t)) (λ t → dot A (⟦ r ⟧ (q t , 1#)) (q′ t))
gradient f e q q′ dq di =
  fin (s₀ ≟ˢ s₀) (≡-≟-identity _≟ˢ_ refl) (proj₁ rd) (λ t t∈ → proj₂ rd t t∈ 1#)
  where rd = reverse-deriv f e q q′ dq di

------------------------------------------------------------------------
-- Lines x + t·v

lineS : ∀ s → Dec (s ≡ s₀) → Car s → Car s → P → Car s
lineS s (yes refl) x v t = S._+_ s₀ x (S._*_ s₀ t v)
lineS s (no _)     x v t = x

line : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → P → ⟦ A ⟧ₒ
line 𝟙                  x       v       t = tt
line (‵ scalar s)       x       v       t = lineS s (s ≟ˢ s₀) x v t
line (‵ tensor _ s)     x       v       t = λ p → lineS s (s ≟ˢ s₀) (x p) (v p) t
line (A × B)            (x , y) (v , w) t = line A x v t , line B y w t

lineS-D : ∀ s e (x v : Car s) → DS s e (lineS s e x v) (λ _ → v)
lineS-D s (yes refl) x v = PR.d-line x v
lineS-D s (no _)     x v = x , λ t t∈ → refl

line-D : ∀ A x v → D A (line A x v) (λ _ → v)
line-D 𝟙              x       v       = tt
line-D (‵ scalar s)   x       v       = lineS-D s (s ≟ˢ s₀) x v
line-D (‵ tensor _ s) x       v       = λ p → lineS-D s (s ≟ˢ s₀) (x p) (v p)
line-D (A × B)        (x , y) (v , w) = line-D A x v , line-D B y w

-- The directional derivative: t ↦ f (x + t·v) has derivative
-- t ↦ ⟨ ∇f (x + t·v) , v ⟩ on [l, u], where ∇f = r (_ , 1) is the
-- gradient that Rᵒ computes.
gradient-line : ∀ {A} (f : A ⇒ ‵ scalar s₀) {r} → Rᵒ f ≡ just r → ∀ x v → DI f (line A x v) →
                Der (λ t → ⟦ f ⟧ (line A x v t)) (λ t → dot A (⟦ r ⟧ (line A x v t , 1#)) v)
gradient-line {A} f e x v di = gradient f e (line A x v) (λ _ → v) (line-D A x v) di
