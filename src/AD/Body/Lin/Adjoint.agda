{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic model of the scalar linear signature (AD.Body.Lin) in
-- any lawful model (Semantics.Lawful.LawfulReal at a float type s₀),
-- and `adjΛ`: each generator is self-adjoint, so the transpose theorem
-- of Syntax.Lin.Model holds for every linear term over Body.
--
-- As in AD.Body.Correct, the pairing is the product at s₀ and 0 at
-- every other scalar type; the pairing lands in the additive monoid
-- of the scalars at s₀.  Tensors do not occur in bodies, but the same
-- space carries the Linalg generators (AD.Linalg.Lin.Adjoint): the
-- pairing of two tensors of s₀ is the sum over positions of the
-- products (0 at the other scalar types), as in AD.Full.Correct.
-- Domains: divR needs a divisor apart from 0 (that is where ÷-def is
-- used); nothing else needs one.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Body.Lin.Adjoint {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProps
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Real using (Body)
open import Syntax.Lin.Space using (Space)
open import AD.Body.Lin

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ; ⟦_⟧ₒ)
open import AD.Body.Semantics Rs ops s₀ law
  using (dotS; DefS; dotS-zeroˡ; dotS-zeroʳ)
open import Linear.Index using (P; ⌜_⌝)

private
  module O = RealOps ops
  module S s = Semiring (Rs s)
  open LawfulReal law using (_#_; -_; isOrderedHeytingField; −-def; ÷-def; field′)

  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing isOrderedHeytingField }
    where open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

  open CommutativeRing CR
    using (Carrier; _≈_; _+_; _*_; 0#; 1#; sym; trans; *-assoc; *-identityʳ; setoid;
           +-cong; *-cong; *-congˡ; *-congʳ; distribˡ; distribʳ; zeroˡ; zeroʳ;
           +-identityˡ; -‿cong; commutativeSemiring; ring) renaming (refl to ≈refl)
  open RingProps ring using (-‿distribˡ-*; -‿distribʳ-*)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
    using (solve; _:*_; _:=_)
  open import Algebra.Ordered.Lemmas field′ using (*-cancelʳ)
  open SetoidReasoning setoid
  open import Linear.Sum (Rs s₀) using (∑; ∑-cong; ∑-zero; ∑-+)

  -- As in AD.Body.Correct (where they are private): division by an
  -- element apart from 0 is multiplication by 1 ÷ y, and 0 − a is - a.
  ÷≈ : ∀ a {y} → y # 0# → O._÷_ s₀ a y ≈ a * O._÷_ s₀ 1# y
  ÷≈ a {y} y#0 = *-cancelʳ y#0 (begin
    O._÷_ s₀ a y * y                     ≈⟨ ÷-def a y#0 ⟩
    a                                    ≈⟨ *-identityʳ a ⟨
    a * 1#                               ≈⟨ *-congˡ (÷-def 1# y#0) ⟨
    a * (O._÷_ s₀ 1# y * y)              ≈⟨ *-assoc a _ y ⟨
    (a * O._÷_ s₀ 1# y) * y              ∎)

  0−≈ : ∀ a → O._−_ s₀ 0# a ≈ - a
  0−≈ a = trans (−-def 0# a) (+-identityˡ (- a))

------------------------------------------------------------------------
-- The space: carriers ⟦ t ⟧ᵀ, pairing dotᵗ

zeroᵇ : ∀ t → ⟦ t ⟧ᵀ
zeroᵇ (scalar s)   = S.0# s
zeroᵇ (tensor _ s) = λ _ → S.0# s

plusᵇ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ
plusᵇ (scalar s)   a a′ = S._+_ s a a′
plusᵇ (tensor _ s) a a′ = λ i → S._+_ s (a i) (a′ i)

-- The pairing of two tensors of s: at s₀ the sum over positions of the
-- products, else 0.
dotTE : ∀ s Z → Dec (s ≡ s₀) → (P Z → Car s) → (P Z → Car s) → Car s₀
dotTE s Z (yes refl) a b = ∑ ⌜ Z ⌝ (λ p → a p * b p)
dotTE s Z (no _)     a b = 0#

dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Car s₀
dotᵗ (scalar s)   = dotS s (s ≟ˢ s₀)
dotᵗ (tensor Z s) = dotTE s Z (s ≟ˢ s₀)

private
  dotTE-zeroˡ : ∀ s Z e (v : P Z → Car s) → dotTE s Z e (λ _ → S.0# s) v ≈ 0#
  dotTE-zeroˡ s Z (yes refl) v = ∑-zero ⌜ Z ⌝ (λ p → zeroˡ (v p))
  dotTE-zeroˡ s Z (no _)     v = ≈refl

  dotTE-zeroʳ : ∀ s Z e (b : P Z → Car s) → dotTE s Z e b (λ _ → S.0# s) ≈ 0#
  dotTE-zeroʳ s Z (yes refl) b = ∑-zero ⌜ Z ⌝ (λ p → zeroʳ (b p))
  dotTE-zeroʳ s Z (no _)     b = ≈refl

  dotTE-+ˡ : ∀ s Z e (a a′ v : P Z → Car s) →
             dotTE s Z e (λ p → S._+_ s (a p) (a′ p)) v ≈ dotTE s Z e a v + dotTE s Z e a′ v
  dotTE-+ˡ s Z (yes refl) a a′ v =
    trans (∑-cong ⌜ Z ⌝ (λ p → distribʳ (v p) (a p) (a′ p))) (∑-+ ⌜ Z ⌝ _ _)
  dotTE-+ˡ s Z (no _)     a a′ v = sym (+-identityˡ 0#)

  dotTE-+ʳ : ∀ s Z e (v a a′ : P Z → Car s) →
             dotTE s Z e v (λ p → S._+_ s (a p) (a′ p)) ≈ dotTE s Z e v a + dotTE s Z e v a′
  dotTE-+ʳ s Z (yes refl) v a a′ =
    trans (∑-cong ⌜ Z ⌝ (λ p → distribˡ (v p) (a p) (a′ p))) (∑-+ ⌜ Z ⌝ _ _)
  dotTE-+ʳ s Z (no _)     v a a′ = sym (+-identityˡ 0#)

  dotS-+ˡ : ∀ s e (a a′ v : Car s) →
            dotS s e (S._+_ s a a′) v ≈ dotS s e a v + dotS s e a′ v
  dotS-+ˡ s (yes refl) a a′ v = distribʳ v a a′
  dotS-+ˡ s (no _)     a a′ v = sym (+-identityˡ 0#)

  dotS-+ʳ : ∀ s e (v a a′ : Car s) →
            dotS s e v (S._+_ s a a′) ≈ dotS s e v a + dotS s e v a′
  dotS-+ʳ s (yes refl) v a a′ = distribˡ v a a′
  dotS-+ʳ s (no _)     v a a′ = sym (+-identityˡ 0#)

space : Space (Semiring.+-commutativeMonoid (Rs s₀)) Ty
space = record
  { Car    = ⟦_⟧ᵀ
  ; zeroᵇ  = zeroᵇ
  ; plusᵇ  = plusᵇ
  ; dotᵇ   = dotᵗ
  ; dot-0ˡ = λ { (scalar s) v → dotS-zeroˡ s (s ≟ˢ s₀) v ; (tensor Z s) v → dotTE-zeroˡ s Z (s ≟ˢ s₀) v }
  ; dot-0ʳ = λ { (scalar s) v → dotS-zeroʳ s (s ≟ˢ s₀) v ; (tensor Z s) v → dotTE-zeroʳ s Z (s ≟ˢ s₀) v }
  ; dot-+ˡ = λ { (scalar s) a a′ v → dotS-+ˡ s (s ≟ˢ s₀) a a′ v
               ; (tensor Z s) a a′ v → dotTE-+ˡ s Z (s ≟ˢ s₀) a a′ v }
  ; dot-+ʳ = λ { (scalar s) v a a′ → dotS-+ʳ s (s ≟ˢ s₀) v a a′
               ; (tensor Z s) v a a′ → dotTE-+ʳ s Z (s ≟ˢ s₀) v a a′ }
  }

K : _
K = Semiring.+-commutativeMonoid (Rs s₀)

open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; dot)
import Syntax.Lin.Model Body ΛBSig K space ⟦_⟧ᵀ as Mod

------------------------------------------------------------------------
-- Semantics and domains of the generators

⟦_⟧ᴸ : ∀ {P X Y} → ΛB P X Y → ⟦ P ⟧ₒ → Vec X → Vec Y
⟦ mulL s ⟧ᴸ p v = S._*_ s p v
⟦ mulR s ⟧ᴸ p v = S._*_ s v p
⟦ divR s ⟧ᴸ p v = O._÷_ s v p
⟦ negl s ⟧ᴸ _ v = O._−_ s (S.0# s) v
⟦ subl s ⟧ᴸ _ (v , w) = O._−_ s v w

Defᴸ : ∀ {P X Y} → ΛB P X Y → ⟦ P ⟧ₒ → Set ℓ₂
Defᴸ (divR s) p = DefS s (s ≟ˢ s₀) (λ y → y # 0#) p
Defᴸ _         _ = ⊤

module Sem = Mod.Semantics ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ

------------------------------------------------------------------------
-- adjΛ: ⟨ lᵀ q b , v ⟩ ≈ ⟨ b , l q v ⟩, at s₀ (and 0 ≈ 0 elsewhere)

private
  mulL-adj : ∀ s e (q b v : Car s) →
             dotS s e (S._*_ s q b) v ≈ dotS s e b (S._*_ s q v)
  mulL-adj s (yes refl) q b v =
    solve 3 (λ q b v → (q :* b) :* v := b :* (q :* v)) ≈refl q b v
  mulL-adj s (no _)     q b v = ≈refl

  mulR-adj : ∀ s e (q b v : Car s) →
             dotS s e (S._*_ s b q) v ≈ dotS s e b (S._*_ s v q)
  mulR-adj s (yes refl) q b v =
    solve 3 (λ q b v → (b :* q) :* v := b :* (v :* q)) ≈refl q b v
  mulR-adj s (no _)     q b v = ≈refl

  divR-adj : ∀ s e (q b v : Car s) → DefS s e (λ y → y # 0#) q →
             dotS s e (O._÷_ s b q) v ≈ dotS s e b (O._÷_ s v q)
  divR-adj s (yes refl) q b v q#0 = begin
    (b ÷ q) * v              ≈⟨ *-congʳ (÷≈ b q#0) ⟩
    (b * (O._÷_ s₀ 1# q)) * v       ≈⟨ solve 3 (λ b r v → (b :* r) :* v := b :* (v :* r)) ≈refl b (O._÷_ s₀ 1# q) v ⟩
    b * (v * (O._÷_ s₀ 1# q))       ≈⟨ *-congˡ (÷≈ v q#0) ⟨
    b * (v ÷ q)              ∎
    where _÷_ = O._÷_ s₀
  divR-adj s (no _)     q b v _ = ≈refl

  negl-adj : ∀ s e (b v : Car s) →
             dotS s e (O._−_ s (S.0# s) b) v ≈ dotS s e b (O._−_ s (S.0# s) v)
  negl-adj s (yes refl) b v = begin
    (0# − b) * v    ≈⟨ *-congʳ (0−≈ b) ⟩
    - b * v         ≈⟨ -‿distribˡ-* b v ⟨
    - (b * v)       ≈⟨ -‿distribʳ-* b v ⟩
    b * - v         ≈⟨ *-congˡ (0−≈ v) ⟨
    b * (0# − v)    ∎
    where _−_ = O._−_ s₀
  negl-adj s (no _)     b v = ≈refl

  subl-adj : ∀ s e (b v w : Car s) →
             dotS s e b v + dotS s e (O._−_ s (S.0# s) b) w ≈ dotS s e b (O._−_ s v w)
  subl-adj s (yes refl) b v w = begin
    b * v + (0# − b) * w   ≈⟨ +-cong ≈refl (*-congʳ (0−≈ b)) ⟩
    b * v + - b * w        ≈⟨ +-cong ≈refl (sym (-‿distribˡ-* b w)) ⟩
    b * v + - (b * w)      ≈⟨ +-cong ≈refl (-‿distribʳ-* b w) ⟩
    b * v + b * - w        ≈⟨ sym (distribˡ b v (- w)) ⟩
    b * (v + - w)          ≈⟨ *-congˡ (sym (−-def v w)) ⟩
    b * (v − w)            ∎
    where _−_ = O._−_ s₀
  subl-adj s (no _)     b v w = +-identityˡ 0#

adjΛ : ∀ {P X Y} (l : ΛB P X Y) (q : ⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
       Defᴸ l q → dot X (Sem.⟦ Λᵀ l ⟧ˡ q b) v ≈ dot Y b (⟦ l ⟧ᴸ q v)
adjΛ (mulL s) q b v _ = mulL-adj s (s ≟ˢ s₀) q b v
adjΛ (mulR s) q b v _ = mulR-adj s (s ≟ˢ s₀) q b v
adjΛ (divR s) q b v d = divR-adj s (s ≟ˢ s₀) q b v d
adjΛ (negl s) q b v _ = negl-adj s (s ≟ˢ s₀) b v
adjΛ (subl s) q b (v , w) _ = subl-adj s (s ≟ˢ s₀) b v w

-- The transpose theorem for every linear term over Body, on its domain:
--   DefL f x → ⟨ ⟦ fᵀ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩.
open Sem.Adjoint Λᵀ adjΛ public using (adjoint)

-- The same for the transpose that drops zeros (Syntax.Lin.Simplify).
open Sem.AdjointS Λᵀ adjΛ public using (adjointˢ)
