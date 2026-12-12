{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse-mode AD as a syntax transformation on the free cartesian
-- category (M6).
--
-- Following reverse derivative categories (Cockett, Cruttwell,
-- Gallagher, Lemay, MacAdam, Plotkin, Pronk, CSL 2020): every
-- f : A ⇒ B gets
--
--   R f : A × B ⇒ A      (a point, an output cotangent ↦ input cotangent)
--
-- by structural recursion, given the left-additive structure of the base
-- types (zero, plus) and each generator's reverse derivative:
--
--   R id        = π₂
--   R (g ∘ f)   = R f ∘ ⟨ π₁ , R g ∘ ⟨ f ∘ π₁ , π₂ ⟩ ⟩        (chain rule)
--   R ⟨ f , g ⟩ = R f ∘ (id × π₁)  +  R g ∘ (id × π₂)
--   R π₁        = ⟨ π₂ , 0 ⟩,  R π₂ = ⟨ 0 , π₂ ⟩,  R ! = 0
--
-- The result is syntax over the same signature, so it is emitted like
-- any program; the primal f ∘ π₁ repeated by the chain rule is shared
-- by the verified CSE (Codegen.CSE) when emitted.  A generator may have
-- no rule (nothing; e.g. a linalg read through a window), and then
-- neither has any morphism using it.
--
-- Cotangents live in the same types as values (tangent = value type);
-- for discrete types (integers, i1) every rule gives 0.  A base type
-- may lack zero or plus in the signature (a scalar body language has
-- no tensors): then R is nothing for morphisms that need them.
--
-- Symbolic zeros (Rᵒ, used by grad).  R as written emits many zero
-- cotangents and additions of them: R π₁ = ⟨ π₂ , 0 ⟩, and pairing adds
-- its components' cotangents, so a body that pairs and projects gets
-- x + 0 and 0 + 0 terms.  MLIR cannot remove them (in IEEE arithmetic
-- −0 + 0 = +0, so x + 0 is not x).  Rᵒ computes the same reverse
-- derivative with cotangents represented symbolically (SCot): either
-- a known zero 𝟘, a term ⟪ m ⟫, or a pair; a zero cotangent is
-- propagated without emitting anything (every R f is linear in the
-- cotangent), sums with 𝟘 are the other summand, and generators whose
-- derivative is 0 (Zᴳ: constants, comparisons, ...) give 𝟘.  Zeros are
-- materialised (by zero) only where a value is needed.
--
-- Deviation from IEEE: skipping a zero cotangent skips computations
-- such as 0 · y, which are 0 for finite y but NaN for y = ±∞ or NaN;
-- the theorem (AD.Reverse.Correct: correctᵒ) holds in every lawful
-- model, where 0 · y ≈ 0.  JAX's symbolic zeros make the same choice.
------------------------------------------------------------------------

open import Data.Maybe.Base using (Maybe)
open import Data.Bool.Base using (Bool; true; false)
open import Syntax.Sig using (Sig)
open import Syntax.Ty
import Syntax.Free as Fr

module AD.Reverse {Σ : Sig}
  (zeroᵗ : ∀ t → Maybe (Fr._⇒_ Σ 𝟙 (‵ t)))
  (plusᵗ : ∀ t → Maybe (Fr._⇒_ Σ (‵ t × ‵ t) (‵ t)))
  (Rᴳ : ∀ {A B} → Σ A B → Maybe (Fr._⇒_ Σ (A × B) A))
  (Zᴳ : ∀ {A B} → Σ A B → Bool)
  where

open import Data.Maybe.Base using (just; nothing; _>>=_)
open import Syntax.Free Σ hiding (Δ)

private
  variable
    A B C : Obj

------------------------------------------------------------------------
-- Left-additive structure on every object

zero : ∀ A → Maybe (𝟙 ⇒ A)
zero 𝟙       = just !
zero (‵ t)   = zeroᵗ t
zero (A × B) = zero A >>= λ a → zero B >>= λ b → just ⟨ a , b ⟩

plus : ∀ A → Maybe (A × A ⇒ A)
plus 𝟙       = just !
plus (‵ t)   = plusᵗ t
plus (A × B) = plus A >>= λ p → plus B >>= λ q →
               just ⟨ p ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , q ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

-- 0 as a constant map.
0̂ : ∀ {X} A → Maybe (X ⇒ A)
0̂ A = zero A >>= λ z → just (z ∘ !)

------------------------------------------------------------------------
-- The reverse derivative

R : A ⇒ B → Maybe (A × B ⇒ A)
R id              = just π₂
R (_∘_ {B} g f)   = R f >>= λ Rf → R g >>= λ Rg →
                    just (Rf ∘ ⟨ π₁ , Rg ∘ ⟨ f ∘ π₁ , π₂ ⟩ ⟩)
R (gen σ)         = Rᴳ σ
R {A} !           = 0̂ A
R {A × B} π₁      = 0̂ B >>= λ z → just ⟨ π₂ , z ⟩
R {A × B} π₂      = 0̂ A >>= λ z → just ⟨ z , π₂ ⟩
R {C} ⟨ f , g ⟩   = R f >>= λ Rf → R g >>= λ Rg → plus C >>= λ p →
                    just (p ∘ ⟨ Rf ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , Rg ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩)


------------------------------------------------------------------------
-- Symbolic cotangents

data SCot (X : Obj) : Obj → Set where
  𝟘    : ∀ {A} → SCot X A
  ⟪_⟫  : ∀ {A} → X ⇒ A → SCot X A
  _,ᶜ_ : ∀ {A B} → SCot X A → SCot X B → SCot X (A × B)

module _ {X : Obj} where

  -- Pairs of zeros are zero.
  pairᶜ : SCot X A → SCot X B → SCot X (A × B)
  pairᶜ 𝟘           𝟘           = 𝟘
  pairᶜ 𝟘           ⟪ n ⟫       = 𝟘 ,ᶜ ⟪ n ⟫
  pairᶜ 𝟘           (d₁ ,ᶜ d₂)  = 𝟘 ,ᶜ (d₁ ,ᶜ d₂)
  pairᶜ ⟪ m ⟫       d           = ⟪ m ⟫ ,ᶜ d
  pairᶜ (c₁ ,ᶜ c₂)  d           = (c₁ ,ᶜ c₂) ,ᶜ d

  fstᶜ : SCot X (A × B) → SCot X A
  fstᶜ 𝟘          = 𝟘
  fstᶜ ⟪ m ⟫      = ⟪ π₁ ∘ m ⟫
  fstᶜ (c₁ ,ᶜ c₂) = c₁

  sndᶜ : SCot X (A × B) → SCot X B
  sndᶜ 𝟘          = 𝟘
  sndᶜ ⟪ m ⟫      = ⟪ π₂ ∘ m ⟫
  sndᶜ (c₁ ,ᶜ c₂) = c₂

  -- A term for a cotangent.
  mat : SCot X A → Maybe (X ⇒ A)
  mat {A} 𝟘     = 0̂ A
  mat ⟪ m ⟫     = just m
  mat (c ,ᶜ d)  = mat c >>= λ m → mat d >>= λ n → just ⟨ m , n ⟩

  -- Sums: 𝟘 is a unit; otherwise componentwise, plus at base types.
  addᶜ addˡ add⁺ : ∀ A → SCot X A → SCot X A → Maybe (SCot X A)
  addᶜ A 𝟘          d = just d
  addᶜ A ⟪ m ⟫      d = addˡ A ⟪ m ⟫ d
  addᶜ A (c₁ ,ᶜ c₂) d = addˡ A (c₁ ,ᶜ c₂) d

  addˡ A c 𝟘          = just c
  addˡ A c ⟪ n ⟫      = add⁺ A c ⟪ n ⟫
  addˡ A c (d₁ ,ᶜ d₂) = add⁺ A c (d₁ ,ᶜ d₂)

  add⁺ 𝟙       c d = just 𝟘
  add⁺ (‵ t)   c d = mat c >>= λ m → mat d >>= λ n → plusᵗ t >>= λ p →
                     just ⟪ p ∘ ⟨ m , n ⟩ ⟫
  add⁺ (A × B) c d = addᶜ A (fstᶜ c) (fstᶜ d) >>= λ e →
                     addᶜ B (sndᶜ c) (sndᶜ d) >>= λ e′ → just (pairᶜ e e′)

  -- A generator's rule at a nonzero cotangent.
  genᶜ : Bool → Σ A B → X ⇒ A → SCot X B → Maybe (SCot X A)
  genᶜ true  σ p c = just 𝟘
  genᶜ false σ p c = mat c >>= λ m → Rᴳ σ >>= λ r → just ⟪ r ∘ ⟨ p , m ⟩ ⟫

  -- R′ f p c: the cotangent of f's input at the point p, given the
  -- cotangent c of its output (R f ∘ ⟨ p , c ⟩, with zeros symbolic).
  R′ R⁺ : A ⇒ B → X ⇒ A → SCot X B → Maybe (SCot X A)
  R′ f p 𝟘          = just 𝟘
  R′ f p ⟪ m ⟫      = R⁺ f p ⟪ m ⟫
  R′ f p (c₁ ,ᶜ c₂) = R⁺ f p (c₁ ,ᶜ c₂)

  R⁺ id          p c = just c
  R⁺ (g ∘ f)     p c = R′ g (f ∘ p) c >>= λ c′ → R′ f p c′
  R⁺ (gen σ)     p c = genᶜ (Zᴳ σ) σ p c
  R⁺ !           p c = just 𝟘
  R⁺ π₁          p c = just (pairᶜ c 𝟘)
  R⁺ π₂          p c = just (pairᶜ 𝟘 c)
  R⁺ {C} ⟨ f , g ⟩ p c = R′ f p (fstᶜ c) >>= λ a → R′ g p (sndᶜ c) >>= λ b →
                       addᶜ C a b

-- The reverse derivative with symbolic zeros (same type as R).
Rᵒ : A ⇒ B → Maybe (A × B ⇒ A)
Rᵒ f = R′ f π₁ ⟪ π₂ ⟫ >>= mat

-- The gradient of a map: seed the output cotangent (1, for a scalar
-- or rank-0 loss).
grad : 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad one f = Rᵒ f >>= λ Rf → just (Rf ∘ ⟨ id , one ∘ ! ⟩)
