{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The named-variable front end.
--
-- Programs are written with Agda's own λ for variables and `let′` for
-- sharing:
--
--   fun₁ λ x →
--   let′ m ≔ op max x ⨾
--   …
--
-- Underneath, a term is intrinsically typed de Bruijn syntax (Tm Γ A),
-- and `compile` sends it to the free cartesian category:
--
--   compile : Tm Γ A → ⟪ Γ ⟫ ⇒ A      (⟪ ε ▸ A ▸ B ⟫ = 𝟙 × A × B)
--
-- with  let′ x ≔ e ⨾ b  ↦  b ∘ ⟨ id , e ⟩,  so e is computed once and
-- shared by every use of x (the emitted code has one copy of e).
-- compile is total and correct (Syntax.Term.Sound).
--
-- Variables.  The binder gives its body a variable usable in every
-- extension of its context: Var Γ A = ∀ {Δ} ⦃ Γ ⊆[ n ] Δ ⦄ → Tm Δ A.
-- The weakening is found by instance search, made deterministic by
-- indexing with n = len Δ - len Γ (which computes, since programs are
-- built from the empty context by fun₁, fun₂, …).  Reusable pieces are
-- closed programs (morphisms) and are applied with `call`.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Term (Σ : Sig) where

open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)

open import Syntax.Ty using (Obj; 𝟙; _×_)
open import Syntax.Free Σ as F using (_⇒_)

infixl 5 _▸_
infix  4 _∋_ _⊆[_]_

------------------------------------------------------------------------
-- Contexts and variables

data Cx : Set where
  ε   : Cx
  _▸_ : Cx → Obj → Cx

⟪_⟫ : Cx → Obj
⟪ ε ⟫     = 𝟙
⟪ Γ ▸ A ⟫ = ⟪ Γ ⟫ × A

len : Cx → Nat
len ε       = zero
len (Γ ▸ _) = suc (len Γ)

private
  variable
    Γ Δ : Cx
    A B C D : Obj
    n : Nat

data _∋_ : Cx → Obj → Set where
  here  : Γ ▸ A ∋ A
  there : Γ ∋ A → Γ ▸ B ∋ A

-- Γ ⊆[ n ] Δ : Δ is Γ extended by n more entries.
data _⊆[_]_ : Cx → Nat → Cx → Set where
  done : Γ ⊆[ zero ] Γ
  skip : Γ ⊆[ n ] Δ → Γ ⊆[ suc n ] Δ ▸ A

instance
  ⊆-done : Γ ⊆[ zero ] Γ
  ⊆-done = done

  ⊆-skip : ⦃ Γ ⊆[ n ] Δ ⦄ → Γ ⊆[ suc n ] Δ ▸ A
  ⊆-skip ⦃ w ⦄ = skip w

wk : Γ ⊆[ n ] Δ → Γ ∋ A → Δ ∋ A
wk done     v = v
wk (skip w) v = there (wk w v)

------------------------------------------------------------------------
-- Terms

infixr 4 _,_

data Tm (Γ : Cx) : Obj → Set where
  var  : Γ ∋ A → Tm Γ A
  ⟨⟩   : Tm Γ 𝟙
  _,_  : Tm Γ A → Tm Γ B → Tm Γ (A × B)
  fst  : Tm Γ (A × B) → Tm Γ A
  snd  : Tm Γ (A × B) → Tm Γ B
  op   : Σ A B → Tm Γ A → Tm Γ B           -- a generator
  call : A ⇒ B → Tm Γ A → Tm Γ B           -- a closed program
  bind : Tm Γ A → Tm (Γ ▸ A) B → Tm Γ B    -- shared definition

-- A variable bound at Γ, usable in every extension of Γ.
Var : Cx → Obj → Set
Var Γ A = ∀ {Δ} ⦃ w : Γ ⊆[ len Δ - len Γ ] Δ ⦄ → Tm Δ A

private
  bound : Var (Γ ▸ A) A
  bound ⦃ w ⦄ = var (wk w here)

  bound₂ : Var (Γ ▸ A ▸ B) A
  bound₂ ⦃ w ⦄ = var (wk w (there here))

  bound₃ : Var (Γ ▸ A ▸ B ▸ C) A
  bound₃ ⦃ w ⦄ = var (wk w (there (there here)))

let′ : Tm Γ A → (Var (Γ ▸ A) A → Tm (Γ ▸ A) B) → Tm Γ B
let′ e k = bind e (k bound)

syntax let′ e (λ x → b) = let′ x ≔ e ⨾ b
infixr 0 let′

------------------------------------------------------------------------
-- Compilation to the free cartesian category

lookup : Γ ∋ A → ⟪ Γ ⟫ ⇒ A
lookup here      = F.π₂
lookup (there v) = lookup v F.∘ F.π₁

compile : Tm Γ A → ⟪ Γ ⟫ ⇒ A
compile (var v)    = lookup v
compile ⟨⟩         = F.!
compile (a , b)    = F.⟨ compile a , compile b ⟩
compile (fst t)    = F.π₁ F.∘ compile t
compile (snd t)    = F.π₂ F.∘ compile t
compile (op g t)   = F.gen g F.∘ compile t
compile (call f t) = f F.∘ compile t
compile (bind e b) = compile b F.∘ F.⟨ F.id , compile e ⟩

------------------------------------------------------------------------
-- Closed programs of one, two and three arguments

fun₁ : (Var (ε ▸ A) A → Tm (ε ▸ A) B) → A ⇒ B
fun₁ k = compile (k bound) F.∘ F.⟨ F.! , F.id ⟩

fun₂ : (Var (ε ▸ A ▸ B) A → Var (ε ▸ A ▸ B) B → Tm (ε ▸ A ▸ B) C) → A × B ⇒ C
fun₂ k = compile (k bound₂ bound) F.∘ F.⟨ F.⟨ F.! , F.π₁ ⟩ , F.π₂ ⟩

fun₃ : (Var (ε ▸ A ▸ B ▸ C) A → Var (ε ▸ A ▸ B ▸ C) B → Var (ε ▸ A ▸ B ▸ C) C →
        Tm (ε ▸ A ▸ B ▸ C) D) → A × B × C ⇒ D
fun₃ k = compile (k bound₃ bound₂ bound)
         F.∘ F.⟨ F.⟨ F.⟨ F.! , F.π₁ ⟩ , F.π₁ F.∘ F.π₂ ⟩ , F.π₂ F.∘ F.π₂ ⟩
