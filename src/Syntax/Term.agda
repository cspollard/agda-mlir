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
-- extension Δ of its context Γ: the entry at position len Δ ∸ len Γ
-- from the end of Δ, at the type found there (`typeAt`).  These
-- compute, since programs are built from the empty context by fun₁,
-- fun₂, … (the entries may be open types; only the spine is closed).
-- A use site checks the decidable side condition len Γ ≤ len Δ, as an
-- irrelevant implicit solved by computation.  Reusable pieces are
-- closed programs (morphisms), applied with `call`; a variable must
-- not be used inside a nested fun (bind it with let′ instead).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Term (Σ : Sig) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _≤ᵇ_)

open import Syntax.Ty using (Obj; 𝟙; _×_)
open import Syntax.Free Σ as F using (_⇒_)

infixl 5 _▸_
infix  4 _∋_

------------------------------------------------------------------------
-- Contexts and variables

data Cx : Set where
  ε   : Cx
  _▸_ : Cx → Obj → Cx

⟪_⟫ : Cx → Obj
⟪ ε ⟫     = 𝟙
⟪ Γ ▸ A ⟫ = ⟪ Γ ⟫ × A

len : Cx → ℕ
len ε       = zero
len (Γ ▸ _) = suc (len Γ)

private
  variable
    Γ Δ : Cx
    A B C D : Obj

data _∋_ : Cx → Obj → Set where
  here  : Γ ▸ A ∋ A
  there : Γ ∋ A → Γ ▸ B ∋ A

-- The type of the entry k places from the end (𝟙 past the start).
typeAt : ℕ → Cx → Obj
typeAt _       ε       = 𝟙
typeAt zero    (Δ ▸ A) = A
typeAt (suc k) (Δ ▸ _) = typeAt k Δ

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

-- Renaming.
Ren : Cx → Cx → Set
Ren Γ Δ = ∀ {A} → Γ ∋ A → Δ ∋ A

ext : Ren Γ Δ → Ren (Γ ▸ A) (Δ ▸ A)
ext ρ here      = here
ext ρ (there v) = there (ρ v)

rename : Ren Γ Δ → Tm Γ A → Tm Δ A
rename ρ (var v)    = var (ρ v)
rename ρ ⟨⟩         = ⟨⟩
rename ρ (a , b)    = rename ρ a , rename ρ b
rename ρ (fst t)    = fst (rename ρ t)
rename ρ (snd t)    = snd (rename ρ t)
rename ρ (op g t)   = op g (rename ρ t)
rename ρ (call f t) = call f (rename ρ t)
rename ρ (bind e b) = bind (rename ρ e) (rename (ext ρ) b)

-- The entry k from the end, as a term (⟨⟩ past the start, which a
-- checked use never reaches).  On entries it is always a var.
at : ∀ k Δ → Tm Δ (typeAt k Δ)
at _       ε       = ⟨⟩
at zero    (Δ ▸ A) = var here
at (suc k) (Δ ▸ _) = rename there (at k Δ)

-- A variable bound as the last entry of Γ, usable in every extension.
Var : Cx → Obj → Set
Var Γ _ = ∀ {Δ} .{ok : True (len Γ ≤ᵇ len Δ)} → Tm Δ (typeAt (len Δ ∸ len Γ) Δ)

-- Where a Var is expected, Agda eta-expands the argument and inserts
-- fresh metas for Δ and ok; the irrelevant ok cannot then be solved
-- for an abstract Δ.  So the binders below pass Δ and ok on
-- explicitly: λ {Δ} {ok} → bound {Γ} {A} {Δ} {ok}.  (Public, for
-- other binders: Syntax.Prog.Term.)
bound : ∀ {Γ A} → Var (Γ ▸ A) A
bound {Γ} {A} {Δ} = at (len Δ ∸ len (Γ ▸ A)) Δ

let′ : Tm Γ A → (Var (Γ ▸ A) A → Tm (Γ ▸ A) B) → Tm Γ B
let′ {Γ} {A} e k = bind e (k (λ {Δ} {ok} → bound {Γ} {A} {Δ} {ok}))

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
fun₁ {A} k = compile (k (λ {Δ} {ok} → bound {ε} {A} {Δ} {ok})) F.∘ F.⟨ F.! , F.id ⟩

fun₂ : (Var (ε ▸ A) A → Var (ε ▸ A ▸ B) B → Tm (ε ▸ A ▸ B) C) → A × B ⇒ C
fun₂ {A} {B} k =
  compile (k (λ {Δ} {ok} → bound {ε} {A} {Δ} {ok}) (λ {Δ} {ok} → bound {ε ▸ A} {B} {Δ} {ok}))
  F.∘ F.⟨ F.⟨ F.! , F.π₁ ⟩ , F.π₂ ⟩

fun₃ : (Var (ε ▸ A) A → Var (ε ▸ A ▸ B) B → Var (ε ▸ A ▸ B ▸ C) C →
        Tm (ε ▸ A ▸ B ▸ C) D) → A × B × C ⇒ D
fun₃ {A} {B} {C} k =
  compile (k (λ {Δ} {ok} → bound {ε} {A} {Δ} {ok})
             (λ {Δ} {ok} → bound {ε ▸ A} {B} {Δ} {ok})
             (λ {Δ} {ok} → bound {ε ▸ A ▸ B} {C} {Δ} {ok}))
         F.∘ F.⟨ F.⟨ F.⟨ F.! , F.π₁ ⟩ , F.π₁ F.∘ F.π₂ ⟩ , F.π₂ F.∘ F.π₂ ⟩
