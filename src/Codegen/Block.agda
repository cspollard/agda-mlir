{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- SSA blocks: the morphisms of the code-generation category.
--
-- A block in context Γ is a sequence of generator applications, each
-- binding its results (one variable per leaf of its codomain), ending
-- in a return.  Variables are de Bruijn indices, so α-equivalent
-- blocks are equal.  This is what gets printed as MLIR.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Codegen.Block (Σ : Sig) where


open import Syntax.Ty

------------------------------------------------------------------------
-- Contexts and variables
--
-- A context is a snoc-list of objects (one per binding: the inputs,
-- then each op's results).  A variable picks a binding and a leaf of it.

infixl 5 _▷_

data Ctx : Set where
  ∙   : Ctx
  _▷_ : Ctx → Obj → Ctx

data Var : Ctx → Ty → Set where
  here  : ∀ {Γ A t} → Leaf A t → Var (Γ ▷ A) t
  there : ∀ {Γ A t} → Var Γ t → Var (Γ ▷ A) t

private
  variable
    Γ Δ : Ctx
    A B C : Obj

-- Values of type A in Γ: one variable per leaf.
Vals : Ctx → Obj → Set
Vals Γ = All (Var Γ)

-- Maps out of the variables of a context, into any family.
_⇛_ : ∀ {p} → Ctx → (Ty → Set p) → Set p
Γ ⇛ P = ∀ {t} → Var Γ t → P t

Ren : Ctx → Ctx → Set
Ren Γ Δ = Γ ⇛ Var Δ

-- The empty context has no variables.
ε : ∀ {p} {P : Ty → Set p} → ∙ ⇛ P
ε ()

-- The variables bound by the last binding.
top : ∀ A → Vals (Γ ▷ A) A
top A = tabulate {A = A} here

-- Extend a map out of Γ by values for a binding of B.
ext : ∀ {p} {P : Ty → Set p} → Γ ⇛ P → All P B → (Γ ▷ B) ⇛ P
ext ρ v (here l)  = lookup v l
ext ρ v (there x) = ρ x

-- Lift a renaming under a binding.
lift : Ren Γ Δ → Ren (Γ ▷ B) (Δ ▷ B)
lift r (here l)  = here l
lift r (there x) = there (r x)

------------------------------------------------------------------------
-- Blocks

data Block (Γ : Ctx) (C : Obj) : Set where
  ret : Vals Γ C → Block Γ C
  op  : ∀ {A B} → Σ A B → Vals Γ A → Block (Γ ▷ B) C → Block Γ C

ren : Ren Γ Δ → Block Γ C → Block Δ C
ren {C = C} r (ret v)    = ret (mapAll r {C} v)
ren r (op {A} s x k)     = op s (mapAll r {A} x) (ren (lift r) k)

-- Morphisms of the code category: blocks over the inputs.
Code : Obj → Obj → Set
Code A B = Block (∙ ▷ A) B

------------------------------------------------------------------------
-- Structure

idC : Code A A
idC {A} = ret (top A)

-- Sequential composition: run f, then g on f's results.
seq : Block Γ B → Code B C → Block Γ C
seq {Γ = Γ} (ret v) g = ren (ext (ε {P = Var Γ}) v) g
seq (op s x k)               g = op s x (seq k g)

-- Append a return of a (weakened through g's bindings) to g.
after : Vals Γ A → Block Γ B → Block Γ (A × B)
after a (ret b)            = ret (a , b)
after {A = A} a (op s x k) = op s x (after (mapAll there {A} a) k)

-- Run f then g (independently), return both.
pair : Block Γ A → Block Γ B → Block Γ (A × B)
pair (ret a)            g = after a g
pair (op s x f) g = op s x (pair f (ren there g))

π₁C : Code (A × B) A
π₁C {A} {B} = ret (fst (top (A × B)))

π₂C : Code (A × B) B
π₂C {A} {B} = ret (snd (top (A × B)))

!C : Code A 𝟙
!C = ret ⟨⟩

-- A single generator application.
genC : Σ A B → Code A B
genC {A} {B} s = op s (top A) (ret (top B))
