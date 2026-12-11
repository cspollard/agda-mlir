{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Object-language types, and the objects of the free cartesian
-- category built over them.
------------------------------------------------------------------------

module Syntax.Ty where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ)
open import Linear.Prod using (Prod)

-- MLIR scalar (builtin) types we support.
data Scalar : Set where
  i1 i32 i64 index f32 f64 : Scalar

-- Object-language value types.  Tensors have static product shapes
-- (MLIR sees their dimensions, Linear.Prod.dimsᴾ).
data Ty : Set where
  scalar : Scalar → Ty
  tensor : Prod → Scalar → Ty

-- Objects of the free cartesian category: finite products of Ty.
-- 𝟙 is the terminal object, _×_ the (cartesian) product.
infixr 7 _×_
data Obj : Set where
  𝟙   : Obj
  ‵_  : Ty → Obj
  _×_ : Obj → Obj → Obj

-- The list of base types an object flattens to (its SSA values).
leaves : Obj → List Ty
leaves 𝟙       = []
leaves (‵ t)   = t ∷ []
leaves (A × B) = leaves A ++ leaves B

------------------------------------------------------------------------
-- Families over the leaves of an object.

-- All P A: one P-value per leaf of A, structured like A.
-- (An inductive family, so that P and A can be inferred from it.)
infixr 4 _,_
data All {p} (P : Ty → Set p) : Obj → Set p where
  ⟨⟩  : All P 𝟙
  ‵_  : ∀ {t} → P t → All P (‵ t)
  _,_ : ∀ {A B} → All P A → All P B → All P (A × B)

mapAll : ∀ {p q} {P : Ty → Set p} {Q : Ty → Set q} →
         (∀ {t} → P t → Q t) → ∀ {A} → All P A → All Q A
mapAll f ⟨⟩      = ⟨⟩
mapAll f (‵ x)   = ‵ f x
mapAll f (a , b) = mapAll f a , mapAll f b

-- Positions of the leaves of an object.
data Leaf : Obj → Ty → Set where
  here  : ∀ {t}     → Leaf (‵ t) t
  left  : ∀ {A B t} → Leaf A t → Leaf (A × B) t
  right : ∀ {A B t} → Leaf B t → Leaf (A × B) t

tabulate : ∀ {p} {P : Ty → Set p} {A} → (∀ {t} → Leaf A t → P t) → All P A
tabulate {A = 𝟙}     f = ⟨⟩
tabulate {A = ‵ t}   f = ‵ f here
tabulate {A = A × B} f = tabulate (λ l → f (left l)) , tabulate (λ l → f (right l))

lookup : ∀ {p} {P : Ty → Set p} {A t} → All P A → Leaf A t → P t
lookup (‵ x)   here      = x
lookup (a , b) (left l)  = lookup a l
lookup (a , b) (right l) = lookup b l

fst : ∀ {p} {P : Ty → Set p} {A B} → All P (A × B) → All P A
fst (a , _) = a

snd : ∀ {p} {P : Ty → Set p} {A B} → All P (A × B) → All P B
snd (_ , b) = b
