{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- End-to-end tests of tensor contractions (Signature.Linalg).
--
-- A fixed family of contractions (matmul, transposed matmul, outer
-- product, dot product, diagonal gather, batched matmul with permuted
-- output) at f32, f64, i32 and i64.  Each is emitted as a func; main
-- builds the inputs as dense constants, calls it, and prints every
-- output element in row-major order.  `expected` prints the oracle's
-- values for the same program (Semantics.Float.oracle).
--
-- Inputs are small integers, so float results are exact.
------------------------------------------------------------------------

module Testing.Linalg where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Float.Base as Float using ()
open import Data.List.Base as List using (List; []; _∷_; upTo; concatMap)
open import Data.Nat.ListAction using (product)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _%_; _<ᵇ_; _^_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_; intersperse; unlines)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)

open import Syntax.Ty
open import Linear.Index hiding (⟦_⟧)
open import Linear.Shape.Flat using (dims)
import Semantics.Tensor as Tensor
open import Signature.Linalg
open import Signature.Arith using (literal)
open import Syntax.Free Linalg using (_⇒_; gen)
open import Semantics.Float using (oracle)
open import Codegen.Emit using (showScalar; showTy; module Emit)

------------------------------------------------------------------------
-- Cases

record Case : Set where
  constructor mkCase
  field
    sc       : Scalar
    S₁ S₂ Tₒ : Prod
    prog     : Tsr S₁ sc × Tsr S₂ sc ⇒ Tsr Tₒ sc

mk : ∀ s {Z S₁ S₂ T} (f₁ : Z ⇒ⁱ S₁) (f₂ : Z ⇒ⁱ S₂) (g : Z ⇒ⁱ T) →
     .{_ : _} → Case
mk s {S₁ = S₁} {S₂} {T} f₁ f₂ g {v} = mkCase s S₁ S₂ T (gen (contract s f₁ f₂ g {v}))

-- Axes of a three-axis iteration shape a ⊗ b ⊗ c.
x0 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) a
x0 = left here
x1 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) b
x1 = right (left here)
x2 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) c
x2 = right (right here)

y0 : ∀ {a b} → Axis (ι a ⊗ ι b) a
y0 = left here
y1 : ∀ {a b} → Axis (ι a ⊗ ι b) b
y1 = right here

forScalar : Scalar → List Case
forScalar s =
  -- matmul  (2×3)(3×4)
    mk s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x0 , ax x1) (ax x1 , ax x2) (ax x0 , ax x2)
  -- transposed matmul: xᵀ y with x : 3×2
  ∷ mk s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x1 , ax x0) (ax x1 , ax x2) (ax x0 , ax x2)
  -- matmul with transposed output (4×2)
  ∷ mk s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x0 , ax x1) (ax x1 , ax x2) (ax x2 , ax x0)
  -- outer product  2 ⊗ 3
  ∷ mk s {ι 2 ⊗ ι 3} (ax y0) (ax y1) (ax y0 , ax y1)
  -- dot product  (rank-0 result)
  ∷ mk s {ι 5} (ax here) (ax here) unit
  -- diagonal gather: x_ii · y_i
  ∷ mk s {ι 3} (ax here , ax here) (ax here) (ax here)
  -- row sums of x weighted by y (matvec)
  ∷ mk s {ι 3 ⊗ ι 4} (ax y0 , ax y1) (ax y1) (ax y0)
  ∷ []

cases : List Case
cases = concatMap forScalar (f32 ∷ f64 ∷ i32 ∷ i64 ∷ [])

------------------------------------------------------------------------
-- Inputs: element k (row-major) of operand j is (k·(2j+3) + j) mod 11.

value : ℕ → ℕ → ℕ
value j k = (k * (2 * j + 3) + j) % 11

-- Row-major enumeration of positions, as lists of coordinates.
coords : List ℕ → List (List ℕ)
coords []       = [] ∷ []
coords (n ∷ ns) = concatMap (λ i → List.map (i ∷_) (coords ns)) (upTo n)

-- Nested dense literal for shape ns, elements f (base + offset).
dense : Scalar → (ℕ → ℕ) → List ℕ → ℕ → String
dense s f []       base = literal s (f base)
dense s f (n ∷ ns) base =
  "[" ++ intersperse ", " (List.map (λ i → dense s f ns (base + i * product ns)) (upTo n)) ++ "]"

------------------------------------------------------------------------
-- MLIR

private
  module E = Emit printLinalg

  name : ℕ → String
  name k = "c" ++ show k

  printer : Scalar → String → String → List String
  printer f32 r e = ("func.call @rt_print_f32(" ++ r ++ ") : (f32) -> ()") ∷ []
  printer f64 r e = ("func.call @rt_print_f64(" ++ r ++ ") : (f64) -> ()") ∷ []
  printer i64 r e = ("func.call @rt_print_i64(" ++ r ++ ") : (i64) -> ()") ∷ []
  printer s   r e = (e ++ " = arith.extsi " ++ r ++ " : " ++ showScalar s ++ " to i64")
                  ∷ ("func.call @rt_print_i64(" ++ e ++ ") : (i64) -> ()") ∷ []

  numbered : ∀ {A : Set} → ℕ → List A → List (ℕ ∧ A)
  numbered k []       = []
  numbered k (a ∷ as) = (k , a) ∷ numbered (suc k) as

  -- Extract and print one output element.
  element : Scalar → String → String → ℕ → List ℕ → List String
  element s r ty e cs =
    case r ++ "_" ++ show e of λ p →
    List.map (λ (d , c) → p ++ "_i" ++ show d ++ " = arith.constant " ++ show c ++ " : index")
             (numbered 0 cs)
    List.++
    (p ++ " = tensor.extract " ++ r ++ "[" ++ intersperse ", " (List.map (λ (d , _) → p ++ "_i" ++ show d) (numbered 0 cs))
       ++ "] : " ++ ty)
    ∷ printer s p (p ++ "_w")

  callCase : ℕ → Case → List String
  callCase k (mkCase s S₁ S₂ T _) =
    case showTy (TTy S₁ s) of λ t₁ →
    case showTy (TTy S₂ s) of λ t₂ →
    case showTy (TTy T s)  of λ tₒ →
    case "%x" ++ show k of λ x →
    case "%y" ++ show k of λ y →
    case "%r" ++ show k of λ r →
      (x ++ " = arith.constant dense<" ++ dense s (value 0) (dims ⌜ S₁ ⌝) 0 ++ "> : " ++ t₁)
    ∷ (y ++ " = arith.constant dense<" ++ dense s (value 1) (dims ⌜ S₂ ⌝) 0 ++ "> : " ++ t₂)
    ∷ (r ++ " = func.call @" ++ name k ++ "(" ++ x ++ ", " ++ y ++ ") : (" ++ t₁ ++ ", " ++ t₂ ++ ") -> " ++ tₒ)
    ∷ concatMap (λ (e , cs) → element s r tₒ e cs) (numbered 0 (coords (dims ⌜ T ⌝)))

  indent : String → String
  indent l = "  " ++ l

mlir : String
mlir =
  case numbered 0 cases of λ cs →
  E.render (List.map (λ (k , mkCase s S₁ S₂ T f) → E.func (name k) (Tsr S₁ s × Tsr S₂ s) (Tsr T s) f) cs
            List.++ E.rawTop (main cs) ∷ [])
  where
    main : List (ℕ ∧ Case) → String
    main cs = unlines
      ( "func.func private @rt_print_f32(f32)"
      ∷ "func.func private @rt_print_f64(f64)"
      ∷ "func.func private @rt_print_i64(i64)"
      ∷ "func.func @main() -> i32 {"
      ∷ List.map indent (concatMap (λ (k , c) → callCase k c) cs
                         List.++ "%c0 = arith.constant 0 : i32" ∷ "func.return %c0 : i32" ∷ [])
      List.++ "}" ∷ [])

------------------------------------------------------------------------
-- The oracle

open Reference oracle using (⟦_⟧)
open import Semantics.Reference oracle using (Car; fromℕ)

private
  lin : ∀ ns → Tensor.Pos ns → ℕ
  lin []       tt      = 0
  lin (n ∷ ns) (i , p) = toℕ i * product ns + lin ns p

  -- All positions in row-major order.
  positions : ∀ ns → List (Tensor.Pos ns)
  positions []       = tt ∷ []
  positions (n ∷ ns) = concatMap (λ i → List.map (i ,_) (positions ns)) (List.allFin n)

  input : ∀ s ns → ℕ → Tensor.Tensor ns (Car s)
  input s ns j p = fromℕ s (value j (lin ns p))

  signed : ℕ → ℕ → String
  signed b r = if r <ᵇ 2 ^ (b ∸ 1) then show r else "-" ++ show (2 ^ b ∸ r)
    where open import Data.Bool.Base using (if_then_else_)

  showCar : ∀ s → Car s → String
  showCar i1    true  = "1"
  showCar i1    false = "0"
  showCar i32   r     = signed 32 r
  showCar i64   r     = signed 64 r
  showCar index r     = signed 64 r
  showCar f32   x     = Float.show x
  showCar f64   x     = Float.show x

  outputs : Case → List String
  outputs (mkCase s S₁ S₂ T f) =
    case ⟦ f ⟧ (input s (dims ⌜ S₁ ⌝) 0 , input s (dims ⌜ S₂ ⌝) 1) of λ r →
    List.map (λ p → showCar s (r p)) (positions (dims ⌜ T ⌝))

expected : String
expected = unlines (concatMap outputs cases)
