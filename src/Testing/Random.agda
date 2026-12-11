{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Random well-typed programs, for the M2 exit tests.
--
-- A pure, seeded generator of programs  Args s n ⇒ S s  at every
-- scalar type, over Arith ⊕ Defined Arith: every constructor of the
-- free cartesian category, function calls (emitted as func.call, with
-- the bodies as func.func) and raw MLIR with specifications.  The
-- oracle evaluates the inlined program.  For each test we produce
--
--   * the MLIR (a function per program, and a main that calls each on
--     fixed inputs and prints the result), and
--   * the oracle's expected outputs (the reference semantics at
--     Semantics.Float.oracle), tagged with the scalar type.
--
-- test/random.sh compiles and runs the former and compares it with the
-- latter: integers exactly (the oracle computes in ℤ/2^b, as the
-- machine does), floats up to a relative tolerance ("up to rounding").
------------------------------------------------------------------------

module Testing.Random where

open import Linear.NatDiv using (_/′_; _%′_)

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Float.Base as Float using ()
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<ᵇ_; _^_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_; intersperse; unlines)
open import Function.Base using (case_of_)

open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (_⊕_)
open import Signature.Arith
open import Signature.Defined Arith using (Defined; call; raw; inline; printDefined; calls; dedup; module Def)
open import Syntax.Free (Arith ⊕ Defined)
open import Semantics.Float using (oracle)
open import Codegen.Emit using (showScalar; _⊕ᴱ_; module Emit)
import Syntax.Free Arith as A

------------------------------------------------------------------------
-- A linear congruential generator.

Seed : Set
Seed = ℕ

next : Seed → Seed
next x = (x * 1103515245 + 12345) %′ 2147483648

-- A number in [0, k).
roll : (k : ℕ) → Seed → ℕ ∧ Seed
roll zero    x = 0 , x
roll (suc k) x = case next x of λ x′ → (x′ /′ 65536) %′ suc k , x′

------------------------------------------------------------------------
-- Programs with n+1 scalar arguments.

Args : Scalar → ℕ → Obj
Args s zero    = S s
Args s (suc n) = S s × Args s n

arg : ∀ s n → ℕ → Args s n ⇒ S s
arg s zero    _       = id
arg s (suc n) zero    = π₁
arg s (suc n) (suc i) = arg s n i ∘ π₂

lit : ∀ {A} s → ℕ → A ⇒ S s
lit s k = gen (inj₁ (const s k)) ∘ !

ar : ∀ {A B} → Arith A B → A ⇒ B
ar s = gen (inj₁ s)

-- A raw MLIR template for a binary op, with the generator as its spec.
rawBin : String → (∀ s → Arith (S s × S s) (S s)) → ∀ s → (S s × S s) ⇒ S s
rawBin o g s = gen (inj₂ (raw ("{o0} = arith." ++ o ++ (if isFloat s then "f" else "i")
                              ++ " {i0}, {i1} : " ++ showScalar s)
                             (A.gen (g s))))

-- Literals: integer types also get large ones, so that multiplication
-- overflows and the wrap-around semantics is exercised.  Floats keep
-- small ones (the oracle computes in double, which would not overflow
-- where f32 does).
literals : Scalar → ℕ → ℕ
literals f32 k = k
literals f64 k = k
literals _   3 = 65537
literals _   4 = 2147483647
literals _   k = k

mutual
  term : ℕ → ∀ s n → Seed → (Args s n ⇒ S s) ∧ Seed
  term zero    s n x = leaf s n x
  term (suc d) s n x = case roll 9 x of λ (r , x′) → pick r d s n x′

  leaf : ∀ s n → Seed → (Args s n ⇒ S s) ∧ Seed
  leaf s n x =
    case roll 3 x        of λ (r , x₁) →
    case roll (suc n) x₁ of λ (i , x₂) →
    case roll 5 x₂       of λ (k , x₃) →
    leafOf r s n i k , x₃

  -- Two subterms.
  two : ℕ → ∀ s n → Seed → (Args s n ⇒ S s) ∧ (Args s n ⇒ S s) ∧ Seed
  two d s n x =
    case term d s n x  of λ (f , x₁) →
    case term d s n x₁ of λ (g , x₂) →
    f , g , x₂

  pick : ℕ → ℕ → ∀ s n → Seed → (Args s n ⇒ S s) ∧ Seed
  -- add / mul of two subterms
  pick 0 d s n x = case two d s n x of λ (f , g , x′) → ar (add s) ∘ ⟨ f , g ⟩ , x′
  pick 1 d s n x = case two d s n x of λ (f , g , x′) → ar (mul s) ∘ ⟨ f , g ⟩ , x′
  -- composition through an intermediate two-argument program
  pick 2 d s n x =
    case two d s n x  of λ (f , g , x₁) →
    case term d s 1 x₁ of λ (h , x₂) →
    h ∘ (⟨ f , g ⟩ ∘ id) , x₂
  -- the staged form  (mul ⁂ id) ∘ ⟨ Δ , ... ⟩ , as in Examples.Poly
  pick 3 d s n x =
    case two d s n x of λ (f , g , x′) →
    ar (add s) ∘ (ar (mul s) ⁂ id) ∘ ⟨ ⟨ f , f ⟩ , g ⟩ , x′
  -- adding a literal zero, through !
  pick 4 d s n x = case term d s n x of λ (f , x′) → ar (add s) ∘ ⟨ f , lit s 0 ⟩ , x′
  -- a call to a function whose body is a random program; the name is
  -- determined by (seed, depth, arity, type), hence so is the body
  pick 5 d s n x =
    case term d s n x of λ (b , x′) →
    gen (inj₂ (call ("c" ++ show x ++ "_" ++ show d ++ "_" ++ show n ++ "_" ++ showScalar s)
                    (inline b))) , x′
  -- raw MLIR with a specification
  pick 6 d s n x = case two d s n x of λ (f , g , x′) → rawBin "mul" mul s ∘ ⟨ f , g ⟩ , x′
  pick _ d s n x = leaf s n x

  leafOf : ℕ → ∀ s n → ℕ → ℕ → Args s n ⇒ S s
  leafOf 0 s n i k = lit s (literals s k)
  leafOf _ s n i k = arg s n i


------------------------------------------------------------------------
-- Test cases

record Case : Set where
  constructor mkCase
  field
    sc    : Scalar
    arity : ℕ               -- number of arguments minus one
    prog  : Args sc arity ⇒ S sc

scalars : ℕ → Scalar
scalars 0 = i1
scalars 1 = i32
scalars 2 = i64
scalars 3 = index
scalars 4 = f32
scalars _ = f64

cases : ℕ → Seed → List Case
cases zero    x = []
cases (suc k) x =
  case roll 6 x  of λ (r , x₁) →
  case roll 3 x₁ of λ (n , x₂) →
  case roll 5 x₂ of λ (d , x₃) →
  case term (suc d) (scalars r) n x₃ of λ (f , x₄) →
  mkCase (scalars r) n f ∷ cases k x₄

-- The i-th argument is the literal i+2.
input : ℕ → ℕ
input i = i + 2

------------------------------------------------------------------------
-- MLIR

private
  module E  = Emit (printArith ⊕ᴱ printDefined)
  module E₀ = Emit printArith

  name : ℕ → String
  name k = "t" ++ show k

  argNames : ℕ → ℕ → ℕ → List String
  argNames k i zero    = ("%a" ++ show k ++ "_" ++ show i) ∷ []
  argNames k i (suc n) = ("%a" ++ show k ++ "_" ++ show i) ∷ argNames k (suc i) n

  -- Print a result value as an i64 (or a float).
  printer : Scalar → String → String → List String
  printer f32   r e = ("func.call @rt_print_f32(" ++ r ++ ") : (f32) -> ()") ∷ []
  printer f64   r e = ("func.call @rt_print_f64(" ++ r ++ ") : (f64) -> ()") ∷ []
  printer i64   r e = ("func.call @rt_print_i64(" ++ r ++ ") : (i64) -> ()") ∷ []
  printer i32   r e = (e ++ " = arith.extsi " ++ r ++ " : i32 to i64")
                    ∷ ("func.call @rt_print_i64(" ++ e ++ ") : (i64) -> ()") ∷ []
  printer i1    r e = (e ++ " = arith.extui " ++ r ++ " : i1 to i64")
                    ∷ ("func.call @rt_print_i64(" ++ e ++ ") : (i64) -> ()") ∷ []
  printer index r e = (e ++ " = arith.index_cast " ++ r ++ " : index to i64")
                    ∷ ("func.call @rt_print_i64(" ++ e ++ ") : (i64) -> ()") ∷ []

  callCase : ℕ → Case → List String
  callCase k (mkCase s n _) =
    case argNames k 0 n of λ as →
    case showScalar s   of λ ty →
    case "%r" ++ show k of λ r →
    List.zipWith (λ a i → a ++ " = arith.constant " ++ literal s (input i) ++ " : " ++ ty)
                 as (List.upTo (suc n))
    List.++
    (r ++ " = func.call @" ++ name k ++ "(" ++ intersperse ", " as ++ ") : ("
         ++ intersperse ", " (List.map (λ _ → ty) as) ++ ") -> " ++ ty)
    ∷ printer s r ("%e" ++ show k)

  numbered : ∀ {A : Set} → ℕ → List A → List (ℕ ∧ A)
  numbered k []       = []
  numbered k (a ∷ as) = (k , a) ∷ numbered (suc k) as

  indent : String → String
  indent l = "  " ++ l

mlir : ℕ → Seed → String
mlir count seed =
  case numbered 0 (cases count seed) of λ cs →
  E₀.render (List.map (λ d → E₀.func (Def.name d) (Def.dom d) (Def.cod d) (Def.prog d))
                      (dedup (List.concatMap (λ { (_ , mkCase _ _ f) → calls f }) cs)))
  ++ E.render (List.map (λ { (k , mkCase s n f) → E.func (name k) (Args s n) (S s) f }) cs
               List.++ E.rawTop (main cs) ∷ [])
  where
    main : List (ℕ ∧ Case) → String
    main cs = unlines
      ( "func.func private @rt_print_f32(f32)"
      ∷ "func.func private @rt_print_f64(f64)"
      ∷ "func.func private @rt_print_i64(i64)"
      ∷ "func.func @main() -> i32 {"
      ∷ List.map indent (List.concatMap (λ { (k , c) → callCase k c }) cs
                         List.++ "%c0 = arith.constant 0 : i32" ∷ "func.return %c0 : i32" ∷ [])
      List.++ "}" ∷ [])

------------------------------------------------------------------------
-- The oracle's expected outputs

open Reference oracle using (⟦_⟧; ⟦_⟧ₒ)
open import Semantics.Reference oracle using (Car; fromℕ)

private
  inputs : ∀ s n → ℕ → ⟦ Args s n ⟧ₒ
  inputs s zero    i = fromℕ s (input i)
  inputs s (suc n) i = fromℕ s (input i) , inputs s n (suc i)

  -- A residue in [0, 2^b), shown as a two's-complement signed integer.
  signed : ℕ → ℕ → String
  signed b r = if r <ᵇ 2 ^ (b ∸ 1) then show r else "-" ++ show (2 ^ b ∸ r)

  showCar : ∀ s → Car s → String
  showCar i1    true  = "1"
  showCar i1    false = "0"
  showCar i32   r     = signed 32 r
  showCar i64   r     = signed 64 r
  showCar index r     = signed 64 r
  showCar f32   x     = Float.show x
  showCar f64   x     = Float.show x

expected : ℕ → Seed → String
expected count seed =
  unlines (List.map (λ { (mkCase s n f) → showScalar s ++ " " ++ showCar s (⟦ inline f ⟧ (inputs s n 0)) })
                    (cases count seed))
