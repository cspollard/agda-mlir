{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Run time of forward-mode AD (AD.Forward.Linalg) on tensor programs of
-- realistic size, against the primal program, for three ways of
-- compiling the derivative of a map or a mapReduce:
--
--   A  separate primal and tangent maps; a mapReduce's tangent is the
--      fused primal mapReduce plus an unfused reduce after a tangent map
--      (the first version of AD.Forward.Linalg: the primal body is
--      recomputed in the tangent map)
--   B  one two-result map, then the reductions (an intermediate tensor
--      of the iteration space)
--   C  the shipped rules: B, with a mapReduce sum as one two-accumulator
--      pass (mapReducePair) and a mapReduce max as a fused max pass and
--      a fused masked-sum pass
--
-- A and B are the earlier rules of AD.Forward.Linalg.Syntax, kept here
-- only as emitted code to time (their correctness proofs were those
-- of the earlier commits; the values printed by each variant are
-- compared by test/forward-bench.sh).  Each program is emitted with a
-- harness that fills the inputs with a deterministic pattern, calls the
-- program `reps` times, and prints seconds per call and the first entry
-- of every result.
------------------------------------------------------------------------

module Testing.ForwardBench where

open import Data.Bool.Base using (Bool; true; false; if_then_else_) renaming (T to True)
open import Data.List.Base as List using (List; []; _∷_; length; upTo; zip; concatMap)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product.Base using (_,_; Σ-syntax) renaming (_×_ to _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String; unlines; intersperse) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Linear.Index using (𝟏; ι; _⊗_; π₁ⁱ; idⁱ; unit; results; Prod)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; mul; isFloat)
open import Signature.Real using (Body; ge)
open import Signature.Linalg.MapFuse.Base using (L; R; _++ᵐ_)
open import Signature.Linalg
  using (Linalg; MapPair; distinct; map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ; []; _∷_; Tsr; Ins; Args; mulBody)
import Signature.Linalg.Named as N
open import NN.MLP using (mlp₂)
open import NN.Softmax using (softmax)
open import Testing.Grad using (mixB; trigB; dimsᵗ)
open import AD.Forward.Linalg.Syntax hiding (Dᴳ)
import AD.Forward.Linalg.Syntax as Ship
import AD.Forward Linalg Σ′ as Fwd
import Syntax.Free Body as B
import Syntax.Free Linalg as FL
open import Syntax.Free Σ′ using (gen; ⟨_,_⟩; _∘_; π₁; π₂; !) renaming (_⇒_ to _⇒ˢ_)
open import Signature.Linalg using (printLinalg; printMapPair)
open import Signature.Linalg.DecEq using (eqLinalg; eqMapPair)
open import Signature.DecEq using (eq⊕)
import Codegen.Functor Linalg as EmitL
import Codegen.Functor Σ′ as EmitS
import Codegen.CSE Linalg eqLinalg as CseL
import Codegen.CSE Σ′ (eq⊕ eqLinalg eqMapPair) as CseS
open import Codegen.Emit using (module Emit; _⊕ᴱ_; showTy)

module EL = Emit printLinalg
module ES = Emit (printLinalg ⊕ᴱ printMapPair)

------------------------------------------------------------------------
-- The earlier rules

module VariantA where
  bodyT : ∀ s Ss → Args Ss s B.⇒ S s → Args (Ss List.++ Ss) s B.⇒ S s
  bodyT s Ss b = B.π₂ B.∘ bodyDD s Ss b

  -- The mask of a mapReduce max over the doubled arguments and y.
  maskᴮ′ : ∀ s Ss T → .{fl : True (isFloat s)} → Args Ss s B.⇒ S s → Args ((Ss List.++ Ss) List.++ T ∷ []) s B.⇒ S s
  maskᴮ′ s Ss T {fl = fl} b =
    B.gen (inj₁ (mul s))
    B.∘ B.⟨ B.gen (inj₂ (ge s {fl})) B.∘ B.⟨ b B.∘ (L s Ss Ss B.∘ L s (Ss List.++ Ss) (T ∷ []))
                                           , B.π₁ B.∘ R s (Ss List.++ Ss) (T ∷ []) ⟩
          , bodyT s Ss b B.∘ L s (Ss List.++ Ss) (T ∷ []) ⟩

  Dᴳ : Fwd.Gens
  Dᴳ (map s {Ss = Ss} fs b) =
    ⟨ ι₁ (map s fs b) ∘ (π₁ ∘ unzipIns s Ss)
    , ι₁ (map s (fs ++ᵐ fs) (bodyT s Ss b)) ∘ (appendΣ s Ss Ss ∘ unzipIns s Ss) ⟩
  Dᴳ (reduce s sumᶜ g {w}) = sumTangent s g {w}
  Dᴳ (reduce s maxᶜ g {w}) = maxTangent s g {w}
  Dᴳ (mapReduce s sumᶜ {Ss = Ss} fs g b {w}) =
    ⟨ ι₁ (mapReduce s sumᶜ fs g b {w}) ∘ (π₁ ∘ unzipIns s Ss)
    , ι₁ (reduce s sumᶜ g {mrSum s fs g w})
      ∘ (ι₁ (map s (fs ++ᵐ fs) (bodyT s Ss b)) ∘ (appendΣ s Ss Ss ∘ unzipIns s Ss)) ⟩
  Dᴳ (mapReduce s maxᶜ {Z} {Ss} {T} fs g b {w}) =
    ⟨ Y ∘ (π₁ ∘ unzipIns s Ss)
    , ι₁ (reduce s sumᶜ g {∧-snd (isFloat s) (distinct (results g)) (mrMax s fs g w)})
      ∘ (ι₁ (map s ((fs ++ᵐ fs) ++ᵐ (fromⁱ g ∷ [])) (maskᴮ′ s Ss T {fl = mrFloat s fs g w} b))
         ∘ (appendΣ s (Ss List.++ Ss) (T ∷ []) ∘ ⟨ appendΣ s Ss Ss ∘ unzipIns s Ss , ⟨ Y ∘ (π₁ ∘ unzipIns s Ss) , ! ⟩ ⟩)) ⟩
    where Y = ι₁ (mapReduce s maxᶜ fs g b {w})
  Dᴳ (scatterᵃ s g) = ⟨ ι₁ (scatterᵃ s g) ∘ π₁ , ι₁ (scatterᵃ s g) ∘ π₂ ⟩

module VariantB where
  Dᴳ : Fwd.Gens
  Dᴳ (map s fs b) = pairD s fs b
  Dᴳ (reduce s sumᶜ g {w}) = sumTangent s g {w}
  Dᴳ (reduce s maxᶜ g {w}) = maxTangent s g {w}
  Dᴳ (mapReduce s sumᶜ fs g b {w}) = sumTangent s g {mrSum s fs g w} ∘ pairD s fs b
  Dᴳ (mapReduce s maxᶜ fs g b {w}) = maxTangent s g {mrMax s fs g w} ∘ pairD s fs b
  Dᴳ (scatterᵃ s g) = ⟨ ι₁ (scatterᵃ s g) ∘ π₁ , ι₁ (scatterᵃ s g) ∘ π₂ ⟩

derivA derivB derivC : ∀ {A B} → A FL.⇒ B → Fwd.Bun A ⇒ˢ Fwd.Bun B
derivA = Fwd.Derivative.D VariantA.Dᴳ
derivB = Fwd.Derivative.D VariantB.Dᴳ
derivC = Ship.D

------------------------------------------------------------------------
-- The workloads

private
  M : ℕ → Prod
  M n = ι n ⊗ ι n

record Work : Set where
  constructor work
  field
    name : String
    In   : Obj
    Out  : Obj
    prog : In FL.⇒ Out
    reps : ℕ

Lg : ∀ {X Y} → Linalg X Y → X FL.⇒ Y
Lg g = FL.gen g

elementwise : ℕ → Work
elementwise n = work "sum of sqrt(x²+1)·sin y + cos(xy), two n×n inputs" (Tsr (M n) f64 × Tsr (M n) f64) (Tsr 𝟏 f64)
  (Lg (reduce f64 sumᶜ unit) FL.∘ Lg (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) trigB) FL.∘ FL.⟨ FL.π₁ , FL.⟨ FL.π₂ , FL.! ⟩ ⟩) 20

matmul : ℕ → Work
matmul n = work "matmul, n×n" (Tsr (M n) f64 × Tsr (M n) f64) (Tsr (M n) f64)
  (Lg (N.matmul f64 n n n) FL.∘ FL.⟨ FL.π₁ , FL.⟨ FL.π₂ , FL.! ⟩ ⟩) 5

rowMaxProd : ℕ → Work
rowMaxProd n = work "row max of x⊙y (mapReduce max), n×n" (Tsr (M n) f64 × Tsr (M n) f64) (Tsr (ι n) f64)
  (Lg (mapReduce f64 maxᶜ (idᵃ _ ∷ idᵃ _ ∷ []) π₁ⁱ (mulBody f64)) FL.∘ FL.⟨ FL.π₁ , FL.⟨ FL.π₂ , FL.! ⟩ ⟩) 20

softmaxW : ℕ → Work
softmaxW n = work "softmax along rows, n×n" (Tsr (M n) f64) (Tsr (M n) f64)
  (softmax f64 tt (π₁ⁱ {ι n} {ι n}) tt) 20

mlpW : ℕ → ℕ → ℕ → ℕ → Work
mlpW b n h m = work "two-layer MLP logits (batch × in → hidden → out)"
  _ (Tsr (ι b ⊗ ι m) f64) (mlp₂ f64 tt b n h m) 5

works : List Work
works = elementwise 512 ∷ matmul 256 ∷ rowMaxProd 512 ∷ softmaxW 512 ∷ mlpW 128 784 256 10 ∷ []

------------------------------------------------------------------------
-- The harness

private
  rank : Ty → ℕ
  rank t = length (dimsᵗ t)

  numbered : ∀ {X : Set} → List X → List (ℕ ∧ X)
  numbered xs = zip (upTo (length xs)) xs

  commas : List String → String
  commas = intersperse ", "

  dimsList : ℕ → String
  dimsList r = commas (List.map (λ d → "d" <> showℕ d) (upTo r))

  amap : ℕ → String
  amap r = "affine_map<(" <> dimsList r <> ") -> (" <> dimsList r <> ")>"

  -- Fill a tensor with a deterministic pattern of values in (-1, 1).
  fill : String → Ty → ℕ → List String
  fill n t salt =
    ( (n <> "_e = tensor.empty() : " <> showTy t)
    ∷ (n <> " = linalg.generic {indexing_maps = [" <> amap r <> "], iterator_types = ["
         <> commas (List.map (λ _ → "\"parallel\"") (upTo r)) <> "]} outs(" <> n <> "_e : " <> showTy t <> ") {")
    ∷ ("^bb0(" <> n <> "_o: f64):")
    ∷ (n <> "_s0 = arith.constant " <> showℕ salt <> " : index")
    ∷ (n <> "_k = arith.constant 97 : index")
    ∷ [] )
    List.++ concatMap idx (upTo r)
    List.++
    ( (n <> "_v = arith.remui " <> n <> "_s" <> showℕ r <> ", " <> n <> "_k : index")
    ∷ (n <> "_w = arith.index_cast " <> n <> "_v : index to i64")
    ∷ (n <> "_f = arith.uitofp " <> n <> "_w : i64 to f64")
    ∷ (n <> "_c = arith.constant 48.0 : f64")
    ∷ (n <> "_d = arith.constant 50.0 : f64")
    ∷ (n <> "_g = arith.subf " <> n <> "_f, " <> n <> "_c : f64")
    ∷ (n <> "_h = arith.divf " <> n <> "_g, " <> n <> "_d : f64")
    ∷ ("linalg.yield " <> n <> "_h : f64")
    ∷ ("} -> " <> showTy t)
    ∷ [] )
    where
    r = rank t
    idx : ℕ → List String
    idx d =
      (n <> "_i" <> showℕ d <> " = linalg.index " <> showℕ d <> " : index")
      ∷ (n <> "_m" <> showℕ d <> " = arith.constant " <> showℕ (2 * d + 3) <> " : index")
      ∷ (n <> "_p" <> showℕ d <> " = arith.muli " <> n <> "_i" <> showℕ d <> ", " <> n <> "_m" <> showℕ d <> " : index")
      ∷ (n <> "_s" <> showℕ (d + 1) <> " = arith.addi " <> n <> "_s" <> showℕ d <> ", " <> n <> "_p" <> showℕ d <> " : index")
      ∷ []

  -- The first entry of a result.
  first : String → Ty → String → List String
  first r t out =
    (out <> "_ix = arith.constant 0 : index")
    ∷ (out <> " = tensor.extract " <> r <> "[" <> commas (List.map (λ _ → out <> "_ix") (upTo (rank t))) <> "] : " <> showTy t)
    ∷ []

  harness : (name : String) → List Ty → List Ty → ℕ → String
  harness name ins outs reps = unlines
    ( "func.func private @rt_print_f64(f64)"
    ∷ "func.func private @rt_clock() -> f64"
    ∷ "func.func @main() -> i32 {"
    ∷ List.map ("  " <>_)
        ( concatMap (λ (j , t) → fill ("%in" <> showℕ j) t (7 * j + 1)) (numbered ins)
        List.++ ( ("%c0 = arith.constant 0 : index")
                ∷ ("%c1 = arith.constant 1 : index")
                ∷ ("%cr = arith.constant " <> showℕ reps <> " : index")
                ∷ ("%z = arith.constant 0.0 : f64")
                ∷ (commas (List.map (λ (j , _) → "%w" <> showℕ j) (numbered outs)) <> " = func.call @" <> name
                   <> "(" <> argsS <> ") : (" <> insS <> ") -> (" <> outsS <> ")")
                ∷ ("%t0 = func.call @rt_clock() : () -> f64")
                ∷ ("%acc = scf.for %it = %c0 to %cr step %c1 iter_args(%s = %z) -> (f64) {")
                ∷ (commas (List.map (λ (j , _) → "%r" <> showℕ j) (numbered outs)) <> " = func.call @" <> name
                   <> "(" <> argsS <> ") : (" <> insS <> ") -> (" <> outsS <> ")")
                ∷ [] )
        List.++ List.map ("  " <>_) (firstOf "%r" "%e0" 0 outs)
        List.++ ( "  %s2 = arith.addf %s, %e0 : f64"
                ∷ "  scf.yield %s2 : f64"
                ∷ "}"
                ∷ "%t1 = func.call @rt_clock() : () -> f64"
                ∷ "%dt = arith.subf %t1, %t0 : f64"
                ∷ ("%cn = arith.constant " <> showℕ reps <> ".0 : f64")
                ∷ "%per = arith.divf %dt, %cn : f64"
                ∷ "func.call @rt_print_f64(%per) : (f64) -> ()"
                ∷ "func.call @rt_print_f64(%acc) : (f64) -> ()"
                ∷ [] )
        List.++ concatMap (λ (j , t) → first ("%w" <> showℕ j) t ("%o" <> showℕ j)
                                       List.++ ("func.call @rt_print_f64(%o" <> showℕ j <> ") : (f64) -> ()") ∷ [])
                          (numbered outs)
        List.++ ( "%r0 = arith.constant 0 : i32"
                ∷ "func.return %r0 : i32"
                ∷ [] ))
    List.++ "}" ∷ [] )
    where
    argsS = commas (List.map (λ (j , _) → "%in" <> showℕ j) (numbered ins))
    insS  = commas (List.map (λ (_ , t) → showTy t) (numbered ins))
    outsS = commas (List.map showTy outs)
    -- extract the first entry of result j₀ (only the first result is summed)
    firstOf : String → String → ℕ → List Ty → List String
    firstOf r out j []       = []
    firstOf r out j (t ∷ ts) = first (r <> showℕ j) t out

------------------------------------------------------------------------
-- Entry points

data Variant : Set where
  primal A B C : Variant

-- The MLIR of a workload under a variant.
bench : Work → Variant → String
bench (work nm In Out p reps) primal =
  EL.render ( EL.code "f" In Out (CseL.cseC (EmitL.emit p))
            ∷ EL.rawTop (harness "f" (leaves In) (leaves Out) reps) ∷ [])
bench (work nm In Out p reps) v =
  ES.render ( ES.code "f" (Fwd.Bun In) (Fwd.Bun Out) (CseS.cseC (EmitS.emit (deriv v p)))
            ∷ ES.rawTop (harness "f" (leaves (Fwd.Bun In)) (leaves (Fwd.Bun Out)) reps) ∷ [])
  where
  deriv : Variant → ∀ {A B} → A FL.⇒ B → Fwd.Bun A ⇒ˢ Fwd.Bun B
  deriv A      = derivA
  deriv B      = derivB
  deriv _      = derivC

-- Workloads by number.
nth : ℕ → Maybe Work
nth n = go n works
  where
  go : ℕ → List Work → Maybe Work
  go _       []       = nothing
  go 0       (w ∷ _)  = just w
  go (suc k) (_ ∷ ws) = go k ws

-- Entry point: workload number and variant name (primal, A, B or C);
-- the given message for anything else.
variantOf : String → Maybe Variant
variantOf "primal" = just primal
variantOf "A"      = just A
variantOf "B"      = just B
variantOf "C"      = just C
variantOf _        = nothing

benchBy : ℕ → String → String → String
benchBy n v bad = run (nth n) (variantOf v)
  where
  run : Maybe Work → Maybe Variant → String
  run (just w) (just x) = bench w x
  run _        _        = bad

-- Number of workloads and their names, for the script.
workNames : String
workNames = unlines (List.map Work.name works)
