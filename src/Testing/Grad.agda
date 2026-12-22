{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Gradients (grad, AD.Select) against central finite differences, in the
-- reference oracle at f64 (Semantics.Float).
--
-- Each case is a loss  f : A ⇒ Tsr 𝟏 f64  with every input an f64
-- tensor.  At a fixed point x, for every input entry e:
--   analytic  (grad f) x  at e
--   numeric   (f (x + h·e) − f (x − h·e)) / 2h,   h = 1e-6
-- and the relative error |a − n| / max(1, |n|) must stay below 1e-6.
-- Inputs are distinct values in (−1.2, 1.2), so maxima are not tied,
-- except in the "tied" cases, whose rows repeat one input four times:
-- there the max has a derivative, and each of the four tied entries must
-- get a quarter of it (AD.Share).
------------------------------------------------------------------------

module Testing.Grad where

open import Agda.Builtin.Float using (primFloatIsNaN)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Float.Base as Fl using (Float; _<ᵇ_)
open import Data.List.Base as List using (List; []; _∷_; _++_; allFin; foldr)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _*_; _+_; _%_)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ-syntax) renaming (_×_ to _∧_)
open import Data.String.Base using (String; unlines) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import Syntax.Ty
open import Linear.Prod using (P; ⌜_⌝; eqᴾ)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (fromFin)
open import Linear.Index using (𝟏; ι; _⊗_; unit; idⁱ; π₁ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; exp; sub; div; sqrt; sin; cos; max; ge; select)
open import Signature.Linalg
  using (Linalg; map; reduce; mapReduce; sumᶜ; maxᶜ; []; _∷_; Tsr; Ins; mulBody)
import Signature.Linalg.Named as N
open import NN.MLP using (mlp₂; Params₂; Batch)
open import NN.CNN using (cnn; module Sizes)
open import Signature.Linalg.Conv using (conv2d; maxPool2d; sumPool2d; Ext)
open import NN.Softmax using (softmax)
open import NN.Loss using (crossEntropy)
open import NN.Layer using (model)
import NN.LayerNorm as NL
import NN.Attention as NA
import NN.Transformer as NT
open import Signature.Full using (Σ)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Semantics.Float using (oracle)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ; fromℕ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using (⟦_⟧)

import Syntax.Free Body as B
import Surface.Linalg as Su
import Surface.Derived as Sd
import Syntax.Free Linalg as F
open import Syntax.Free Σ hiding (Δ)
open import Syntax.Free.Subst Linalg Σ using (⟪_⟫)
open import AD.Select using (grad)

private
  variable
    A : Obj

------------------------------------------------------------------------
-- Cases

record Case : Set where
  constructor case
  field
    name : String
    In   : Obj
    loss : In ⇒ Tsr 𝟏 f64

Lᴸ : ∀ {X Y} → X F.⇒ Y → X ⇒ Y
Lᴸ = ⟪ (λ g → gen (inj₂ (inj₁ g))) ⟫

L : ∀ {X Y} → Linalg X Y → X ⇒ Y
L g = gen (inj₂ (inj₁ g))

-- Total sum, and the sum of squares.
total : ∀ {Z} → Tsr Z f64 ⇒ Tsr 𝟏 f64
total = L (reduce f64 sumᶜ unit)

sq : ∀ {Z} → Tsr Z f64 ⇒ Tsr Z f64
sq {Z} = L (map f64 (idᵃ Z ∷ []) (B.gen (inj₁ (mul f64)) B.∘ B.⟨ B.π₁ , B.π₁ ⟩)) ∘ ⟨ id , ! ⟩

-- Pointwise  e^x · y − x / y.
mixB : S f64 × (S f64 × 𝟙) B.⇒ S f64
mixB = B.gen (inj₂ (sub f64)) B.∘
       B.⟨ B.gen (inj₁ (mul f64)) B.∘ B.⟨ B.gen (inj₂ (exp f64)) B.∘ x , y ⟩
         , B.gen (inj₂ (div f64)) B.∘ B.⟨ x , y ⟩ ⟩
  where x = B.π₁
        y = B.π₁ B.∘ B.π₂

-- Pointwise  tanh (x·y) + tanh x  (tanh is the derived surface combinator).
tanhB : S f64 × (S f64 × 𝟙) B.⇒ S f64
tanhB = Su.body₂ λ x y → tanh (x Su.* y) Su.+ tanh x
  where tanh = Sd.tanh f64 tt

-- Pointwise  √(x·x + 1) · sin y + cos (x·y)  (√ of a positive).
trigB : S f64 × (S f64 × 𝟙) B.⇒ S f64
trigB = add′ (mul′ (B.gen (inj₂ (sqrt f64)) B.∘ add′ (mul′ x x) (B.gen (inj₁ (const f64 1)) B.∘ B.!))
                   (B.gen (inj₂ (sin f64)) B.∘ y))
             (B.gen (inj₂ (cos f64)) B.∘ mul′ x y)
  where x = B.π₁
        y = B.π₁ B.∘ B.π₂
        add′ mul′ : ∀ {A} → A B.⇒ S f64 → A B.⇒ S f64 → A B.⇒ S f64
        add′ f g = B.gen (inj₁ (add f64)) B.∘ B.⟨ f , g ⟩
        mul′ f g = B.gen (inj₁ (mul f64)) B.∘ B.⟨ f , g ⟩

-- The Huber loss of r = x − y (select on the 0/1 of ge), plus x where
-- x ≥ 1/3 and y elsewhere, through a condition that is 0 or 2.
huberB : S f64 × (S f64 × 𝟙) B.⇒ S f64
huberB = add′ huber (sel (mul′ (lit 2) (ge′ x third)) x y)
  where x = B.π₁
        y = B.π₁ B.∘ B.π₂
        add′ sub′ mul′ max′ ge′ : ∀ {A} → A B.⇒ S f64 → A B.⇒ S f64 → A B.⇒ S f64
        add′ f g = B.gen (inj₁ (add f64)) B.∘ B.⟨ f , g ⟩
        sub′ f g = B.gen (inj₂ (sub f64)) B.∘ B.⟨ f , g ⟩
        mul′ f g = B.gen (inj₁ (mul f64)) B.∘ B.⟨ f , g ⟩
        max′ f g = B.gen (inj₂ (max f64)) B.∘ B.⟨ f , g ⟩
        ge′ f g  = B.gen (inj₂ (ge f64)) B.∘ B.⟨ f , g ⟩
        sel : ∀ {A} → A B.⇒ S f64 → A B.⇒ S f64 → A B.⇒ S f64 → A B.⇒ S f64
        sel c f g = B.gen (inj₂ (select f64)) B.∘ B.⟨ c , B.⟨ f , g ⟩ ⟩
        lit : ∀ {A} → ℕ → A B.⇒ S f64
        lit n = B.gen (inj₁ (const f64 n)) B.∘ B.!
        half : ∀ {A} → A B.⇒ S f64
        half = B.gen (inj₂ (div f64)) B.∘ B.⟨ lit 1 , lit 2 ⟩
        third : ∀ {A} → A B.⇒ S f64
        third = B.gen (inj₂ (div f64)) B.∘ B.⟨ lit 1 , lit 3 ⟩
        r    = sub′ x y
        sqr  = mul′ r r
        absr = max′ r (sub′ (lit 0) r)
        huber = sel (ge′ (lit 1) sqr) (mul′ half sqr) (sub′ absr half)

-- Row maxima of x ⊙ y (mapReduce max) and of x (reduce max).
rowMaxProd : Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 3 ⊗ ι 4) f64 ⇒ Tsr (ι 3) f64
rowMaxProd = L (mapReduce f64 maxᶜ (idᵃ _ ∷ idᵃ _ ∷ []) π₁ⁱ (mulBody f64)) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

rowMax : Tsr (ι 3 ⊗ ι 4) f64 ⇒ Tsr (ι 3) f64
rowMax = L (reduce f64 maxᶜ π₁ⁱ)

-- Each entry of a vector, four times: a matrix with constant rows.
repeat₄ : Tsr (ι 3) f64 ⇒ Tsr (ι 3 ⊗ ι 4) f64
repeat₄ = L (map f64 (fromⁱ (π₁ⁱ {ι 3} {ι 4}) ∷ []) B.π₁) ∘ ⟨ id , ! ⟩

matmul : Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 4 ⊗ ι 2) f64 ⇒ Tsr (ι 3 ⊗ ι 2) f64
matmul = L (N.matmul f64 3 4 2) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

-- Convolution (2 images, 3×4 inputs with 2 channels, 2×2 kernels, 2
-- filters), at stride 1 and at stride (2, 1): the input is read
-- through windows.
conv : ∀ {sh sw} → Tsr (ι 2 ⊗ ι (Ext sh 1 1) ⊗ ι (Ext sw 2 1) ⊗ ι 2) f64 × Tsr (ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2) f64
                   ⇒ Tsr (ι 2 ⊗ ι 2 ⊗ ι 3 ⊗ ι 2) f64
conv {sh} {sw} = L (conv2d f64 sh sw {2} {1} {2} {1} {1} {2} {2}) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

-- Max pooling, 2×2 at stride 2 (disjoint windows) and at stride 1
-- (overlapping), and a sum pooling at stride 3 (some inputs unread).
maxPool₂ : Tsr (ι 2 ⊗ ι 4 ⊗ ι 4 ⊗ ι 2) f64 ⇒ Tsr (ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2) f64
maxPool₂ = Lᴸ (maxPool2d f64 tt 2 2 {2} {1} {1} {1} {1} {2})

maxPool₁ : Tsr (ι 2 ⊗ ι 3 ⊗ ι 4 ⊗ ι 1) f64 ⇒ Tsr (ι 2 ⊗ ι 2 ⊗ ι 3 ⊗ ι 1) f64
maxPool₁ = Lᴸ (maxPool2d f64 tt 1 1 {2} {1} {2} {1} {1} {1})

sumPool₃ : Tsr (ι 1 ⊗ ι 5 ⊗ ι 5 ⊗ ι 1) f64 ⇒ Tsr (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 1) f64
sumPool₃ = Lᴸ (sumPool2d f64 3 3 {1} {1} {1} {1} {1} {1})

-- The CNN of NN.CNN: batch 2, 5×5×1 images, 2×2 kernels with 2
-- filters (conv 4×4), pooled to 2×2, dense to 3 classes.
module Net = Sizes f64 tt 2 1 2 1 1 1 1 3
cnnLogits : Tsr Net.Input f64 × Net.Params ⇒ Tsr (ι 2 ⊗ ι 3) f64
cnnLogits = Lᴸ (cnn f64 tt {2} {1} {2} {1} {1} {1} {1} {3})

cases : List Case
cases =
    case "sum of squares of a matmul" _ (total ∘ sq ∘ matmul)
  ∷ case "matmul times itself (fan-out)" _
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) (mulBody f64)) ∘ ⟨ matmul , ⟨ matmul , ! ⟩ ⟩)
  ∷ case "exp, sub and div pointwise" (Tsr (ι 2 ⊗ ι 3) f64 × Tsr (ι 2 ⊗ ι 3) f64)
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) mixB) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
  ∷ case "sqrt, sin and cos pointwise" (Tsr (ι 2 ⊗ ι 3) f64 × Tsr (ι 2 ⊗ ι 3) f64)
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) trigB) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
  ∷ case "tanh pointwise" (Tsr (ι 2 ⊗ ι 3) f64 × Tsr (ι 2 ⊗ ι 3) f64)
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) tanhB) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
  ∷ case "Huber and select" (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 3 ⊗ ι 4) f64)
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) huberB) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
  ∷ case "row max (reduce)" _ (total ∘ sq ∘ rowMax)
  ∷ case "row max of a product (mapReduce)" _ (total ∘ sq ∘ rowMaxProd)
  ∷ case "tied row max (reduce)" _ (total ∘ sq ∘ rowMax ∘ repeat₄)
  ∷ case "tied row max of a product (mapReduce)" _ (total ∘ sq ∘ rowMaxProd ∘ ⟨ repeat₄ , repeat₄ ⟩)
  ∷ case "softmax along rows" _
      (total ∘ L (map f64 (idᵃ _ ∷ idᵃ _ ∷ []) (mulBody f64))
             ∘ ⟨ Lᴸ (softmax f64 tt (π₁ⁱ {ι 3} {ι 4}) tt) , ⟨ id , ! ⟩ ⟩)
  ∷ case "two-layer MLP, squared outputs" (Batch 3 4 f64 × Params₂ f64 tt 4 5 2)
      (total ∘ sq ∘ Lᴸ (mlp₂ f64 tt 3 4 5 2))
  ∷ case "softmax cross-entropy of a two-layer MLP" (Batch 3 4 f64 × (Batch 3 2 f64 × Params₂ f64 tt 4 5 2))
      (Lᴸ (crossEntropy f64 tt 3 2) ∘ ⟨ Lᴸ (mlp₂ f64 tt 3 4 5 2) ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ , π₁ ∘ π₂ ⟩)
  ∷ case "convolution, stride 1 (2 channels)" _ (total ∘ sq ∘ conv {1} {1})
  ∷ case "convolution, stride (2, 1)" _ (total ∘ sq ∘ conv {2} {1})
  ∷ case "max pool 2×2, stride 2" _ (total ∘ sq ∘ maxPool₂)
  ∷ case "max pool 2×2, stride 1 (overlapping windows)" _ (total ∘ sq ∘ maxPool₁)
  ∷ case "sum pool 2×2, stride 3 (unread inputs)" _ (total ∘ sq ∘ sumPool₃)
  ∷ case "CNN logits, squared" _ (total ∘ sq ∘ cnnLogits)
  ∷ case "softmax cross-entropy of the CNN" (Tsr Net.Input f64 × (Batch 2 3 f64 × Net.Params))
      (Lᴸ (crossEntropy f64 tt 2 3) ∘ ⟨ cnnLogits ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ , π₁ ∘ π₂ ⟩)
  ∷ case "layer norm, squared" _ (total ∘ sq ∘ Lᴸ (model (NL.layerNorm f64 tt 2 3)))
  ∷ case "self-attention (2 tokens, 1 head), squared" _ (total ∘ sq ∘ Lᴸ (model (NA.attention f64 tt 2 2 1 1)))
  ∷ case "transformer block, squared" _ (total ∘ sq ∘ Lᴸ (model (NT.block f64 tt 2 2 1 1 3)))
  ∷ []

------------------------------------------------------------------------
-- Points and perturbations

-- Distinct values in (−1.2, 1.2) from a counter.
value : ℕ → Float
value k = Fl._÷_ (Fl._-_ (Fl.fromℕ ((k * 37 + 11) % 97)) 48.0) 40.0

-- A point, and the next counter value.
point : ∀ A → ℕ → ⟦ A ⟧ₒ
point 𝟙                   k = lift tt
point (‵ scalar f64)      k = value k
point (‵ scalar s)        k = fromℕ s (k % 5)
point (‵ tensor Z f64)    k = λ p → value (k + toℕ (Linear.Shape.Flat.toFin ⌜ Z ⌝ p))
point (‵ tensor Z s)      k = λ _ → fromℕ s (k % 5)
point (A × B)             k = point A k , point B (k + 50)

-- One input coordinate: move along it, and read a gradient there.
record Coord (A : Obj) : Set where
  field
    bump : Float → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ
    read : ⟦ A ⟧ₒ → Float

open Coord

entry : ∀ Z → P Z → Coord (‵ tensor Z f64)
entry Z p = record
  { bump = λ h x q → if eqᴾ Z q p then Fl._+_ (x q) h else x q
  ; read = λ g → g p }

coords : ∀ A → List (Coord A)
coords (‵ tensor Z f64) = List.map (λ i → entry Z (fromFin ⌜ Z ⌝ i)) (allFin (size ⌜ Z ⌝))
coords (A × B) =
  List.map (λ c → record { bump = λ h x → bump c h (proj₁ x) , proj₂ x ; read = λ g → read c (proj₁ g) }) (coords A)
  ++ List.map (λ c → record { bump = λ h x → proj₁ x , bump c h (proj₂ x) ; read = λ g → read c (proj₂ g) }) (coords B)
coords _ = []

------------------------------------------------------------------------
-- The check

one : 𝟙 ⇒ Tsr 𝟏 f64
one = L (map f64 [] (B.gen (inj₁ (const f64 1))))

abs : Float → Float
abs x = if x <ᵇ 0.0 then Fl.-_ x else x

-- NaN wins, so that a NaN error at any coordinate fails the case.
maxF : Float → Float → Float
maxF x y = if primFloatIsNaN x then x else if primFloatIsNaN y then y else if x <ᵇ y then y else x

h : Float
h = 1.0e-6

-- Relative error at one coordinate.
err : ∀ {A} → (⟦ A ⟧ₒ → Float) → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → Coord A → Float
err f x g c =
  Fl._÷_ (abs (Fl._-_ (read c g) n)) (maxF 1.0 (abs n))
  where n = Fl._÷_ (Fl._-_ (f (bump c h x)) (f (bump c (Fl.-_ h) x))) (Fl._*_ 2.0 h)

tol : Float
tol = 1.0e-6

report : Case → String ∧ Bool
report (case nm A f) = go (grad one f)
  where
    x = point A 0
    lossAt : ⟦ A ⟧ₒ → Float
    lossAt y = ⟦ f ⟧ y tt
    go : Maybe (A ⇒ A) → String ∧ Bool
    go nothing  = (nm <> ": no reverse derivative") , false
    go (just g) =
      let worst = foldr maxF 0.0 (List.map (err lossAt x (⟦ g ⟧ x)) (coords A))
          ok    = worst <ᵇ tol
      in ((if ok then "ok   " else "FAIL ") <> nm <> ": max relative error " <> Fl.show worst) , ok

-- The report, and whether every case passed.
gradCheck : String ∧ Bool
gradCheck = unlines (List.map proj₁ rs) , all proj₂ rs
  where rs = List.map report cases

------------------------------------------------------------------------
-- The gradients as MLIR, against the oracle (test/grad.sh)
--
-- Each case's gradient program In ⇒ In is a func (after CSE); main
-- builds the same point as dense constants, calls it and prints every
-- gradient entry, leaf by leaf in row-major order.  `expected` prints
-- the oracle's values.  (Cases have f64 tensor inputs only.)

open import Data.List.Base using (concatMap; upTo; take; drop; length; zip)
open import Data.Nat.ListAction using (product)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.String.Base using (intersperse)
open import Function.Base using (case_of_)
open import Linear.Prod using (positions; dimsᴾ)
open import Codegen.Emit using (showTy; module Emit)
open import Codegen.Functor Σ using (emit)
open import Signature.Full using (printΣ; eqΣ)
open import Codegen.CSE Σ eqΣ using (cseC)

-- (a module, not private: Testing.Forward reuses these helpers)
module Helpers where
  -- Every f64 entry of a value, leaf by leaf, with the leaf's type.
  entries : ∀ A → ⟦ A ⟧ₒ → List (Ty ∧ List Float)
  entries (‵ tensor Z f64) x = (tensor Z f64 , List.map x (positions Z)) ∷ []
  entries (‵ scalar f64)   x = (scalar f64 , x ∷ []) ∷ []
  entries (A × B)          x = entries A (proj₁ x) ++ entries B (proj₂ x)
  entries _                x = []

  dimsᵗ : Ty → List ℕ
  dimsᵗ (tensor Z _) = dimsᴾ Z
  dimsᵗ (scalar _)   = []

  -- Nested dense literal of shape ns from row-major elements.
  dense : List ℕ → List String → String
  dense []       xs = List.foldr (λ x _ → x) "0.0" xs
  dense (n ∷ ns) xs =
    "[" <> intersperse ", " (List.map (λ i → dense ns (take (product ns) (drop (i * product ns) xs))) (upTo n)) <> "]"

  coordsOf : List ℕ → List (List ℕ)
  coordsOf []       = [] ∷ []
  coordsOf (n ∷ ns) = concatMap (λ i → List.map (i ∷_) (coordsOf ns)) (upTo n)

  numbered : ∀ {X : Set} → List X → List (ℕ ∧ X)
  numbered xs = zip (upTo (length xs)) xs

  indent : String → String
  indent l = "  " <> l

  -- Extract and print one f64 element of r (of type ty).
  element : String → Ty → ℕ → List ℕ → List String
  element r (scalar _) e cs = ("func.call @rt_print_f64(" <> r <> ") : (f64) -> ()") ∷ []
  element r ty e cs =
    List.map (λ (d , c) → p <> "_i" <> showℕ d <> " = arith.constant " <> showℕ c <> " : index") (numbered cs)
    ++ (p <> " = tensor.extract " <> r <> "[" <> intersperse ", " (List.map (λ (d , _) → p <> "_i" <> showℕ d) (numbered cs))
          <> "] : " <> showTy ty)
    ∷ ("func.call @rt_print_f64(" <> p <> ") : (f64) -> ()") ∷ []
    where p = r <> "_" <> showℕ e

  callCase : ℕ → Case → List String
  callCase k (case _ A f) =
    List.map (λ (j , (t , xs)) → x j <> " = arith.constant dense<" <> dense (dimsᵗ t) (List.map Fl.show xs)
                                   <> "> : " <> showTy t) (numbered ins)
    ++ (intersperse ", " (List.map (λ (j , _) → r j) (numbered ins)) <> " = func.call @g" <> showℕ k
          <> "(" <> intersperse ", " (List.map (λ (j , _) → x j) (numbered ins)) <> ") : (" <> tys <> ") -> (" <> tys <> ")")
    ∷ concatMap (λ (j , (t , _)) →
         concatMap (λ (e , cs) → element (r j) t e cs) (numbered (coordsOf (dimsᵗ t)))) (numbered ins)
    where
      ins = entries A (point A 0)
      tys = intersperse ", " (List.map (λ (t , _) → showTy t) ins)
      x r : ℕ → String
      x j = "%x" <> showℕ k <> "_" <> showℕ j
      r j = "%r" <> showℕ k <> "_" <> showℕ j

  -- Cases with a gradient, numbered.
  withGrad : List (ℕ ∧ Σ[ c ∈ Case ] (Case.In c ⇒ Case.In c))
  withGrad = go 0 cases
    where
      go : ℕ → List Case → List (ℕ ∧ Σ[ c ∈ Case ] (Case.In c ⇒ Case.In c))
      go k [] = []
      go k (c ∷ cs) = pick (grad one (Case.loss c))
        where pick : Maybe (Case.In c ⇒ Case.In c) → _
              pick nothing  = go (k + 1) cs
              pick (just g) = (k , (c , g)) ∷ go (k + 1) cs

open Helpers public

module E = Emit printΣ

mlir : String
mlir = E.render
  ( List.map (λ (k , (c , g)) → E.code ("g" <> showℕ k) (Case.In c) (Case.In c) (cseC (emit g))) withGrad
  ++ E.rawTop main ∷ [])
  where
    main : String
    main = unlines
      ( "func.func private @rt_print_f64(f64)"
      ∷ "func.func @main() -> i32 {"
      ∷ List.map indent (concatMap (λ (k , (c , _)) → callCase k c) withGrad
                         ++ "%c0 = arith.constant 0 : i32" ∷ "func.return %c0 : i32" ∷ [])
      ++ "}" ∷ [])

expected : String
expected = unlines (concatMap (λ (_ , (c , g)) →
  concatMap (λ (_ , xs) → List.map (λ v → "f64 " <> Fl.show v) xs)
            (entries (Case.In c) (⟦ g ⟧ (point (Case.In c) 0)))) withGrad)
