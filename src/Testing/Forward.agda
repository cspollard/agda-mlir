{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Code size of forward-mode AD (AD.Forward.Linalg) against the
-- primal program and the reverse mode (AD.Full), on tensor programs.  For each case the same program is written once, over any
-- signature that contains Linalg, and emitted three
-- ways, each after CSE:
--
--   p<k>   the program         In ⇒ Tsr 𝟏 f64
--   d<k>   its forward derivative D f : Bun In ⇒ Bun (Tsr 𝟏 f64)
--   g<k>   its gradient           grad f : In ⇒ In  (AD.Select.grad)
--
-- `size` is a tool for counting ops in the printed text
-- (scripts/forward-size.sh); there is no run-time test here, the
-- correctness of D is the theorem AD.Forward.Linalg.D-correct.
------------------------------------------------------------------------

module Testing.Forward where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; Σ-syntax) renaming (_×_ to _∧_)
open import Data.String.Base using (String; unlines) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Nat.Base using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index using (𝟏; ι; _⊗_; unit; π₁ⁱ; idⁱ)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; mul)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; MapPair; mapPair; mapReducePair; map; reduce; mapReduce; sumᶜ; maxᶜ; []; _∷_; Tsr; mulBody)
open import Testing.Grad using (mixB; trigB; tanhB)
open import AD.Forward.Linalg.Syntax using (D; Σ′)
import Signature.Linalg.Named as N
import Syntax.Free Body as B
import Syntax.Free Linalg as FL

------------------------------------------------------------------------
-- The cases, over any signature containing Linalg

module Cases (Σ′ : Sig) where
  open import Syntax.Free Σ′ renaming (_⇒_ to _⇒′_) public

  module With (L : ∀ {X Y} (g : Linalg X Y) → X ⇒′ Y) where

    Mat : Obj
    Mat = Tsr (ι 8 ⊗ ι 8) f64

    total : ∀ {Z} → Tsr Z f64 ⇒′ Tsr 𝟏 f64
    total = L (reduce f64 sumᶜ unit)

    sq : ∀ {Z} → Tsr Z f64 ⇒′ Tsr Z f64
    sq {Z} = L (map f64 (idᵃ Z ∷ []) (B.gen (inj₁ (mul f64)) B.∘ B.⟨ B.π₁ , B.π₁ ⟩)) ∘ ⟨ id , ! ⟩

    zipMap : ∀ {Z} → (S f64 × (S f64 × 𝟙) B.⇒ S f64) → Tsr Z f64 × Tsr Z f64 ⇒′ Tsr Z f64
    zipMap {Z} b = L (map f64 (idᵃ Z ∷ idᵃ Z ∷ []) b) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

    record Case : Set where
      constructor case
      field
        In   : Obj
        loss : In ⇒′ Tsr 𝟏 f64

    cases : List Case
    cases =
        case Mat (total ∘ sq)
      ∷ case Mat (total ∘ sq ∘ sq ∘ sq ∘ sq)
      ∷ case (Mat × Mat) (total ∘ zipMap mixB)
      ∷ case (Mat × Mat) (total ∘ zipMap trigB)
      ∷ case (Mat × Mat) (total ∘ zipMap tanhB)
      ∷ case (Mat × Mat) (total ∘ sq ∘ zipMap trigB ∘ ⟨ sq ∘ π₁ , π₂ ⟩)
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64) (total ∘ sq ∘ L (reduce f64 maxᶜ π₁ⁱ))
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 3 ⊗ ι 4) f64)
          (total ∘ sq ∘ L (mapReduce f64 maxᶜ (idᵃ _ ∷ idᵃ _ ∷ []) π₁ⁱ (mulBody f64)) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 3 ⊗ ι 4) f64)
          (total ∘ sq ∘ L (mapReduce f64 sumᶜ (idᵃ _ ∷ idᵃ _ ∷ []) (idⁱ _) (mulBody f64)) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
      ∷ case (Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 4 ⊗ ι 2) f64)
          (total ∘ sq ∘ L (N.matmul f64 3 4 2) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)
      ∷ []

------------------------------------------------------------------------
-- The three families

open import Signature.Full using (Σ; printΣ; eqΣ)
open import Signature.Linalg using (printLinalg; printMapPair)
open import Signature.Linalg.DecEq using (eqLinalg; eqMapPair)
open import Signature.DecEq using (eq⊕)
open import AD.Select using (grad)
import Codegen.Functor Linalg as EmitL
import Codegen.Functor Σ′ as EmitS
import Codegen.Functor Σ as EmitF
import Codegen.CSE Linalg eqLinalg as CseL
import Codegen.CSE Σ′ (eq⊕ eqLinalg eqMapPair) as CseS
import Codegen.CSE Σ eqΣ as CseF
open import Codegen.Emit using (module Emit; _⊕ᴱ_)

module Pr = Cases Linalg
module Fu = Cases Σ

module PrL = Pr.With (λ g → Pr.gen g)
module FuL = Fu.With (λ g → Fu.gen (inj₂ (inj₁ g)))

module EL = Emit printLinalg
module ES = Emit (printLinalg ⊕ᴱ printMapPair)
module EF = Emit printΣ

one : 𝟙 Fu.⇒′ Tsr 𝟏 f64
one = Fu.gen (inj₂ (inj₁ (map f64 [] (B.gen (inj₁ (Signature.Arith.const f64 1)))))) 

private
  name : String → ℕ → String
  name p k = p <> showℕ k

  indexed : ∀ {X : Set} → ℕ → List X → List (ℕ ∧ X)
  indexed k []       = []
  indexed k (x ∷ xs) = (k , x) ∷ indexed (k + 1) xs

-- p<k>: the programs.
primal : String
primal = EL.render (List.map (λ (k , PrL.case A f) → EL.code (name "p" k) A (Tsr 𝟏 f64) (CseL.cseC (EmitL.emit f)))
                             (indexed 0 PrL.cases))

-- d<k>: their forward derivatives.
forward : String
forward = ES.render (List.map (λ (k , PrL.case A f) → ES.code (name "d" k) _ _ (CseS.cseC (EmitS.emit (D f))))
                              (indexed 0 PrL.cases))

-- g<k>: their gradients.
reverse : String
reverse = EF.render (List.concatMap (λ (k , FuL.case A f) → go k A (grad one f)) (indexed 0 FuL.cases))
  where go : ∀ k A → Maybe (A Fu.⇒′ A) → List EF.TopDecl
        go k A nothing  = []
        go k A (just g) = EF.code (name "g" k) A A (CseF.cseC (EmitF.emit g)) ∷ []

------------------------------------------------------------------------
-- Run-time test of D
--
-- Each case's forward derivative D f is evaluated at a bundle (x, v) in
-- the reference oracle at f64 and compared with the central difference
-- of the primal along v (forward-check), and emitted as MLIR and
-- compared with the oracle's value of the same D f (test/forward.sh;
-- forward-run, forward-expected).  Inputs are the points of Testing.Grad,
-- distinct values in (−1.2, 1.2), so maxima are not tied (the point
-- starts at counter 60, which keeps the second input of the 8×8 pair
-- away from the zero the division case would trip over).

open import Data.Bool.Base using (Bool; if_then_else_)
import Data.Bool.Base
open import Data.Bool.ListAction using (all)
open import Data.Float.Base as Fl using (Float; _<ᵇ_)
open import Data.List.Base using (concatMap)
open import Data.Product.Base using (proj₁; proj₂)
open import Level using (lift)
open import Semantics.Float using (oracle)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open import Testing.Oracle using (⟦_⟧ᴳ; memo; module LinR)
open Interpret ⟦_⟧ᴳ using (⟦_⟧)
open import Testing.Grad using (Lᴸ; point; entries; dimsᵗ; dense; coordsOf; numbered; indent; element; abs; maxF; h; tol)
open import Codegen.Emit using (showTy)
open import Data.Unit.Base using (tt)
open import Data.String.Base using (intersperse)
import AD.Forward Linalg Σ′ as FwdL

private
  -- x + t·v, entrywise.
  axpy : ∀ A → Float → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ
  axpy 𝟙            t x v = x
  axpy (‵ scalar f64) t x v = Fl._+_ x (Fl._*_ t v)
  axpy (‵ scalar s) t x v = x
  axpy (‵ tensor Z f64) t x v = λ p → Fl._+_ (x p) (Fl._*_ t (v p))
  axpy (‵ tensor Z s) t x v = x
  axpy (A × B)      t x v = axpy A t (proj₁ x) (proj₁ v) , axpy B t (proj₂ x) (proj₂ v)

  -- The bundle (x, v), as a value of Bun A.
  bundle : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ FwdL.Bun A ⟧ₒ
  bundle 𝟙       x v = x
  bundle (‵ t)   x v = x , v
  bundle (A × B) x v = bundle A (proj₁ x) (proj₁ v) , bundle B (proj₂ x) (proj₂ v)

  -- The leaves of a bundle, x₁ v₁ x₂ v₂ …, with their types.
  bundleLeaves : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → List (Ty ∧ List Float)
  bundleLeaves 𝟙       x v = []
  bundleLeaves (‵ t)   x v = entries (‵ t) x List.++ entries (‵ t) v
  bundleLeaves (A × B) x v = bundleLeaves A (proj₁ x) (proj₁ v) List.++ bundleLeaves B (proj₂ x) (proj₂ v)

-- The oracle for the target of D: Linalg as in Testing.Oracle (entries
-- computed once), and the two-result map, each result tabulated.
open import Syntax.Free.Universal Σ′ RefCC ⟦_⟧ᵀ using () renaming (Gens to Gens′; module Interpret to Interpret′)

⟦_⟧ᵒ : Gens′
⟦ inj₁ g ⟧ᵒ = ⟦ inj₂ (inj₁ g) ⟧ᴳ
⟦ inj₂ g@(mapPair s {Z} _ _) ⟧ᵒ x = memo {Z} {s} (proj₁ (LinR.⟦ g ⟧ᴾ x)) , memo {Z} {s} (proj₂ (LinR.⟦ g ⟧ᴾ x))
⟦ inj₂ g@(mapReducePair s {T = T} _ _ _) ⟧ᵒ x = memo {T} {s} (proj₁ (LinR.⟦ g ⟧ᴾ x)) , memo {T} {s} (proj₂ (LinR.⟦ g ⟧ᴾ x))

open Interpret′ ⟦_⟧ᵒ using () renaming (⟦_⟧ to ⟦_⟧ᴰ)

------------------------------------------------------------------------
-- The finite-difference check

private
  err : Float → Float → Float
  err a n = Fl._÷_ (abs (Fl._-_ a n)) (maxF 1.0 (abs n))

  -- The check of one case: D's tangent against the central difference
  -- of the primal along v, and D's primal against the primal.
  report : ℕ → PrL.Case → String ∧ Bool
  report k (PrL.case A f) = line , ok
    where
      x = point A 60
      v = point A 7
      lossAt : ⟦ A ⟧ₒ → Float
      lossAt y = ⟦ Lᴸ f ⟧ y tt
      d = ⟦ D f ⟧ᴰ (bundle A x v)
      n = Fl._÷_ (Fl._-_ (lossAt (axpy A h x v)) (lossAt (axpy A (Fl.-_ h) x v))) (Fl._*_ 2.0 h)
      eT = err (proj₂ d tt) n
      eP = abs (Fl._-_ (proj₁ d tt) (lossAt x))
      ok = (eT <ᵇ tol) Data.Bool.Base.∧ (eP <ᵇ 1.0e-12)
      line = (if ok then "ok   " else "FAIL ") <> "case " <> showℕ k <> ": tangent error " <> Fl.show eT
               <> ", primal error " <> Fl.show eP

-- The report, and whether every case passed.
forwardCheck : String ∧ Bool
forwardCheck = unlines (List.map proj₁ rs) , all proj₂ rs
  where rs = List.map (λ (k , c) → report k c) (indexed 0 PrL.cases)

------------------------------------------------------------------------
-- The emitted D against the oracle (test/forward.sh)

private
  callCase : ℕ → PrL.Case → List String
  callCase k (PrL.case A f) =
    List.map (λ (j , (t , xs)) → x j <> " = arith.constant dense<" <> dense (dimsᵗ t) (List.map Fl.show xs)
                                   <> "> : " <> showTy t) (numbered ins)
    List.++ ((r 0 <> ", " <> r 1 <> " = func.call @" <> name "d" k
          <> "(" <> intersperse ", " (List.map (λ (j , _) → x j) (numbered ins)) <> ") : (" <> tys <> ") -> ("
          <> showTy (tensor 𝟏 f64) <> ", " <> showTy (tensor 𝟏 f64) <> ")")
       ∷ element (r 0) (tensor 𝟏 f64) 0 [] List.++ element (r 1) (tensor 𝟏 f64) 0 [])
    where
      ins = bundleLeaves A (point A 60) (point A 7)
      tys = intersperse ", " (List.map (λ (t , _) → showTy t) ins)
      x r : ℕ → String
      x j = "%x" <> showℕ k <> "_" <> showℕ j
      r j = "%r" <> showℕ k <> "_" <> showℕ j

  main : String
  main = unlines
    ( "func.func private @rt_print_f64(f64)"
    ∷ "func.func @main() -> i32 {"
    ∷ List.map indent (List.concatMap (λ (k , c) → callCase k c) (indexed 0 PrL.cases)
                       List.++ "%c0 = arith.constant 0 : i32" ∷ "func.return %c0 : i32" ∷ [])
    List.++ "}" ∷ [])

-- The d<k> functions and a main that calls them and prints, for each
-- case, the primal and the tangent.
forwardRun : String
forwardRun = ES.render
  (List.map (λ (k , PrL.case A f) → ES.code (name "d" k) _ _ (CseS.cseC (EmitS.emit (D f)))) (indexed 0 PrL.cases)
   List.++ ES.rawTop main ∷ [])

-- What the oracle says they print.
forwardExpected : String
forwardExpected = unlines (List.concatMap (λ (_ , PrL.case A f) →
  List.concatMap (λ (_ , xs) → List.map (λ v → "f64 " <> Fl.show v) xs)
                 (entries (Tsr 𝟏 f64 × Tsr 𝟏 f64) (⟦ D f ⟧ᴰ (bundle A (point A 60) (point A 7)))))
  (indexed 0 PrL.cases))
