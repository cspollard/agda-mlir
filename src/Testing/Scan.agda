{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- End-to-end oracle test for the stratified bounded `scan n` signature
-- (`Signature.Scan`, `AD.Scan.Lin.Emit`, `AD.Scan.EndToEnd`).
--
-- Builds a composed `Σˢ = Full ⊕ Scan` program `loss ∘ scan 4 step`
-- with a multi-leaf carry `S = (h, c)` and per-step input `X`:
--
--   h' = sin (p * h + x) + 0.5 * c
--   c' = 0.7 * c + 0.3 * h
--   loss (ht, ct) = ∑_{k,i} (0.5 * ht[k,i]² + 0.25 * ct[k,i] * ht[k,i])
--
-- Differentiates the whole composed morphism via `AD.Scan.Lin.Emit.gradᵉ`,
-- compiles both `prog` and `gradProg` through `Codegen.CSE Σˢ eqΣˢ` and
-- `Codegen.Emit.Emit printΣˢ` as standalone C-ABI kernels:
--
--   @scan_prog      : (p, xs, h0, c0) -> loss
--   @scan_prog_grad : (p, xs, h0, c0) -> (dp, dxs, dh0, dc0)
--
-- `expected` prints the Agda Float oracle outputs for deterministic
-- inputs matching `test/scan.py`.
------------------------------------------------------------------------

module Testing.Scan where

open import Data.Fin.Base using (toℕ)
open import Data.Float.Base as Fl using (Float)
open import Data.List.Base as List using ([]; _∷_; allFin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.String.Base using (String; unlines; intersperse) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty using (Obj; 𝟙; f64; _×_)
open import Linear.Index using (Prod; P; 𝟏; ι; _⊗_; ⌜_⌝; unit)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (fromFin)
open import Signature.Arith using (const)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Tsr; map; [])
open import Signature.Full using (Σ; eqΣ)
open import Signature.Scan using (Σˢ; Tape; scan; scanRev; embedFull; printΣˢ; eqΣˢ; module Reference)
import Syntax.Free Body as B
import Syntax.Free Linalg as L
import Syntax.Free Σ as F
import Syntax.Free Σˢ as FS
import Syntax.Free.Subst Linalg Σ as SubL
open import Surface.Linalg using (fun₁; fun₂; fst; snd; map₂; sum[_]; id′; _+_; _*_; lit) renaming (_,_ to _,ₜ_)
open import AD.Scan.Lin.Emit using (gradᵉ)
import Codegen.Emit as CE
open import Codegen.Functor Σˢ using (emit)
open import Codegen.CSE Σˢ eqΣˢ using (cseC)
import Codegen.CSE Σ eqΣ as FCSE
import Codegen.Functor Σ as FF
open import Semantics.Float using (oracle; oracleOps; oracleCmp)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ)
import Codegen.Correct Σ ⟦_⟧ᵀ as FCode
import Codegen.Correct Σˢ ⟦_⟧ᵀ as SCode
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (module Interpret)
import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ as UF
import Testing.Oracle as TO

private
  module E   = CE.Emit printΣˢ
  module Ref = Reference oracle oracleOps oracleCmp
  open UF.Interpret TO.⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᶠ)

  -- Memoized Σˢ oracle: uses Testing.Oracle.⟦_⟧ᴳ (memoized linalg/iota)
  -- and evaluates CSE'd blocks for scan/scanRev steps and the outer program.
  evalF : ∀ {U V} → (U F.⇒ V) → UF.⟦ U ⟧ₒ → UF.⟦ V ⟧ₒ
  evalF {U} f x = FCode.toS (FCode.Correct.Sem TO.⟦_⟧ᴳ (FCSE.cseC (FF.emit f)) (FCode.fromS U x))

  scanTapeM : ∀ {Q₀ X₀ S₀} (n : ℕ) → (Q₀ × (X₀ × S₀) F.⇒ S₀) →
              UF.⟦ Q₀ ⟧ₒ Data.Product.Base.× (UF.⟦ Tape n X₀ ⟧ₒ Data.Product.Base.× UF.⟦ S₀ ⟧ₒ) →
              UF.⟦ Tape (suc n) S₀ ⟧ₒ
  scanTapeM {S₀ = S₀} zero    step (_ , _ , s₀) = Ref.mkTape S₀ (λ _ → s₀)
  scanTapeM {X₀ = X₀} {S₀ = S₀} (suc m) step (p , xs , s₀) =
    let prev  = scanTapeM m step (p , Ref.tailTape X₀ xs , s₀)
        sₘ    = Ref.headLastTape S₀ prev
        xₘ    = Ref.headLastTape X₀ xs
        sNext = evalF step (p , (xₘ , sₘ))
    in Ref.snocTape S₀ prev sNext

  scanRevTapeM : ∀ {Q₀ X₀ S₀} (n : ℕ) → (((Q₀ × (X₀ × S₀)) × S₀) F.⇒ (Q₀ × (X₀ × S₀))) →
                 (UF.⟦ Q₀ ⟧ₒ Data.Product.Base.× (UF.⟦ Tape n X₀ ⟧ₒ Data.Product.Base.× UF.⟦ Tape (suc n) S₀ ⟧ₒ))
                 Data.Product.Base.× UF.⟦ Tape (suc n) S₀ ⟧ₒ →
                 UF.⟦ Q₀ ⟧ₒ Data.Product.Base.× (UF.⟦ Tape n X₀ ⟧ₒ Data.Product.Base.× UF.⟦ S₀ ⟧ₒ)
  scanRevTapeM {Q₀} {X₀} {S₀} zero    r (_ , dtape) =
    Ref.zeroO Q₀ , (Ref.mkTape X₀ (λ ()) , Ref.atTape S₀ dtape Data.Fin.Base.zero)
  scanRevTapeM {Q₀} {X₀} {S₀} (suc m) r ((p , xs , tape) , dtape) =
    let sₘ     = Ref.atTape S₀ tape (Data.Fin.Base.inject₁ (Data.Fin.Base.fromℕ m))
        xₘ     = Ref.headLastTape X₀ xs
        bLast  = Ref.headLastTape S₀ dtape
        res    = evalF r (((p , (xₘ , sₘ)) , bLast))
        dpₘ    = proj₁ res
        dxₘ    = proj₁ (proj₂ res)
        dsₘ    = proj₂ (proj₂ res)
        dtape′ = Ref.addLastO S₀ (Ref.tailTape S₀ dtape) dsₘ
        prev   = scanRevTapeM m r ((p , Ref.tailTape X₀ xs , Ref.tailTape S₀ tape) , dtape′)
    in Ref.plusO Q₀ (proj₁ prev) dpₘ
     , (Ref.snocTape X₀ (proj₁ (proj₂ prev)) dxₘ , proj₂ (proj₂ prev))

  ⟦_⟧ᴳᴹ : ∀ {U V} → Σˢ U V → UF.⟦ U ⟧ₒ → UF.⟦ V ⟧ₒ
  ⟦ inj₁ g ⟧ᴳᴹ             = TO.⟦ g ⟧ᴳ
  ⟦ inj₂ (scan n step) ⟧ᴳᴹ = scanTapeM n step
  ⟦ inj₂ (scanRev n r) ⟧ᴳᴹ = scanRevTapeM n r

  evalS : ∀ {U V} → (U FS.⇒ V) → UF.⟦ U ⟧ₒ → UF.⟦ V ⟧ₒ
  evalS {U} f x = SCode.toS (SCode.Correct.Sem ⟦_⟧ᴳᴹ (cseC (emit f)) (SCode.fromS U x))

  liftL : ∀ {A B} → A L.⇒ B → A F.⇒ B
  liftL = SubL.⟪ (λ g → F.gen (inj₂ (inj₁ g))) ⟫

  Z : Prod
  Z = ι 3

  steps : ℕ
  steps = 4

  Q X S A : Obj
  Q = Tsr Z f64
  X = Tsr Z f64
  S = Tsr Z f64 × Tsr Z f64
  A = Q × (Tape steps X × S)

  -- step : Q × (X × (h , c)) ⇒Full (h' , c')
  step : (Q × (X × S)) F.⇒ S
  step = liftL (fun₂ λ p xs →
    let x = fst xs
        h = fst (snd xs)
        c = snd (snd xs)
        h′ = map₂ id′ id′ (λ u v →
               let open Surface.Linalg.Float f64 tt in sin u + (lit 1 / lit 2) * v)
               (map₂ id′ id′ (λ a b →
                 let open Surface.Linalg.Float f64 tt in a + b)
                 (map₂ id′ id′ (λ a b →
                   let open Surface.Linalg.Float f64 tt in a * b) p h)
                 x)
               c
        c′ = map₂ id′ id′ (λ a b →
               let open Surface.Linalg.Float f64 tt in (lit 7 / lit 10) * a + (lit 3 / lit 10) * b)
               c h
    in (h′ ,ₜ c′))

  -- loss : Tape (suc steps) S ⇒Full Tsr 𝟏 f64
  -- ∑_{k,i} (0.5 * h[k,i]² + 0.25 * c[k,i] * h[k,i])
  loss : Tape (suc steps) S F.⇒ Tsr 𝟏 f64
  loss = liftL (fun₁ λ tape →
    let ht = fst tape
        ct = snd tape
        term = map₂ id′ id′ (λ h c →
                 let open Surface.Linalg.Float f64 tt in
                 (lit 1 / lit 2) * (h * h) + (lit 1 / lit 4) * (c * h))
                 ht ct
    in sum[ unit {ι (suc steps) ⊗ Z} ] term)

  -- Composed Σˢ program: loss ∘ scan steps step
  prog : A FS.⇒ Tsr 𝟏 f64
  prog = embedFull loss FS.∘ FS.gen (inj₂ (scan steps step))

  one : 𝟙 FS.⇒ Tsr 𝟏 f64
  one = embedFull (liftL (L.gen (map f64 [] (B.gen (inj₁ (const f64 1))))))

  -- Compile-time guarantee that `gradᵉ one prog` succeeds (no silent fallback).
  gradOk : ∃ λ g → gradᵉ one prog ≡ just g
  gradOk = _ , refl

  gradProg : A FS.⇒ A
  gradProg = proj₁ gradOk

  ----------------------------------------------------------------------
  -- Deterministic inputs (matching test/scan.py)

  pIn : P Z → Float
  pIn i = (Fl.fromℕ (toℕ i) Fl.+ 1.0) Fl.* 0.4

  xsIn : P (ι steps ⊗ Z) → Float
  xsIn (k , i) = (Fl.fromℕ (toℕ k) Fl.* 0.15 Fl.- 0.2) Fl.* (Fl.fromℕ (toℕ i) Fl.+ 1.0)

  h0In : P Z → Float
  h0In i = (Fl.fromℕ (toℕ i) Fl.* 0.3) Fl.+ 0.2

  c0In : P Z → Float
  c0In i = (Fl.fromℕ (toℕ i) Fl.* 0.2) Fl.- 0.1

  showT : ∀ {W} → (P W → Float) → String
  showT {W} t =
    intersperse " " (List.map (λ k → Fl.show (t (fromFin ⌜ W ⌝ k))) (allFin (size ⌜ W ⌝)))

  valOut  = evalS prog     (pIn , (xsIn , (h0In , c0In)))
  gradOut = evalS gradProg (pIn , (xsIn , (h0In , c0In)))

  dpOut  = proj₁ gradOut
  dxsOut = proj₁ (proj₂ gradOut)
  dh0Out = proj₁ (proj₂ (proj₂ gradOut))
  dc0Out = proj₂ (proj₂ (proj₂ gradOut))

mlir : String
mlir = E.render
  ( E.kernelCode "scan_prog"      A (Tsr 𝟏 f64) (cseC (emit prog))
  ∷ E.kernelCode "scan_prog_grad" A A           (cseC (emit gradProg))
  ∷ [])

expected : String
expected = unlines
  ( ("scan_prog "        <> showT valOut)
  ∷ ("scan_prog_grad_p " <> showT dpOut)
  ∷ ("scan_prog_grad_x " <> showT dxsOut)
  ∷ ("scan_prog_grad_h " <> showT dh0Out)
  ∷ ("scan_prog_grad_c " <> showT dc0Out)
  ∷ []) <> "\n"
