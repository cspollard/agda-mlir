{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stratified bounded `scan n` signature over `Signature.Full`
-- (PLAN.md §4.1).
--
-- Mirrors the stratification of `Signature.Linalg` over `Body`:
-- `Scan` is a plain first-order `Sig` whose generators carry step
-- morphisms in `Signature.Full.Σ`, forming
--
--   Σˢ = Signature.Full.Σ ⊕ Scan
--
-- without making `Syntax.Sig` or `Syntax.Free` higher-order.
--
-- `Tape n A` lifts an arbitrary object `A : Obj` to a static-length
-- trajectory tape by prepending axis `ι n` to every leaf:
--
--   Tape n 𝟙              = 𝟙
--   Tape n (‵ scalar s)   = ‵ tensor (ι n) s
--   Tape n (‵ tensor Z s) = ‵ tensor (ι n ⊗ Z) s
--   Tape n (A × B)        = Tape n A × Tape n B
--
-- Generators:
--   `scan n step`    : Q × (Tape n X × S) ⇒ Tape (suc n) S
--                      iterates `step : Q × (X × S) ⇒Full S` n times,
--                      storing `s₀` at slot 0 and `s_{k+1}` at slot k+1.
--   `scanRev n r`    : (Q × (Tape n X × Tape (suc n) S)) × Tape (suc n) S
--                      ⇒ Q × (Tape n X × S)
--                      tape-based reverse sweep running backward from
--                      step n - 1 down to 0, accumulating parameter
--                      cotangents in Q, writing per-step input cotangents
--                      to Tape n X, and propagating state cotangents in S.
------------------------------------------------------------------------

module Signature.Scan where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (if_then_else_)
open import Data.Fin.Base as Fin using (Fin; zero; suc; fromℕ; inject₁; toℕ)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_)
open import Data.Nat.Properties as ℕ using ()
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.String.Base as String using (String) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Syntax.Ty using (Scalar; Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; All; ⟨⟩; _,_; fst; snd; leaves)
open import Syntax.Sig using (Sig; _⊕_)
open import Syntax.DecEq using (Dec₂; Same; agreed; ⌊_⌋; _≟ᴼ_; unpack)
open import Linear.Index using (Prod; P; ι; _⊗_)
open import Linear.Prod using (dimsᴾ)
open import Signature.Arith using (isFloat; literal)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Full as Full using (Σ; printΣ; eqΣ)
open import Codegen.Block Σ using (ε; ext)
open import Signature.DecEq using (eq⊕)
import Syntax.Free Σ as F
import Syntax.Free.DecEq Σ eqΣ as FDec
import Codegen.Emit as CE
open CE using (PrintGen; _⊕ᴱ_; Names; names; freshNames; showScalar; showTy; commaSep)
import Codegen.Functor Σ as FF
open import Codegen.CSE Σ eqΣ using (cseC)

------------------------------------------------------------------------
-- Trajectory tape object constructor

TapeTy : ℕ → Ty → Ty
TapeTy n (scalar s)   = tensor (ι n) s
TapeTy n (tensor Z s) = tensor (ι n ⊗ Z) s

Tape : ℕ → Obj → Obj
Tape n 𝟙       = 𝟙
Tape n (‵ t)   = ‵ TapeTy n t
Tape n (A × B) = Tape n A × Tape n B

------------------------------------------------------------------------
-- Scan signature and extended full signature Σˢ = Full ⊕ Scan

data Scan : Sig where
  scan    : (n : ℕ) {Q X S : Obj} →
            (Q × (X × S) F.⇒ S) →
            Scan (Q × (Tape n X × S)) (Tape (suc n) S)
  scanRev : (n : ℕ) {Q X S : Obj} →
            (((Q × (X × S)) × S) F.⇒ (Q × (X × S))) →
            Scan ((Q × (Tape n X × Tape (suc n) S)) × Tape (suc n) S) (Q × (Tape n X × S))

Σˢ : Sig
Σˢ = Σ ⊕ Scan

import Syntax.Free Σˢ as FS
import Syntax.Free.Subst Σ Σˢ as SubF

-- Embed any `Signature.Full` morphism into `Σˢ`.
embedFull : ∀ {A B} → (A F.⇒ B) → (A FS.⇒ B)
embedFull = SubF.⟪ (λ g → FS.gen (inj₁ g)) ⟫

------------------------------------------------------------------------
-- Reference semantics (over any RawSemiring)

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ)
  (ops : RealOps R) (cops : CmpOps R) where

  open import Semantics.Reference R using (⟦_⟧ᵀ; Car; RefCC)
  import Signature.Real
  import Signature.Cmp
  import Signature.Linalg
  import Signature.Iota
  open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ; module Interpret)
  import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ as Uˢ

  private
    module RawS s = RawSemiring (R s)
    module BodyR  = Signature.Real.Reference R ops
    module CmpR   = Signature.Cmp.Reference R cops
    module LinR   = Signature.Linalg.Reference R ops
    module IotaR  = Signature.Iota.Reference R (RealOps.bits ops)

  ⟦_⟧ᴳᶠ : Gens
  ⟦ inj₁ (inj₁ g) ⟧ᴳᶠ = BodyR.⟦ g ⟧ᴳ
  ⟦ inj₁ (inj₂ g) ⟧ᴳᶠ = CmpR.⟦ g ⟧ᴳ
  ⟦ inj₂ (inj₁ g) ⟧ᴳᶠ = LinR.⟦ g ⟧ᴳ
  ⟦ inj₂ (inj₂ g) ⟧ᴳᶠ = IotaR.⟦ g ⟧ᴳ

  open Interpret ⟦_⟧ᴳᶠ using () renaming (⟦_⟧ to ⟦_⟧ᶠ)

  -- Pointwise zero and addition on `⟦ A ⟧ₒ`.
  zeroT : ∀ t → ⟦ t ⟧ᵀ
  zeroT (scalar s)   = RawS.0# s
  zeroT (tensor Z s) = λ _ → RawS.0# s

  plusT : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ
  plusT (scalar s)   x y = RawS._+_ s x y
  plusT (tensor Z s) x y = λ z → RawS._+_ s (x z) (y z)

  zeroO : ∀ A → ⟦ A ⟧ₒ
  zeroO 𝟙       = tt
  zeroO (‵ t)   = zeroT t
  zeroO (A × B) = zeroO A , zeroO B

  plusO : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ
  plusO 𝟙       _         _         = tt
  plusO (‵ t)   x         y         = plusT t x y
  plusO (A × B) (a₁ , b₁) (a₂ , b₂) = plusO A a₁ a₂ , plusO B b₁ b₂

  -- Indexing and constructing tapes for arbitrary objects.
  atTapeT : ∀ {n} t → ⟦ TapeTy n t ⟧ᵀ → Fin n → ⟦ t ⟧ᵀ
  atTapeT (scalar s)   t i = t i
  atTapeT (tensor Z s) t i = λ z → t (i , z)

  atTape : ∀ {n} A → ⟦ Tape n A ⟧ₒ → Fin n → ⟦ A ⟧ₒ
  atTape 𝟙       _       _ = tt
  atTape (‵ t)   x       i = atTapeT t x i
  atTape (A × B) (a , b) i = atTape A a i , atTape B b i

  mkTapeT : ∀ {n} t → (Fin n → ⟦ t ⟧ᵀ) → ⟦ TapeTy n t ⟧ᵀ
  mkTapeT (scalar s)   f i       = f i
  mkTapeT (tensor Z s) f (i , z) = f i z

  mkTape : ∀ {n} A → (Fin n → ⟦ A ⟧ₒ) → ⟦ Tape n A ⟧ₒ
  mkTape 𝟙       _ = tt
  mkTape (‵ t)   f = mkTapeT t f
  mkTape (A × B) f = mkTape A (λ i → proj₁ (f i)) , mkTape B (λ i → proj₂ (f i))

  tailTape : ∀ {m} A → ⟦ Tape (suc m) A ⟧ₒ → ⟦ Tape m A ⟧ₒ
  tailTape 𝟙       _       = tt
  tailTape (‵ t)   x       = mkTapeT t (λ j → atTapeT t x (inject₁ j))
  tailTape (A × B) (a , b) = tailTape A a , tailTape B b

  headLastTape : ∀ {m} A → ⟦ Tape (suc m) A ⟧ₒ → ⟦ A ⟧ₒ
  headLastTape {m} A t = atTape A t (fromℕ m)

  snocFin : ∀ {a} {B : Set a} {m} → (Fin m → B) → B → Fin (suc m) → B
  snocFin {m = zero}  _ x Fin.zero    = x
  snocFin {m = suc _} f _ Fin.zero    = f Fin.zero
  snocFin {m = suc _} f x (Fin.suc i) = snocFin (λ j → f (Fin.suc j)) x i

  snocTape : ∀ {m} A → ⟦ Tape m A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ Tape (suc m) A ⟧ₒ
  snocTape 𝟙       _         _         = tt
  snocTape (‵ t)   t′        x         = mkTapeT t (snocFin (atTapeT t t′) x)
  snocTape (A × B) (t₁ , t₂) (x₁ , x₂) = snocTape A t₁ x₁ , snocTape B t₂ x₂

  addLastT : ∀ {m} t → ⟦ TapeTy (suc m) t ⟧ᵀ → ⟦ t ⟧ᵀ → ⟦ TapeTy (suc m) t ⟧ᵀ
  addLastT {zero}  (scalar s)   t ds Fin.zero    = RawS._+_ s (t Fin.zero) ds
  addLastT {suc m} (scalar s)   t ds Fin.zero    = t Fin.zero
  addLastT {suc m} (scalar s)   t ds (Fin.suc j) = addLastT {m} (scalar s) (λ j′ → t (Fin.suc j′)) ds j
  addLastT {zero}  (tensor Z s) t ds (Fin.zero  , z) = RawS._+_ s (t (Fin.zero , z)) (ds z)
  addLastT {suc m} (tensor Z s) t ds (Fin.zero  , z) = t (Fin.zero , z)
  addLastT {suc m} (tensor Z s) t ds (Fin.suc j , z) =
    addLastT {m} (tensor Z s) (λ { (j′ , z′) → t (Fin.suc j′ , z′) }) ds (j , z)

  addLastO : ∀ {m} A → ⟦ Tape (suc m) A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ Tape (suc m) A ⟧ₒ
  addLastO 𝟙       _       _         = tt
  addLastO (‵ t)   x       d         = addLastT t x d
  addLastO (A × B) (a , b) (da , db) = addLastO A a da , addLastO B b db

  -- Snoc-based forward tape builder: slot 0 = s₀, slot (k + 1) = step(p, xs[k], s_k).
  scanTape : ∀ {Q X S} → (n : ℕ) → (Q × (X × S) F.⇒ S) →
             ⟦ Q ⟧ₒ ∧ₚ (⟦ Tape n X ⟧ₒ ∧ₚ ⟦ S ⟧ₒ) → ⟦ Tape (suc n) S ⟧ₒ
  scanTape {S = S} zero    step (p , xs , s₀) = mkTape S (λ _ → s₀)
  scanTape {X = X} {S = S} (suc m) step (p , xs , s₀) =
    let prev = scanTape m step (p , tailTape X xs , s₀)
        sₘ   = headLastTape S prev
        xₘ   = headLastTape X xs
        sNext = ⟦ step ⟧ᶠ (p , (xₘ , sₘ))
    in snocTape S prev sNext

  -- Tape-based reverse scan: sweeps backward from m = n - 1 down to 0.
  scanRevTape : ∀ {Q X S} → (n : ℕ) → (((Q × (X × S)) × S) F.⇒ (Q × (X × S))) →
                (⟦ Q ⟧ₒ ∧ₚ (⟦ Tape n X ⟧ₒ ∧ₚ ⟦ Tape (suc n) S ⟧ₒ)) ∧ₚ ⟦ Tape (suc n) S ⟧ₒ →
                ⟦ Q ⟧ₒ ∧ₚ (⟦ Tape n X ⟧ₒ ∧ₚ ⟦ S ⟧ₒ)
  scanRevTape {Q} {X} {S} zero r ((p , xs , tape) , dtape) =
    zeroO Q , (mkTape X (λ ()) , atTape S dtape Fin.zero)
  scanRevTape {Q} {X} {S} (suc m) r ((p , xs , tape) , dtape) =
    let sₘ     = atTape S tape (inject₁ (fromℕ m))
        xₘ     = headLastTape X xs
        bLast  = headLastTape S dtape
        res    = ⟦ r ⟧ᶠ (((p , (xₘ , sₘ)) , bLast))
        dpₘ    = proj₁ res
        dxₘ    = proj₁ (proj₂ res)
        dsₘ    = proj₂ (proj₂ res)
        dtape′ = addLastO S (tailTape S dtape) dsₘ
        prev   = scanRevTape m r ((p , tailTape X xs , tailTape S tape) , dtape′)
    in plusO Q (proj₁ prev) dpₘ
     , (snocTape X (proj₁ (proj₂ prev)) dxₘ , proj₂ (proj₂ prev))

  ⟦_⟧ᴳˢ : Uˢ.Gens
  ⟦ inj₁ g ⟧ᴳˢ = ⟦ g ⟧ᴳᶠ
  ⟦ inj₂ (scan n step) ⟧ᴳˢ    = scanTape n step
  ⟦ inj₂ (scanRev n r) ⟧ᴳˢ    = scanRevTape n r

------------------------------------------------------------------------
-- MLIR printer for Scan (inline scf.for with iter_args)

private
  module FE = CE.Emit printΣ

  zerosOf : List ℕ → List String
  zerosOf = List.map (λ _ → "0")

  onesOf : List ℕ → List String
  onesOf = List.map (λ _ → "1")

  indent : List String → List String
  indent = List.map ("  " <>_)

  joinZip : String → List String → List String → List String
  joinZip sep (a ∷ as) (b ∷ bs) = (a <> sep <> b) ∷ joinZip sep as bs
  joinZip _   _        _        = []

  firstOr : String → List String → String
  firstOr d []      = d
  firstOr _ (x ∷ _) = x

  -- Emit empty tape tensor(s) for `Tape n A`.
  emitEmptyTape : ∀ n A → Names (Tape n A) → List String
  emitEmptyTape n 𝟙       ⟨⟩      = []
  emitEmptyTape n (‵ t)   (‵ nm)  = (nm <> " = tensor.empty() : " <> showTy (TapeTy n t)) ∷ []
  emitEmptyTape n (A × B) (a , b) = emitEmptyTape n A a ++ emitEmptyTape n B b

  -- Emit zero constants/tensors for an arbitrary object A.
  emitZeroLeaf : String → Ty → List String
  emitZeroLeaf nm (scalar s) =
    (nm <> " = arith.constant " <> literal s 0 <> " : " <> showScalar s) ∷ []
  emitZeroLeaf nm (tensor Z s) =
    let ty = showTy (tensor Z s)
        sc = showScalar s
    in (nm <> "_z = arith.constant " <> literal s 0 <> " : " <> sc)
       ∷ (nm <> "_e = tensor.empty() : " <> ty)
       ∷ (nm <> " = linalg.fill ins(" <> nm <> "_z : " <> sc <> ") outs(" <> nm <> "_e : " <> ty <> ") -> " <> ty)
       ∷ []

  emitZeroObj : ∀ A → Names A → List String
  emitZeroObj 𝟙       ⟨⟩      = []
  emitZeroObj (‵ t)   (‵ nm)  = emitZeroLeaf nm t
  emitZeroObj (A × B) (a , b) = emitZeroObj A a ++ emitZeroObj B b

  -- Emit pointwise addition of two objects of type A.
  emitAddLeaf : String → String → String → Ty → List String
  emitAddLeaf out a b (scalar s) =
    let op = if isFloat s then "arith.addf" else "arith.addi"
    in (out <> " = " <> op <> " " <> a <> ", " <> b <> " : " <> showScalar s) ∷ []
  emitAddLeaf out a b (tensor Z s) =
    let ty = showTy (tensor Z s)
    in (out <> "_e = tensor.empty() : " <> ty)
       ∷ (out <> " = linalg.add ins(" <> a <> ", " <> b <> " : " <> ty <> ", " <> ty <> ") outs(" <> out <> "_e : " <> ty <> ") -> " <> ty)
       ∷ []

  emitAddObj : ∀ A → Names A → Names A → Names A → List String
  emitAddObj 𝟙       ⟨⟩        ⟨⟩        ⟨⟩        = []
  emitAddObj (‵ t)   (‵ o)     (‵ a)     (‵ b)     = emitAddLeaf o a b t
  emitAddObj (A × B) (o₁ , o₂) (a₁ , a₂) (b₁ , b₂) = emitAddObj A o₁ a₁ b₁ ++ emitAddObj B o₂ a₂ b₂

  -- Extract slice at `idx` along dim 0 from `Tape n A` into `A`.
  emitExtractLeaf : String → String → String → ℕ → Ty → String
  emitExtractLeaf dst src idx n (scalar s) =
    dst <> " = tensor.extract " <> src <> "[" <> idx <> "] : " <> showTy (TapeTy n (scalar s))
  emitExtractLeaf dst src idx n (tensor Z s) =
    let dz     = dimsᴾ Z
        tapeTy = showTy (TapeTy n (tensor Z s))
        stTy   = showTy (tensor Z s)
        offs   = commaSep (idx ∷ zerosOf dz)
        sizes  = commaSep ("1" ∷ List.map show dz)
        strds  = commaSep ("1" ∷ onesOf dz)
    in dst <> " = tensor.extract_slice " <> src <> "[" <> offs <> "] [" <> sizes <> "] [" <> strds <> "] : "
       <> tapeTy <> " to " <> stTy

  emitExtractObj : ∀ n A → Names A → Names (Tape n A) → String → List String
  emitExtractObj n 𝟙       ⟨⟩        ⟨⟩        _   = []
  emitExtractObj n (‵ t)   (‵ d)     (‵ s)     idx = emitExtractLeaf d s idx n t ∷ []
  emitExtractObj n (A × B) (d₁ , d₂) (s₁ , s₂) idx =
    emitExtractObj n A d₁ s₁ idx ++ emitExtractObj n B d₂ s₂ idx

  -- Insert `A` into `Tape n A` at `idx` along dim 0.
  emitInsertLeaf : String → String → String → String → ℕ → Ty → String
  emitInsertLeaf dst val tape idx n (scalar s) =
    dst <> " = tensor.insert " <> val <> " into " <> tape <> "[" <> idx <> "] : " <> showTy (TapeTy n (scalar s))
  emitInsertLeaf dst val tape idx n (tensor Z s) =
    let dz     = dimsᴾ Z
        tapeTy = showTy (TapeTy n (tensor Z s))
        stTy   = showTy (tensor Z s)
        offs   = commaSep (idx ∷ zerosOf dz)
        sizes  = commaSep ("1" ∷ List.map show dz)
        strds  = commaSep ("1" ∷ onesOf dz)
    in dst <> " = tensor.insert_slice " <> val <> " into " <> tape <> "[" <> offs <> "] [" <> sizes <> "] [" <> strds <> "] : "
       <> stTy <> " into " <> tapeTy

  emitInsertObj : ∀ n A → Names (Tape n A) → Names A → Names (Tape n A) → String → List String
  emitInsertObj n 𝟙       ⟨⟩        ⟨⟩        ⟨⟩        _   = []
  emitInsertObj n (‵ t)   (‵ d)     (‵ v)     (‵ tp)    idx = emitInsertLeaf d v tp idx n t ∷ []
  emitInsertObj n (A × B) (d₁ , d₂) (v₁ , v₂) (t₁ , t₂) idx =
    emitInsertObj n A d₁ v₁ t₁ idx ++ emitInsertObj n B d₂ v₂ t₂ idx

printScan : PrintGen Scan
printScan (scan n {Q} {X} {S} step) (pNm , xsNm , s0Nm) outTapeNm =
  case names outTapeNm of λ
    { []       → []   -- S has 0 leaves: Tape (suc n) S is unit, nothing to emit.
    ; (p0 ∷ _) →
      let stEmpty   = proj₁ (freshNames (p0 <> "_te") (Tape (suc n) S) 0)
          tpInit    = proj₁ (freshNames (p0 <> "_ti") (Tape (suc n) S) 0)
          stCur     = proj₁ (freshNames (p0 <> "_sc") S 0)
          tpCur     = proj₁ (freshNames (p0 <> "_tc") (Tape (suc n) S) 0)
          stFin     = proj₁ (freshNames (p0 <> "_sf") S 0)
          xCur      = proj₁ (freshNames (p0 <> "_xk") X 0)
          tpNext    = proj₁ (freshNames (p0 <> "_tn") (Tape (suc n) S) 0)
          bodyPair  = FE.printBlockWith (p0 <> "_b") (cseC (FF.emit step)) (ext ε (pNm , xCur , stCur)) 0
          bodyLines = proj₁ bodyPair
          stNext    = proj₂ bodyPair
          c0        = p0 <> "_c0"
          c1        = p0 <> "_c1"
          cn        = p0 <> "_cn"
          iv        = p0 <> "_i"
          ip1       = p0 <> "_ip1"
          lhsNames  = names stFin ++ names outTapeNm
          curNames  = names stCur ++ names tpCur
          initNames = names s0Nm  ++ names tpInit
          nextNames = names stNext ++ names tpNext
          allTys    = List.map showTy (leaves S ++ leaves (Tape (suc n) S))
          tyList    = commaSep allTys
          iterPairs = commaSep (joinZip " = " curNames initNames)
      in (c0 <> " = arith.constant 0 : index")
         ∷ (c1 <> " = arith.constant 1 : index")
         ∷ (cn <> " = arith.constant " <> show n <> " : index")
         ∷ emitEmptyTape (suc n) S stEmpty
         ++ emitInsertObj (suc n) S tpInit s0Nm stEmpty c0
         ++ ((commaSep lhsNames <> " = scf.for " <> iv <> " = " <> c0 <> " to " <> cn <> " step " <> c1
              <> " iter_args(" <> iterPairs <> ") -> (" <> tyList <> ") {")
             ∷ indent (emitExtractObj n X xCur xsNm iv
                       ++ bodyLines
                       ++ ((ip1 <> " = arith.addi " <> iv <> ", " <> c1 <> " : index")
                           ∷ emitInsertObj (suc n) S tpNext stNext tpCur ip1
                           ++ (("scf.yield " <> commaSep nextNames <> " : " <> tyList) ∷ [])))
             ++ ("}" ∷ []))
    }
printScan (scanRev n {Q} {X} {S} r) ((pNm , xsNm , tapeNm) , dtapeNm) outNm =
  case names outNm of λ
    { []       → []   -- Q × (Tape n X × S) has 0 leaves: nothing to emit.
    ; (p0 ∷ _) →
      let apZero    = proj₁ (freshNames (p0 <> "_az") Q 0)
          dxsInit   = proj₁ (freshNames (p0 <> "_xe") (Tape n X) 0)
          asInit    = proj₁ (freshNames (p0 <> "_si") S 0)
          apCur     = proj₁ (freshNames (p0 <> "_ac") Q 0)
          dxsCur    = proj₁ (freshNames (p0 <> "_xc") (Tape n X) 0)
          asCur     = proj₁ (freshNames (p0 <> "_sc") S 0)
          skNm      = proj₁ (freshNames (p0 <> "_sk") S 0)
          xkNm      = proj₁ (freshNames (p0 <> "_xk") X 0)
          dtkNm     = proj₁ (freshNames (p0 <> "_dk") S 0)
          apNext    = proj₁ (freshNames (p0 <> "_an") Q 0)
          dxsNext   = proj₁ (freshNames (p0 <> "_xn") (Tape n X) 0)
          asNext    = proj₁ (freshNames (p0 <> "_sn") S 0)
          bodyPair  = FE.printBlockWith (p0 <> "_r") (cseC (FF.emit r)) (ext ε ((pNm , xkNm , skNm) , asCur)) 0
          bodyLines = proj₁ bodyPair
          dpStep    = fst (proj₂ bodyPair)
          dxStep    = fst (snd (proj₂ bodyPair))
          dsStep    = snd (snd (proj₂ bodyPair))
          c0        = p0 <> "_c0"
          c1        = p0 <> "_c1"
          cn        = p0 <> "_cn"
          cnm1      = p0 <> "_cnm1"
          kv        = p0 <> "_k"
          idx       = p0 <> "_idx"
          lhsNames  = names outNm
          curNames  = names apCur ++ names dxsCur ++ names asCur
          initNames = names apZero ++ names dxsInit ++ names asInit
          nextNames = names apNext ++ names dxsNext ++ names asNext
          allTys    = List.map showTy (leaves (Q × (Tape n X × S)))
          tyList    = commaSep allTys
          iterPairs = commaSep (joinZip " = " curNames initNames)
      in (c0 <> " = arith.constant 0 : index")
         ∷ (c1 <> " = arith.constant 1 : index")
         ∷ (cn <> " = arith.constant " <> show n <> " : index")
         ∷ (cnm1 <> " = arith.constant " <> show (n ∸ 1) <> " : index")
         ∷ emitZeroObj Q apZero
         ++ emitEmptyTape n X dxsInit
         ++ emitExtractObj (suc n) S asInit dtapeNm cn
         ++ ((commaSep lhsNames <> " = scf.for " <> kv <> " = " <> c0 <> " to " <> cn <> " step " <> c1
              <> " iter_args(" <> iterPairs <> ") -> (" <> tyList <> ") {")
             ∷ indent ((idx <> " = arith.subi " <> cnm1 <> ", " <> kv <> " : index")
                       ∷ emitExtractObj (suc n) S skNm tapeNm idx
                       ++ emitExtractObj n X xkNm xsNm idx
                       ++ bodyLines
                       ++ emitAddObj Q apNext apCur dpStep
                       ++ emitInsertObj n X dxsNext dxStep dxsCur idx
                       ++ emitExtractObj (suc n) S dtkNm dtapeNm idx
                       ++ emitAddObj S asNext dtkNm dsStep
                       ++ (("scf.yield " <> commaSep nextNames <> " : " <> tyList) ∷ []))
             ++ ("}" ∷ []))
    }

printΣˢ : PrintGen Σˢ
printΣˢ = printΣ ⊕ᴱ printScan

------------------------------------------------------------------------
-- Decidable syntactic equality for CSE (Codegen.CSE)

eqScan : Dec₂ Scan
eqScan (scan n {Q} {X} {S} f) (scan n′ {Q′} {X′} {S′} f′) =
  ⌊ n ℕ.≟ n′ ⌋ >>= λ { refl →
  ⌊ Q ≟ᴼ Q′ ⌋  >>= λ { refl →
  ⌊ X ≟ᴼ X′ ⌋  >>= λ { refl →
  ⌊ S ≟ᴼ S′ ⌋  >>= λ { refl →
  FDec.eqF f f′ >>= λ { (agreed _ _ e) →
    just (agreed refl refl (cong (λ g → _ , _ , scan n g) (unpack e))) } } } } }
eqScan (scanRev n {Q} {X} {S} f) (scanRev n′ {Q′} {X′} {S′} f′) =
  ⌊ n ℕ.≟ n′ ⌋ >>= λ { refl →
  ⌊ Q ≟ᴼ Q′ ⌋  >>= λ { refl →
  ⌊ X ≟ᴼ X′ ⌋  >>= λ { refl →
  ⌊ S ≟ᴼ S′ ⌋  >>= λ { refl →
  FDec.eqF f f′ >>= λ { (agreed _ _ e) →
    just (agreed refl refl (cong (λ g → _ , _ , scanRev n g) (unpack e))) } } } } }
eqScan _ _ = nothing

eqΣˢ : Dec₂ Σˢ
eqΣˢ = eq⊕ eqΣ eqScan
