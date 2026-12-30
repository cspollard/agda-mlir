{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The named-variable front end for effectful programs (Syntax.Prog).
--
-- Programs are written in Agda's do notation, which needs no instances
-- (it desugars to the _>>=_ and _>>_ in scope).  Each step binds its
-- result to a name, as let′ does for pure terms (Syntax.Term):
--
--   prog = compileᴾ do
--     x ← withFile "x.csv" read λ f → readT f S s
--     y ← value (map₁ id′ (λ a → a * a) x)
--     for 3 y λ i acc → do
--       printT stdout acc
--       return acc
--
-- The pure parts are terms (Tm, here over Σ), so they use the same
-- names.  Files are named too: withFile's body gets the file as a
-- name usable in every nested scope (de Bruijn underneath: the file
-- opened with H files open is index K ∸ suc H with K open).
--
-- Underneath, `Pg H Γ B` is Prog with contexts Cx in place of objects,
-- and compileᴾ : Pg H Γ B → Prog H ⟪ Γ ⟫ B is structural, the pure
-- parts compiled by Syntax.Term's compile (so a `value e` is computed
-- once: Prog's share).  It is correct: Syntax.Prog.Term.Sound.
--
-- As in Syntax.Term, a name is usable only where the context's spine
-- is closed, as it is in programs built from ε.  A helper generic in
-- its context Γ cannot use the names it binds (the offsets do not
-- compute); such helpers are written with `var here` (see readFrom).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Prog.Term (Σ : Sig) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.Unit.Base using (⊤)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _<ᵇ_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj; 𝟙; _×_; ‵_; tensor; scalar; Scalar)
open import Linear.Prod using (Prod; ι; _⊗_)
open import Syntax.Term Σ
import Syntax.Prog Σ as Pr
open Pr public using (Out; stdout; stderr; file; Mode; read; write; append; Index; Bit)
open Pr using (Cmd)

private
  variable
    H : ℕ
    Γ : Cx
    A B X Y : Obj

------------------------------------------------------------------------
-- Programs over named contexts

data Pg : ℕ → Cx → Obj → Set where
  retᵖ   : Tm Γ B → Pg H Γ B
  callᵖ  : Cmd H X Y → Tm Γ X → Pg H (Γ ▸ Y) B → Pg H Γ B
  forᵖ   : ℕ → Tm Γ X → Pg H (Γ ▸ Index ▸ X) X → Pg H (Γ ▸ X) B → Pg H Γ B
  ifᵖ    : Tm Γ Bit → Pg H Γ Y → Pg H Γ Y → Pg H (Γ ▸ Y) B → Pg H Γ B
  whileᵖ : Tm Γ X → Tm (Γ ▸ X) Bit → Pg H (Γ ▸ X) X → Pg H (Γ ▸ X) B → Pg H Γ B
  fileᵖ  : String → Mode → Pg (suc H) Γ Y → Pg H (Γ ▸ Y) B → Pg H Γ B
  shareᵖ  : Tm Γ X → Pg H (Γ ▸ X) B → Pg H Γ B
  parForᵖ : (n : ℕ) (S : Prod) (s : Scalar) → Tm (Γ ▸ Index) (‵ tensor S s) →
            Pg H (Γ ▸ ‵ tensor (ι n ⊗ S) s) B → Pg H Γ B

compileᴾ : Pg H Γ B → Pr.Prog H ⟪ Γ ⟫ B
compileᴾ (retᵖ t)           = Pr.ret (compile t)
compileᴾ (callᵖ c a k)      = Pr.call c (compile a) (compileᴾ k)
compileᴾ (forᵖ n i b k)     = Pr.for n (compile i) (compileᴾ b) (compileᴾ k)
compileᴾ (ifᵖ c t e k)      = Pr.if (compile c) (compileᴾ t) (compileᴾ e) (compileᴾ k)
compileᴾ (whileᵖ i c b k)   = Pr.while (compile i) (compile c) (compileᴾ b) (compileᴾ k)
compileᴾ (fileᵖ p m b k)    = Pr.withFile p m (compileᴾ b) (compileᴾ k)
compileᴾ (shareᵖ e k)       = Pr.share (compile e) (compileᴾ k)
compileᴾ (parForᵖ n S s b k) = Pr.parFor n S s (compile b) (compileᴾ k)

------------------------------------------------------------------------
-- Renaming, and a program used as a step

renameᴾ : ∀ {H Γ Δ B} → Ren Γ Δ → Pg H Γ B → Pg H Δ B
renameᴾ ρ (retᵖ t)         = retᵖ (rename ρ t)
renameᴾ ρ (callᵖ c a k)    = callᵖ c (rename ρ a) (renameᴾ (ext ρ) k)
renameᴾ ρ (forᵖ n i b k)   = forᵖ n (rename ρ i) (renameᴾ (ext (ext ρ)) b) (renameᴾ (ext ρ) k)
renameᴾ ρ (ifᵖ c t e k)    = ifᵖ (rename ρ c) (renameᴾ ρ t) (renameᴾ ρ e) (renameᴾ (ext ρ) k)
renameᴾ ρ (whileᵖ i c b k) = whileᵖ (rename ρ i) (rename (ext ρ) c) (renameᴾ (ext ρ) b) (renameᴾ (ext ρ) k)
renameᴾ ρ (fileᵖ p m b k)  = fileᵖ p m (renameᴾ ρ b) (renameᴾ (ext ρ) k)
renameᴾ ρ (shareᵖ e k)     = shareᵖ (rename ρ e) (renameᴾ (ext ρ) k)
renameᴾ ρ (parForᵖ n S s b k) = parForᵖ n S s (rename (ext ρ) b) (renameᴾ (ext ρ) k)

-- Run p, then k with p's result: at each final `retᵖ t` of p (in an
-- extension Γ′ of Γ, reached by ρ), the value t is shared and k runs
-- in Γ′ (only the continuations of p are followed; loop and branch
-- bodies return to their step).
private
  bindᴾ : ∀ {H Γ₀ Γ Y B} → Ren Γ₀ Γ → Pg H Γ Y → Pg H (Γ₀ ▸ Y) B → Pg H Γ B
  bindᴾ ρ (retᵖ t)         q = shareᵖ t (renameᴾ (ext ρ) q)
  bindᴾ ρ (callᵖ c a k)    q = callᵖ c a (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (forᵖ n i b k)   q = forᵖ n i b (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (ifᵖ c t e k)    q = ifᵖ c t e (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (whileᵖ i c b k) q = whileᵖ i c b (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (fileᵖ p m b k)  q = fileᵖ p m b (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (shareᵖ e k)     q = shareᵖ e (bindᴾ (λ v → there (ρ v)) k q)
  bindᴾ ρ (parForᵖ n S s b k) q = parForᵖ n S s b (bindᴾ (λ v → there (ρ v)) k q)

------------------------------------------------------------------------
-- Steps: each binds its result, in do notation

-- A step returning a Y: given what follows (in the context extended
-- by the result), the program.
record Step (H : ℕ) (Γ : Cx) (Y : Obj) : Set where
  constructor step
  field run : ∀ {B} → Pg H (Γ ▸ Y) B → Pg H Γ B
open Step

infixl 1 _>>=_ _>>_

_>>=_ : Step H Γ Y → (Var (Γ ▸ Y) Y → Pg H (Γ ▸ Y) B) → Pg H Γ B
_>>=_ {Γ = Γ} {Y = Y} s k = run s (k (λ {Δ} {ok} → bound {Γ} {Y} {Δ} {ok}))

-- A step whose result is not named (typically 𝟙).
_>>_ : Step H Γ Y → Pg H (Γ ▸ Y) B → Pg H Γ B
s >> k = run s k

return : Tm Γ B → Pg H Γ B
return = retᵖ

skip : Pg H Γ 𝟙
skip = retᵖ ⟨⟩

-- A sub-program as a step: x ← block (do …) names its result.
block : Pg H Γ Y → Step H Γ Y
block p = step (bindᴾ (λ v → v) p)

-- A pure value, computed once and named.
value : Tm Γ X → Step H Γ X
value e = step (shareᵖ e)

------------------------------------------------------------------------
-- Files, by name

-- The file opened when H files were open, among K open files.
FileVar : ℕ → Set
FileVar H = ∀ {K} .{ok : True (H <ᵇ K)} → Fin K

private
  fileAt : (k K : ℕ) → .(True (k <ᵇ K)) → Fin K
  fileAt zero    (suc K) _ = zero
  fileAt (suc k) (suc K) p = suc (fileAt k K p)

  <ᵇ-suc : ∀ n → True (n <ᵇ suc n)
  <ᵇ-suc zero    = _
  <ᵇ-suc (suc n) = <ᵇ-suc n

  <ᵇ-weaken : ∀ j K → True (j <ᵇ K) → True (j <ᵇ suc K)
  <ᵇ-weaken zero    K       _ = _
  <ᵇ-weaken (suc j) (suc K) p = <ᵇ-weaken j K p

  -- K ∸ H < suc K, for all H.
  ∸-<ᵇ : ∀ K H → True ((K ∸ H) <ᵇ suc K)
  ∸-<ᵇ K       zero    = <ᵇ-suc K
  ∸-<ᵇ zero    (suc H) = _
  ∸-<ᵇ (suc K) (suc H) = <ᵇ-weaken (K ∸ H) (suc K) (∸-<ᵇ K H)

  -- K ∸ suc H < K, for K ≥ 1 (so whenever H < K).
  offset : ∀ H K → .(True (H <ᵇ K)) → True ((K ∸ suc H) <ᵇ K)
  offset H (suc K) _ = ∸-<ᵇ K H

  opened : ∀ H → FileVar H
  opened H {K} {ok} = fileAt (K ∸ suc H) K (offset H K ok)

-- Open a file for the body, which names it.
withFile : String → Mode → (FileVar H → Pg (suc H) Γ Y) → Step H Γ Y
withFile {H = H} p m b = step (fileᵖ p m (b (λ {K} {ok} → opened H {K} {ok})))

------------------------------------------------------------------------
-- Commands

puts : Out H → String → Step H Γ 𝟙
puts o s = step (callᵖ (Pr.puts o s) ⟨⟩)

print : ∀ {s} → Out H → Tm Γ (‵ scalar s) → Step H Γ 𝟙
print {s = s} o t = step (callᵖ (Pr.print o s) t)

printT : ∀ {S s} → Out H → Tm Γ (‵ tensor S s) → Step H Γ 𝟙
printT {S = S} {s} o t = step (callᵖ (Pr.printT o S s) t)

readT : Fin H → ∀ S s → Step H Γ (‵ tensor S s)
readT j S s = step (callᵖ (Pr.readT j S s) ⟨⟩)

------------------------------------------------------------------------
-- Control

-- n iterations from init; the body names the iteration and the state.
for : ℕ → Tm Γ X →
      (Var (Γ ▸ Index) Index → Var (Γ ▸ Index ▸ X) X → Pg H (Γ ▸ Index ▸ X) X) →
      Step H Γ X
for {Γ = Γ} {X = X} n i b =
  step (forᵖ n i (b (λ {Δ} {ok} → bound {Γ} {Index} {Δ} {ok})
                    (λ {Δ} {ok} → bound {Γ ▸ Index} {X} {Δ} {ok})))

-- While the condition holds of the state, run the body.
while : Tm Γ X → (Var (Γ ▸ X) X → Tm (Γ ▸ X) Bit) →
        (Var (Γ ▸ X) X → Pg H (Γ ▸ X) X) → Step H Γ X
while {Γ = Γ} {X = X} i c b =
  step (whileᵖ i (c (λ {Δ} {ok} → bound {Γ} {X} {Δ} {ok}))
                 (b (λ {Δ} {ok} → bound {Γ} {X} {Δ} {ok})))

if_then_else_ : Tm Γ Bit → Pg H Γ Y → Pg H Γ Y → Step H Γ Y
if c then t else e = step (ifᵖ c t e)

-- Embarrassingly parallel pure loop over n indices; emits scf.forall.
parFor : (n : ℕ) (S : Prod) (s : Scalar) →
         (Var (Γ ▸ Index) Index → Tm (Γ ▸ Index) (‵ tensor S s)) →
         Step H Γ (‵ tensor (ι n ⊗ S) s)
parFor {Γ = Γ} n S s b =
  step (parForᵖ n S s (b (λ {Δ} {ok} → bound {Γ} {Index} {Δ} {ok})))

------------------------------------------------------------------------
-- Helpers generic in the context (so with `var here`, not names)

-- Read a whole tensor from a file.
readFrom : String → ∀ S s → Step H Γ (‵ tensor S s)
readFrom p S s = step (fileᵖ p read (callᵖ (Pr.readT zero S s) ⟨⟩ (retᵖ (var here))))

-- Write a tensor to a file.
writeTo : ∀ {S s} → String → Tm Γ (‵ tensor S s) → Step H Γ 𝟙
writeTo {S = S} {s} p t =
  step (fileᵖ p write (callᵖ (Pr.printT (file zero) S s) t (retᵖ ⟨⟩)))

------------------------------------------------------------------------
-- Objects of tensors, one file each

-- A name for each tensor of an object (no scalar leaves).
Names : Obj → Set
Names 𝟙              = ⊤
Names (‵ scalar _)   = ⊥
Names (‵ tensor _ _) = String
Names (A × B)        = Names A ∧ Names B

-- The names, in order.
names : ∀ A → Names A → List String
names 𝟙              _       = []
names (‵ scalar _)   ()
names (‵ tensor _ _) n       = n ∷ []
names (A × B)        (m , n) = names A m ++ names B n

private
  wk : ∀ {Γ C} → Ren Γ (Γ ▸ C)
  wk v = there v

-- Read an object, each tensor from the file its name gives (by f).
readAll : (String → String) → ∀ A → Names A → Step H Γ A
readAll f 𝟙              _       = value ⟨⟩
readAll f (‵ scalar _)   ()
readAll f (‵ tensor S s) n       = readFrom (f n) S s
readAll f (A × B)        (m , n) = step λ k →
  run (readAll f A m) (run (readAll f B n)
    (shareᵖ (var (there here) , var here) (renameᴾ (ext (λ v → wk (wk v))) k)))

-- Write an object, each tensor to the file its name gives (by f).
writeAll : (String → String) → ∀ A → Names A → Tm Γ A → Step H Γ 𝟙
writeAll f 𝟙              _       t = value ⟨⟩
writeAll f (‵ scalar _)   ()      t
writeAll f (‵ tensor S s) n       t = writeTo (f n) t
writeAll f (A × B)        (m , n) t = step λ k →
  run (writeAll f A m (fst t)) (run (writeAll f B n (rename wk (snd t))) (renameᴾ (ext wk) k))
