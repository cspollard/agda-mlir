{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse-mode AD for full tensor programs (Signature.Full):
-- AD.Reverse instantiated with every generator's reverse derivative.
--
-- Linalg rules.  An op computing  y(t) = ⊕_{z ↦ t} b(x₁(f₁ z), …)
-- sends the output cotangent ȳ to, for each input i,
--
--   x̄ᵢ(p) = Σ_{z : fᵢ z = p} c(z) · ∂ᵢb(args z)
--
-- a mapReduce by sum over the same iteration space, written back
-- through fᵢ.  Its body is AD.Body's reverse derivative of b at the
-- scalar cotangent c(z):
--   map, sum reductions   c(z) = ȳ(g z)               (g = id for map)
--   max reductions        c(z) = ȳ(g z) · [b(args z) ≥ y(g z)],
--                         y the recomputed maximum; at ties every
--                         maximising z receives the gradient.
-- For an index map fᵢ this is a mapReduce, and the side conditions
-- are decided here.  A window read (a convolution's input, a pooling
-- window: affine fᵢ with `win`) is not an index map, so its cotangent
-- is the scatter, through fᵢ (scatterᵃ), of the tensor on Z of the
-- contributions c(z)·∂ᵢb(args z):
--
--   x̄ᵢ = scatterᵃ fᵢ (map (pre ++ all) (body's component i))
--
-- Other generators: comparisons have zero derivative; a cast between
-- floats casts the cotangent back (other casts: zero); iota is constant,
-- and so are a conversion of integers to floats (uitofpᵀ) and an
-- integer scalar as a tensor (scalarᵀ).  The data-dependent gather has
-- no rule (its adjoint would be a scatter-add through the data): it is
-- used outside differentiated code.
------------------------------------------------------------------------

module AD.Full where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_) renaming (T to True)
open import Data.List.Base using (List; _++_) renaming (_∷_ to _∷ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Linear.Index using (_⇒ⁱ_; unit; ax; _,_)
open import Linear.Index.Affine using (_⇒ᵃ_; fromⁱ; idᵃ)
import Linear.Index.Affine as Af
open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (Body; ge)
open import Signature.Cmp using (Cmp; lt; cast; castable)
open import Signature.Linalg
  using (Linalg; map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ; Maps; []; _∷_; Ins; Args; Tsr; validMapReduce)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather)
open import Signature.Full using (Σ)

import Syntax.Free Body as A
open import Syntax.Free Σ hiding (Δ)
open import Syntax.Free.Subst Body Σ using (⟪_⟫)
import AD.Body as RB

private
  variable
    X : Obj

------------------------------------------------------------------------
-- Helpers

-- A decided side condition.
check : (b : Bool) → Maybe (True b)
check true  = just tt
check false = nothing

-- Body morphisms inside Σ.
embed : ∀ {A B} → A A.⇒ B → A ⇒ B
embed = ⟪ (λ g → gen (inj₁ (inj₁ g))) ⟫

L : ∀ {A B} → Linalg A B → A ⇒ B
L l = gen (inj₂ (inj₁ l))

-- An affine map that is an index map.
toⁱ : ∀ {S T} → S ⇒ᵃ T → Maybe (S ⇒ⁱ T)
toⁱ Af.unit         = just unit
toⁱ (Af.ax a)       = just (ax a)
toⁱ (Af.win _ _ _)  = nothing
toⁱ (f Af., g)      = toⁱ f >>= λ f′ → toⁱ g >>= λ g′ → just (f′ , g′)

-- Scalar bodies.
mulᴮ : ∀ s {A} → A A.⇒ S s → A A.⇒ S s → A A.⇒ S s
mulᴮ s f g = A.gen (inj₁ (mul s)) A.∘ A.⟨ f , g ⟩

zeroᴮ : ∀ s {A} → A A.⇒ S s
zeroᴮ s = A.gen (inj₁ (const s 0)) A.∘ A.!

------------------------------------------------------------------------
-- Concatenating inputs: extra inputs (Ps) before the op's own (Ss).

_++ᵐ_ : ∀ {Z Ps Ss} → Maps Z Ps → Maps Z Ss → Maps Z (Ps ++ Ss)
[]       ++ᵐ gs = gs
(f ∷ fs) ++ᵐ gs = f ∷ (fs ++ᵐ gs)

catIns : ∀ {s Z Ps Ss} → Maps Z Ps → X ⇒ Ins Ps s → X ⇒ Ins Ss s → X ⇒ Ins (Ps ++ Ss) s
catIns []       a b = b
catIns (_ ∷ fs) a b = ⟨ π₁ ∘ a , catIns fs (π₂ ∘ a) b ⟩

splitArgs : ∀ {s Z Ps Ss} → Maps Z Ps → Args (Ps ++ Ss) s A.⇒ Args Ps s × Args Ss s
splitArgs []       = A.⟨ A.! , A.id ⟩
splitArgs (_ ∷ fs) =
  A.⟨ A.⟨ A.π₁ , A.π₁ A.∘ splitArgs fs A.∘ A.π₂ ⟩ , A.π₂ A.∘ splitArgs fs A.∘ A.π₂ ⟩

------------------------------------------------------------------------
-- Input cotangents of a linalg op with inputs Ins Ss s.
--
--   all    the op's input maps
--   pre    maps of the extra inputs (ȳ, and y for max), read via preIns
--   cB     the scalar cotangent c(z) from the extra and own arguments
--   Rb     the body's reverse derivative

module Cot {s Z Ps Ss} {X : Obj}
  (all : Maps Z Ss) (pre : Maps Z Ps) (preIns : X ⇒ Ins Ps s) (xs : X ⇒ Ins Ss s)
  (cB : Args Ps s × Args Ss s A.⇒ S s)
  (Rb : Args Ss s × S s A.⇒ Args Ss s) where

  ins : X ⇒ Ins (Ps ++ Ss) s
  ins = catIns pre preIns xs

  -- Body for the input selected by sel: its component of Rb at c(z).
  body : ∀ {Ss′} → Args Ss s A.⇒ Args Ss′ s → Args (Ps ++ Ss) s A.⇒ Args Ss′ s
  body sel = sel A.∘ Rb A.∘ A.⟨ A.π₂ , cB ⟩ A.∘ splitArgs pre

  -- The cotangent of an input read through f (m = toⁱ f, given as an
  -- argument).  Through an index map g: the mapReduce above.  Through
  -- a window (m = nothing): the body's contribution c(z)·∂ᵢb(args z)
  -- at every iteration point z, a tensor on Z (a map), summed over the
  -- fibres of f (scatterᵃ f), the adjoint of the window read.
  cotAux : ∀ {W Ss′} → Z ⇒ᵃ W → Maybe (Z ⇒ⁱ W) → Args Ss s A.⇒ Args (W ∷ˡ Ss′) s →
           Maybe (X ⇒ Tsr W s)
  cotAux {W} {Ss′} f (just g) sel =
    check (validMapReduce s sumᶜ (pre ++ᵐ all) g) >>= λ ok →
    just (L (mapReduce s sumᶜ (pre ++ᵐ all) g (A.π₁ A.∘ body {W ∷ˡ Ss′} sel) {ok}) ∘ ins)
  cotAux {W} {Ss′} f nothing sel =
    just (L (scatterᵃ s f) ∘ (L (map s (pre ++ᵐ all) (A.π₁ A.∘ body {W ∷ˡ Ss′} sel)) ∘ ins))

  cot : ∀ {W Ss′} → Z ⇒ᵃ W → Args Ss s A.⇒ Args (W ∷ˡ Ss′) s → Maybe (X ⇒ Tsr W s)
  cot f sel = cotAux f (toⁱ f) sel

  go : ∀ {Ss′} → Maps Z Ss′ → Args Ss s A.⇒ Args Ss′ s → Maybe (X ⇒ Ins Ss′ s)
  go []       sel = just !
  go {Ss′} (f ∷ fs) sel =
    cot f sel >>= λ c →
    go fs (A.π₂ A.∘ sel) >>= λ rest →
    just ⟨ c , rest ⟩

  cots : Maybe (X ⇒ Ins Ss s)
  cots = go all A.id

------------------------------------------------------------------------
-- Generators

Rᴸ : ∀ {A B} → Linalg A B → Maybe (A × B ⇒ A)
Rᴸ (map s {Z} fs b) =
  RB.Rᵒ b >>= λ Rb →
  Cot.cots fs (idᵃ Z ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb
Rᴸ (mapReduce s sumᶜ fs g b) =
  RB.Rᵒ b >>= λ Rb →
  Cot.cots fs (fromⁱ g ∷ []) ⟨ π₂ , ! ⟩ π₁ (A.π₁ A.∘ A.π₁) Rb
Rᴸ (mapReduce s maxᶜ fs g b {v}) =
  RB.Rᵒ b >>= λ Rb → check (isFloat s) >>= λ fl →
  Cot.cots fs (fromⁱ g ∷ fromⁱ g ∷ [])
    ⟨ π₂ , ⟨ L (mapReduce s maxᶜ fs g b {v}) ∘ π₁ , ! ⟩ ⟩ π₁
    (mulᴮ s (A.π₁ A.∘ A.π₁)
            (A.gen (inj₂ (ge s {fl})) A.∘ A.⟨ b A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₁ ⟩))
    Rb
-- The gather through g is the adjoint of the scatter: w̄(z) = ȳ(g z).
Rᴸ (scatterᵃ s {Z} g) =
  just (L (map s (g ∷ []) A.π₁) ∘ ⟨ π₂ , ! ⟩)
Rᴸ (reduce s sumᶜ g) =
  just (L (map s (fromⁱ g ∷ []) A.π₁) ∘ ⟨ π₂ , ! ⟩)
Rᴸ (reduce s maxᶜ {Z} g {v}) =
  check (isFloat s) >>= λ fl →
  just (L (map s (fromⁱ g ∷ idᵃ Z ∷ fromⁱ g ∷ [])
             (mulᴮ s A.π₁ (A.gen (inj₂ (ge s {fl})) A.∘
                           A.⟨ A.π₁ A.∘ A.π₂ , A.π₁ A.∘ A.π₂ A.∘ A.π₂ ⟩)))
        ∘ ⟨ π₂ , ⟨ π₁ , ⟨ L (reduce s maxᶜ g {v}) ∘ π₁ , ! ⟩ ⟩ ⟩)

Rᶜ : ∀ {A B} → Cmp A B → Maybe (A × B ⇒ A)
Rᶜ (lt s) = just ⟨ embed (zeroᴮ s) , embed (zeroᴮ s) ⟩
Rᶜ (cast s t) = if isFloat s ∧ isFloat t then castBack else just (embed (zeroᴮ s))
  where castBack = check (castable t s) >>= λ ok →
                   just (gen (inj₁ (inj₂ (cast t s {ok}))) ∘ π₂)

Rᴵ : ∀ {A B} → Iota A B → Maybe (A × B ⇒ A)
Rᴵ (iota s n) = just !
Rᴵ (uitofpᵀ s t Z) = just (L (map s [] (A.gen (inj₁ (const s 0)))) ∘ !)
Rᴵ (scalarᵀ s) = just (embed (zeroᴮ s))
Rᴵ (gather s t n Y Z) = nothing

Rᴳ : ∀ {A B} → Σ A B → Maybe (A × B ⇒ A)
Rᴳ (inj₁ (inj₁ σ)) = RB.Rᴳ σ >>= λ r → just (embed r)
Rᴳ (inj₁ (inj₂ σ)) = Rᶜ σ
Rᴳ (inj₂ (inj₁ σ)) = Rᴸ σ
Rᴳ (inj₂ (inj₂ σ)) = Rᴵ σ

------------------------------------------------------------------------
-- Left-additive structure

zeroᵗ : ∀ t → Maybe (𝟙 ⇒ ‵ t)
zeroᵗ (scalar s)   = just (embed (A.gen (inj₁ (const s 0))))
zeroᵗ (tensor Z s) = just (L (map s [] (A.gen (inj₁ (const s 0)))))

plusᵗ : ∀ t → Maybe (‵ t × ‵ t ⇒ ‵ t)
plusᵗ (scalar s)   = just (embed (A.gen (inj₁ (add s))))
plusᵗ (tensor Z s) =
  just (L (map s (idᵃ Z ∷ idᵃ Z ∷ []) (A.gen (inj₁ (add s)) A.∘ A.⟨ A.π₁ , A.π₁ A.∘ A.π₂ ⟩))
        ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩)

-- Generators whose derivative is 0.
Zᴳ : ∀ {A B} → Σ A B → Bool
Zᴳ (inj₁ (inj₁ σ))          = RB.Zᴳ σ
Zᴳ (inj₁ (inj₂ (lt s)))     = true
Zᴳ (inj₁ (inj₂ (cast s t))) = false
Zᴳ (inj₂ (inj₁ σ))          = false
Zᴳ (inj₂ (inj₂ (iota s n)))        = true
Zᴳ (inj₂ (inj₂ (uitofpᵀ s t Z)))   = true
Zᴳ (inj₂ (inj₂ (scalarᵀ s)))       = true
Zᴳ (inj₂ (inj₂ (gather s t n Y Z))) = false

open import AD.Reverse zeroᵗ plusᵗ Rᴳ Zᴳ public
