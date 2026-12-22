{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The equational theory of tensor programs over the full signature
-- (Signature.Full), and its two fusion passes: the axioms of
-- Signature.Linalg.Theory, stated at the linalg generators of Σ, so that
-- the producer's inputs may be any program over Σ, with two differences:
-- the producer may be any argument of the consumer, not only the first,
-- the consumer may be a mapReduce as well as a map, and a scatterᵃ
-- through a projection fuses as a reduce does (sfusion).
--
--   fuse, mfuse       the passes (Syntax.Free.Rewrite, one rule each)
--   fuse-≈, mfuse-≈   each equals its input in the quotient by FullTh
--   fuseˢ             both rules, seeing through shared values
--                     (Syntax.Free.Share), for generated code
--
-- That the axioms hold for values and derivatives, and hence that the
-- passes keep the gradient, is AD.Full.Theory.
------------------------------------------------------------------------

module Signature.Full.Theory where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Bool.Properties using () renaming (T? to True?)
open import Data.List.Base using (List; []; _∷_; _++_) renaming (map to mapᴸ)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_) renaming (map to mapᴹ)
open import Data.Product.Base using (∃; _,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; precomp; L; R)
open import Signature.Full using (Σ; eqΣ)
open import Linear.Index using (Prod; _⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; Proj; proj?)
import Syntax.Free Body as B
open import Syntax.Free Σ hiding (Δ)
import Syntax.Free.Quotient
import Syntax.Free.Rewrite
import Syntax.Free.Share

private
  variable
    A C X : Obj

-- A linalg generator, in Σ.
pattern lin g = inj₂ (inj₁ g)

-- Concatenate input tuples (as Signature.Linalg.MapFuse.Base's append).
appendᶠ : ∀ s Gs Fs → Ins Gs s × Ins Fs s ⇒ Ins (Gs ++ Fs) s
appendᶠ s []       Fs = π₂
appendᶠ s (G ∷ Gs) Fs = ⟨ π₁ ∘ π₁ , appendᶠ s Gs Fs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

-- The arguments of a consumer around the one at which it reads Z₁, with
-- Ts after it:
--   plug a x rest   all of them, x being the one read at Z₁
--   others a rest   all but that one
data Around (X : Obj) (s : Scalar) (Z₁ : Prod) (Ts : List Prod) : List Prod → List Prod → Set where
  here  : Around X s Z₁ Ts (Z₁ ∷ Ts) Ts
  there : ∀ {Z Ss Fs} → X ⇒ Tsr Z s → Around X s Z₁ Ts Ss Fs → Around X s Z₁ Ts (Z ∷ Ss) (Z ∷ Fs)

plug : ∀ {s Z₁ Ts Ss Fs} → Around X s Z₁ Ts Ss Fs → X ⇒ Tsr Z₁ s → X ⇒ Ins Ts s → X ⇒ Ins Ss s
others : ∀ {s Z₁ Ts Ss Fs} → Around X s Z₁ Ts Ss Fs → X ⇒ Ins Ts s → X ⇒ Ins Fs s

plug here        x rest = ⟨ x , rest ⟩
plug (there y a) x rest = ⟨ y , plug a x rest ⟩

others here        rest = rest
others (there y a) rest = ⟨ y , others a rest ⟩

-- The consumer's index maps, with f at that argument.
insᵐ : ∀ {s Z₁ Ts Z₂ Ss Fs} → Around X s Z₁ Ts Ss Fs → Z₂ ⇒ᵃ Z₁ → Maps Z₂ Fs → Maps Z₂ Ss
insᵐ here        f fs       = f ∷ fs
insᵐ (there y a) f (m ∷ fs) = m ∷ insᵐ a f fs

-- The same on a body's arguments.
plugᴮ : ∀ {s Z₁ Ts Ss Fs Y} → Around X s Z₁ Ts Ss Fs → Y B.⇒ S s → Y B.⇒ Args Fs s → Y B.⇒ Args Ss s
plugᴮ here        u r = B.⟨ u , r ⟩
plugᴮ (there y a) u r = B.⟨ B.π₁ B.∘ r , plugᴮ a u (B.π₂ B.∘ r) ⟩

-- The fused body and its inputs.
fusedᵇ : ∀ {s Z₁ Ts Gs Ss Fs} → Around X s Z₁ Ts Ss Fs →
         Args Ss s B.⇒ S s → Args Gs s B.⇒ S s → Args (Gs ++ Fs) s B.⇒ S s
fusedᵇ {s = s} {Gs = Gs} {Fs = Fs} a b₂ b₁ =
  b₂ B.∘ plugᴮ a (b₁ B.∘ L s Gs Fs) (R s Gs Fs)

fusedⁱ : ∀ {s Z₁ Ts Gs Ss Fs} → Around X s Z₁ Ts Ss Fs →
         X ⇒ Ins Gs s → X ⇒ Ins Ts s → X ⇒ Ins (Gs ++ Fs) s
fusedⁱ {s = s} {Gs = Gs} {Fs = Fs} a h rest = appendᶠ s Gs Fs ∘ ⟨ h , others a rest ⟩

data FullTh : ∀ {A C} → A ⇒ C → A ⇒ C → Set where
  fusion : ∀ s k {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T)
             (b : Args Ss s B.⇒ S s) .{v w} →
           FullTh (gen (lin (reduce s k g {v})) ∘ gen (lin (map s fs b)))
                  (gen (lin (mapReduce s k fs g b {w})))
  -- reading back through a projection (which is how derivative code
  -- writes its sums) is a reduction
  sfusion : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ᵃ T) (pr : Proj g)
              (b : Args Ss s B.⇒ S s) .{w} →
            FullTh (gen (lin (scatterᵃ s g)) ∘ gen (lin (map s fs b)))
                   (gen (lin (mapReduce s sumᶜ fs (proj₁ pr) b {w})))
  -- a map that produces one argument of a map
  mfusion : ∀ {s Z₁ Z₂ X Gs Ts Ss Fs} (a : Around X s Z₁ Ts Ss Fs) (f : Z₂ ⇒ᵃ Z₁) (pr : Proj f)
              (fs : Maps Z₂ Fs) (b₂ : Args Ss s B.⇒ S s) (gs : Maps Z₁ Gs)
              (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Ts s) →
            FullTh (gen (lin (map s (insᵐ a f fs) b₂)) ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)
                   (gen (lin (map s (precomp gs (proj₁ pr) ++ᵐ fs) (fusedᵇ a b₂ b₁)))
                    ∘ fusedⁱ a h rest)
  -- and one argument of a mapReduce
  rfusion : ∀ {s k Z₁ Z₂ X T Gs Ts Ss Fs} (a : Around X s Z₁ Ts Ss Fs) (f : Z₂ ⇒ᵃ Z₁) (pr : Proj f)
              (fs : Maps Z₂ Fs) (g : Z₂ ⇒ⁱ T) (b₂ : Args Ss s B.⇒ S s) (gs : Maps Z₁ Gs)
              (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Ts s) .{v w} →
            FullTh (gen (lin (mapReduce s k (insᵐ a f fs) g b₂ {v}))
                    ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)
                   (gen (lin (mapReduce s k (precomp gs (proj₁ pr) ++ᵐ fs) g (fusedᵇ a b₂ b₁) {w}))
                    ∘ fusedⁱ a h rest)

------------------------------------------------------------------------
-- The passes

open Syntax.Free.Rewrite Σ FullTh

fusionRule : Rule
fusionRule (gen (lin (reduce s c g {v}))) (gen (lin (map _ fs b))) = valid (True? (validMapReduce s c fs g))
  where
  valid : Dec (True (validMapReduce s c fs g)) →
          Maybe (∃ (FullTh (gen (lin (reduce s c g {v})) ∘ gen (lin (map s fs b)))))
  valid (yes p) = just (_ , fusion s c fs g b {v} {p})
  valid (no _)  = nothing
fusionRule (gen (lin (scatterᵃ s g))) (gen (lin (map _ fs b))) = found (proj? g)
  where
  found : Maybe (Proj g) →
          Maybe (∃ (FullTh (gen (lin (scatterᵃ s g)) ∘ gen (lin (map s fs b)))))
  found nothing   = nothing
  found (just pr) = valid (True? (validMapReduce s sumᶜ fs (proj₁ pr)))
    where
    valid : Dec (True (validMapReduce s sumᶜ fs (proj₁ pr))) →
            Maybe (∃ (FullTh (gen (lin (scatterᵃ s g)) ∘ gen (lin (map s fs b)))))
    valid (yes w) = just (_ , sfusion s fs g pr b {w})
    valid (no _)  = nothing
fusionRule _ _ = nothing

-- The arguments, seen as written around a producing map.
data Producer (s : Scalar) {X : Obj} (Ss : List Prod) : X ⇒ Ins Ss s → Set where
  producer : ∀ {Z₁ Ts Fs Gs} (a : Around X s Z₁ Ts Ss Fs) (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s)
               (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Ts s) →
             Producer s Ss (plug a (gen (lin (map s gs b₁)) ∘ h) rest)

private
  -- one at the first argument
  first : ∀ {s X Z Ss} (p : X ⇒ Tsr Z s) (q : X ⇒ Ins Ss s) → List (Producer s (Z ∷ Ss) ⟨ p , q ⟩)
  first (gen (lin (map _ gs b₁)) ∘ h) q = producer here gs b₁ h q ∷ []
  first _                             _ = []

  later : ∀ {s X Z Ss} (p : X ⇒ Tsr Z s) {q : X ⇒ Ins Ss s} →
          Producer s Ss q → Producer s (Z ∷ Ss) ⟨ p , q ⟩
  later p (producer a gs b₁ h rest) = producer (there p a) gs b₁ h rest

-- All of them, left to right.
producers : ∀ s {X} Ss (args : X ⇒ Ins Ss s) → List (Producer s Ss args)
producers s []       _         = []
producers s (Z ∷ Ss) ⟨ p , q ⟩ = first p q ++ mapᴸ (later p) (producers s Ss q)
producers s (Z ∷ Ss) _         = []

-- The index map at the produced argument, and the others.
data Split {X s Z₁ Z₂ Ts} : ∀ {Ss Fs} → Around X s Z₁ Ts Ss Fs → Maps Z₂ Ss → Set where
  split : ∀ {Ss Fs} {a : Around X s Z₁ Ts Ss Fs} (f : Z₂ ⇒ᵃ Z₁) (fs : Maps Z₂ Fs) →
          Split a (insᵐ a f fs)

splitᵐ : ∀ {s Z₁ Z₂ Ts Ss Fs} (a : Around X s Z₁ Ts Ss Fs) (ms : Maps Z₂ Ss) → Split a ms
splitᵐ here        (f ∷ fs) = split f fs
splitᵐ (there y a) (m ∷ ms) = keep (splitᵐ a ms)
  where
  keep : Split a ms → Split (there y a) (m ∷ ms)
  keep (split f fs) = split f (m ∷ fs)

-- The fusion of a map with one producer of its arguments, when the
-- argument is read through a projection.
mapStep : ∀ s {X Z₂ Ss} (ms : Maps Z₂ Ss) (b₂ : Args Ss s B.⇒ S s) (args : X ⇒ Ins Ss s) →
          Producer s Ss args → Maybe (∃ (FullTh (gen (lin (map s ms b₂)) ∘ args)))
mapStep s ms b₂ _ (producer a gs b₁ h rest) = go (splitᵐ a ms)
  where
  go : ∀ {ms} → Split a ms →
       Maybe (∃ (FullTh (gen (lin (map s ms b₂)) ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)))
  go (split f fs) = mapᴹ (λ p → _ , mfusion a f p fs b₂ gs b₁ h rest) (proj? f)

-- The same for a mapReduce, when the fused one meets linalg's side
-- condition.
reduceStep : ∀ s k {X Z₂ Ss T} (ms : Maps Z₂ Ss) (g : Z₂ ⇒ⁱ T) (b₂ : Args Ss s B.⇒ S s)
               .{v : True (validMapReduce s k ms g)} (args : X ⇒ Ins Ss s) → Producer s Ss args →
             Maybe (∃ (FullTh (gen (lin (mapReduce s k ms g b₂ {v})) ∘ args)))
reduceStep s k ms g b₂ {v} _ (producer a gs b₁ h rest) = go (splitᵐ a ms) v
  where
  go : ∀ {ms} → Split a ms → .(v : True (validMapReduce s k ms g)) →
       Maybe (∃ (FullTh (gen (lin (mapReduce s k ms g b₂ {v}))
                         ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)))
  go (split {Fs = Fs} f fs) v = found (proj? f)
    where
    found : Maybe (Proj f) → Maybe (∃ (FullTh (gen (lin (mapReduce s k (insᵐ a f fs) g b₂ {v}))
                                               ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)))
    found nothing   = nothing
    found (just pr) = valid (True? (validMapReduce s k (precomp gs (proj₁ pr) ++ᵐ fs) g))
      where
      valid : Dec (True (validMapReduce s k (precomp gs (proj₁ pr) ++ᵐ fs) g)) →
              Maybe (∃ (FullTh (gen (lin (mapReduce s k (insᵐ a f fs) g b₂ {v}))
                                ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest)))
      valid (yes w) = just (_ , rfusion a f pr fs g b₂ gs b₁ h rest {v} {w})
      valid (no _)  = nothing

private
  firstJust : ∀ {a b} {P : Set a} {Q : Set b} → (P → Maybe Q) → List P → Maybe Q
  firstJust f []       = nothing
  firstJust f (x ∷ xs) = f x <∣> firstJust f xs

mfusionRule : Rule
mfusionRule (gen (lin (map s {Ss = Ss} ms b₂))) args =
  firstJust (mapStep s ms b₂ args) (producers s Ss args)
mfusionRule (gen (lin (mapReduce s k {Ss = Ss} ms g b₂ {v}))) args =
  firstJust (reduceStep s k ms g b₂ {v} args) (producers s Ss args)
mfusionRule _ _ = nothing

fuse mfuse : A ⇒ C → A ⇒ C
fuse  = pass fusionRule
mfuse = pass mfusionRule

module Q = Syntax.Free.Quotient Σ FullTh

fuse-≈ : ∀ (f : A ⇒ C) → fuse f Q.≈ f
fuse-≈ = pass-≈ fusionRule

mfuse-≈ : ∀ (f : A ⇒ C) → mfuse f Q.≈ f
mfuse-≈ = pass-≈ mfusionRule

open Syntax.Free.Share Σ FullTh eqΣ using (share; share-≈)

bothRules : Rule
bothRules f g = mfusionRule f g <∣> fusionRule f g

-- the fuel bounds the length of a chain rewritten at one binding
fuseˢ : A ⇒ C → A ⇒ C
fuseˢ = share bothRules 8

fuseˢ-≈ : ∀ (f : A ⇒ C) → fuseˢ f Q.≈ f
fuseˢ-≈ = share-≈ bothRules 8
