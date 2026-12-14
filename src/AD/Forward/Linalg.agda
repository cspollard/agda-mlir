{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward-mode AD of the linalg ops (a prototype of AD.Forward beyond
-- scalars): map, sum and max reductions, mapReduce, scatter.
--
-- Source and target are both Linalg (AD.Forward takes the two so that D
-- can also go between different signatures).  On the bundle (a tensor
-- and its tangent) the rules are:
--
--   reduce sum, scatterᵃ (linear)   ⟨ op x , op x′ ⟩
--   map fs b                        ⟨ map fs b xs ,
--                                     map (fs ++ fs) b′ (xs ++ xs′) ⟩
--   mapReduce sum fs g b            ⟨ mapReduce … xs ,
--                                     reduce sum g (map (fs ++ fs) b′ …) ⟩
--   reduce max g x                  ⟨ y , reduce sum g (map [x, y∘g, x′]
--                                         (x, y, x′) ↦ [x ≥ y]·x′) ⟩,  y = reduce max g x
--   mapReduce max fs g b            the same with the body b and its tangent
--
-- where b′ is the tangent of the scalar body, read through D of
-- AD.Forward.Body: b′ (args ++ targs) = snd (D b (zip args targs)).
-- A max reduction sends the tangent to every maximiser ([x ≥ y] is 1 at a
-- tie), the same convention as AD.Full.Correct.  The mapReduce rules use
-- the unfused reduce ∘ map for the tangent, which needs only the side
-- condition of the reduction (distinct results), a part of the original's.
-- The correctness (D-correct, AD.Forward.CorrectRel) is up to entry-by-
-- entry equality, and its cases for a generator are the gather lemmas of
-- Signature.Linalg.Theory.Sound and D-correct of the scalar body.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Forward.Linalg {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

import Linear.Index as I
open import Linear.Index using (P)
open import Linear.Index.Affine using (idᵃ; ⟦_⟧ᵃ; ⟦⟧-fromⁱ; fromⁱ)
open import Level using (lift)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; append; L; R)
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)
import AD.Forward Body Body as BFwd

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
import AD.Forward.Body Rs ops s₀ law as FB
module BR = Signature.Real.Reference Raw ops
module LR = Signature.Linalg.Reference Raw ops
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ; Rᵗ-eq; gen-resp; combine-resp)
open import Signature.Linalg.Theory.Sound Raw ops using (gather-L; gather-R)

open import AD.Forward.Linalg.Syntax public
import AD.Forward Linalg Linalg as Fwd

------------------------------------------------------------------------
-- Semantics and the semantic forward derivative

module Sm s = Semiring (Rs s)
module O = RealOps ops

Tᴳ : ∀ {A B} → Linalg A B → LR.⟦ A ⟧ₒ → LR.⟦ A ⟧ₒ → LR.⟦ B ⟧ₒ
Tᴳ (map s fs b)                  xs vs z = FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)
Tᴳ (reduce s sumᶜ g)             _  v    = LR.combine s sumᶜ g v
Tᴳ (reduce s maxᶜ g {w})         x  v    =
  LR.combine s sumᶜ g (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x (I.⟦ g ⟧ z))) (v z))
Tᴳ (mapReduce s sumᶜ fs g b)     xs vs   =
  LR.combine s sumᶜ g (λ z → FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z))
Tᴳ (mapReduce s maxᶜ fs g b {w}) xs vs   =
  LR.combine s sumᶜ g (λ z → Sm._*_ s (O._≥ᶜ_ s (BR.⟦ b ⟧ (LR.gatherAll fs xs z))
                                                (LR.⟦ mapReduce s maxᶜ fs g b {w} ⟧ᴳ xs (I.⟦ g ⟧ z)))
                                      (FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)))
Tᴳ (scatterᵃ s g)                _  v    = LR.⟦ scatterᵃ s g ⟧ᴳ v

import AD.Forward.CorrectRel {Linalg} {Linalg} ⟦_⟧ᵀ Rᵗ Rᵗ-eq as FR
open FR.Model LR.⟦_⟧ᴳ LR.⟦_⟧ᴳ gen-resp Tᴳ Dᴳ using (zip; T)
  renaming (⟦_⟧′ to ⟦_⟧ˡ; Eq to Eqˡ)

------------------------------------------------------------------------
-- Generators

unzip-ok : ∀ s Ss xs vs → ⟦ unzipIns s Ss ⟧ˡ (zip (Ins Ss s) xs vs) ≡ (xs , vs)
unzip-ok s []       xs vs = refl
unzip-ok s (_ ∷ Ss) xs vs =
  cong (λ u → (proj₁ xs , proj₁ u) , (proj₁ vs , proj₂ u)) (unzip-ok s Ss (proj₂ xs) (proj₂ vs))

zipArgs-ok : ∀ s Ss a b → BR.⟦ zipArgs s Ss ⟧ (a , b) ≡ FB.zip (Args Ss s) a b
zipArgs-ok s []       a        b        = refl
zipArgs-ok s (_ ∷ Ss) (x , a) (y , b) = cong ((x , y) ,_) (zipArgs-ok s Ss a b)

-- The tangent body at doubled inputs is the tangent of the body at their halves.
bodyT-ok : ∀ s Ss (b : Args Ss s B.⇒ S s) g →
           BR.⟦ bodyT s Ss b ⟧ g ≡ FB.T b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)
bodyT-ok s Ss b g =
  cong proj₂ (trans (cong (BR.⟦_⟧ (FB.bodyD b)) (zipArgs-ok s Ss (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)))
                    (FB.D-correct b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)))

-- The tangent map's body at the doubled arguments, at one point.
tanMap : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) xs vs z →
         BR.⟦ bodyT s Ss b ⟧ (LR.gatherAll (fs ++ᵐ fs) (⟦ append s Ss Ss ⟧ˡ (xs , vs)) z)
         ≡ FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)
tanMap s {Ss = Ss} fs b xs vs z =
  trans (bodyT-ok s Ss b _) (cong₂ (FB.T b) (gather-L fs fs xs vs z) (gather-R fs fs xs vs z))

idᵃ-sem : ∀ Z (z : P Z) → ⟦ idᵃ Z ⟧ᵃ z ≡ z
idᵃ-sem Z z = trans (⟦⟧-fromⁱ (I.idⁱ Z) z) (I.⟦⟧-id Z z)

-- The three inputs of a max reduction's tangent map, at one point.
gather3 : ∀ s {Z T} (g : Z I.⇒ⁱ T) x y v z →
          LR.gatherAll {s} (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ []) (x , y , v , lift tt) z
          ≡ (x z , y (I.⟦ g ⟧ z) , v z , lift tt)
gather3 s {Z} g x y v z =
  cong₂ _,_ (cong x (idᵃ-sem Z z)) (cong₂ _,_ (cong y (⟦⟧-fromⁱ g z)) (cong₂ _,_ (cong v (idᵃ-sem Z z)) refl))

-- The tangent map of a mapReduce max, at one point.
maxTan : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z I.⇒ⁱ T) (b : Args Ss s B.⇒ S s) .{fl : True (isFloat s)}
         xs vs (Y : P T → Car s) z →
         BR.⟦ maskᴮ′ s Ss T {fl = fl} b ⟧
           (LR.gatherAll ((fs ++ᵐ fs) ++ᵐ (fromⁱ g ∷ []))
              (⟦ append s (Ss ++ Ss) (T ∷ []) ⟧ˡ (⟦ append s Ss Ss ⟧ˡ (xs , vs) , (Y , lift tt))) z)
         ≡ Sm._*_ s (O._≥ᶜ_ s (BR.⟦ b ⟧ (LR.gatherAll fs xs z)) (Y (I.⟦ g ⟧ z)))
                    (FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z))
maxTan s {Ss = Ss} {T} fs g b xs vs Y z =
  trans (cong (λ a → F a r₀ t₀) u) (trans (cong (λ a → F u′ a t₀) r) (cong (F u′ r′) t))
  where
  F = λ u r t → Sm._*_ s (O._≥ᶜ_ s (BR.⟦ b ⟧ u) r) t
  args = LR.gatherAll ((fs ++ᵐ fs) ++ᵐ (fromⁱ g ∷ []))
           (⟦ append s (Ss ++ Ss) (T ∷ []) ⟧ˡ (⟦ append s Ss Ss ⟧ˡ (xs , vs) , (Y , lift tt))) z
  u′ = LR.gatherAll fs xs z
  r′ = Y (I.⟦ g ⟧ z)
  t′ = FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)
  r₀ = proj₁ (BR.⟦ R s (Ss ++ Ss) (T ∷ []) ⟧ args)
  t₀ = BR.⟦ bodyT s Ss b ⟧ (BR.⟦ L s (Ss ++ Ss) (T ∷ []) ⟧ args)
  e₁ = gather-L (fs ++ᵐ fs) (fromⁱ g ∷ []) (⟦ append s Ss Ss ⟧ˡ (xs , vs)) (Y , lift tt) z
  e₂ = gather-R (fs ++ᵐ fs) (fromⁱ g ∷ []) (⟦ append s Ss Ss ⟧ˡ (xs , vs)) (Y , lift tt) z
  u : BR.⟦ L s Ss Ss ⟧ (BR.⟦ L s (Ss ++ Ss) (T ∷ []) ⟧ args) ≡ u′
  u = trans (cong (BR.⟦ L s Ss Ss ⟧) e₁) (gather-L fs fs xs vs z)
  r : r₀ ≡ r′
  r = trans (cong proj₁ e₂) (cong Y (⟦⟧-fromⁱ g z))
  t : t₀ ≡ t′
  t = trans (cong (BR.⟦ bodyT s Ss b ⟧) e₁) (tanMap s fs b xs vs z)

Dᴳ-ok : ∀ {A B} (σ : Linalg A B) x v →
        Eqˡ (Fwd.Bun B) (⟦ Dᴳ σ ⟧ˡ (zip A x v)) (zip B (LR.⟦ σ ⟧ᴳ x) (Tᴳ σ x v))
Dᴳ-ok (map s {Ss = Ss} fs b) xs vs =
  (λ z → cong (λ w → LR.⟦ map s fs b ⟧ᴳ (proj₁ w) z) (unzip-ok s Ss xs vs))
  , (λ z → trans (cong (λ w → LR.⟦ map s (fs ++ᵐ fs) (bodyT s Ss b) ⟧ᴳ (⟦ append s Ss Ss ⟧ˡ w) z)
                       (unzip-ok s Ss xs vs))
                 (tanMap s fs b xs vs z))
Dᴳ-ok (reduce s sumᶜ g)       x v = (λ p → refl) , (λ p → refl)
Dᴳ-ok (reduce s maxᶜ {Z} {T} g {w}) x v =
  (λ p → refl)
  , combine-resp s sumᶜ g (λ z → cong BR.⟦ maskᴮ s {Z} {T} {fl = ∧-fst (isFloat s) (distinct (I.results g)) w} ⟧
                                      (gather3 s g x (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x) v z))
Dᴳ-ok (mapReduce s sumᶜ {Ss = Ss} fs g b {w}) xs vs =
  (λ p → cong (λ u → LR.⟦ mapReduce s sumᶜ fs g b {w} ⟧ᴳ (proj₁ u) p) (unzip-ok s Ss xs vs))
  , combine-resp s sumᶜ g
      (λ z → trans (cong (λ w → BR.⟦ bodyT s Ss b ⟧ (LR.gatherAll (fs ++ᵐ fs) (⟦ append s Ss Ss ⟧ˡ w) z))
                         (unzip-ok s Ss xs vs))
                   (tanMap s fs b xs vs z))
Dᴳ-ok (mapReduce s maxᶜ {Z} {Ss} {T} fs g b {w}) xs vs =
  (λ p → cong (λ u → LR.⟦ mapReduce s maxᶜ fs g b {w} ⟧ᴳ (proj₁ u) p) (unzip-ok s Ss xs vs))
  , combine-resp s sumᶜ g
      (λ z → trans (cong (λ u → BR.⟦ maskᴮ′ s Ss T {fl = mrFloat s fs g w} b ⟧
                                   (LR.gatherAll ((fs ++ᵐ fs) ++ᵐ (fromⁱ g ∷ []))
                                      (⟦ append s (Ss ++ Ss) (T ∷ []) ⟧ˡ
                                         (⟦ append s Ss Ss ⟧ˡ u , (LR.⟦ mapReduce s maxᶜ fs g b {w} ⟧ᴳ (proj₁ u) , lift tt))) z))
                         (unzip-ok s Ss xs vs))
                   (maxTan s fs g b {fl = mrFloat s fs g w} xs vs (LR.⟦ mapReduce s maxᶜ fs g b {w} ⟧ᴳ xs) z))
Dᴳ-ok (scatterᵃ s g)          x v = (λ p → refl) , (λ p → refl)

-- Hence D computes the forward derivative of every Linalg program.
open FR.Model LR.⟦_⟧ᴳ LR.⟦_⟧ᴳ gen-resp Tᴳ Dᴳ using (module Proof)
open Proof Dᴳ-ok public using (D-correct)
