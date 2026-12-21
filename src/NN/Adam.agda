{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Adam (Kingma and Ba) and AdamW (Loshchilov and Hutter), as
-- optimisers (NN.Train) over any parameter object.
--
-- Each float leaf p, with gradient g, has its own state: the moment
-- estimates m and v (the shape of p, initially 0) and the powers
-- t₁ = β₁ᵗ and t₂ = β₂ᵗ (rank 0, initially 1).  One step is
--
--   t₁′ = β₁ t₁          m′ = β₁ m + (1−β₁) g
--   t₂′ = β₂ t₂          v′ = β₂ v + (1−β₂) g²
--   p′  = d(p) − η · (m′ / (1−t₁′)) / (√(v′ / (1−t₂′)) + ε)
--
-- where d(p) = p for Adam and p − (η λ) p for AdamW, whose weight
-- decay is decoupled from the moments.  The constants are ratios of
-- naturals, and 1−β is the ratio (den−num)/den.  Leaves of other types
-- are kept, and the optimiser of a pair is componentwise (_⊗ᵒ_).
-- Nothing here is differentiated.
--
-- Laws: adam-entry gives each entry of a tensor leaf's step by the
-- formulas above, over any scalars.
------------------------------------------------------------------------

module NN.Adam where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _∸_)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; cong₂; trans)

open import Syntax.Ty hiding (fst; snd)
open import Linear.Index using (Prod; P; 𝟏; idⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (unit; idᵃ; ⟦_⟧ᵃ; ⟦⟧-fromⁱ)
open import Signature.Arith using (S; isFloat; const)
open import Signature.Real using (Body; RealOps)
open import Signature.Linalg using (Linalg; Tsr; map; []; module Reference)
open import Signature.Full using (Σ)
import Syntax.Free Body as BF
import Syntax.Free Linalg as FL
open import Syntax.Free Σ hiding (Δ)
open import Syntax.Free.Subst Linalg Σ using (rename)
import Syntax.Free.Subst Body Σ as Sc
import Surface.Linalg as Su
open import NN.Train using (Optimiser; keepᵒ; _⊗ᵒ_)

private
  module B = Su.B

-- num / den.
record Ratio : Set where
  constructor _//_
  field num den : ℕ

record Hyper : Set where
  field
    η β₁ β₂ ε : Ratio
    decay     : Maybe Ratio  -- λ: AdamW's weight decay (nothing: Adam)

-- The usual constants, at learning rate η.
adamAt : Ratio → Hyper
adamAt η = record { η = η ; β₁ = 9 // 10 ; β₂ = 999 // 1000 ; ε = 1 // 100000000 ; decay = nothing }

adamWAt : (η decay : Ratio) → Hyper
adamWAt η λʷ = record (adamAt η) { decay = just λʷ }

-- The state of a tensor leaf: (m, v), (β₁ᵗ, β₂ᵗ).
Moments : Prod → Scalar → Obj
Moments Z s = (Tsr Z s × Tsr Z s) × (Tsr 𝟏 s × Tsr 𝟏 s)

module OnLeaf (h : Hyper) (s : Scalar) .(fl : True (isFloat s)) where
  open Hyper h
  open Su.Float s fl using (_-_; _/_; sqrt)
  open Su using (lit; _+_; _*_; map₁; map₂; map₃; id′; fst; snd)

  private
    variable
      Γ : B.Cx

    frac co : Ratio → B.Tm Γ (S s)
    frac (n // d) = lit n / lit d
    co   (n // d) = lit (d ∸ n) / lit d          -- 1 − n/d

  -- The scalar formulas.
  power : Ratio → B.Tm Γ (S s) → B.Tm Γ (S s)
  power β t = frac β * t

  first second : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
  first  m g = frac β₁ * m + co β₁ * g
  second v g = frac β₂ * v + co β₂ * (g * g)

  -- The bias-corrected moment, and the denominator √v̂ + ε.
  unbias root : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
  unbias m t = m / (lit 1 - t)
  root   v t = sqrt (unbias v t) + frac ε

  decayed : Maybe Ratio → B.Tm Γ (S s) → B.Tm Γ (S s)
  decayed nothing   p = p
  decayed (just λʷ) p = p - frac η * frac λʷ * p

  descend : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
  descend p m̂ r = decayed decay p - frac η * m̂ / r

  -- One step on a tensor: ((p, state), g) ⇒ (p′, state′).
  tensorStep : ∀ Z → (Tsr Z s × Moments Z s) × Tsr Z s FL.⇒ Tsr Z s × Moments Z s
  tensorStep Z = Su.fun₂ λ q g →
    Su.let′ t₁ ≔ map₁ id′ (λ t → power β₁ t) (fst (snd (snd q))) ⨾
    Su.let′ t₂ ≔ map₁ id′ (λ t → power β₂ t) (snd (snd (snd q))) ⨾
    Su.let′ m ≔ map₂ id′ id′ (λ a b → first a b) (fst (fst (snd q))) g ⨾
    Su.let′ v ≔ map₂ id′ id′ (λ a b → second a b) (snd (fst (snd q))) g ⨾
    ( map₃ id′ id′ id′ (λ a b c → descend a b c) (fst q)
        (map₂ id′ unit (λ a t → unbias a t) m t₁)
        (map₂ id′ unit (λ a t → root a t) v t₂)
    Su., ((m Su., v) Su., (t₁ Su., t₂)) )

  private
    constant : ∀ Z → ℕ → 𝟙 ⇒ Tsr Z s
    constant Z n = rename (λ g → inj₂ (inj₁ g)) (FL.gen (map s [] (BF.gen (inj₁ (const s n)))))

  onTensor : ∀ Z → Optimiser (Tsr Z s)
  onTensor Z = record
    { State  = Moments Z s
    ; state₀ = ⟨ ⟨ constant Z 0 , constant Z 0 ⟩ , ⟨ constant 𝟏 1 , constant 𝟏 1 ⟩ ⟩
    ; update = rename (λ g → inj₂ (inj₁ g)) (tensorStep Z)
    }

  private
    scalarStep : (S s × ((S s × S s) × (S s × S s))) × S s BF.⇒ S s × ((S s × S s) × (S s × S s))
    scalarStep = B.fun₂ λ q g →
      B.let′ t₁ ≔ power β₁ (B.fst (B.snd (B.snd q))) ⨾
      B.let′ t₂ ≔ power β₂ (B.snd (B.snd (B.snd q))) ⨾
      B.let′ m ≔ first (B.fst (B.fst (B.snd q))) g ⨾
      B.let′ v ≔ second (B.snd (B.fst (B.snd q))) g ⨾
      ( descend (B.fst q) (unbias m t₁) (root v t₂) B., ((m B., v) B., (t₁ B., t₂)) )

    embed : ∀ {X Y} → X BF.⇒ Y → X ⇒ Y
    embed = Sc.⟪_⟫ (λ g → gen (inj₁ (inj₁ g)))

    literal : ℕ → 𝟙 ⇒ S s
    literal n = embed (BF.gen (inj₁ (const s n)))

  onScalar : Optimiser (S s)
  onScalar = record
    { State  = (S s × S s) × (S s × S s)
    ; state₀ = ⟨ ⟨ literal 0 , literal 0 ⟩ , ⟨ literal 1 , literal 1 ⟩ ⟩
    ; update = embed scalarStep
    }

-- Adam (or, with a decay, AdamW) on every float leaf of P.
adam : Hyper → ∀ P → Optimiser P
adam h 𝟙                = keepᵒ 𝟙
adam h (‵ tensor Z f32) = OnLeaf.onTensor h f32 _ Z
adam h (‵ tensor Z f64) = OnLeaf.onTensor h f64 _ Z
adam h (‵ scalar f32)   = OnLeaf.onScalar h f32 _
adam h (‵ scalar f64)   = OnLeaf.onScalar h f64 _
adam h (‵ t)            = keepᵒ (‵ t)
adam h (A × C)          = adam h A ⊗ᵒ adam h C

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → RawSemiring c ℓ) (ops : RealOps Rs)
            (s : Scalar) .(fl : True (isFloat s)) where
  open Reference Rs ops using (⟦_⟧)
  open RealOps ops
  private
    module R = RawSemiring (Rs s)
    open import Semantics.Reference Rs using (fromℕ)

    frac co : Ratio → R.Carrier
    frac (n // d) = _÷_ s (fromℕ s n) (fromℕ s d)
    co   (n // d) = _÷_ s (fromℕ s (d ∸ n)) (fromℕ s d)

    unbias : R.Carrier → R.Carrier → R.Carrier
    unbias m t = _÷_ s m (_−_ s (fromℕ s 1) t)

    decayed : Hyper → Maybe Ratio → R.Carrier → R.Carrier
    decayed h nothing   p = p
    decayed h (just λʷ) p = _−_ s p (R._*_ (R._*_ (frac (Hyper.η h)) (frac λʷ)) p)

  private
    T : Prod → Set c
    T Z = P Z → R.Carrier

    -- The new moments at a position.
    first′ : Hyper → ∀ Z → T Z → T Z → T Z
    first′ h Z m g i = R._+_ (R._*_ (frac (Hyper.β₁ h)) (m i)) (R._*_ (co (Hyper.β₁ h)) (g i))

    second′ : Hyper → ∀ Z → T Z → T Z → T Z
    second′ h Z v g i =
      R._+_ (R._*_ (frac (Hyper.β₂ h)) (v i)) (R._*_ (co (Hyper.β₂ h)) (R._*_ (g i) (g i)))

    -- The new parameter: p read at a, the moments and gradient at b.
    new : Hyper → ∀ Z → (p m v : T Z) (t₁ t₂ : T 𝟏) (g : T Z) → P Z → P Z → R.Carrier
    new h Z p m v t₁ t₂ g a b =
      _−_ s (decayed h (Hyper.decay h) (p a))
            (_÷_ s (R._*_ (frac (Hyper.η h)) (unbias (first′ h Z m g b) (R._*_ (frac (Hyper.β₁ h)) (t₁ tt))))
                   (R._+_ (√ s (unbias (second′ h Z v g b) (R._*_ (frac (Hyper.β₂ h)) (t₂ tt))))
                          (frac (Hyper.ε h))))

  -- The statement for a tensor leaf's step, entry by entry: the new
  -- parameter and moments are the formulas above, at the same position.
  Entry : Hyper → Prod → Set c
  Entry h Z = ∀ p m v t₁ t₂ g i →
    let out = ⟦ OnLeaf.tensorStep h s fl Z ⟧ ((p , (m , v) , (t₁ , t₂)) , g)
    in proj₁ out i ≡ new h Z p m v t₁ t₂ g i i
     ∧ proj₁ (proj₁ (proj₂ out)) i ≡ first′ h Z m g i
     ∧ proj₂ (proj₁ (proj₂ out)) i ≡ second′ h Z v g i

  private
    -- A map's inputs are read through the identity index map, which
    -- is the identity position by position (not by computation).
    read : ∀ Z → P Z → P Z
    read Z = ⟦ idᵃ Z ⟧ᵃ

    read-id : ∀ Z i → read Z i ≡ i
    read-id Z i = trans (⟦⟧-fromⁱ (idⁱ Z) i) (⟦⟧-id Z i)

    -- p is read through one map, the moments through up to three.
    thrice : ∀ Z i → read Z (read Z (read Z i)) ≡ i
    thrice Z i = trans (cong (λ j → read Z (read Z j)) (read-id Z i))
                       (trans (cong (read Z) (read-id Z i)) (read-id Z i))

  adam-entry : ∀ h Z → Entry h Z
  adam-entry h@record { decay = nothing } Z p m v t₁ t₂ g i =
      cong₂ (new h Z p m v t₁ t₂ g) (read-id Z i) (thrice Z i)
    , cong (first′ h Z m g) (read-id Z i)
    , cong (second′ h Z v g) (read-id Z i)
  adam-entry h@record { decay = just _ }  Z p m v t₁ t₂ g i =
      cong₂ (new h Z p m v t₁ t₂ g) (read-id Z i) (thrice Z i)
    , cong (first′ h Z m g) (read-id Z i)
    , cong (second′ h Z v g) (read-id Z i)
