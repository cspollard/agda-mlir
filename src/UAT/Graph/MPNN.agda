{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Message-passing networks are universal for message-passing targets
-- (UAT.md, phase 5, step 3).
--
-- Targets.  A message-passing target on n-node graphs with edge
-- features in [lE, uE] ⊂ Aᶜ and node states in [l, u] ⊂ Aᵈ is
--
--   readoutᵗ ρ               ρ (h 0, …, h (n − 1)), ρ symmetric and
--                            uniformly continuous on the state box, or
--   roundᵗ k l′ u′ G … T     T after one exact round
--                            h′ v = G (cat c (E v w) (h w))_{w < n},
--                            with G : (Aᶜ⁺ᵈ)ⁿ → Aᵏ symmetric in w,
--                            uniformly continuous, and mapping into
--                            the next state box [l′, u′].
--
-- That is colour refinement with continuous (not necessarily
-- injective) hashes G; UAT.Graph.WL shows every such target is constant
-- on exact colour-refinement classes.
--
--   relu-mpnn : IsArchimedean → ∀ … (T : MP c n lE uE d l u) m →
--               an MPNN g with rounds g ≡ roundsᵗ T and
--               ∣ ⟦ T ⟧ᵐᵖ E x - ⟦ g ⟧ᵍ n E x ∣ ≤ 1/[1+ m ] on the boxes
--
-- Proof: by induction on T, with the robust form (robust): the network
-- is within 1/[1+ m ] even when its input states ĥ are only within
-- 1/[1+ μ ] of the target's states h (both in the box).  Each round
-- approximates every coordinate of G by one deep set (relu-deep-setsᵈ,
-- elements in Aᶜ⁺ᵈ) to half the error the rest of the network allows,
-- spends the other half on G's modulus, and clamps the result into
-- [l′, u′] (clampˢ, nonexpansive towards the box: ∣x-clamp∣≤), so the
-- next round again sees states in its box.  No decoder of multisets is
-- needed: each round is a target of the deep-sets theorem.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.MPNN
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties using (_<?_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-half)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-resp-≈; ∣∣≤-mono)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; ∣x-clamp∣≤; ∣-∣-tri)

open import UAT.Base F L
  using (Point; _∈ᴮ[_,_]; Close; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsUniformlyContinuousᵀ; Symmetricᵀ)
open import UAT.Graph.Base F L
  using (Edges; cat; cat∈; cat-close; _∈ᴱ[_,_]; IsUniformlyContinuousᵀᵛ)
open import UAT.Net.Deep F L using (zeroᵈ)
open import UAT.Net.Set F L using (SetNetᵈ; ⟦_⟧ˢᵉᵗᵈ)
open import UAT.Net.Graph F L using (MPNN; readout; round; msgs; step; ⟦_⟧ᵍ; rounds; clampˢ; ⟦clampˢ⟧)
open import UAT.SetD F L using (relu-deep-setsᵈ)

------------------------------------------------------------------------
-- Targets

module _ (c n : ℕ) (lE uE : Point) where

  data MP : (d : ℕ) (l u : Point) → Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    readoutᵗ : ∀ {d l u} (ρ : Tuple → A) →
               IsUniformlyContinuousᵀ n d l u ρ → Symmetricᵀ n ρ → MP d l u
    roundᵗ   : ∀ {d l u} k (l′ u′ : Point) (G : Tuple → Point) →
               IsUniformlyContinuousᵀᵛ n (c ℕ.+ d) k (cat c lE l) (cat c uE u) G →
               (∀ j → j ℕ.< k → Symmetricᵀ n (λ y → G y j)) →
               (∀ y → _∈ᵀ[_,_] {n} {c ℕ.+ d} y (cat c lE l) (cat c uE u) →
                      _∈ᴮ[_,_] {k} (G y) l′ u′) →
               MP k l′ u′ → MP d l u

  ⟦_⟧ᵐᵖ : ∀ {d l u} → MP d l u → Edges → Tuple → A
  ⟦ readoutᵗ ρ _ _           ⟧ᵐᵖ E h = ρ h
  ⟦ roundᵗ k l′ u′ G _ _ _ T ⟧ᵐᵖ E h = ⟦ T ⟧ᵐᵖ E (λ v → G (msgs c E h v))

  roundsᵗ : ∀ {d l u} → MP d l u → ℕ
  roundsᵗ (readoutᵗ _ _ _)          = zero
  roundsᵗ (roundᵗ _ _ _ _ _ _ _ T) = suc (roundsᵗ T)

-- The statement.
MPNN-UAT : (c n : ℕ) (lE uE : Point) (d : ℕ) (l u : Point) → Set _
MPNN-UAT c n lE uE d l u =
  ∀ (T : MP c n lE uE d l u) m →
  Σ[ g ∈ MPNN c d ] (rounds g ≡ roundsᵗ c n lE uE T ×
    (∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
       ∣ ⟦_⟧ᵐᵖ c n lE uE T E x - ⟦ g ⟧ᵍ n E x ∣ ≤ 1/[1+ m ]))

------------------------------------------------------------------------
-- The proof

private
  ∣x-x∣≤ : ∀ x {δ} → 0# ≤ δ → ∣ x - x ∣ ≤ δ
  ∣x-x∣≤ x 0≤δ = ≈0⇒∣∣≤ (-‿inverseʳ x) 0≤δ

  half : ∀ {x y z} m → ∣ x - y ∣ ≤ 1/[1+ m ⊗ 1 ] → ∣ y - z ∣ ≤ 1/[1+ m ⊗ 1 ] → ∣ x - z ∣ ≤ 1/[1+ m ]
  half m p q = ≤-respʳ-≈ (1/[1+]-half m) (∣-∣-tri p q)

  dummy : ∀ {d Dφ} → SetNetᵈ d Dφ
  dummy = record { K = 1 ; Dρ = 0 ; φ = zeroᵈ ; ρ = zeroᵈ }

module Proof (arch : IsArchimedean) (c n : ℕ) (lE uE : Point) where

  -- The network for T, robust to errors 1/[1+ μ ] in its input states.
  record Robust {d l u} (T : MP c n lE uE d l u) (m : ℕ) : Set (a ⊔ˡ ℓ₃) where
    field
      net     : MPNN c d
      μ       : ℕ
      rounds≡ : rounds net ≡ roundsᵗ c n lE uE T
      est     : ∀ E h ĥ → _∈ᴱ[_,_] {n} {c} E lE uE →
                _∈ᵀ[_,_] {n} {d} h l u → _∈ᵀ[_,_] {n} {d} ĥ l u →
                Closeᵀ n d 1/[1+ μ ] h ĥ →
                ∣ ⟦_⟧ᵐᵖ c n lE uE T E h - ⟦ net ⟧ᵍ n E ĥ ∣ ≤ 1/[1+ m ]

  msgs∈ : ∀ {d l u E h} → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} h l u →
          ∀ v → v ℕ.< n → _∈ᵀ[_,_] {n} {c ℕ.+ d} (msgs c E h v) (cat c lE l) (cat c uE u)
  msgs∈ E∈ h∈ v v< w w< = cat∈ c (E∈ v w v< w<) (h∈ w w<)

  msgs-close : ∀ {d δ E h ĥ} → 0# ≤ δ → Closeᵀ n d δ h ĥ →
               ∀ v → Closeᵀ n (c ℕ.+ d) δ (msgs c E h v) (msgs c E ĥ v)
  msgs-close {E = E} 0≤δ cl v w w< = cat-close c (λ i _ → ∣x-x∣≤ (E v w i) 0≤δ) (cl w w<)

  robust : ∀ {d l u} (T : MP c n lE uE d l u) m → Robust T m
  robust {d} {l} {u} (readoutᵗ ρ uc sy) m = record
    { net = readout net₀ ; μ = ω e ; rounds≡ = ≡.refl
    ; est = λ E h ĥ E∈ h∈ ĥ∈ cl → half m (est e h ĥ h∈ ĥ∈ cl) (proj₂ ds ĥ ĥ∈)
    }
    where
    open IsUniformlyContinuousᵀ uc
    e  = m ⊗ 1
    ds = relu-deep-setsᵈ arch d n l u ρ (uc , sy) e
    net₀ = proj₁ ds
  robust {d} {l} {u} (roundᵗ k l′ u′ G uc sy maps T) m = record
    { net = round k nets net′ ; μ = ω e ; rounds≡ = ≡.cong suc rounds≡′ ; est = est′ }
    where
    open Robust (robust T m) renaming (net to net′; μ to μ′; rounds≡ to rounds≡′; est to estT)
    open IsUniformlyContinuousᵀᵛ uc
    e = μ′ ⊗ 1
    lᵐ = cat c lE l
    uᵐ = cat c uE u

    ucⱼ : ∀ j → j ℕ.< k → IsUniformlyContinuousᵀ n (c ℕ.+ d) lᵐ uᵐ (λ y → G y j)
    ucⱼ j j< = record { ω = ω ; est = λ n′ x y x∈ y∈ cl → est n′ x y x∈ y∈ cl j j< }

    -- The deep set for coordinate j (any network past k).
    Dφ = _
    netFor : ∀ j → Dec (j ℕ.< k) → SetNetᵈ (c ℕ.+ d) Dφ
    netFor j (yes j<) = proj₁ (relu-deep-setsᵈ arch (c ℕ.+ d) n lᵐ uᵐ (λ y → G y j) (ucⱼ j j< , sy j j<) e)
    netFor j (no _)   = dummy

    netFor-ok : ∀ j (dec : Dec (j ℕ.< k)) → j ℕ.< k → ∀ y → _∈ᵀ[_,_] {n} {c ℕ.+ d} y lᵐ uᵐ →
                ∣ G y j - ⟦ netFor j dec ⟧ˢᵉᵗᵈ n y ∣ ≤ 1/[1+ e ]
    netFor-ok j (yes j<) _  y y∈ =
      proj₂ (relu-deep-setsᵈ arch (c ℕ.+ d) n lᵐ uᵐ (λ y → G y j) (ucⱼ j j< , sy j j<) e) y y∈
    netFor-ok j (no ¬j<) j< y y∈ = ⊥-elim (¬j< j<)

    nets : ℕ → SetNetᵈ (c ℕ.+ d) Dφ
    nets j = clampˢ (l′ j) (u′ j) (netFor j (j <? k))

    est′ : ∀ E h ĥ → _∈ᴱ[_,_] {n} {c} E lE uE →
           _∈ᵀ[_,_] {n} {d} h l u → _∈ᵀ[_,_] {n} {d} ĥ l u →
           Closeᵀ n d 1/[1+ ω e ] h ĥ →
           ∣ ⟦_⟧ᵐᵖ c n lE uE T E (λ v → G (msgs c E h v)) - ⟦ net′ ⟧ᵍ n E (step c nets n E ĥ) ∣
             ≤ 1/[1+ m ]
    est′ E h ĥ E∈ h∈ ĥ∈ cl = estT E h′ ĥ′ E∈ h′∈ ĥ′∈ cl′
      where
      h′ ĥ′ : Tuple
      h′ v = G (msgs c E h v)
      ĥ′   = step c nets n E ĥ

      h′∈ : _∈ᵀ[_,_] {n} {k} h′ l′ u′
      h′∈ v v< = maps (msgs c E h v) (msgs∈ E∈ h∈ v v<)

      l′≤u′ : ∀ v → v ℕ.< n → ∀ j → j ℕ.< k → l′ j ≤ u′ j
      l′≤u′ v v< j j< = ≤-trans (_∈[_,_].lo z∈) (_∈[_,_].hi z∈)
        where z∈ = h′∈ v v< j j<

      -- The clamped value, before clamping.
      raw : ℕ → ℕ → A
      raw v j = ⟦ netFor j (j <? k) ⟧ˢᵉᵗᵈ n (msgs c E ĥ v)

      ĥ′≈ : ∀ v j → ĥ′ v j ≈ ((raw v j ⊔ l′ j) ⊓ u′ j)
      ĥ′≈ v j = ⟦clampˢ⟧ (l′ j) (u′ j) (netFor j (j <? k)) n (msgs c E ĥ v)

      ĥ′∈ : _∈ᵀ[_,_] {n} {k} ĥ′ l′ u′
      ĥ′∈ v v< j j< =
        mk∈ (≤-respʳ-≈ (sym (ĥ′≈ v j)) (⊓-glb (y≤x⊔y (raw v j) (l′ j)) (l′≤u′ v v< j j<)))
            (≤-respˡ-≈ (sym (ĥ′≈ v j)) (x⊓y≤y _ (u′ j)))

      cl′ : Closeᵀ n k 1/[1+ μ′ ] h′ ĥ′
      cl′ v v< j j< =
        ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (ĥ′≈ v j))))
          (∣x-clamp∣≤ (_∈[_,_].lo z∈) (_∈[_,_].hi z∈)
            (half μ′ (est e (msgs c E h v) (msgs c E ĥ v) (msgs∈ E∈ h∈ v v<) (msgs∈ E∈ ĥ∈ v v<)
                          (msgs-close {E = E} (0≤1/[1+] (ω e)) cl v) j j<)
                     (netFor-ok j (j <? k) j< (msgs c E ĥ v) (msgs∈ E∈ ĥ∈ v v<))))
        where z∈ = h′∈ v v< j j<

relu-mpnn : IsArchimedean → ∀ c n lE uE d l u → MPNN-UAT c n lE uE d l u
relu-mpnn arch c n lE uE d l u T m =
  net , rounds≡ , λ E x E∈ x∈ → est E x x E∈ x∈ x∈ (λ v _ i _ → ∣x-x∣≤ (x v i) (0≤1/[1+] μ))
  where open Proof.Robust (Proof.robust arch c n lE uE T m)
