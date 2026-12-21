{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The converse of the colour-refinement bound (UAT.md, phase 8).
--
-- Statement.  Exact refinement classes (UAT.Graph.WL) are too coarse
-- for a uniform approximation: a modulus for the factor through the
-- refinement map needs a modulus of injectivity.  So the hypothesis
-- on a target F is quantitative, and is a modulus for refinement:
--
--   WL~ᴳ n c d R δ E E′ h h′   the graphs agree up to δ after R rounds:
--                              WLᴳ with every comparison of features
--                              "within δ" in place of "equal", and without
--                              WL's component "v also agreed after r
--                              rounds": a round of a message-passing
--                              target sees only the messages, not the
--                              node's own previous state, so the
--                              converse is about this coarser relation
--   WLModulus … R F            a modulus ω: graphs in the boxes that
--                              agree up to 1/[1+ ω m ] after R rounds
--                              have targets within 1/[1+ m ]
--   WL-Converse … R            every F with a WLModulus is within
--                              1/[1+ m ] of a message-passing target
--                              with R rounds, on the boxes, for every m
--
-- Classically, on compact boxes, a WLModulus is equivalent to F being
-- constant on exact refinement classes (compactness; the bijections
-- are finite), and by relu-mpnn a message-passing target is within
-- 1/[1+ m ] of an MPNN with R rounds.  Constructively the modulus is
-- the right form of the hypothesis: it is the modulus of injectivity
-- that UAT.md §5 says is needed.  It implies uniform continuity
-- (take π = id), invariance and constancy on exact classes.
--
-- Proved here:
--   wl-modulus-mp      every message-passing target has a WLModulus
--                      with its own number of rounds (the hypothesis
--                      is necessary, and so the statement is sharp)
--   modulus-wl         a WLModulus makes G constant on exact classes
--   converse-0         WL-Converse for R = 0 (given one graph in the
--                      box): a target that does not see the edges is
--                      a readout of the node states
-- R > 0 is UAT.Graph.ConverseNet (converse-net: given nets of the boxes),
-- built from UAT.Graph.Perm, Match, Ref, RefRounds and RefMP; the nets
-- and the theorem for every R are UAT.Graph.GridNet (wl-converse)
-- (UAT.md §4, phase 8).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.Converse
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; Within; mkWithin)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-half; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-lower; ∣x-y∣≈∣y-x∣)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; ∣-∣-tri)
open import Upstream.Complete F using (Within-all⇒≈)

open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤y; ⊓-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x; y≤x⇒x⊔y≈x)

open import UAT.Base F L
  using (Point; Close; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsPerm; IsUniformlyContinuousᵀ; Symmetricᵀ)
open import UAT.Graph.Base F L using (Edges; cat; cat∈; cat-close; _∈ᴱ[_,_]; IsUniformlyContinuousᵀᵛ)
open import UAT.Net.Graph F L using (msgs)
open import UAT.Graph.WL F L using (WL; WLᴳ)
open import UAT.Graph.MPNN F L using (MP; readoutᵗ; roundᵗ; ⟦_⟧ᵐᵖ; roundsᵗ)

------------------------------------------------------------------------
-- Refinement up to δ

module _ (n c d : ℕ) where

  WL~ : (r : ℕ) (δ : A) (E E′ : Edges) (h h′ : Tuple) → ℕ → ℕ → Set ℓ₃
  WL~ zero    δ E E′ h h′ v v′ = Close d δ (h v) (h′ v′)
  WL~ (suc r) δ E E′ h h′ v v′ =
    Σ[ π ∈ (ℕ → ℕ) ] (IsPerm n π ×
      (∀ w → w ℕ.< n → Close c δ (E v w) (E′ v′ (π w)) × WL~ r δ E E′ h h′ w (π w)))

  WL~ᴳ : (r : ℕ) (δ : A) (E E′ : Edges) (h h′ : Tuple) → Set ℓ₃
  WL~ᴳ r δ E E′ h h′ =
    Σ[ π ∈ (ℕ → ℕ) ] (IsPerm n π × (∀ v → v ℕ.< n → WL~ r δ E E′ h h′ v (π v)))

------------------------------------------------------------------------
-- The statement

module _ (c n : ℕ) (lE uE : Point) (d : ℕ) (l u : Point) where

  -- A modulus for refinement, for a target F after R rounds.
  WLModulus : ℕ → (Edges → Tuple → A) → Set _
  WLModulus R G =
    Σ[ ω ∈ (ℕ → ℕ) ] ∀ m E E′ x x′ →
      _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᴱ[_,_] {n} {c} E′ lE uE →
      _∈ᵀ[_,_] {n} {d} x l u → _∈ᵀ[_,_] {n} {d} x′ l u →
      WL~ᴳ n c d R 1/[1+ ω m ] E E′ x x′ → ∣ G E x - G E′ x′ ∣ ≤ 1/[1+ m ]

  -- The converse: F with a modulus is a message-passing target, within
  -- 1/[1+ m ] for every m.
  WL-Converse : ℕ → Set _
  WL-Converse R =
    ∀ G → WLModulus R G → ∀ m →
    Σ[ T ∈ MP c n lE uE d l u ] (roundsᵗ c n lE uE T ≡ R ×
      (∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
         ∣ G E x - ⟦_⟧ᵐᵖ c n lE uE T E x ∣ ≤ 1/[1+ m ]))

------------------------------------------------------------------------
-- Small facts

private
  ∣x-x∣≤ : ∀ x {δ} → 0# ≤ δ → ∣ x - x ∣ ≤ δ
  ∣x-x∣≤ x 0≤δ = ≈0⇒∣∣≤ (-‿inverseʳ x) 0≤δ

  ≈⇒∣∣≤ : ∀ {x y δ} → x ≈ y → 0# ≤ δ → ∣ x - y ∣ ≤ δ
  ≈⇒∣∣≤ {x} {y} x≈y 0≤δ = ≈0⇒∣∣≤ (trans (+-cong x≈y refl) (-‿inverseʳ y)) 0≤δ

  half : ∀ {x y z} m → ∣ x - y ∣ ≤ 1/[1+ m ⊗ 1 ] → ∣ y - z ∣ ≤ 1/[1+ m ⊗ 1 ] → ∣ x - z ∣ ≤ 1/[1+ m ]
  half m p q = ≤-respʳ-≈ (1/[1+]-half m) (∣-∣-tri p q)

  Close-mono : ∀ k {δ ε x y} → δ ≤ ε → Close k δ x y → Close k ε x y
  Close-mono k δ≤ε cl i i< = ≤-trans (cl i i<) δ≤ε

------------------------------------------------------------------------
-- Message-passing targets have a modulus

module _ (c n : ℕ) (lE uE : Point) where

  private
    msgs∈ : ∀ {d l u E h} → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} h l u →
            ∀ v → v ℕ.< n →
            _∈ᵀ[_,_] {n} {c ℕ.+ d} (msgs c E h v) (cat c lE l) (cat c uE u)
    msgs∈ E∈ h∈ v v< w w< = cat∈ c (E∈ v w v< w<) (h∈ w w<)

  -- One round of a target turns agreement up to δ after r + 1 rounds
  -- into agreement up to 1/[1+ e ] of the new states after r.
  step~ : ∀ {d l u k} (G : Tuple → Point)
          (uc : IsUniformlyContinuousᵀᵛ n (c ℕ.+ d) k (cat c lE l) (cat c uE u) G) →
          (∀ j → j ℕ.< k → Symmetricᵀ n (λ y → G y j)) → ∀ e {δ} →
          δ ≤ 1/[1+ IsUniformlyContinuousᵀᵛ.ω uc e ] → δ ≤ 1/[1+ e ] →
          ∀ r {E E′ h h′} → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᴱ[_,_] {n} {c} E′ lE uE →
          _∈ᵀ[_,_] {n} {d} h l u → _∈ᵀ[_,_] {n} {d} h′ l u → ∀ {v v′} → v ℕ.< n → v′ ℕ.< n →
          WL~ n c d (suc r) δ E E′ h h′ v v′ →
          WL~ n c k r 1/[1+ e ] E E′ (λ w → G (msgs c E h w)) (λ w → G (msgs c E′ h′ w)) v v′
  step~ {d} G uc sy e δ≤a δ≤b zero {E} {E′} {h} {h′} E∈ E′∈ h∈ h′∈ {v} {v′} v< v′< (π , p , f) j j< =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sy j j< π p (msgs c E′ h′ v′))))
      (est e (msgs c E h v) (λ w → msgs c E′ h′ v′ (π w))
         (msgs∈ E∈ h∈ v v<) (λ w w< → msgs∈ E′∈ h′∈ v′ v′< (π w) (IsPerm.maps p w w<))
         (λ w w< → cat-close c (Close-mono c δ≤a (proj₁ (f w w<)))
                               (Close-mono d δ≤a (proj₂ (f w w<))))
         j j<)
    where open IsUniformlyContinuousᵀᵛ uc
  step~ G uc sy e δ≤a δ≤b (suc r) E∈ E′∈ h∈ h′∈ v< v′< (π , p , f) =
    π , p , λ w w< → Close-mono c δ≤b (proj₁ (f w w<))
                   , step~ G uc sy e δ≤a δ≤b r E∈ E′∈ h∈ h′∈ w< (IsPerm.maps p w w<) (proj₂ (f w w<))

  wl-modulus-mp : ∀ {d l u} (T : MP c n lE uE d l u) →
                  WLModulus c n lE uE d l u (roundsᵗ c n lE uE T) (⟦_⟧ᵐᵖ c n lE uE T)
  wl-modulus-mp (readoutᵗ ρ uc sy) =
    (λ m → ω (m ⊗ 1)) ,
    λ m E E′ x x′ E∈ E′∈ x∈ x′∈ (π , p , f) →
      half m (est (m ⊗ 1) x (λ v → x′ (π v)) x∈ (λ v v< → x′∈ (π v) (IsPerm.maps p v v<)) f)
             (≈⇒∣∣≤ (sy π p x′) (0≤1/[1+] (m ⊗ 1)))
    where open IsUniformlyContinuousᵀ uc
  wl-modulus-mp {d} {l} {u} (roundᵗ k l′ u′ G uc sy mapsᵗ T) =
    (λ m → ωG (ω′ m) ℕ.+ ω′ m) ,
    λ m E E′ x x′ E∈ E′∈ x∈ x′∈ (π , p , f) →
      proj₂ (wl-modulus-mp T) m E E′ (λ w → G (msgs c E x w)) (λ w → G (msgs c E′ x′ w)) E∈ E′∈
        (λ v v< → mapsᵗ (msgs c E x v) (msgs∈ E∈ x∈ v v<))
        (λ v v< → mapsᵗ (msgs c E′ x′ v) (msgs∈ E′∈ x′∈ v v<))
        (π , p , λ v v< →
          step~ G uc sy (ω′ m) (shrink-ˡ (ωG (ω′ m)) (ω′ m) ≤-refl) (shrink-ʳ (ωG (ω′ m)) (ω′ m) ≤-refl)
                (roundsᵗ c n lE uE T) E∈ E′∈ x∈ x′∈ v< (IsPerm.maps p v v<) (f v v<))
    where
    open IsUniformlyContinuousᵀᵛ uc renaming (ω to ωG)
    ω′ = proj₁ (wl-modulus-mp T)

------------------------------------------------------------------------
-- R = 0: a target that does not see the edges is a readout

-- The identity permutation.
idPerm : ∀ N → IsPerm N (λ i → i)
idPerm N = record
  { inv = λ i → i ; maps = λ i i< → i< ; inv-maps = λ i i< → i<
  ; σ∘inv = λ j _ → ≡.refl ; inv∘σ = λ i _ → ≡.refl }

-- Coordinatewise clamping of node states into [l, u]: the readout is
-- defined, and symmetric, on all of Aⁿᵈ.
module _ (n d : ℕ) (l u : Point) where

  clampᵀ : Tuple → Tuple
  clampᵀ x v i = (x v i ⊔ l i) ⊓ u i

  clamp∈ : (∀ i → i ℕ.< d → l i ≤ u i) → ∀ x → _∈ᵀ[_,_] {n} {d} (clampᵀ x) l u
  clamp∈ lu x v v< i i< = mk∈ (⊓-glb (y≤x⊔y (x v i) (l i)) (lu i i<)) (x⊓y≤y _ (u i))

  clamp≈ : ∀ {x} → _∈ᵀ[_,_] {n} {d} x l u → ∀ v → v ℕ.< n → ∀ i → i ℕ.< d → clampᵀ x v i ≈ x v i
  clamp≈ x∈ v v< i i< =
    trans (⊓-cong (y≤x⇒x⊔y≈x (_∈[_,_].lo z∈)) refl) (x≤y⇒x⊓y≈x (_∈[_,_].hi z∈))
    where z∈ = x∈ v v< i i<

converse-0 : IsArchimedean → ∀ c n lE uE d l u → (∀ i → i ℕ.< d → l i ≤ u i) →
             ∀ E₀ → _∈ᴱ[_,_] {n} {c} E₀ lE uE → WL-Converse c n lE uE d l u 0
converse-0 arch c n lE uE d l u lu E₀ E₀∈ G (ω , hyp) m =
  readoutᵗ ρ ucρ syρ , ≡.refl ,
  λ E x E∈ x∈ → hyp m E E₀ x (clampᵀ n d l u x) E∈ E₀∈ x∈ (clamp∈ n d l u lu x)
                  ((λ v → v) , idPerm n , λ v v< i i< → ≈⇒∣∣≤ (sym (clamp≈ n d l u x∈ v v< i i<)) (0≤1/[1+] (ω m)))
  where
  ρ : Tuple → A
  ρ x = G E₀ (clampᵀ n d l u x)

  ucρ : IsUniformlyContinuousᵀ n d l u ρ
  ucρ = record
    { ω = ω
    ; est = λ k x y x∈ y∈ cl →
        hyp k E₀ E₀ (clampᵀ n d l u x) (clampᵀ n d l u y) E₀∈ E₀∈
          (clamp∈ n d l u lu x) (clamp∈ n d l u lu y)
          ((λ v → v) , idPerm n , λ v v< i i< →
            ∣∣≤-resp-≈ (+-cong (sym (clamp≈ n d l u x∈ v v< i i<)) (-‿cong (sym (clamp≈ n d l u y∈ v v< i i<))))
                       (cl v v< i i<))
    }

  syρ : Symmetricᵀ n ρ
  syρ σ p x = Within-all⇒≈ arch (λ k → mkWithin (∣∣≤-lower (d≤ k)) (∣∣≤-lower (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) (d≤ k))))
    where
    d≤ : ∀ k → ∣ ρ (λ i → x (σ i)) - ρ x ∣ ≤ 1/[1+ k ]
    d≤ k = hyp k E₀ E₀ (clampᵀ n d l u (λ i → x (σ i))) (clampᵀ n d l u x) E₀∈ E₀∈
             (clamp∈ n d l u lu _) (clamp∈ n d l u lu x)
             (σ , p , λ v v< i i< → ∣x-x∣≤ _ (0≤1/[1+] (ω k)))

------------------------------------------------------------------------
-- A modulus implies constancy on exact refinement classes

WL⇒WL~ : ∀ n c d r {δ E E′ h h′ v v′} → 0# ≤ δ →
         WL n c d r E E′ h h′ v v′ → WL~ n c d r δ E E′ h h′ v v′
WL⇒WL~ n c d zero    0≤δ p = λ i i< → ≈⇒∣∣≤ (p i i<) 0≤δ
WL⇒WL~ n c d (suc r) 0≤δ (q , π , p , f) =
  π , p ,
  λ w w< → (λ i i< → ≈⇒∣∣≤ (proj₁ (f w w<) i i<) 0≤δ) , WL⇒WL~ n c d r 0≤δ (proj₂ (f w w<))

modulus-wl : IsArchimedean → ∀ c n lE uE d l u R G → WLModulus c n lE uE d l u R G →
             ∀ {E E′ x x′} → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᴱ[_,_] {n} {c} E′ lE uE →
             _∈ᵀ[_,_] {n} {d} x l u → _∈ᵀ[_,_] {n} {d} x′ l u →
             WLᴳ n c d R E E′ x x′ → G E x ≈ G E′ x′
modulus-wl arch c n lE uE d l u R G (ω , hyp) {E} {E′} {x} {x′} E∈ E′∈ x∈ x′∈ (π , p , f) =
  Within-all⇒≈ arch (λ m →
    let d≤ = hyp m E E′ x x′ E∈ E′∈ x∈ x′∈
               (π , p , λ v v< → WL⇒WL~ n c d R (0≤1/[1+] (ω m)) (f v v<))
    in mkWithin (∣∣≤-lower d≤) (∣∣≤-lower (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) d≤)))
