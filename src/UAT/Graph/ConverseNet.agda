{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The WL converse for R > 0, given nets (UAT.md, phase 8).
--
--   Net δ                reference graphs in the boxes and a layout, such
--                        that every graph in the boxes is, in a double
--                        negation, within δ (in every feature, node for
--                        node) of one of them
--   converse-net         if every δ = 1/[1+ k ] has a Net, then
--                        WL-Converse holds for R = suc R′
--
-- The target is the reference-distance network of UAT.Graph.RefRounds
-- (round 1, R′ rounds of distances) followed by the readout
--   ρ s = max over reference graphs a of (F a − Λ · D_a s)
-- with D_a the matching distance of the final states to the states
-- of the nodes of a, Λ a natural number computed from the modulus.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.ConverseNet
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Function.Bundles using (module Equivalence)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Negation using (DoubleNegation)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣x-y∣≈∣y-x∣; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤-intro; ∣+∣≤; ∣∣≤-resp-≈; ∣∣≤⇔)
open import Upstream.Order.Properties isPseudoOrder using (¬¬-≤)

open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; x-y+y≈x; +-mono-≤-≤; +-mono-<ˡ)
open import Data.Real.Abstract.Field.Abs F L using (*-mono-≤ˡ; 0≤*0≤)
open import Upstream.Field.Properties F using (≤⇒-≤0; x≤x+y; x-y≤x; x-y≤x-z+c)
open import Upstream.Field.Abs F L using (≤-shift; ≤-shift⁻¹; ∣x-y∣≤⇐)
open import UAT.Base F L using (Point; Close; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsPerm; Symmetricᵀ; IsUniformlyContinuousᵀ)
open import UAT.Graph.Base F L using (Edges; _∈ᴱ[_,_])
open import UAT.Graph.Match F L
open import UAT.Graph.Perm F L using (IsPerm-inv)
open import UAT.Graph.Ref F L
open import UAT.Graph.RefRounds F L
open import UAT.Graph.RefMP F L
open import UAT.Graph.Converse F L using (WL~; WL~ᴳ; WLModulus; WL-Converse; idPerm)
open import UAT.Graph.MPNN F L using (MP; ⟦_⟧ᵐᵖ; roundsᵗ)

module _ (c n d : ℕ) (lE uE : Point) (l u : Point) where

  -- Graphs within δ, node for node
  Near : A → Edges → Tuple → Edges → Tuple → Set ℓ₃
  Near δ E x E′ x′ =
    (∀ v w → v ℕ.< n → w ℕ.< n → Close c δ (E v w) (E′ v w)) ×
    (∀ v → v ℕ.< n → Close d δ (x v) (x′ v))

  record Net (δ : A) : Set (a ⊔ˡ ℓ₃) where
    field
      Ly    : Layout n
      Ea    : ℕ → Edges
      xa    : ℕ → Tuple
      Ea∈   : ∀ a → a ℕ.< Layout.N Ly → _∈ᴱ[_,_] {n} {c} (Ea a) lE uE
      xa∈   : ∀ a → a ℕ.< Layout.N Ly → _∈ᵀ[_,_] {n} {d} (xa a) l u
      cover : ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
              DoubleNegation (Σ[ a ∈ ℕ ] (a ℕ.< Layout.N Ly × Near δ (Ea a) (xa a) E x))

  near⇒WL~ : ∀ r {δ E x E′ x′} → Near δ E x E′ x′ → ∀ v → v ℕ.< n → WL~ n c d r δ E E′ x x′ v v
  near⇒WL~ zero    nr v v< = proj₂ nr v v<
  near⇒WL~ (suc r) nr v v< = (λ i → i) , idPerm n , λ w w< → proj₁ nr v w v< w< , near⇒WL~ r nr w w<

  near⇒WL~ᴳ : ∀ r {δ E x E′ x′} → Near δ E x E′ x′ → WL~ᴳ n c d r δ E E′ x x′
  near⇒WL~ᴳ r nr = (λ i → i) , idPerm n , near⇒WL~ r nr

  Near-mono : ∀ {δ ε E x E′ x′} → δ ≤ ε → Near δ E x E′ x′ → Near ε E x E′ x′
  Near-mono δ≤ε (e , s) =
    (λ v w v< w< i i< → ≤-trans (e v w v< w< i i<) δ≤ε) , (λ v v< i i< → ≤-trans (s v v< i i<) δ≤ε)

------------------------------------------------------------------------
-- Real-number helpers

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The readout

module _ (c n d : ℕ) (lE uE : Point) (l u : Point) where

  module Readout {δ} (nt : Net c n d lE uE l u δ) (Φ : Edges → Tuple → A) (Mn q : ℕ) where
    open Net nt
    open Layout Ly

    Λ : A
    Λ = fromℕ (suc q)

    0≤Λ : 0# ≤ Λ
    0≤Λ = 0≤fromℕ (suc q)

    costR : ℕ → ℕ → Point → A
    costR a u y = y (idx a u)

    Dg : ℕ → Tuple → A
    Dg a s = matchD n 1# (costR a) s

    term : ℕ → Tuple → A
    term a s = Φ (Ea a) (xa a) - (Λ * Dg a s)

    ρ : Tuple → A
    ρ s = supᵗ (- fromℕ Mn) N (λ a → term a s)

    Dg-0≤ : ∀ a s → 0# ≤ Dg a s
    Dg-0≤ a s = 0≤match n 1# (costR a) (<⇒≤ 0<1) s

    Dg-≤1 : ∀ a s → Dg a s ≤ 1#
    Dg-≤1 a s = match-≤t n 1# (costR a) s

    Dg-lip : ∀ a {s s′ ε} → a ℕ.< N → 0# ≤ ε → (∀ w → w ℕ.< n → Close dim ε (s w) (s′ w)) →
             Dg a s ≤ (Dg a s′ + ε)
    Dg-lip a {s} {s′} a< 0≤ε cl =
      match-lip n 1# (costR a) s s′ 0≤ε (λ j w j< w< → ≤-shift (cl w w< (idx a j) (idx-lt a j a< j<)))

    Dg-sym : ∀ a σ → IsPerm n σ → ∀ s → Dg a (λ i → s (σ i)) ≈ Dg a s
    Dg-sym a σ p s = match-sym n 1# (costR a) s σ p

    term-lip : ∀ a {s s′ ε} → a ℕ.< N → 0# ≤ ε → (∀ w → w ℕ.< n → Close dim ε (s w) (s′ w)) →
               term a s ≤ (term a s′ + (Λ * ε))
    term-lip a {s} {s′} {ε} a< 0≤ε cl =
      x-y≤x-z+c (≤-trans (*-mono-≤ˡ 0≤Λ (Dg-lip a {s′} {s} a< 0≤ε (λ w w< i i< → ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) (cl w w< i i<))))
                       (≤-respʳ-≈ (distribˡ Λ (Dg a s) ε) ≤-refl))

    ρ-lip : ∀ {s s′ ε} → 0# ≤ ε → (∀ w → w ℕ.< n → Close dim ε (s w) (s′ w)) →
            ρ s ≤ (ρ s′ + (Λ * ε))
    ρ-lip {s} {s′} {ε} 0≤ε cl =
      supᵗ-lip (- fromℕ Mn) N (0≤*0≤ 0≤Λ 0≤ε) (λ a a< → term-lip a a< 0≤ε cl)

    ρ-sym : Symmetricᵀ n ρ
    ρ-sym σ p s = supᵗ-cong (- fromℕ Mn) N (λ a a< →
      +-cong refl (-‿cong (*-cong refl (Dg-sym a σ p s))))

    ρ-uc : IsUniformlyContinuousᵀ n dim (λ _ → 0#) (λ _ → 1#) ρ
    ρ-uc = record
      { ω = λ m → m ⊗ q
      ; est = λ m x y _ _ cl →
          ∣x-y∣≤⇐ (≤-respʳ-≈ (+-cong refl (1/[1+]-⊗ m q)) (ρ-lip {x} {y} (0≤1/[1+] (m ⊗ q)) cl))
                (≤-respʳ-≈ (+-cong refl (1/[1+]-⊗ m q))
                  (ρ-lip {y} {x} (0≤1/[1+] (m ⊗ q))
                    (λ w w< i i< → ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) (cl w w< i i<))))
      }

------------------------------------------------------------------------
-- The graph distance measures refinement up to δ

module _ (c n d : ℕ) (lE uE : Point) (l u : Point) where

  module Chars {δ} (nt : Net c n d lE uE l u δ) (R′ : ℕ) where
    open Net nt
    open Layout Ly

    Dg-complete : ∀ a {E x δ′} → a ℕ.< N → 0# ≤ δ′ →
                  WL~ᴳ n c d (suc R′) δ′ (Ea a) E (xa a) x →
                  matchD n 1# (λ u y → y (idx a u)) (st c n d Ly Ea xa R′ E x) ≤ δ′
    Dg-complete a {E} {x} {δ′} a< 0≤δ′ (π , p , f) =
      ≤-trans (match-≤σ n 1# (λ u y → y (idx a u)) (st c n d Ly Ea xa R′ E x) π p)
        (≤-trans (x⊓y≤x _ 1#)
          (maxᵗ-lub n 0≤δ′ (λ j j< → st-complete c n d Ly Ea xa R′ a j (π j) j< 0≤δ′ (f j j<))))

    Dg-sound : ∀ a {E x δ′} → a ℕ.< N → δ′ ≤ 1# →
               matchD n 1# (λ u y → y (idx a u)) (st c n d Ly Ea xa R′ E x) < δ′ →
               WL~ᴳ n c d (suc R′) δ′ (Ea a) E (xa a) x
    Dg-sound a {E} {x} {δ′} a< δ′≤1 D< = go (match-sound n 1# (λ u y → y (idx a u)) (st c n d Ly Ea xa R′ E x) δ′≤1 D<)
      where
      go : _ → _
      go (σ , p , ok) = σ , p , λ j j< → st-sound c n d Ly Ea xa R′ a j (σ j) j< δ′≤1 (ok j j<)

------------------------------------------------------------------------
-- A bound for the target, from a coarse net

module _ (c n d : ℕ) (lE uE : Point) (l u : Point) where

  bounded : ∀ {R′ δ} (nt : Net c n d lE uE l u δ) (Φ : Edges → Tuple → A) (ω : ℕ → ℕ) →
            δ ≤ 1/[1+ ω 0 ] →
            (∀ E E′ x x′ → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᴱ[_,_] {n} {c} E′ lE uE →
               _∈ᵀ[_,_] {n} {d} x l u → _∈ᵀ[_,_] {n} {d} x′ l u →
               WL~ᴳ n c d (suc R′) 1/[1+ ω 0 ] E E′ x x′ → ∣ Φ E x - Φ E′ x′ ∣ ≤ 1/[1+ 0 ]) →
            Σ[ S ∈ A ] ((∀ a → a ℕ.< Layout.N (Net.Ly nt) → ∣ Φ (Net.Ea nt a) (Net.xa nt a) ∣ ≤ S) ×
              ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u → ∣ Φ E x ∣ ≤ (S + 1#))
  bounded {R′} nt Φ ω δ≤ hyp =
    maxᵗ N (λ a → ∣ Φ (Ea a) (xa a) ∣) ,
    (λ a a< → maxᵗ-≥ N _ a a<) ,
    λ E x E∈ x∈ → ¬¬-≤ (cover E x E∈ x∈) (λ { (a , a< , nr) →
      let wl = near⇒WL~ᴳ c n d lE uE l u (suc R′) (Near-mono c n d lE uE l u δ≤ nr)
          d1 = hyp (Ea a) E (xa a) x (Ea∈ a a<) E∈ (xa∈ a a<) x∈ wl
          dx = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) d1
      in ∣∣≤-resp-≈ (x-y+y≈x (Φ E x) (Φ (Ea a) (xa a)))
           (≤-respʳ-≈ (+-comm 1# (maxᵗ N (λ a → ∣ Φ (Ea a) (xa a) ∣)))
             (∣+∣≤ (≤-trans dx (1/[1+]≤1 0)) (maxᵗ-≥ N (λ a → ∣ Φ (Ea a) (xa a) ∣) a a<))) })
    where open Net nt; open Layout Ly

------------------------------------------------------------------------
-- The theorem

private
  far-bound : ∀ {pa px m′ W v} → pa ≤ m′ → (- m′) ≤ px → W ≈ (1# + (m′ + m′)) → W ≤ v →
              (pa - v) ≤ px
  far-bound {pa} {px} {m′} {W} {v} pa≤ -m≤ W≈ W≤v =
    ≤-shift⁻¹ (≤-trans pa≤ (≤-trans m≤1+m (≤-respˡ-≈ (sym eq) (+-mono-≤-≤ W≤v -m≤))))
    where
    m≤1+m : m′ ≤ (1# + m′)
    m≤1+m = ≤-respʳ-≈ (+-comm m′ 1#) (x≤x+y {m′} (<⇒≤ 0<1))
    eq : (1# + m′) ≈ (W + (- m′))
    eq = trans (solve 1 (λ M → (con (+ 1) :+ M) := ((con (+ 1) :+ (M :+ M)) :+ (:- M))) refl m′)
               (+-cong (sym W≈) refl)

module _ (c n d : ℕ) (lE uE : Point) (l u : Point) where

  converse-net : IsArchimedean → (∀ k → Net c n d lE uE l u 1/[1+ k ]) → ∀ R′ →
                 WL-Converse c n lE uE d l u (suc R′)
  converse-net arch nets R′ Φ (ω , hyp) m =
    Tg.full R′ Ro.ρ Ro.ρ-uc Ro.ρ-sym , Tg.rounds-full R′ Ro.ρ Ro.ρ-uc Ro.ρ-sym ,
    λ E x E∈ x∈ →
      ≡.subst (λ z → ∣ Φ E x - z ∣ ≤ 1/[1+ m ]) (≡.sym (Tg.sem-full R′ Ro.ρ Ro.ρ-uc Ro.ρ-sym E x))
        (∣x-y∣≤⇐ (Lo E x E∈ x∈) (Up E x E∈ x∈))
    where
    -- a bound for Φ, from a coarse net
    b₀ = bounded c n d lE uE l u (nets (ω 0)) Φ ω ≤-refl (hyp 0)
    Mk = bound-ℕ arch (proj₁ b₀ + 1#)
    Mn = proj₁ Mk

    Mb : ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u → ∣ Φ E x ∣ ≤ fromℕ Mn
    Mb E x E∈ x∈ = ≤-trans (proj₂ (proj₂ b₀) E x E∈ x∈) (proj₂ Mk)

    -- the constants
    h  = m ⊗ 1
    wm = ω h
    K  = wm ⊗ 1
    q  = K ℕ.+ (Mn ℕ.+ Mn) ℕ.* suc K
    kc = (h ⊗ q) ℕ.+ wm

    nt = nets kc
    open Net nt
    open Layout Ly
    module Tg = Target c n d Ly Ea xa lE uE l u
    module Ro = Readout c n d lE uE l u nt Φ Mn q
    module Ch = Chars c n d lE uE l u nt R′

    εm εh δw δh δc : A
    εm = 1/[1+ m ]
    εh = 1/[1+ h ]
    δw = 1/[1+ wm ]
    δh = 1/[1+ K ]
    δc = 1/[1+ kc ]

    0≤εm : 0# ≤ εm
    0≤εm = 0≤1/[1+] m
    0≤εh : 0# ≤ εh
    0≤εh = 0≤1/[1+] h

    hh : (εh + εh) ≈ εm
    hh = 1/[1+]-half m

    εh≤εm : εh ≤ εm
    εh≤εm = ≤-trans (x≤x+y {εh} 0≤εh) (≤-respʳ-≈ hh ≤-refl)

    δh<δw : δh < δw
    δh<δw = <-respˡ-≈ (+-identityʳ δh) (<-respʳ-≈ (1/[1+]-half wm) (+-mono-<ˡ δh (0<1/[1+] K)))

    -- Λ · δh = 2·Mn + 1
    Λδh : (Ro.Λ * δh) ≈ fromℕ (suc (Mn ℕ.+ Mn))
    Λδh = trans (*-cong (fromℕ-* (suc (Mn ℕ.+ Mn)) (suc K)) refl)
            (trans (*-assoc (fromℕ (suc (Mn ℕ.+ Mn))) (fromℕ (suc K)) δh)
              (trans (*-cong refl (1/[1+]-inverse K)) (*-identityʳ _)))

    W≈ : fromℕ (suc (Mn ℕ.+ Mn)) ≈ (1# + (fromℕ Mn + fromℕ Mn))
    W≈ = +-cong refl (fromℕ-+ Mn Mn)

    Up : ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
        Ro.ρ (st c n d Ly Ea xa R′ E x) ≤ (Φ E x + εm)
    Up E x E∈ x∈ = supᵗ-lub (- fromℕ Mn) N
      (≤-trans (proj₁ (Equivalence.to ∣∣≤⇔ (Mb E x E∈ x∈))) (x≤x+y {Φ E x} 0≤εm))
      (λ a a< → each a a<)
      where
      s = st c n d Ly Ea xa R′ E x
      Φa≤ : ∀ a → a ℕ.< N → Φ (Ea a) (xa a) ≤ fromℕ Mn
      Φa≤ a a< = ∣∣≤-lower (Mb (Ea a) (xa a) (Ea∈ a a<) (xa∈ a a<))
      0≤ΛD : ∀ a → 0# ≤ (Ro.Λ * Ro.Dg a s)
      0≤ΛD a = 0≤*0≤ Ro.0≤Λ (Ro.Dg-0≤ a s)
      each : ∀ a → a ℕ.< N → Ro.term a s ≤ (Φ E x + εm)
      each a a< = go (cotrans δh<δw (Ro.Dg a s))
        where
        go : _ ⊎ _ → _
        go (inj₂ D<δw) =
          ≤-trans (x-y≤x (0≤ΛD a))
            (≤-trans (≤-shift (hyp h (Ea a) E (xa a) x (Ea∈ a a<) E∈ (xa∈ a a<) x∈
                               (Ch.Dg-sound a a< (1/[1+]≤1 wm) D<δw)))
                     (+-mono-≤ˡ (Φ E x) εh≤εm))
        go (inj₁ δh<D) =
          ≤-trans (far-bound (Φa≤ a a<) (proj₁ (Equivalence.to ∣∣≤⇔ (Mb E x E∈ x∈))) W≈
                    (≤-respˡ-≈ Λδh (*-mono-≤ˡ Ro.0≤Λ (<⇒≤ δh<D))))
                  (x≤x+y {Φ E x} 0≤εm)

    Lo : ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
        Φ E x ≤ (Ro.ρ (st c n d Ly Ea xa R′ E x) + εm)
    Lo E x E∈ x∈ = ¬¬-≤ (cover E x E∈ x∈) (λ { (a , a< , nr) →
      let s    = st c n d Ly Ea xa R′ E x
          δc≤δw = shrink-ʳ (h ⊗ q) wm {δc} ≤-refl
          δc≤δq = shrink-ˡ (h ⊗ q) wm {δc} ≤-refl
          wlc  = near⇒WL~ᴳ c n d lE uE l u (suc R′) nr
          wlw  = near⇒WL~ᴳ c n d lE uE l u (suc R′) (Near-mono c n d lE uE l u δc≤δw nr)
          D≤   = Ch.Dg-complete a a< (0≤1/[1+] kc) wlc
          dd   = hyp h (Ea a) E (xa a) x (Ea∈ a a<) E∈ (xa∈ a a<) x∈ wlw
          Φx≤  = ≤-shift (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) dd)
          ΛD≤  = ≤-trans (*-mono-≤ˡ Ro.0≤Λ D≤)
                   (≤-trans (*-mono-≤ˡ Ro.0≤Λ δc≤δq) (≤-respʳ-≈ (1/[1+]-⊗ h q) ≤-refl))
          c1   : Φ (Ea a) (xa a) ≤ (Ro.term a s + εh)
          c1   = ≤-trans (≤-respˡ-≈ (x-y+y≈x (Φ (Ea a) (xa a)) (Ro.Λ * Ro.Dg a s))
                            (+-mono-≤ˡ (Ro.term a s) ΛD≤)) ≤-refl
          term≤ρ = supᵗ-≥ (- fromℕ Mn) N (λ a′ → Ro.term a′ s) a a<
      in ≤-trans Φx≤
           (≤-trans (+-mono-≤ εh c1)
             (≤-trans (+-mono-≤ εh (+-mono-≤ εh term≤ρ))
               (≤-respʳ-≈ (trans (+-assoc (Ro.ρ s) εh εh) (+-cong refl hh)) ≤-refl))) })
