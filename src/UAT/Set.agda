{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep sets are universal (UAT.md, phase 4, step 4): every uniformly
-- continuous symmetric f of N elements of [l, u] (l ≤ u) is within
-- 1/[1+ n ] of a ReLU network ρ (Σᵢ φ xᵢ).
--
--   rampᵈ c s       clamp₀¹ (s·y + c) as a ReLU network with one hidden
--                   layer of two units: relu w − relu (w − 1)
--   φᵈ l S′ K       the soft-count features φᴴ k of UAT.PL.Histogram,
--                   k ≤ K, side by side (stackᵈ): exact, depth 1
--   relu-deep-sets  DeepSets-UAT 1 N l u.  The histogram theorem gives
--                   f ≈ g ∘ hist with g = f ∘ decode, to 1/[1+ n ⊗ 1 ].
--                   g is uniformly continuous on the box [0, N]ᴷ⁺¹ of
--                   soft counts (decode moves by at most (K + 1)·δ when
--                   every count moves by δ: σ j and ⊓ u are
--                   nonexpansive and h ≤ 1), with modulus ω m ⊗ K; so
--                   relu-uat-box-log gives ρ ≈ g, to 1/[1+ n ⊗ 1 ], at
--                   depth 1 + ⌈log₂ (K + 2)⌉.
--
-- l ≤ u is assumed: decode lands in [l, u]ᴺ only then.  (For N ≥ 1 it
-- follows from any x in the box, but the network is built before x is
-- given.)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Set
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; *-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; ∣∣≤-resp-≈; 0≤*0≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-⊗; 1/[1+]-half)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ--; Σ-nonneg; Σ-mono<; Σ-∣∣≤; Σ-*ʳ)
open import Upstream.Field.Lattice F L using (x-[x-y]⊔0; [x⊔0-c]⊔0)
open import Upstream.Field.Abs F L using (∣x⊓u-y⊓u∣≤)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; IsUniformlyContinuousᴮ)
open import UAT.Family using (_∷ᶠ_)
open import UAT.Net.Deep F L using (Deep; out; hid; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; stackᵈ; ⟦stackᵈ⟧)
open import UAT.Net.Set F L using (SetNet; feat; ⟦_⟧ˢᵉᵗ; DeepSets-UAT)
open import UAT.PL.Histogram F L using (clamp; clamp-cong; clamp-nonneg; σ; σ-lip; φᴴ; histᴴ; decodeᴴ; histogram; Σ-1)
open import UAT.ReLU.Box F L using (relu-uat-box-log)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The features, exactly

-- clamp₀¹ (s·y + c) = relu w − relu (w − 1), w = s·y + c.
rampᵈ : A → A → Deep 1 1 1
rampᵈ c s =
  hid {k = 2} (record { W = λ _ _ → s ; b = c ∷ᶠ (λ _ → c - 1#) })
      (out (record { W = λ _ → 1# ∷ᶠ (λ _ → - 1#) ; b = λ _ → 0# }))

⟦rampᵈ⟧ : ∀ c s x → ⟦ rampᵈ c s ⟧ᵈ x 0 ≈ clamp ((s * x 0) + c)
⟦rampᵈ⟧ c s x =
  trans (solve 2 (λ p q → ((con (+ 0) :+ (con (+ 1) :* p)) :+ ((:- con (+ 1)) :* q)) :+ con (+ 0) := p :- q)
               refl (w ⊔ 0#) (w′ ⊔ 0#))
  (trans (+-cong refl (-‿cong (trans (⊔-cong w′≈ refl) (sym ([x⊔0-c]⊔0 (<⇒≤ 0<1) w)))))
  (trans (x-[x-y]⊔0 (w ⊔ 0#) 1#) (clamp-cong (+-cong (+-identityˡ (s * x 0)) refl))))
  where
  w  = (0# + (s * x 0)) + c
  w′ = (0# + (s * x 0)) + (c - 1#)

  w′≈ : w′ ≈ (w - 1#)
  w′≈ = solve 3 (λ y c o → y :+ (c :- o) := (y :+ c) :- o) refl (0# + (s * x 0)) c 1#

-- Output k is φᴴ l S′ k, for k ≤ K.
φᵈ : A → ℕ → (K : ℕ) → Deep 1 1 (suc K)
φᵈ l S′ K = stackᵈ K (λ k → rampᵈ (fromℕ (suc k) + (l * S)) (- S))
  where S = fromℕ (suc S′)

⟦φᵈ⟧ : ∀ l S′ K k y → k ℕ.≤ K → feat (φᵈ l S′ K) k y ≈ φᴴ l S′ k y
⟦φᵈ⟧ l S′ K k y k≤K =
  trans (⟦stackᵈ⟧ K _ (λ _ → y) k k≤K)
  (trans (⟦rampᵈ⟧ (fromℕ (suc k) + (l * S)) (- S) (λ _ → y))
         (clamp-cong (solve 4 (λ J l S y → ((:- S) :* y) :+ (J :+ (l :* S)) := J :- ((y :- l) :* S))
                              refl (fromℕ (suc k)) l S y)))
  where S = fromℕ (suc S′)

------------------------------------------------------------------------
-- The theorem

relu-deep-sets : IsArchimedean → ∀ N l u → l ≤ u → DeepSets-UAT 1 N l u
relu-deep-sets arch N l u l≤u f (uc , symm) n = net , within
  where
  open IsUniformlyContinuousᴮ uc
  e = n ⊗ 1

  H  = histogram arch N l u f uc symm e
  S′ = proj₁ H
  K  = proj₁ (proj₂ H)
  Kf = suc K
  h  = 1/[1+ S′ ]

  0≤h = 0≤1/[1+] S′

  dec : Point → Point
  dec = decodeᴴ l u S′ Kf

  -- The readout target, on the box of soft counts.
  g : Point → A
  g C = f (dec C)

  lC uC : Point
  lC _ = 0#
  uC _ = fromℕ N

  dec∈ : ∀ C → _∈ᴮ[_,_] {N} (dec C) (λ _ → l) (λ _ → u)
  dec∈ C j _ =
    mk∈ (⊓-glb (≤-respˡ-≈ (+-identityʳ l) (+-mono-≤ˡ l (0≤*0≤ 0≤h (Σ-nonneg Kf (λ k → clamp-nonneg _))))) l≤u)
        (x⊓y≤y _ _)

  -- Every count moving by δ moves each decoded point by (K + 1)·h·δ.
  close : ∀ m C C′ → Close Kf 1/[1+ ω m ⊗ K ] C C′ → Close N 1/[1+ ω m ] (dec C) (dec C′)
  close m C C′ cl j _ =
    ∣x⊓u-y⊓u∣≤
      (∣∣≤-resp-≈ (solve 4 (λ l h X Y → h :* (X :- Y) := (l :+ (h :* X)) :- (l :+ (h :* Y))) refl l h (ΣA C) (ΣA C′))
        (≤-trans (∣*∣≤ (∣∣≤-nonneg 0≤h) sums)
                 (≤-respʳ-≈ (*-identityˡ _) (*-mono-≤-nonneg (0≤1/[1+] (ω m)) (1/[1+]≤1 S′)))))
    where
    δC = 1/[1+ ω m ⊗ K ]

    ΣA : Point → A
    ΣA D = Σ[< Kf ] (λ k → σ j (D k))

    total : (Σ[< Kf ] (λ _ → δC)) ≈ 1/[1+ ω m ]
    total = trans (Σ-cong Kf (λ _ → sym (*-identityˡ δC)))
            (trans (Σ-*ʳ δC (λ _ → 1#) Kf) (trans (*-cong (Σ-1 Kf) refl) (1/[1+]-⊗ (ω m) K)))

    sums : ∣ ΣA C - ΣA C′ ∣ ≤ 1/[1+ ω m ]
    sums = ∣∣≤-resp-≈ (Σ-- _ _ Kf)
             (≤-trans (Σ-∣∣≤ _ Kf)
               (≤-trans (Σ-mono< Kf (λ k k< → σ-lip j (cl k k<))) (≤-respʳ-≈ total ≤-refl)))

  guc : IsUniformlyContinuousᴮ Kf lC uC g
  guc = record
    { ω   = λ m → ω m ⊗ K
    ; est = λ m C C′ _ _ cl → est m (dec C) (dec C′) (dec∈ C) (dec∈ C′) (close m C C′ cl)
    }

  R = relu-uat-box-log arch Kf lC uC g guc e
  ρ = proj₁ R

  net : SetNet 1
  net = record { K = Kf ; Dρ = suc ⌈log₂ (suc Kf) ⌉ ; φ = φᵈ l S′ K ; ρ = ρ }

  within : ∀ x → _∈ᴮ[_,_] {N} x (λ _ → l) (λ _ → u) → ∣ f x - ⟦ net ⟧ˢᵉᵗ N x ∣ ≤ 1/[1+ n ]
  within x x∈ =
    ∣∣≤-resp-≈ split
      (≤-respʳ-≈ (1/[1+]-half n)
        (∣+∣≤ (proj₂ (proj₂ H) x x∈) (∣∣≤-resp-≈ (+-cong refl (-‿cong (sym feat≈))) (proj₂ R Hx Hx∈))))
    where
    Hx = histᴴ l S′ N x

    Hx∈ : _∈ᴮ[_,_] {Kf} Hx lC uC
    Hx∈ k _ = mk∈ (Σ-nonneg N (λ i → clamp-nonneg _)) (≤-respʳ-≈ (Σ-1 N) (Σ-mono< N (λ i _ → x⊓y≤y _ _)))

    feat≈ : ⟦ net ⟧ˢᵉᵗ N x ≈ ⟦ ρ ⟧ᵈ Hx 0
    feat≈ = ⟦⟧ᵈ-cong ρ (λ k k< → Σ-cong N (λ i → ⟦φᵈ⟧ l S′ K k (x i) (ℕP.≤-pred k<))) 0

    split : ((f x - g Hx) + (g Hx - ⟦ net ⟧ˢᵉᵗ N x)) ≈ (f x - ⟦ net ⟧ˢᵉᵗ N x)
    split = solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (f x) (g Hx) (⟦ net ⟧ˢᵉᵗ N x)
