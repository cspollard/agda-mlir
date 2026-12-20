{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Derivative.Theorems
-- (UPSTREAM.md).  Same parameters as the target module.
--
-- The fundamental theorem in the form "a Riemann sum of the derivative
-- approximates the increment", with no integral and no grid location:
--
--   riemann-est   IsDerivative p q Q Q′ and n points x + c τ (c ≤ n) in
--                 [ p , q ] with ∣ τ ∣ ≤ 1/[1+ ω m ] give
--                   ∣ (Q (x + n τ) − Q x) − τ Σ_{c<n} Q′ (x + c τ) ∣
--                       ≤ n · (1/[1+ m ] · ∣ τ ∣) .
--
-- Proof: the increment telescopes over the n cells [ x + c τ , x + (c+1) τ ],
-- and on each the derivative estimate is a bound on the remainder.
-- The point x + 0 τ is written as such (no congruence of Q is used).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Derivative.Riemann
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣-x∣≈∣x∣; ∣∣-cong)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ--; Σ-*ˡ; Σ-telescope)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_])
open import Upstream.Series.Base F L using (Σ-bound-const)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

riemann-est : ∀ {p q Q Q′} (D : IsDerivative p q Q Q′) m x τ n →
              (∀ c → c ℕ.≤ n → (x + (fromℕ c * τ)) ∈[ p , q ]) →
              ∣ τ ∣ ≤ 1/[1+ IsDerivative.ω D m ] →
              ∣ (Q (x + (fromℕ n * τ)) - Q (x + (fromℕ 0 * τ))) - (τ * (Σ[< n ] λ c → Q′ (x + (fromℕ c * τ)))) ∣
                ≤ (fromℕ n * (1/[1+ m ] * ∣ τ ∣))
riemann-est {Q = Q} {Q′ = Q′} D m x τ n in∈ close =
  ∣∣≤-resp-≈ eq (Σ-bound-const {e = e} {c = 1/[1+ m ] * ∣ τ ∣} n bd)
  where
  open IsDerivative D renaming (ω to ωD; est to estD)

  xc : ℕ → A
  xc c = x + (fromℕ c * τ)

  e : ℕ → A
  e c = (Q (xc (suc c)) - Q (xc c)) - (τ * Q′ (xc c))

  -- the sum of the cell errors is the left-hand side
  eq : (Σ[< n ] e) ≈ ((Q (xc n) - Q (xc 0)) - (τ * (Σ[< n ] λ c → Q′ (xc c))))
  eq = trans (Σ-- (λ c → Q (xc (suc c)) - Q (xc c)) (λ c → τ * Q′ (xc c)) n)
              (+-cong (Σ-telescope (λ c → Q (xc c)) n) (-‿cong (Σ-*ˡ τ (λ c → Q′ (xc c)) n)))

  step : ∀ c → (xc (suc c) - xc c) ≈ τ
  step c = solve 3 (λ x τ c → (x :+ (con (+ 1) :+ c) :* τ) :- (x :+ c :* τ) := τ) refl x τ (fromℕ c)

  bd : ∀ c → c ℕ.< n → ∣ e c ∣ ≤ (1/[1+ m ] * ∣ τ ∣)
  bd c c<n =
    ∣∣≤-resp-≈
      (solve 6 (λ Qy Qx Q′x τ x c → (Qy :- Qx) :- Q′x :* ((x :+ (con (+ 1) :+ c) :* τ) :- (x :+ c :* τ)) := (Qy :- Qx) :- τ :* Q′x)
               refl (Q (xc (suc c))) (Q (xc c)) (Q′ (xc c)) τ x (fromℕ c))
      (≤-respʳ-≈ (*-cong refl (∣∣-cong (step c)))
         (estD m (xc c) (xc (suc c)) (in∈ c (ℕP.<⇒≤ c<n)) (in∈ (suc c) c<n)
               (∣∣≤-resp-≈ (solve 3 (λ x τ c → :- τ := (x :+ c :* τ) :- (x :+ (con (+ 1) :+ c) :* τ)) refl x τ (fromℕ c))
                           (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ τ)) close))))
