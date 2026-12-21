{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Abs (UPSTREAM.md).
-- Same parameters as the target module.
--
--   convex     a convex combination of two ε-bounded values is ε-bounded
--   ∣x-t⊓u∣≤   clamping t to u ≥ x keeps it as close to x
--   0≤⇒∣x∣≈x   a nonnegative value is its own absolute value
--   ≈0⇒∣∣≤     a value equal to 0 is within any c ≥ 0
--   [y-x]²≈∣x-y∣²   the square of a difference through ∣_∣
--   ∣x⊓u-y⊓u∣≤  clamping both values to u keeps them as close
--   ∣x⊔u-y⊔u∣≤  likewise from below
--   ∣x-clamp∣≤  clamping t into [l, u] ∋ x keeps it as close to x
--   ∣-∣-tri     the triangle inequality for distances
--   ≤-shift, ≤-shift⁻¹   ∣ x − y ∣ ≤ c ⇒ x ≤ y + c, and x ≤ y + c ⇒ x − y ≤ c
--   ∣x-y∣≤⇐    x ≤ y + c and y ≤ x + c ⇒ ∣ x − y ∣ ≤ c
--   #0⇒0<∣x∣    x # 0 ⇒ 0 < ∣ x ∣ (the converse of agda-reals' 0<∣x∣⇒#0)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Field.Abs
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; ≤⇒0≤-; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-upper; ∣∣≤-lower; 0≤bound;
         x≤∣x∣; -x≤∣x∣; -0≈0; ∣∣-cong; ∣x*y∣≈∣x∣*∣y∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; -‿anti-≤; -‿anti-<; square-nonneg; x-y+y≈x; +-reflects-≤)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x; y≤x⇒x⊓y≈y; x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

convex : ∀ {ρ p q ε} → 0# ≤ ρ → ρ ≤ 1# → ∣ p ∣ ≤ ε → ∣ q ∣ ≤ ε →
         ∣ ((1# - ρ) * p) + (ρ * q) ∣ ≤ ε
convex {ρ} {p} {q} {ε} 0≤ρ ρ≤1 p≤ q≤ =
  ≤-respʳ-≈ (solve 2 (λ ρ ε → (con (+ 1) :- ρ) :* ε :+ ρ :* ε := ε) refl ρ ε)
    (∣+∣≤ (∣*∣≤ (∣∣≤-nonneg (≤⇒0≤- ρ≤1)) p≤) (∣*∣≤ (∣∣≤-nonneg 0≤ρ) q≤))

∣x-t⊓u∣≤ : ∀ {x t u c} → x ≤ u → ∣ x - t ∣ ≤ c → ∣ x - (t ⊓ u) ∣ ≤ c
∣x-t⊓u∣≤ {x} {t} {u} {c} x≤u xt≤ = ¬¬-≤ (≤⊎>-¬¬ t u) clamp
  where
  neg : ∀ y → (y - x) ≈ (- (x - y))
  neg y = solve 2 (λ x y → y :- x := :- (x :- y)) refl x y

  clamp : t ≤ u ⊎ u < t → ∣ x - (t ⊓ u) ∣ ≤ c
  clamp (inj₁ t≤u) = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (x≤y⇒x⊓y≈x t≤u)))) xt≤
  clamp (inj₂ u<t) =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊓y≈y (<⇒≤ u<t)))))
      (∣∣≤-intro (≤-trans (≤⇒-≤0 x≤u) (0≤bound xt≤))
                 (≤-trans (≤-respˡ-≈ (neg u) (≤-respʳ-≈ (neg t) (+-mono-≤ (- x) (<⇒≤ u<t))))
                          (∣∣≤-upper xt≤)))

0≤⇒∣x∣≈x : ∀ {x} → 0# ≤ x → ∣ x ∣ ≈ x
0≤⇒∣x∣≈x 0≤x = ≤-antisym′ (∣∣≤-nonneg 0≤x) (x≤∣x∣ _)

≈0⇒∣∣≤ : ∀ {x c} → x ≈ 0# → 0# ≤ c → ∣ x ∣ ≤ c
≈0⇒∣∣≤ x≈0 0≤c = ≤-trans (≤-respˡ-≈ (∣∣-cong (sym x≈0)) (∣∣≤-nonneg ≤-refl)) 0≤c

[y-x]²≈∣x-y∣² : ∀ x y → ((y - x) * (y - x)) ≈ (∣ x - y ∣ * ∣ x - y ∣)
[y-x]²≈∣x-y∣² x y =
  trans (sym (0≤⇒∣x∣≈x (square-nonneg (y - x))))
  (trans (∣x*y∣≈∣x∣*∣y∣ (y - x) (y - x))
         (*-cong (∣x-y∣≈∣y-x∣ y x) (∣x-y∣≈∣y-x∣ y x)))

∣x⊓u-y⊓u∣≤ : ∀ {x y u c} → ∣ x - y ∣ ≤ c → ∣ (x ⊓ u) - (y ⊓ u) ∣ ≤ c
∣x⊓u-y⊓u∣≤ {x} {y} {u} {c} xy≤ = ¬¬-≤ (≤⊎>-¬¬ x u) caseₓ
  where
  caseₓ : x ≤ u ⊎ u < x → ∣ (x ⊓ u) - (y ⊓ u) ∣ ≤ c
  caseₓ (inj₁ x≤u) = ∣∣≤-resp-≈ (+-cong (sym (x≤y⇒x⊓y≈x x≤u)) refl) (∣x-t⊓u∣≤ x≤u xy≤)
  caseₓ (inj₂ u<x) = ∣∣≤-resp-≈ (+-cong (sym (y≤x⇒x⊓y≈y (<⇒≤ u<x))) refl) (¬¬-≤ (≤⊎>-¬¬ y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ u - (y ⊓ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) = ∣x-t⊓u∣≤ ≤-refl
      (∣∣≤-intro (≤-trans (+-mono-≤ (- y) (<⇒≤ u<x)) (∣∣≤-lower xy≤))
                 (≤-trans (≤-respˡ-≈ (solve 2 (λ u y → y :- u := :- (u :- y)) refl u y) (≤⇒-≤0 y≤u))
                          (0≤bound xy≤)))
    caseᵧ (inj₂ u<y) =
      ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (y≤x⇒x⊓y≈y (<⇒≤ u<y)))) (-‿inverseʳ u)) (0≤bound xy≤)

∣x⊔u-y⊔u∣≤ : ∀ {x y u c} → ∣ x - y ∣ ≤ c → ∣ (x ⊔ u) - (y ⊔ u) ∣ ≤ c
∣x⊔u-y⊔u∣≤ {x} {y} {u} {c} xy≤ = ¬¬-≤ (≤⊎>-¬¬ x u) caseₓ
  where
  neg : ∀ a b → (b - a) ≈ (- (a - b))
  neg a b = solve 2 (λ a b → b :- a := :- (a :- b)) refl a b

  0≤c = 0≤bound xy≤

  caseₓ : x ≤ u ⊎ u < x → ∣ (x ⊔ u) - (y ⊔ u) ∣ ≤ c
  caseₓ (inj₁ x≤u) = ∣∣≤-resp-≈ (+-cong (sym (x≤y⇒x⊔y≈y x≤u)) refl) (¬¬-≤ (≤⊎>-¬¬ y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ u - (y ⊔ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) =
      ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (x≤y⇒x⊔y≈y y≤u))) (-‿inverseʳ u)) 0≤c
    caseᵧ (inj₂ u<y) =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<y)))))
        (∣∣≤-intro (≤-trans (≤⇒-≤0 (<⇒≤ u<y)) 0≤c)
                   (≤-respˡ-≈ (neg u y)
                     (≤-trans (+-mono-≤ˡ y (-‿anti-≤ x≤u)) (≤-respˡ-≈ (sym (neg x y)) (∣∣≤-upper xy≤)))))
  caseₓ (inj₂ u<x) = ∣∣≤-resp-≈ (+-cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<x))) refl) (¬¬-≤ (≤⊎>-¬¬ y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ x - (y ⊔ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (x≤y⇒x⊔y≈y y≤u))))
        (∣∣≤-intro (≤-trans (+-mono-≤ˡ x (-‿anti-≤ y≤u)) (∣∣≤-lower xy≤))
                   (≤-respˡ-≈ (neg x u) (≤-trans (≤⇒-≤0 (<⇒≤ u<x)) 0≤c)))
    caseᵧ (inj₂ u<y) = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<y))))) xy≤

∣x-clamp∣≤ : ∀ {x t l u c} → l ≤ x → x ≤ u → ∣ x - t ∣ ≤ c → ∣ x - ((t ⊔ l) ⊓ u) ∣ ≤ c
∣x-clamp∣≤ l≤x x≤u xt≤ = ∣x-t⊓u∣≤ x≤u (∣∣≤-resp-≈ (+-cong (y≤x⇒x⊔y≈x l≤x) refl) (∣x⊔u-y⊔u∣≤ xt≤))

∣-∣-tri : ∀ {x y z a b} → ∣ x - y ∣ ≤ a → ∣ y - z ∣ ≤ b → ∣ x - z ∣ ≤ (a + b)
∣-∣-tri {x} {y} {z} xy≤ yz≤ =
  ∣∣≤-resp-≈ (solve 3 (λ x y z → (x :- y) :+ (y :- z) := x :- z) refl x y z) (∣+∣≤ xy≤ yz≤)

#0⇒0<∣x∣ : ∀ {x} → x # 0# → 0# < ∣ x ∣
#0⇒0<∣x∣ {x} x#0 = [ neg , pos ]′ (Equivalence.to (#⇔<⊎> {x} {0#}) x#0)
  where
  pos : 0# < x → 0# < ∣ x ∣
  pos 0<x = <-≤-trans {0#} {x} {∣ x ∣} 0<x (x≤∣x∣ x)

  neg : x < 0# → 0# < ∣ x ∣
  neg x<0 = <-≤-trans {0#} {(- x)} {∣ x ∣} (<-respˡ-≈ -0≈0 (-‿anti-< x<0)) (-x≤∣x∣ x)

≤-shift : ∀ {x y c} → ∣ x - y ∣ ≤ c → x ≤ (y + c)
≤-shift {x} {y} {c} h =
  ≤-respˡ-≈ (x-y+y≈x x y) (≤-respʳ-≈ (+-comm c y) (+-mono-≤ y (∣∣≤-lower h)))

≤-shift⁻¹ : ∀ {x y c} → x ≤ (y + c) → (x - y) ≤ c
≤-shift⁻¹ {x} {y} {c} h =
  +-reflects-≤ y (≤-respˡ-≈ (sym (x-y+y≈x x y)) (≤-respʳ-≈ (+-comm y c) h))

∣x-y∣≤⇐ : ∀ {x y c} → x ≤ (y + c) → y ≤ (x + c) → ∣ x - y ∣ ≤ c
∣x-y∣≤⇐ {x} {y} {c} p q =
  ∣∣≤-intro (≤-shift⁻¹ p)
            (≤-respˡ-≈ (solve 2 (λ X Y → (Y :- X) := :- (X :- Y)) refl x y) (≤-shift⁻¹ q))
