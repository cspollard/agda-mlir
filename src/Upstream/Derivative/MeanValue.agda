{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Derivative.Theorems
-- (UPSTREAM.md).  Same parameters as the target module.
--
-- The mean-value inequality for uniform derivatives (Bishop–Bridges,
-- Constructive Analysis, ch. 2 §6), over an Archimedean ordered Heyting
-- field with a pseudo-ordered lattice.  For IsDerivative l u g g′ and a
-- bound ∣ g′ x ∣ ≤ M on [ l , u ]:
--
--   mvi-ε    x ≤ y in [ l , u ]:  ∣ g y - g x ∣ ≤ (M + 1/[1+ n ]) * (y - x)
--            for every n
--   mvi      x ≤ y:  ∣ g y - g x ∣ ≤ M * (y - x)
--   mvi-abs  any x, y:  ∣ g y - g x ∣ ≤ M * ∣ y - x ∣
--
-- agda-reals has only the local  derivative⇒lip.  Proof of mvi-ε: with
-- c = M + 1/[1+ n ] the derivative estimate gives  ∣ g y - g x ∣ ≤ c (y - x)
-- for 0 ≤ y - x ≤ 1/[1+ ω n ] (the remainder is at most 1/[1+ n ] (y - x),
-- the linear part at most M (y - x)).  The estimate is additive in the
-- interval (the triangle inequality), so it holds for all x ≤ y in [ l , u ]
-- by induction on a grid x + k t, t = 1/[1+ ω n ⊗ 1 ], with cotransitivity
-- of x + k t < x + (k + 1) t at y: the grid induction of
-- Data.Real.Abstract.Derivative.Increasing, for ∣ g y - g x ∣ in place of a
-- lower bound.  mvi drops the ε: if M (y - x) < ∣ g y - g x ∣ the gap is
-- above 2/[1+ K ] for some K, and mvi-ε at K ⊗ N, with y - x ≤ N,
-- contradicts it.  mvi-abs splits on the order under double negation (the
-- goal is a ≤).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Derivative.MeanValue
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; [_,_]′; inj₁; inj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; small-modulus)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  abs-≈ : ∀ {h} → 0# ≤ h → ∣ h ∣ ≈ h
  abs-≈ {h} 0≤h = ≤-antisym (∣∣≤-nonneg 0≤h) (x≤∣x∣ h)

  -- c ≤ x ≤ c + d  gives  ∣ x - c ∣ ≤ d
  abs-near : ∀ {x c d} → c ≤ x → x ≤ (c + d) → ∣ x - c ∣ ≤ d
  abs-near {x} {c} {d} c≤x x≤c+d = ∣∣≤-intro up dn
    where
    up : (x - c) ≤ d
    up = 0≤-⇒≤ {x - c} {d} (≤-respʳ-≈ (solve 3 (λ c d x → (c :+ d) :- x := d :- (x :- c)) refl c d x) (≤⇒0≤- x≤c+d))

    0≤d : 0# ≤ d
    0≤d = ≤-trans {0#} {x - c} {d} (≤⇒0≤- c≤x) up

    dn : (- (x - c)) ≤ d
    dn = ≤-trans { - (x - c)} {0#} {d} (≤-respʳ-≈ -0≈0 (-‿anti-≤ (≤⇒0≤- c≤x))) 0≤d

-- The grid induction of mvi-ε, for any g with a local estimate: if
--   ∣ g y - g x ∣ ≤ c (y - x)   for x ≤ y in [ l , u ] with ∣ x - y ∣ ≤ 1/[1+ m ]
-- then it holds for all x ≤ y in [ l , u ] (a local Lipschitz bound is global).
module Local (arch : IsArchimedean) {l u : A} (g : A → A) (c : A) (m : ℕ)
             (loc : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ x - y ∣ ≤ 1/[1+ m ] →
                    ∣ g y - g x ∣ ≤ (c * (y - x))) where

  private
   module Grid where
      δ t : A
      δ = 1/[1+ m ]
      t = 1/[1+ m ⊗ 1 ]

      0<t : 0# < t
      0<t = 0<1/[1+] (m ⊗ 1)

      0≤t : 0# ≤ t
      0≤t = <⇒≤ 0<t

      t+t≈δ : (t + t) ≈ δ
      t+t≈δ = 1/[1+]-half m

      t≤δ : t ≤ δ
      t≤δ = ≤-trans {t} {t + t} {δ} (≤-addʳ 0≤t) (≤-reflexive t+t≈δ)


      pk : A → ℕ → A
      pk x k = x + (fromℕ k * t)

      pk-suc : ∀ x k → pk x (suc k) ≈ (pk x k + t)
      pk-suc x k = solve 3 (λ x fk t → x :+ (con (+ 1) :+ fk) :* t := (x :+ fk :* t) :+ t) refl x (fromℕ k) t

      pk-suc² : ∀ x k → pk x (suc (suc k)) ≈ (pk x k + (t + t))
      pk-suc² x k = solve 3 (λ x fk t → x :+ (con (+ 1) :+ (con (+ 1) :+ fk)) :* t := (x :+ fk :* t) :+ (t :+ t)) refl x (fromℕ k) t

      pk-0 : ∀ x → pk x 0 ≈ x
      pk-0 x = solve 2 (λ x t → x :+ con (+ 0) :* t := x) refl x t

      pk<pk : ∀ x k → pk x k < pk x (suc k)
      pk<pk x k = <-respʳ-≈ (sym (pk-suc x k)) (<-respˡ-≈ (+-identityʳ (pk x k)) (+-mono-<ˡ (pk x k) 0<t))

      x≤pk : ∀ x k → x ≤ pk x k
      x≤pk x k = ≤-addʳ (0≤*0≤ (0≤fromℕ k) 0≤t)

      -- the triangle inequality through z
      via : ∀ {x y z} → ∣ g z - g x ∣ ≤ (c * (z - x)) → ∣ g y - g z ∣ ≤ (c * (y - z)) →
            ∣ g y - g x ∣ ≤ (c * (y - x))
      via {x} {y} {z} p q =
        ≤-respʳ-≈ (solve 4 (λ c x y z → c :* (z :- x) :+ c :* (y :- z) := c :* (y :- x)) refl c x y z)
          (∣∣≤-resp-≈ (solve 3 (λ gx gy gz → (gz :- gx) :+ (gy :- gz) := gy :- gx) refl (g x) (g y) (g z))
                      (∣+∣≤ p q))

      global-k : ∀ x → x ∈[ l , u ] → ∀ k y → y ∈[ l , u ] → x ≤ y → y < pk x (suc k) →
                 ∣ g y - g x ∣ ≤ (c * (y - x))
      global-k x x∈ zero y y∈ x≤y lt =
        loc x y x∈ y∈ x≤y
          (≤-trans {∣ x - y ∣} {t} {δ}
             (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ y x)
                (abs-near x≤y (≤-trans {y} {pk x 1} {x + t} (<⇒≤ lt)
                   (≤-trans {pk x 1} {pk x 0 + t} {x + t} (≤-reflexive (pk-suc x 0)) (≤-reflexive (+-cong (pk-0 x) refl))))))
             t≤δ)
      global-k x x∈ (suc k) y y∈ x≤y lt = [ right , left ]′ (cotrans (pk<pk x k) y)
        where
        left : y < pk x (suc k) → ∣ g y - g x ∣ ≤ (c * (y - x))
        left y<p = global-k x x∈ k y y∈ x≤y y<p

        right : pk x k < y → ∣ g y - g x ∣ ≤ (c * (y - x))
        right z<y =
          via {z = pk x k} (global-k x x∈ k (pk x k) z∈ (x≤pk x k) (pk<pk x k))
                           (loc (pk x k) y z∈ y∈ (<⇒≤ z<y) near)
          where
          z∈ : pk x k ∈[ l , u ]
          z∈ = mk∈ (≤-trans {l} {x} {pk x k} (_∈[_,_].lo x∈) (x≤pk x k)) (≤-trans {pk x k} {y} {u} (<⇒≤ z<y) (_∈[_,_].hi y∈))

          near : ∣ pk x k - y ∣ ≤ δ
          near = ≤-trans {∣ pk x k - y ∣} {t + t} {δ}
                   (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ y (pk x k))
                      (abs-near (<⇒≤ z<y) (≤-trans {y} {pk x (suc (suc k))} {pk x k + (t + t)} (<⇒≤ lt) (≤-reflexive (pk-suc² x k)))))
                   (≤-reflexive t+t≈δ)

      Nb : Σ[ N ∈ ℕ ] (((u - l) * fromℕ (suc (m ⊗ 1))) ≤ fromℕ N)
      Nb = bound-ℕ arch ((u - l) * fromℕ (suc (m ⊗ 1)))

      N : ℕ
      N = proj₁ Nb

      u-l≤Nt : (u - l) ≤ (fromℕ N * t)
      u-l≤Nt = ≤-respˡ-≈ (trans (solve 3 (λ d f t → (d :* f) :* t := d :* (f :* t)) refl (u - l) (fromℕ (suc (m ⊗ 1))) t)
                                 (trans (*-cong refl (1/[1+]-inverse (m ⊗ 1))) (*-identityʳ (u - l))))
                 (*-mono-≤-nonneg 0≤t (proj₂ Nb))

      global : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ g y - g x ∣ ≤ (c * (y - x))
      global x y x∈ y∈ x≤y =
        global-k x x∈ N y y∈ x≤y
          (≤-<-trans {y} {pk x N} {pk x (suc N)} (0≤-⇒≤ {y} {pk x N} (≤-respʳ-≈ eq (≤⇒0≤- dN))) (pk<pk x N))
        where
        dN : (y - x) ≤ (fromℕ N * t)
        dN = ≤-trans {y - x} {u - l} {fromℕ N * t}
               (+-mono-≤-≤ (_∈[_,_].hi y∈) (-‿anti-≤ (_∈[_,_].lo x∈))) u-l≤Nt

        eq : ((fromℕ N * t) - (y - x)) ≈ (pk x N - y)
        eq = solve 4 (λ n t y x → n :* t :- (y :- x) := (x :+ n :* t) :- y) refl (fromℕ N) t y x

  global : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ g y - g x ∣ ≤ (c * (y - x))
  global = Grid.global

module Aux (arch : IsArchimedean) {l u : A} {g g′ : A → A} (D : IsDerivative l u g g′)
         (M : A) (bd : ∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ M) where

  open IsDerivative D renaming (ω to ωD; est to estD)

  private
    module Grid (n : ℕ) where
      c δ : A
      c = M + 1/[1+ n ]
      δ = 1/[1+ ωD n ]

      -- the local estimate
      loc : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ x - y ∣ ≤ δ →
            ∣ g y - g x ∣ ≤ (c * (y - x))
      loc x y x∈ y∈ x≤y h =
        ∣∣≤-resp-≈ (solve 5 (λ fy fx p d q → (fy :- fx) :- p :* d :+ p :* d := fy :- fx) refl (g y) (g x) (g′ x) (y - x) 0#)
          (≤-respʳ-≈ (solve 3 (λ ε M d → ε :* d :+ M :* d := (M :+ ε) :* d) refl 1/[1+ n ] M (y - x))
             (∣+∣≤ E′ lin))
        where
        0≤d : 0# ≤ (y - x)
        0≤d = ≤⇒0≤- x≤y

        E′ : ∣ (g y - g x) - (g′ x * (y - x)) ∣ ≤ (1/[1+ n ] * (y - x))
        E′ = ≤-respʳ-≈ (*-cong refl (abs-≈ 0≤d)) (estD n x y x∈ y∈ h)

        lin : ∣ g′ x * (y - x) ∣ ≤ (M * (y - x))
        lin = ≤-respʳ-≈ (*-cong refl (abs-≈ 0≤d)) (∣*∣≤ (bd x x∈) ≤-refl)

      global : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ g y - g x ∣ ≤ (c * (y - x))
      global = Local.global arch g c (ωD n) loc

  mvi-ε′ : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y →
          ∣ g y - g x ∣ ≤ ((M + 1/[1+ n ]) * (y - x))
  mvi-ε′ n = Grid.global n

  mvi′ : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ g y - g x ∣ ≤ (M * (y - x))
  mvi′ x y x∈ y∈ x≤y gap = upper below
    where
    d : A
    d = y - x

    Nb : Σ[ N ∈ ℕ ] (d ≤ fromℕ N)
    Nb = bound-ℕ arch d

    0<gap : 0# < (∣ g y - g x ∣ - (M * d))
    0<gap = Equivalence.to y<x⇔0<x-y gap

    sm = small-modulus arch 0<gap
    K  = proj₁ sm
    s  = 1/[1+ K ]

    -- d · 1/[1+ K ⊗ N ] ≤ s
    small-d : (d * 1/[1+ K ⊗ proj₁ Nb ]) ≤ s
    small-d = *1/[1+]-⊗≤ {c = d} (proj₁ Nb) K (proj₂ Nb)

    upper : ∣ g y - g x ∣ ≤ ((M * d) + s)
    upper = ≤-trans (mvi-ε′ (K ⊗ proj₁ Nb) x y x∈ y∈ x≤y)
              (≤-trans (≤-reflexive (solve 3 (λ M ε d → (M :+ ε) :* d := M :* d :+ d :* ε) refl M 1/[1+ K ⊗ proj₁ Nb ] d))
                       (+-mono-≤ˡ (M * d) small-d))

    s<gap : s < (∣ g y - g x ∣ - (M * d))
    s<gap = ≤-<-trans {s} {s + s} {∣ g y - g x ∣ - (M * d)}
              (≤-addʳ (0≤1/[1+] K)) (proj₂ sm)

    below : ((M * d) + s) < ∣ g y - g x ∣
    below = <-respʳ-≈ (solve 2 (λ b a → b :+ (a :- b) := a) refl (M * d) ∣ g y - g x ∣)
              (+-mono-<ˡ (M * d) s<gap)

  mvi-abs′ : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ g y - g x ∣ ≤ (M * ∣ y - x ∣)
  mvi-abs′ x y x∈ y∈ = ¬¬-≤ (≤⊎>-¬¬ x y) split
    where
    split : (x ≤ y ⊎ y < x) → ∣ g y - g x ∣ ≤ (M * ∣ y - x ∣)
    split (inj₁ x≤y) = ≤-respʳ-≈ (*-cong refl (sym (abs-≈ (≤⇒0≤- x≤y)))) (mvi′ x y x∈ y∈ x≤y)
    split (inj₂ y<x) =
      ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (g x) (g y))
        (≤-respʳ-≈ (*-cong refl (sym (trans (∣x-y∣≈∣y-x∣ y x) (abs-≈ (≤⇒0≤- (<⇒≤ y<x))))))
                   (mvi′ y x y∈ x∈ (<⇒≤ y<x)))

mvi-ε : IsArchimedean → ∀ {l u g g′} → IsDerivative l u g g′ → ∀ M →
        (∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ M) →
        ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y →
        ∣ g y - g x ∣ ≤ ((M + 1/[1+ n ]) * (y - x))
mvi-ε arch D M bd = Aux.mvi-ε′ arch D M bd

mvi : IsArchimedean → ∀ {l u g g′} → IsDerivative l u g g′ → ∀ M →
      (∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ M) →
      ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ g y - g x ∣ ≤ (M * (y - x))
mvi arch D M bd = Aux.mvi′ arch D M bd

mvi-abs : IsArchimedean → ∀ {l u g g′} → IsDerivative l u g g′ → ∀ M →
          (∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ M) →
          ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ g y - g x ∣ ≤ (M * ∣ y - x ∣)
mvi-abs arch D M bd = Aux.mvi-abs′ arch D M bd
