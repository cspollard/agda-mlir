{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Division with remainder and base-B digits on ℕ, with the facts that
-- the grid nets of UAT.Graph.GridNet need (UAT.md, phase 8).  No
-- instance arguments: the stdlib's _/_ and _%_ ask for NonZero.
--
--   dm d j        (j / suc d , j % suc d), by recursion on j
--   dmz b j       the same for any b; (0 , 0) when b = 0
--   dm-at         dm d (q * suc d + r) ≡ (q , r) for r < suc d
--   dm-ok         dm d j = (q , r) gives q * suc d + r ≡ j and r < suc d
--   dmz-lt        j < N * n gives the quotient < N and the remainder < n
--   dig d a j     digit j of a in base suc d (little endian)
--   enc d m Z     the number with digits m 0, …, m (Z - 1)
--   dig-enc       dig d (enc d m Z) j ≡ m j for j < Z
--   enc-lt        enc d m Z < suc d ^ Z
------------------------------------------------------------------------

module UAT.Graph.Digits where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)

------------------------------------------------------------------------
-- Division with remainder

stepC : ∀ d q r → Dec (r ≡ d) → ℕ × ℕ
stepC d q r (yes _) = suc q , 0
stepC d q r (no _)  = q , suc r

step : ℕ → ℕ × ℕ → ℕ × ℕ
step d (q , r) = stepC d q r (r ≟ d)

-- j / suc d and j % suc d
dm : ℕ → ℕ → ℕ × ℕ
dm d zero    = 0 , 0
dm d (suc j) = step d (dm d j)

stepC-yes : ∀ d q r (dc : Dec (r ≡ d)) → r ≡ d → stepC d q r dc ≡ (suc q , 0)
stepC-yes d q r (yes _)  _ = refl
stepC-yes d q r (no ne)  p = ⊥-elim (ne p)

stepC-no : ∀ d q r (dc : Dec (r ≡ d)) → r < d → stepC d q r dc ≡ (q , suc r)
stepC-no d q r (yes p) lt = ⊥-elim (<⇒≢ lt p)
stepC-no d q r (no _)  _  = refl

row : ∀ d q → dm d (q * suc d) ≡ (q , 0) →
      ∀ r → r < suc d → dm d (q * suc d + r) ≡ (q , r)
row d q h zero    _        = subst (λ t → dm d t ≡ (q , 0)) (sym (+-identityʳ (q * suc d))) h
row d q h (suc r) (s≤s lt) =
  trans (cong (λ t → dm d t) (+-suc (q * suc d) r))
        (trans (cong (step d) (row d q h r (≤-trans lt (n≤1+n d))))
               (stepC-no d q r (r ≟ d) lt))

mutual
  base : ∀ d q → dm d (q * suc d) ≡ (q , 0)
  base d zero    = refl
  base d (suc q) =
    trans (cong (λ t → dm d (suc t)) (+-comm d (q * suc d)))
          (trans (cong (step d) (dm-at d q d (n<1+n d)))
                 (stepC-yes d q d (d ≟ d) refl))

  dm-at : ∀ d q r → r < suc d → dm d (q * suc d + r) ≡ (q , r)
  dm-at d q = row d q (base d q)

stepC-ok : ∀ d q r j → q * suc d + r ≡ j → r < suc d → (dc : Dec (r ≡ d)) →
           (proj₁ (stepC d q r dc) * suc d + proj₂ (stepC d q r dc) ≡ suc j)
           × (proj₂ (stepC d q r dc) < suc d)
stepC-ok d q r j e lt (yes p) =
  trans (+-identityʳ (suc q * suc d))
        (trans (cong suc (+-comm d (q * suc d)))
               (cong suc (trans (cong (λ t → q * suc d + t) (sym p)) e)))
  , s≤s z≤n
stepC-ok d q r j e lt (no ne) =
  trans (+-suc (q * suc d) r) (cong suc e)
  , s≤s (≤∧≢⇒< (≤-pred lt) ne)

dm-ok : ∀ d j → (proj₁ (dm d j) * suc d + proj₂ (dm d j) ≡ j) × (proj₂ (dm d j) < suc d)
dm-ok d zero    = refl , s≤s z≤n
dm-ok d (suc j) =
  stepC-ok d (proj₁ (dm d j)) (proj₂ (dm d j)) j (proj₁ (dm-ok d j)) (proj₂ (dm-ok d j))
           (proj₂ (dm d j) ≟ d)

-- the same for any divisor; (0 , 0) for 0
dmz : ℕ → ℕ → ℕ × ℕ
dmz zero    j = 0 , 0
dmz (suc d) j = dm d j

dmz-at : ∀ b q r → r < b → dmz b (q * b + r) ≡ (q , r)
dmz-at zero    q r ()
dmz-at (suc d) q r lt = dm-at d q r lt

-- a * n + u < N * n for a < N and u < n
idx-< : ∀ a N n u → a < N → u < n → a * n + u < N * n
idx-< a N n u a<N u<n =
  <-≤-trans (+-monoʳ-< (a * n) u<n)
            (≤-trans (≤-reflexive (+-comm (a * n) n)) (*-monoˡ-≤ n a<N))

dmz-lt : ∀ n N j → j < N * n → (proj₁ (dmz n j) < N) × (proj₂ (dmz n j) < n)
dmz-lt zero    N j lt = ⊥-elim (n≮0 (subst (j <_) (*-zeroʳ N) lt))
dmz-lt (suc d) N j lt =
  ≰⇒> (λ N≤q → 1+n≰n (≤-trans lt (≤-trans (*-monoˡ-≤ (suc d) N≤q)
                         (≤-trans (m≤m+n (proj₁ (dm d j) * suc d) (proj₂ (dm d j)))
                                  (≤-reflexive (proj₁ (dm-ok d j)))))))
  , proj₂ (dm-ok d j)

------------------------------------------------------------------------
-- Digits

dig : ℕ → ℕ → ℕ → ℕ
dig d a zero    = proj₂ (dm d a)
dig d a (suc j) = dig d (proj₁ (dm d a)) j

enc : ℕ → (ℕ → ℕ) → ℕ → ℕ
enc d m zero    = 0
enc d m (suc Z) = enc d (λ i → m (suc i)) Z * suc d + m 0

dig-enc : ∀ d Z m j → j < Z → (∀ i → i < Z → m i < suc d) → dig d (enc d m Z) j ≡ m j
dig-enc d zero    m j ()
dig-enc d (suc Z) m zero    _ ok =
  cong proj₂ (dm-at d (enc d (λ i → m (suc i)) Z) (m 0) (ok 0 (s≤s z≤n)))
dig-enc d (suc Z) m (suc j) (s≤s j<Z) ok =
  trans (cong (λ p → dig d (proj₁ p) j) (dm-at d (enc d (λ i → m (suc i)) Z) (m 0) (ok 0 (s≤s z≤n))))
        (dig-enc d Z (λ i → m (suc i)) j j<Z (λ i i<Z → ok (suc i) (s≤s i<Z)))

enc-lt : ∀ d Z m → (∀ i → i < Z → m i < suc d) → enc d m Z < suc d ^ Z
enc-lt d zero    m ok = s≤s z≤n
enc-lt d (suc Z) m ok =
  <-≤-trans (+-monoʳ-< (e * suc d) (ok 0 (s≤s z≤n)))
    (≤-trans (≤-reflexive (+-comm (e * suc d) (suc d)))
      (≤-trans (*-monoˡ-≤ (suc d) ih)
               (≤-reflexive (*-comm (suc d ^ Z) (suc d)))))
  where
  e  = enc d (λ i → m (suc i)) Z
  ih = enc-lt d Z (λ i → m (suc i)) (λ i i<Z → ok (suc i) (s≤s i<Z))
