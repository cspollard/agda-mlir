{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward differences of polynomials (UAT.md, phase 7, steps 5 and 8).
-- The univariate theory that Ridge (polarization) and Leshno need;
-- UAT.Act.Base has Δ and Δ[ k ] with their algebra.
--
-- Powers, factorials, signed binomial coefficients:
--
--   pow x n, pw n         xⁿ, and x ↦ xⁿ as a function
--   fac, facA             n! in ℕ and in A
--   Sg k j                (−1)^(k−j) · C(k, j), by Pascal's rule with the
--                         sign built in; Sg-above: Sg k j ≈ 0 for k < j
--
-- The expansion and its size:
--
--   Δ[]-expand            Δ[ k ] h f x ≈ Σⱼ≤k Sg k j · f (x + j·h), for f
--                         respecting ≈
--   Δ[]-Σ                 Δ[ suc k ] h is linear over finite sums
--   Sg-abs                Σⱼ ∣ Sg k j ∣ ≤ 2ᵏ
--   Δ[]-bound             f bounded by ε at x, x + h, …, x + k·h gives
--                         ∣ Δ[ k ] h f x ∣ ≤ 2ᵏ·ε
--
-- Polynomials in Horner form, without coefficient lists:
--
--   Lt r f                f is a polynomial of degree < r (zero, c + x·g with
--                         g of degree < r − 1, sums, scalar multiples);
--                         Lt-pow, Lt-shift, Lt-up, Lt0 (degree < 0 is zero)
--   Δ-Lt                  Δ h lowers the degree: Lt (suc r) f → Lt r (Δ h f)
--   Lt-Δ[], Lt-vanish     Δ[ q ] takes degree < q + m to < m; Δ[ k ] kills
--                         degree < k
--   Δ-pow                 Δ h (xⁿ⁺¹) = (n+1)·h·xⁿ + (a polynomial of degree < n)
--   Δ[]-pow-top           Δ[ k ] h (xᵏ) x ≈ k!·hᵏ
--   poly-lead             Δ[ q ] t (x^(q+m)) = rf·tᵠ·xᵐ + (degree < m)
--
-- Polarization:
--
--   polar-Δ               Δ[ p ] s (Δ[ q ] t (xⁿ)) 0 ≈ n!·sᵖ·tᵠ,  n = q + p
--   polar                 n!·sᵖ·tᵠ = Σ_b Σ_c Sg p b · Sg q c · (b·s + c·t)ⁿ
--                         (the identity UAT.Act.RidgeSum turns into
--                         "a product of ridge powers is a sum of ridge powers")
--
-- Estimates on [−R, R] for the approximation of ridge powers:
--
--   pow-nonneg, pow-bound, pow-lip   ∣ sᵏ − tᵏ ∣ ≤ k·Rᵏ·∣ s − t ∣ for
--                         ∣ s ∣, ∣ t ∣ ≤ R and R ≥ 1
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Diff
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; *-mono-≤-nonneg; +-mono-≤ˡ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣-∣≤; ∣*∣≤; ∣+∣≤; ∣∣≤-resp-≈; ∣∣-cong; ∣∣≤-mono; ∣-x∣≈∣x∣; 0≤∣x∣; ∣∣≤-nonneg; 0≤bound;
         0≤*0≤; ≤⇒0≤-)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-+; Σ--; Σ-*ˡ; Σ-*ʳ; Σ-zero; Σ-mono<; Σ-∣∣≤; abs)
open import UAT.Act.Base F L
  using (Fun; Cong; _≐_; Δ; Δ[_]; Δ-cong; Δ[]-cong; Δ[]-resp; Δ[]-+; Δ[]-*; Δ[]-const)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Powers, factorials, signed binomial coefficients

pow : A → ℕ → A
pow x zero    = 1#
pow x (suc n) = x * pow x n

pow-cong : ∀ n {x y} → x ≈ y → pow x n ≈ pow y n
pow-cong zero    e = refl
pow-cong (suc n) e = *-cong e (pow-cong n e)

-- x ↦ xⁿ, as a function
pw : ℕ → Fun
pw n x = pow x n

pw-cong : ∀ n → Cong (pw n)
pw-cong n = pow-cong n

fac : ℕ → ℕ
fac zero    = 1
fac (suc n) = suc n ℕ.* fac n

facA : ℕ → A
facA n = fromℕ (fac n)

facA-suc : ∀ n → facA (suc n) ≈ (fromℕ (suc n) * facA n)
facA-suc n = fromℕ-* (suc n) (fac n)

-- Sg k j = (−1)^{k−j} C(k,j), by Pascal's rule with the sign built in.
Sg : ℕ → ℕ → A
Sg zero    zero    = 1#
Sg zero    (suc j) = 0#
Sg (suc k) zero    = - Sg k 0
Sg (suc k) (suc j) = Sg k j - Sg k (suc j)

Sg-above : ∀ k j → k ℕ.< j → Sg k j ≈ 0#
Sg-above zero    (suc j) _         = refl
Sg-above (suc k) (suc j) (s≤s k<j) =
  trans (+-cong (Sg-above k j k<j) (-‿cong (Sg-above k (suc j) (ℕP.m<n⇒m<1+n k<j))))
        (solve 0 (con (+ 0) :+ :- (con (+ 0)) := con (+ 0)) refl)

------------------------------------------------------------------------
-- Δ[ k ] h f x = Σⱼ Sg k j · f (x + j h)

private
  Sg-step : ∀ k (g : ℕ → A) m →
    (Σ[< suc m ] λ j → Sg (suc k) j * g j) ≈
    ((Σ[< m ] λ j → Sg k j * g (suc j)) - (Σ[< suc m ] λ j → Sg k j * g j))
  Sg-step k g zero =
    solve 2 (λ p q → con (+ 0) :+ (:- p :* q) := con (+ 0) :- (con (+ 0) :+ p :* q)) refl (Sg k 0) (g 0)
  Sg-step k g (suc m) =
    trans (+-cong (Sg-step k g m) refl)
          (solve 6 (λ X Y a b c d → (X :- Y) :+ ((a :- b) :* c) := (X :+ a :* c) :- (Y :+ b :* c)) refl
                   (Σ[< m ] λ j → Sg k j * g (suc j)) (Σ[< suc m ] λ j → Sg k j * g j)
                   (Sg k m) (Sg k (suc m)) (g (suc m)) 0#)

  Sg-sum : ∀ k (g : ℕ → A) →
    (Σ[< suc (suc k) ] λ j → Sg (suc k) j * g j) ≈
    ((Σ[< suc k ] λ j → Sg k j * g (suc j)) - (Σ[< suc k ] λ j → Sg k j * g j))
  Sg-sum k g =
    trans (Sg-step k g (suc k))
      (+-cong refl (-‿cong (trans (+-cong refl (trans (*-cong (Sg-above k (suc k) (ℕP.n<1+n k)) refl) (zeroˡ _)))
                                  (+-identityʳ _))))

Δ[]-expand : ∀ k h {f} → Cong f → ∀ x →
             Δ[ k ] h f x ≈ (Σ[< suc k ] λ j → Sg k j * f (x + (fromℕ j * h)))
Δ[]-expand zero h {f} cf x =
  trans (cf (sym (trans (+-cong refl (zeroˡ h)) (+-identityʳ x))))
        (solve 1 (λ v → v := con (+ 0) :+ con (+ 1) :* v) refl (f (x + (0# * h))))
Δ[]-expand (suc k) h {f} cf x =
  trans (+-cong (trans (Δ[]-expand k h cf (x + h)) (Σ-cong (suc k) (λ j → *-cong refl (cf (shift j))))) 
                (-‿cong (Δ[]-expand k h cf x)))
        (sym (Sg-sum k (λ j → f (x + (fromℕ j * h)))))
  where
  shift : ∀ j → ((x + h) + (fromℕ j * h)) ≈ (x + (fromℕ (suc j) * h))
  shift j = solve 3 (λ x h J → (x :+ h) :+ J :* h := x :+ (con (+ 1) :+ J) :* h) refl x h (fromℕ j)

------------------------------------------------------------------------
-- Polynomials of degree < r, in Horner form

infix 4 _isZero

_isZero : Fun → Set (a ⊔ˡ ℓ)
f isZero = ∀ x → f x ≈ 0#

data Lt : ℕ → Fun → Set (a ⊔ˡ ℓ) where
  lzero   : ∀ {r f} → f isZero → Lt r f
  lhorner : ∀ {r g f} (c : A) → Lt r g → (∀ x → f x ≈ (c + (x * g x))) → Lt (suc r) f
  ladd    : ∀ {r f g h} → Lt r f → Lt r g → (∀ x → h x ≈ (f x + g x)) → Lt r h
  lscale  : ∀ {r f h} (c : A) → Lt r f → (∀ x → h x ≈ (c * f x)) → Lt r h

Lt-cong : ∀ {r f g} → (∀ x → g x ≈ f x) → Lt r f → Lt r g
Lt-cong e (lzero z)         = lzero (λ x → trans (e x) (z x))
Lt-cong e (lhorner c p q)   = lhorner c p (λ x → trans (e x) (q x))
Lt-cong e (ladd p p′ q)     = ladd p p′ (λ x → trans (e x) (q x))
Lt-cong e (lscale c p q)    = lscale c p (λ x → trans (e x) (q x))

-- Degree < 0 means zero.
Lt0 : ∀ {f} → Lt 0 f → f isZero
Lt0 (lzero z)       = z
Lt0 (ladd p p′ q)   = λ x → trans (q x) (trans (+-cong (Lt0 p x) (Lt0 p′ x)) (+-identityˡ 0#))
Lt0 (lscale c p q)  = λ x → trans (q x) (trans (*-cong refl (Lt0 p x)) (zeroʳ c))

Lt-up : ∀ {r f} → Lt r f → Lt (suc r) f
Lt-up (lzero z)         = lzero z
Lt-up (lhorner c p q)   = lhorner c (Lt-up p) q
Lt-up (ladd p p′ q)     = ladd (Lt-up p) (Lt-up p′) q
Lt-up (lscale c p q)    = lscale c (Lt-up p) q

Lt-+ : ∀ {r f g} → Lt r f → Lt r g → Lt r (λ x → f x + g x)
Lt-+ p q = ladd p q (λ x → refl)

Lt-* : ∀ {r f} c → Lt r f → Lt r (λ x → c * f x)
Lt-* c p = lscale c p (λ x → refl)

-- x · f, for f of degree < r, has degree < r + 1.
Lt-x : ∀ {r f} → Lt r f → Lt (suc r) (λ x → x * f x)
Lt-x p = lhorner 0# p (λ x → sym (+-identityˡ _))

-- A constant has degree < 1 (hence < r for every r ≥ 1).
Lt-const : ∀ {r} c → Lt (suc r) (λ _ → c)
Lt-const c = lhorner c (lzero (λ _ → refl)) (λ x → sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ c)))

Lt-pow : ∀ m → Lt (suc m) (pw m)
Lt-pow zero    = Lt-const 1#
Lt-pow (suc m) = lhorner 0# (Lt-pow m) (λ x → sym (+-identityˡ _))

Lt-shift : ∀ {r f} h → Lt r f → Lt r (λ x → f (x + h))
Lt-shift h (lzero z)       = lzero (λ x → z (x + h))
Lt-shift h (lhorner {g = g} c p q) =
  ladd (lhorner c (Lt-shift h p) (λ x → refl))
       (lscale h (Lt-up (Lt-shift h p)) (λ x → refl))
       (λ x → trans (trans (q (x + h))
                      (+-cong refl (*-cong refl refl)))
                    (solve 4 (λ c x h G → c :+ (x :+ h) :* G := (c :+ x :* G) :+ h :* G) refl c x h (g (x + h))))
Lt-shift h (ladd p p′ q)   = ladd (Lt-shift h p) (Lt-shift h p′) (λ x → q (x + h))
Lt-shift h (lscale c p q)  = lscale c (Lt-shift h p) (λ x → q (x + h))

-- Δ lowers the degree.
Δ-Lt : ∀ h {r f} → Lt (suc r) f → Lt r (Δ h f)
Δ-Lt h {zero} (lzero z) = lzero (λ x → trans (+-cong (z (x + h)) (-‿cong (z x))) (solve 0 (con (+ 0) :+ :- (con (+ 0)) := con (+ 0)) refl))
Δ-Lt h {suc r} (lzero z) = lzero (λ x → trans (+-cong (z (x + h)) (-‿cong (z x))) (solve 0 (con (+ 0) :+ :- (con (+ 0)) := con (+ 0)) refl))
Δ-Lt h {zero} (lhorner {g = g} c p q) =
  lzero (λ x → trans (+-cong (q (x + h)) (-‿cong (q x)))
         (trans (solve 6 (λ c x h G H e → (c :+ (x :+ h) :* G) :- (c :+ x :* H) := (x :+ h) :* G :- x :* H) refl
                         c x h (g (x + h)) (g x) 0#)
         (trans (+-cong (*-cong refl (Lt0 p (x + h))) (-‿cong (*-cong refl (Lt0 p x))))
                (solve 2 (λ x h → (x :+ h) :* con (+ 0) :- x :* con (+ 0) := con (+ 0)) refl x h))))
Δ-Lt h {suc r} (lhorner {g = g} c p q) =
  ladd (Lt-x (Δ-Lt h p))
       (Lt-* h (Lt-shift h p))
       (λ x → trans (+-cong (q (x + h)) (-‿cong (q x)))
              (solve 6 (λ c x h G H e → (c :+ (x :+ h) :* G) :- (c :+ x :* H) := x :* (G :- H) :+ h :* G) refl
                     c x h (g (x + h)) (g x) 0#))
Δ-Lt h (ladd p p′ q) =
  ladd (Δ-Lt h p) (Δ-Lt h p′)
       (λ x → trans (+-cong (q (x + h)) (-‿cong (q x))) (solve 4 (λ a b c d → (a :+ b) :- (c :+ d) := (a :- c) :+ (b :- d)) refl _ _ _ _))
Δ-Lt h (lscale c p q) =
  lscale c (Δ-Lt h p)
       (λ x → trans (+-cong (q (x + h)) (-‿cong (q x))) (solve 3 (λ c a b → c :* a :- c :* b := c :* (a :- b)) refl c _ _))

------------------------------------------------------------------------
-- Iterated differences of polynomials

-- Δ[ k ] h (Δ h f) = Δ[ suc k ] h f: the new difference may be taken first.
Δ[]-suc : ∀ k h f → Δ[ k ] h (Δ h f) ≐ Δ[ suc k ] h f
Δ[]-suc zero    h f x = refl
Δ[]-suc (suc k) h f x = Δ-cong h (Δ[]-suc k h f) x

-- Δ[ q ] takes degree < q + m to degree < m.
Lt-Δ[] : ∀ q h {m f} → Lt (q ℕ.+ m) f → Lt m (Δ[ q ] h f)
Lt-Δ[] zero    h p = p
Lt-Δ[] (suc q) h p = Lt-cong (λ x → sym (Δ[]-suc q h _ x)) (Lt-Δ[] q h (Δ-Lt h p))

-- Δ[ k ] kills the polynomials of degree < k.
Lt-vanish : ∀ k h {f} → Lt k f → Δ[ k ] h f isZero
Lt-vanish zero    h p = Lt0 p
Lt-vanish (suc k) h p = λ x → trans (sym (Δ[]-suc k h _ x)) (Lt-vanish k h (Δ-Lt h p) x)

-- Δ of xⁿ⁺¹: (n+1)·h·xⁿ plus a polynomial of degree < n.
Δ-pow : ∀ h k → Σ[ g ∈ Fun ] (Lt k g × (∀ x → Δ h (pw (suc k)) x ≈ (((fromℕ (suc k) * h) * pow x k) + g x)))
Δ-pow h zero    = (λ _ → 0#) , lzero (λ _ → refl) ,
  λ x → solve 2 (λ x h → ((x :+ h) :* con (+ 1)) :- (x :* con (+ 1)) :=
                   ((con (+ 1) :+ con (+ 0)) :* h) :* con (+ 1) :+ con (+ 0)) refl x h
Δ-pow h (suc k) = g′ , pg , eq
  where
  g  = proj₁ (Δ-pow h k)
  pg₀ = proj₁ (proj₂ (Δ-pow h k))
  e  = proj₂ (proj₂ (Δ-pow h k))
  c  = fromℕ (suc k) * h
  g′ : Fun
  g′ x = ((h * c) * pow x k) + ((x * g x) + (h * g x))
  pg : Lt (suc k) g′
  pg = ladd (Lt-* (h * c) (Lt-pow k)) (ladd (Lt-x pg₀) (Lt-* h (Lt-up pg₀)) (λ x → refl)) (λ x → refl)
  eq : ∀ x → Δ h (pw (suc (suc k))) x ≈ (((fromℕ (suc (suc k)) * h) * pow x (suc k)) + g′ x)
  Pform : ∀ x → pow (x + h) (suc k) ≈ ((x * pow x k) + ((c * pow x k) + g x))
  Pform x = trans (solve 2 (λ P Q → P := Q :+ (P :- Q)) refl (pow (x + h) (suc k)) (x * pow x k)) (+-cong refl (e x))
  eq x = trans (+-cong (*-cong refl (Pform x)) refl)
               (solve 5 (λ x h N p G →
                   (x :+ h) :* ((x :* p) :+ (((N :* h) :* p) :+ G)) :- x :* (x :* p) :=
                   ((((con (+ 1) :+ N) :* h) :* (x :* p)) :+ (((h :* (N :* h)) :* p) :+ ((x :* G) :+ (h :* G)))))
                   refl x h (fromℕ (suc k)) (pow x k) (g x))

-- The top difference of xᵏ is the constant k!·hᵏ.
Δ[]-pow-top : ∀ k h x → Δ[ k ] h (pw k) x ≈ (facA k * pow h k)
Δ[]-pow-top zero    h x = solve 0 (con (+ 1) := (con (+ 1) :+ con (+ 0)) :* con (+ 1)) refl
Δ[]-pow-top (suc k) h x =
  trans (sym (Δ[]-suc k h (pw (suc k)) x))
  (trans (Δ[]-cong k h {g = λ y → ((fromℕ (suc k) * h) * pow y k) + g y} (λ y → e y) x)
  (trans (Δ[]-+ k h (λ y → (fromℕ (suc k) * h) * pow y k) g x)
  (trans (+-cong (Δ[]-* k h (fromℕ (suc k) * h) (pw k) x) (Lt-vanish k h pg x))
  (trans (+-cong (*-cong refl (Δ[]-pow-top k h x)) refl)
  (trans (+-identityʳ _)
  (trans (solve 4 (λ N h F H → (N :* h) :* (F :* H) := (N :* F) :* (h :* H)) refl (fromℕ (suc k)) h (facA k) (pow h k))
         (sym (*-cong (facA-suc k) refl))))))))
  where
  g  = proj₁ (Δ-pow h k)
  pg = proj₁ (proj₂ (Δ-pow h k))
  e  = proj₂ (proj₂ (Δ-pow h k))

-- Rising factorial: rf m q · m! = (q + m)!.
rf : ℕ → ℕ → A
rf m zero    = 1#
rf m (suc q) = fromℕ (suc (q ℕ.+ m)) * rf m q

rf-fac : ∀ m q → (rf m q * facA m) ≈ facA (q ℕ.+ m)
rf-fac m zero    = *-identityˡ (facA m)
rf-fac m (suc q) =
  trans (solve 3 (λ N R F → (N :* R) :* F := N :* (R :* F)) refl (fromℕ (suc (q ℕ.+ m))) (rf m q) (facA m))
        (trans (*-cong refl (rf-fac m q)) (sym (facA-suc (q ℕ.+ m))))

-- Δ[ q ] t of x^(q+m): rf·tᵠ·xᵐ plus a polynomial of degree < m.
poly-lead : ∀ q m t → Σ[ g ∈ Fun ] (Lt m g ×
  (∀ x → Δ[ q ] t (pw (q ℕ.+ m)) x ≈ (((rf m q * pow t q) * pow x m) + g x)))
poly-lead zero m t = (λ _ → 0#) , lzero (λ _ → refl) ,
  λ x → solve 1 (λ p → p := ((con (+ 1) :* con (+ 1)) :* p) :+ con (+ 0)) refl (pow x m)
poly-lead (suc q) m t = g , pg , eq
  where
  n  = q ℕ.+ m
  c  = fromℕ (suc n) * t
  g₁ = proj₁ (Δ-pow t n)
  p₁ = proj₁ (proj₂ (Δ-pow t n))
  e₁ = proj₂ (proj₂ (Δ-pow t n))
  g₂ = proj₁ (poly-lead q m t)
  p₂ = proj₁ (proj₂ (poly-lead q m t))
  e₂ = proj₂ (proj₂ (poly-lead q m t))
  g : Fun
  g x = (c * g₂ x) + Δ[ q ] t g₁ x
  pg : Lt m g
  pg = ladd (lscale c p₂ (λ x → refl)) (Lt-Δ[] q t p₁) (λ x → refl)
  eq : ∀ x → Δ[ suc q ] t (pw (suc q ℕ.+ m)) x ≈ (((rf m (suc q) * pow t (suc q)) * pow x m) + g x)
  eq x =
    trans (sym (Δ[]-suc q t (pw (suc n)) x))
    (trans (Δ[]-cong q t {g = λ y → (c * pow y n) + g₁ y} e₁ x)
    (trans (Δ[]-+ q t (λ y → c * pow y n) g₁ x)
    (trans (+-cong (Δ[]-* q t c (pw n) x) refl)
    (trans (+-cong (*-cong refl (e₂ x)) refl)
           (solve 7 (λ N t R T X G D → (N :* t) :* ((R :* T) :* X :+ G) :+ D :=
                                       ((N :* R) :* (t :* T)) :* X :+ ((N :* t) :* G :+ D)) refl
                    (fromℕ (suc n)) t (rf m q) (pow t q) (pow x m) (g₂ x) (Δ[ q ] t g₁ x))))))

------------------------------------------------------------------------
-- Polarization: sᵖ tᵠ from powers of (b s + c t)

polar-Δ : ∀ p q s t → Δ[ p ] s (Δ[ q ] t (pw (q ℕ.+ p))) 0# ≈ (facA (q ℕ.+ p) * (pow s p * pow t q))
polar-Δ p q s t =
  trans (Δ[]-cong p s {g = λ y → (K * pow y p) + g y} e 0#)
  (trans (Δ[]-+ p s (λ y → K * pow y p) g 0#)
  (trans (+-cong (Δ[]-* p s K (pw p) 0#) (Lt-vanish p s pg 0#))
  (trans (+-identityʳ _)
  (trans (*-cong refl (Δ[]-pow-top p s 0#))
  (trans (solve 4 (λ R T F S → (R :* T) :* (F :* S) := (R :* F) :* (S :* T)) refl (rf p q) (pow t q) (facA p) (pow s p))
         (*-cong (rf-fac p q) refl))))))
  where
  K  = rf p q * pow t q
  g  = proj₁ (poly-lead q p t)
  pg = proj₁ (proj₂ (poly-lead q p t))
  e  = proj₂ (proj₂ (poly-lead q p t))

-- The identity, as a double sum over b ≤ p and c ≤ q with signs:
--   n! sᵖ tᵠ = Σ_b Σ_c (−1)^(p−b+q−c) C(p,b) C(q,c) (b s + c t)ⁿ,   n = q + p.
polar : ∀ p q s t →
  (Σ[< suc p ] λ b → Sg p b * (Σ[< suc q ] λ c → Sg q c * pow ((fromℕ b * s) + (fromℕ c * t)) (q ℕ.+ p)))
  ≈ (facA (q ℕ.+ p) * (pow s p * pow t q))
polar p q s t =
  trans (sym (trans (Δ[]-expand p s (Δ[]-resp q t (pw-cong (q ℕ.+ p))) 0#)
                    (Σ-cong (suc p) (λ b → *-cong refl (inner b)))))
        (polar-Δ p q s t)
  where
  inner : ∀ b → Δ[ q ] t (pw (q ℕ.+ p)) (0# + (fromℕ b * s))
                  ≈ (Σ[< suc q ] λ c → Sg q c * pow ((fromℕ b * s) + (fromℕ c * t)) (q ℕ.+ p))
  inner b = trans (Δ[]-expand q t (pw-cong (q ℕ.+ p)) _)
                (Σ-cong (suc q) (λ c → *-cong refl (pow-cong (q ℕ.+ p) (+-cong (+-identityˡ _) refl))))

-- Δ[ suc k ] is linear over finite sums.
Δ[]-Σ : ∀ k h n (g : ℕ → Fun) y →
        Δ[ suc k ] h (λ z → Σ[< n ] λ j → g j z) y ≈ (Σ[< n ] λ j → Δ[ suc k ] h (g j) y)
Δ[]-Σ k h zero    g y = Δ[]-const k h 0# y
Δ[]-Σ k h (suc n) g y =
  trans (Δ[]-+ (suc k) h (λ z → Σ[< n ] λ j → g j z) (g n) y) (+-cong (Δ[]-Σ k h n g y) refl)

------------------------------------------------------------------------
-- The coefficients of Δ[ k ] have total size at most 2ᵏ

private
  Sg-abs-step : ∀ k m →
    (Σ[< suc m ] λ j → ∣ Sg (suc k) j ∣) ≤
    ((Σ[< m ] λ j → ∣ Sg k j ∣) + (Σ[< suc m ] λ j → ∣ Sg k j ∣))
  Sg-abs-step k zero =
    ≤-respʳ-≈ (sym (trans (+-cong refl (+-identityˡ _)) (+-identityˡ _)))
              (≤-respˡ-≈ (sym (trans (+-identityˡ _) (∣-x∣≈∣x∣ (Sg k 0)))) ≤-refl)
  Sg-abs-step k (suc m) =
    ≤-respʳ-≈ (solve 6 (λ X Y a b c d → (X :+ a) :+ (Y :+ b) := (X :+ Y) :+ (a :+ b)) refl _ _ _ _ 0# 0#)
      (+-mono-≤-≤ (Sg-abs-step k m)
        (∣∣≤-resp-≈ refl (∣-∣≤ {a = ∣ Sg k m ∣} {b = ∣ Sg k (suc m) ∣} ≤-refl ≤-refl)))

2A : A
2A = 1# + 1#

Sg-abs : ∀ k → (Σ[< suc k ] λ j → ∣ Sg k j ∣) ≤ pow 2A k
Sg-abs zero    = ≤-respˡ-≈ (sym (+-identityˡ _)) (∣∣≤-nonneg (<⇒≤ 0<1))
Sg-abs (suc k) =
  ≤-trans (Sg-abs-step k (suc k))
    (≤-respʳ-≈ (solve 1 (λ P → P :+ (P :+ con (+ 0)) := (con (+ 1) :+ con (+ 1)) :* P) refl (pow 2A k))
      (+-mono-≤-≤ (Sg-abs k)
        (+-mono-≤-≤ (Sg-abs k) (≈0⇒∣∣≤ (Sg-above k (suc k) (ℕP.n<1+n k)) ≤-refl))))

-- A bound on f at the k + 1 points x, x + h, …, x + k·h bounds Δ[ k ] h f at x
-- by 2ᵏ times as much.
Δ[]-bound : ∀ k h {f} → Cong f → ∀ x {ε} →
            (∀ j → j ℕ.< suc k → ∣ f (x + (fromℕ j * h)) ∣ ≤ ε) →
            ∣ Δ[ k ] h f x ∣ ≤ (pow 2A k * ε)
Δ[]-bound k h {f} cf x {ε} bd =
  ∣∣≤-resp-≈ (sym (Δ[]-expand k h cf x))
    (≤-trans (Σ-∣∣≤ (λ j → Sg k j * f (x + (fromℕ j * h))) (suc k))
    (≤-trans (Σ-mono< (suc k) (λ j j<k → ∣*∣≤ {a = ∣ Sg k j ∣} {b = ε} ≤-refl (bd j j<k)))
    (≤-trans (≤-respˡ-≈ (sym (Σ-*ʳ ε (λ j → ∣ Sg k j ∣) (suc k))) ≤-refl)
             (*-mono-≤-nonneg (0≤bound (bd 0 (s≤s ℕ.z≤n))) (Sg-abs k)))))

------------------------------------------------------------------------
-- Powers on [−R, R]

pow-nonneg : ∀ k {R} → 0# ≤ R → 0# ≤ pow R k
pow-nonneg zero    0≤R = <⇒≤ 0<1
pow-nonneg (suc k) 0≤R = 0≤*0≤ 0≤R (pow-nonneg k 0≤R)

pow-bound : ∀ k {s R} → ∣ s ∣ ≤ R → ∣ pow s k ∣ ≤ pow R k
pow-bound zero    h = ∣∣≤-nonneg (<⇒≤ 0<1)
pow-bound (suc k) h = ∣*∣≤ h (pow-bound k h)

≤+nonneg : ∀ {x z} → 0# ≤ z → x ≤ (x + z)
≤+nonneg {x} {z} 0≤z = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤z)

-- ∣sᵏ − tᵏ∣ ≤ k·Rᵏ·∣s − t∣ for ∣s∣, ∣t∣ ≤ R, R ≥ 1.
pow-lip : ∀ k {s t R} → 1# ≤ R → ∣ s ∣ ≤ R → ∣ t ∣ ≤ R →
          ∣ pow s k - pow t k ∣ ≤ ((fromℕ k * pow R k) * ∣ s - t ∣)
pow-lip zero {s} {t} {R} 1≤R hs ht =
  ≈0⇒∣∣≤ (-‿inverseʳ 1#) (0≤*0≤ (0≤*0≤ (0≤fromℕ 0) (pow-nonneg 0 (<⇒≤ 0<1))) (0≤∣x∣ _))
pow-lip (suc k) {s} {t} {R} 1≤R hs ht =
  ≤-trans step bound
  where
  δ  = ∣ s - t ∣
  P  = pow R k
  0≤R : 0# ≤ R
  0≤R = ≤-trans (<⇒≤ 0<1) 1≤R
  0≤Pδ : 0# ≤ (P * δ)
  0≤Pδ = 0≤*0≤ (pow-nonneg k 0≤R) (0≤∣x∣ _)

  split : (pow s (suc k) - pow t (suc k)) ≈ ((s * (pow s k - pow t k)) + (pow t k * (s - t)))
  split = solve 4 (λ s t S T → s :* S :- t :* T := s :* (S :- T) :+ T :* (s :- t)) refl s t (pow s k) (pow t k)

  step : ∣ pow s (suc k) - pow t (suc k) ∣ ≤ ((R * ((fromℕ k * P) * δ)) + (P * δ))
  step = ∣∣≤-resp-≈ (sym split)
           (∣+∣≤ (∣*∣≤ hs (pow-lip k 1≤R hs ht))
                 (∣*∣≤ (pow-bound k ht) (≤-refl)))

  bound : ((R * ((fromℕ k * P) * δ)) + (P * δ)) ≤ ((fromℕ (suc k) * (R * P)) * δ)
  bound = ≤-respʳ-≈ eq (≤+nonneg {z = (R - 1#) * (P * δ)} (0≤*0≤ (≤⇒0≤- 1≤R) 0≤Pδ))
    where
    eq : (((R * ((fromℕ k * P) * δ)) + (P * δ)) + ((R - 1#) * (P * δ))) ≈ ((fromℕ (suc k) * (R * P)) * δ)
    eq = solve 4 (λ R K P δ → (R :* ((K :* P) :* δ) :+ P :* δ) :+ (R :- con (+ 1)) :* (P :* δ) :=
                              ((con (+ 1) :+ K) :* (R :* P)) :* δ) refl R (fromℕ k) P δ

