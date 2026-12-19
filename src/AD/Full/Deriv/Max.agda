{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The derivative of a max reduction, away from ties: the one tensor
-- primitive that is not linear or pointwise.
--
-- In a lawful model at the float type s₀ (LawfulReal, LawfulDeriv,
-- LawfulTies), fix [l, u] with l < u.  The reduction
--
--   y o = −∞ ⊔ … ⊔ w z ⊔ …   over the z with g z = o   (combine maxᶜ g)
--
-- is a fold in which −∞ is merely some scalar of the model (an ordered
-- field has no least element) and ⊔ is free at ties.  It is
-- differentiable where each fibre has a strict maximiser throughout
-- [l, u], which is the uniform condition (StrictMax, the analogue of
-- NoTie for binary max):
--
--   for every o, an entry z* of the fibre of o, above −∞ and strictly
--   above every other entry of the fibre, at every t ∈ [l, u].
--
-- Theorem (d-maxred): if w has derivative w′ (componentwise), then
--
--   t ↦ combine maxᶜ g (w t)   has derivative
--   t ↦ Σ_{z : g z = o} [w t z ≥ y t o] · w′ t z     (y the reduction)
--
-- which is AD.Full.Semantics's T of the max reductions: under StrictMax
-- the reduction is w t z* (fold-at; LawfulTies.⊔-lub keeps the other
-- entries, ties among them included, below it) and the indicator is
-- 1 at z* (LawfulTies.≥ᶜ-≈, a tie of z* with itself) and 0 elsewhere.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module AD.Full.Deriv.Max {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
  {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s₀ : Scalar}
  (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Product.Properties using (≡-dec)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level renaming (_⊔_ to _⊔ˡ_) using ()
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Linear.Prod using (Prod; P; ⌜_⌝; 𝟏; ι; _⊗_; eqᴾ; foldᴾ; foldFin)
open import Linear.Index as I using (_⇒ⁱ_)
open import Signature.Linalg using (module Reference; maxᶜ)
import Linear.Einsum.Base

private
  module O = RealOps ops
  open LawfulReal law using (_<_; isOrderedHeytingField; ⊔-<; ⊔->; ≥ᶜ-<; field′)
  open LawfulDeriv dlaw using (isLattice; isArchimedean)
  open LawfulTies ties using (⊔-lub; ≥ᶜ-≈)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open Semiring (Rs s₀) using (_≈_; _*_; 0#; 1#) renaming (Carrier to A)
open IsOrderedHeytingField isOrderedHeytingField
  using (sym; trans; reflexive; *-congˡ; *-congʳ; *-identityˡ;
         zeroˡ; *-comm; *-assoc; irrefl; <-respʳ-≈)
open import Linear.Sum (Rs s₀) using (∑-cong; ∑-δˡ)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s₀)) using (δ)
open import Linear.Sum.Ordered field′ using (δ-view; δ-≡)
open import Data.Real.Abstract.Derivative.Rules isOrderedHeytingField isLattice
  using (derivative-resp-f; derivative-resp-f′)
open import Linear.Deriv (Rs s₀) isOrderedHeytingField isLattice isArchimedean l u l<u public
  using (Der; DerT)
open import AD.Body.Deriv.Prim law dlaw l u l<u using (In)
open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (combine)

private
  ninf : A
  ninf = O.-∞ s₀

  _⊔_ : A → A → A
  x ⊔ y = O._⊔_ s₀ x y

  scatter : ∀ {Z T} → Z ⇒ⁱ T → (P Z → A) → P T → A
  scatter = Linear.Einsum.Base.scatter (Semiring.rawSemiring (Rs s₀))

------------------------------------------------------------------------
-- Positions: decidable equality, and eqᴾ decides it

decP : ∀ S (p q : P S) → Dec (p ≡ q)
decP 𝟏       tt tt = yes refl
decP (ι n)   i  j  = i FinP.≟ j
decP (S ⊗ T) p  q  = ≡-dec (decP S) (decP T) p q

private
  ∧-true : ∀ a b → (a ∧ b) ≡ true → a ≡ true ∧ₚ b ≡ true
  ∧-true true true e = refl , refl

  T→true : ∀ {b} → Data.Bool.Base.T b → b ≡ true
  T→true {true} _ = refl

  true→T : ∀ {b} → b ≡ true → Data.Bool.Base.T b
  true→T refl = tt

eqᴾ-sound : ∀ S (p q : P S) → eqᴾ S p q ≡ true → p ≡ q
eqᴾ-sound 𝟏       tt      tt      e = refl
eqᴾ-sound (ι n)   i       j       e = FinP.toℕ-injective (ℕP.≡ᵇ⇒≡ (toℕ i) (toℕ j) (true→T e))
eqᴾ-sound (S ⊗ T) (a , b) (c , d) e =
  ≡.cong₂ _,_ (eqᴾ-sound S a c (proj₁ (∧-true _ _ e))) (eqᴾ-sound T b d (proj₂ (∧-true _ _ e)))

eqᴾ-refl : ∀ S (p : P S) → eqᴾ S p p ≡ true
eqᴾ-refl 𝟏       tt      = refl
eqᴾ-refl (ι n)   i       = T→true (ℕP.≡⇒≡ᵇ (toℕ i) (toℕ i) refl)
eqᴾ-refl (S ⊗ T) (a , b) = ≡.cong₂ _∧_ (eqᴾ-refl S a) (eqᴾ-refl T b)

------------------------------------------------------------------------
-- Folds of ⊔ with a strict maximum (at one point t)

private
  finF : ∀ n → (Fin n → A) → A
  finF = foldFin ninf _⊔_

  fold : ∀ S → (P S → A) → A
  fold = foldᴾ ninf _⊔_

-- Entries all below m (and −∞ below m): so is the fold.
foldFin-below : ∀ n {f : Fin n → A} {m} → ninf < m → (∀ i → f i < m) → finF n f < m
foldFin-below zero    n<m h = n<m
foldFin-below (suc n) n<m h = ⊔-lub (h zero) (foldFin-below n n<m (λ i → h (suc i)))

fold-below : ∀ S {f : P S → A} {m} → ninf < m → (∀ p → f p < m) → fold S f < m
fold-below 𝟏       n<m h = h tt
fold-below (ι n)   n<m h = foldFin-below n n<m h
fold-below (S ⊗ T) n<m h = fold-below S n<m (λ s → fold-below T n<m (λ t → h (s , t)))

-- One entry is m, every other is below it: the fold is m.
private
  absurd-zs : ∀ {n} {i : Fin n} → suc i ≡ zero → ⊥
  absurd-zs ()

  absurd-sz : ∀ {n} {i : Fin n} → zero ≡ suc i → ⊥
  absurd-sz ()

  others : ∀ {X : Set} {p q : X} {Q : Set ℓ₂} → (p ≡ q → ⊥) → p ≡ q ⊎ Q → Q
  others ne (inj₁ e) = ⊥-elim (ne e)
  others ne (inj₂ q) = q

foldFin-at : ∀ n {f : Fin n → A} {m} (i* : Fin n) → ninf < m → f i* ≈ m →
             (∀ i → i ≡ i* ⊎ f i < m) → finF n f ≈ m
foldFin-at (suc n) {f} zero n<m e h =
  trans (⊔-> (<-respʳ-≈ (sym e) rest)) e
  where rest = foldFin-below n n<m (λ i → others absurd-zs (h (suc i)))
foldFin-at (suc n) {f} (suc j) n<m e h =
  trans (⊔-< (<-respʳ-≈ (sym rest) (others absurd-sz (h zero)))) rest
  where rest = foldFin-at n j n<m e (λ i → map-suc (h (suc i)))
          where map-suc : ∀ {i} → suc i ≡ suc j ⊎ f (suc i) < _ → i ≡ j ⊎ f (suc i) < _
                map-suc (inj₁ e′) = inj₁ (FinP.suc-injective e′)
                map-suc (inj₂ lt) = inj₂ lt

fold-at : ∀ S {f : P S → A} {m} (p* : P S) → ninf < m → f p* ≈ m →
          (∀ p → p ≡ p* ⊎ f p < m) → fold S f ≈ m
fold-at 𝟏       tt         n<m e h = e
fold-at (ι n)   i*         n<m e h = foldFin-at n i* n<m e h
fold-at (S ⊗ T) {f} {m} (s* , t*) n<m e h =
  fold-at S s* n<m (fold-at T t* n<m e (λ t → inner (h (s* , t)))) (λ s → row s (decP S s s*))
  where
  inner : ∀ {t} → (s* , t) ≡ (s* , t*) ⊎ f (s* , t) < m → t ≡ t* ⊎ f (s* , t) < m
  inner (inj₁ e′) = inj₁ (cong proj₂ e′)
  inner (inj₂ lt) = inj₂ lt

  row : ∀ s → Dec (s ≡ s*) → s ≡ s* ⊎ fold T (λ t → f (s , t)) < m
  row s (yes e′) = inj₁ e′
  row s (no ne)  = inj₂ (fold-below T n<m (λ t → others (λ e′ → ne (cong proj₁ e′)) (h (s , t))))

------------------------------------------------------------------------
-- Max reductions

-- For every output o, a strict maximiser of its fibre throughout [l, u].
StrictMax : ∀ {Z T} → Z ⇒ⁱ T → (A → P Z → A) → Set (c ⊔ˡ ℓ₂)
StrictMax {Z} {T} g w =
  ∀ o → Σ[ z* ∈ P Z ] (I.⟦ g ⟧ z* ≡ o
                      ∧ₚ (∀ t → In t → ninf < w t z*)
                      ∧ₚ (∀ z → I.⟦ g ⟧ z ≡ o → z ≡ z* ⊎ (∀ t → In t → w t z < w t z*)))

private
  if-true : ∀ {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true refl = refl

module _ {Z T} (g : Z ⇒ⁱ T) (w : A → P Z → A) (o : P T) (z* : P Z) (go : I.⟦ g ⟧ z* ≡ o)
         (t : A) (n<m : ninf < w t z*)
         (others′ : ∀ z → I.⟦ g ⟧ z ≡ o → z ≡ z* ⊎ w t z < w t z*) where

  private
    m = w t z*
    f : P Z → A
    f z = if eqᴾ T o (I.⟦ g ⟧ z) then w t z else ninf

    at* : f z* ≈ m
    at* = reflexive (if-true (≡.trans (cong (eqᴾ T o) go) (eqᴾ-refl T o)))

    each : ∀ z → (b : Bool) → eqᴾ T o (I.⟦ g ⟧ z) ≡ b →
           z ≡ z* ⊎ (if b then w t z else ninf) < m
    each z true  e = others′ z (≡.sym (eqᴾ-sound T o _ e))
    each z false e = inj₂ n<m

  -- the reduction is the maximiser's entry
  max≈ : combine s₀ maxᶜ g (w t) o ≈ m
  max≈ = fold-at Z z* n<m at* (λ z → each z (eqᴾ T o (I.⟦ g ⟧ z)) refl)

module _ {Z T} (g : Z ⇒ⁱ T) (w w′ : A → P Z → A) (o : P T) (z* : P Z) (go : I.⟦ g ⟧ z* ≡ o)
         (t : A) (n<m : ninf < w t z*)
         (others′ : ∀ z → I.⟦ g ⟧ z ≡ o → z ≡ z* ⊎ w t z < w t z*) where

  private
    y : P T → A
    y = combine s₀ maxᶜ g (w t)

    y≈ : ∀ z → o ≡ I.⟦ g ⟧ z → y (I.⟦ g ⟧ z) ≈ w t z*
    y≈ z e = trans (reflexive (cong y (≡.sym e))) (max≈ g w o z* go t n<m others′)

    -- on the fibre: the indicator times w′ is δ z* z · w′
    onFibre : ∀ z → o ≡ I.⟦ g ⟧ z →
              O._≥ᶜ_ s₀ (w t z) (y (I.⟦ g ⟧ z)) * w′ t z ≈ δ ⌜ Z ⌝ z* z * w′ t z
    onFibre z e = by (others′ z (≡.sym e))
      where
      by : z ≡ z* ⊎ w t z < w t z* → _
      by (inj₁ refl) =
        trans (*-congʳ (≥ᶜ-≈ (sym (y≈ z e)))) (sym (*-congʳ (δ-≡ ⌜ Z ⌝ refl)))
      by (inj₂ lt) = trans (*-congʳ (≥ᶜ-< (<-respʳ-≈ (sym (y≈ z e)) lt)))
                           (trans (zeroˡ _) (sym (δ0 (δ-view ⌜ Z ⌝ z* z))))
        where
        δ0 : δ ⌜ Z ⌝ z* z ≈ 0# ⊎ z* ≡ z → δ ⌜ Z ⌝ z* z * w′ t z ≈ 0#
        δ0 (inj₁ d)    = trans (*-congʳ d) (zeroˡ _)
        δ0 (inj₂ refl) = ⊥-elim (irrefl (reflexive refl) lt)

    term : ∀ z → δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * (O._≥ᶜ_ s₀ (w t z) (y (I.⟦ g ⟧ z)) * w′ t z)
               ≈ δ ⌜ Z ⌝ z* z * (δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * w′ t z)
    term z = trans (by (δ-view ⌜ T ⌝ o (I.⟦ g ⟧ z))) (swap _ _ _)
      where
      swap : ∀ a b x → a * (b * x) ≈ b * (a * x)
      swap a b x = trans (sym (*-assoc a b x)) (trans (*-congʳ (*-comm a b)) (*-assoc b a x))

      by : δ ⌜ T ⌝ o (I.⟦ g ⟧ z) ≈ 0# ⊎ o ≡ I.⟦ g ⟧ z → _
      by (inj₁ d) = trans (*-congʳ d) (trans (zeroˡ _) (sym (trans (*-congʳ d) (zeroˡ _))))
      by (inj₂ e) = *-congˡ (onFibre z e)

  -- the tangent of the reduction is the maximiser's
  dmax≈ : scatter g (λ z → O._≥ᶜ_ s₀ (w t z) (y (I.⟦ g ⟧ z)) * w′ t z) o ≈ w′ t z*
  dmax≈ = trans (∑-cong ⌜ Z ⌝ term)
            (trans (∑-δˡ ⌜ Z ⌝ z* (λ z → δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * w′ t z))
                   (trans (*-congʳ (δ-≡ ⌜ T ⌝ (≡.sym go))) (*-identityˡ _)))

-- The theorem.
d-maxred : ∀ {Z T} (g : Z ⇒ⁱ T) {w w′ : A → P Z → A} → DerT w w′ → StrictMax g w →
           DerT (λ t → combine s₀ maxᶜ g (w t))
                (λ t → scatter g (λ z → O._≥ᶜ_ s₀ (w t z) (combine s₀ maxᶜ g (w t) (I.⟦ g ⟧ z)) * w′ t z))
d-maxred g {w} {w′} dw sm o =
  derivative-resp-f (λ t t∈ → sym (max≈ g w o z* go t (n<m t t∈) (oth t t∈)))
    (derivative-resp-f′ (λ t t∈ → sym (dmax≈ g w w′ o z* go t (n<m t t∈) (oth t t∈))) (dw z*))
  where
  z*  = proj₁ (sm o)
  go  = proj₁ (proj₂ (sm o))
  n<m = proj₁ (proj₂ (proj₂ (sm o)))

  oth : ∀ t → In t → ∀ z → I.⟦ g ⟧ z ≡ o → z ≡ z* ⊎ w t z < w t z*
  oth t t∈ z e = pick (proj₂ (proj₂ (proj₂ (sm o))) z e)
    where pick : z ≡ z* ⊎ (∀ t → In t → w t z < w t z*) → z ≡ z* ⊎ w t z < w t z*
          pick (inj₁ e′) = inj₁ e′
          pick (inj₂ lt) = inj₂ (lt t t∈)
