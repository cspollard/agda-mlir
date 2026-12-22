{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The derivative of a max reduction.
--
--   y o = −∞ ⊔ … ⊔ w z ⊔ …   over the z with g z = o   (combine maxᶜ g)
--
-- UniformMax: each fibre has an entry z* at or above −∞ such that every
-- other entry of the fibre is either below it at every t ∈ [l, u], or
-- equal to it at every t ∈ [l, u].  Entries that tie throughout are
-- allowed (the same patch under a pooling window, an all-zero ReLU
-- window); a tie at some t only, where the max has a kink, is not.
--
-- Theorem (d-maxred): if w has derivative w′ (componentwise), then
--
--   t ↦ combine maxᶜ g (w t)   has derivative
--   t ↦ Σ_{z : g z = o} share z · w′ t z     (share: AD.Share)
--
-- which is AD.Full.Semantics's T of the max reductions.  Proof: the
-- reduction is w t z* (join laws); the entries with [w t z ≥ y t o] = 1
-- are those equal to it, which have its derivative (derivatives are
-- unique), so the sum of [w t z ≥ y t o] · w′ t z is n o · w′ t z*,
-- and n o ≥ 1 cancels.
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
  open LawfulReal law using (_<_; _#_; isOrderedHeytingField; ≥ᶜ-<; ÷-def; field′)
  open LawfulDeriv dlaw using (isLattice; isArchimedean)
  open LawfulTies ties using (⊔-lub; ⊔-ubˡ; ⊔-ubʳ; ≥ᶜ-≈)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open Semiring (Rs s₀) using (_≈_; _+_; _*_; 0#; 1#) renaming (Carrier to A)
open IsOrderedHeytingField isOrderedHeytingField
  using (_≤_; sym; trans; reflexive; *-congˡ; *-congʳ; +-congˡ; *-identityˡ; +-identityˡ; +-identityʳ;
         zeroˡ; *-comm; *-assoc; irrefl; <-respˡ-≈; <-respʳ-≈; 0<1; #⇒invertible;
         ≤-refl; ≤-trans; ≤-antisym; <⇒≤; ≤-<-trans; <-≤-trans; ≤-respˡ-≈; ≤-respʳ-≈)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open OrderedHeytingField field′ using (+-mono-≤-<; 0<⇒#0)
open import Linear.Sum (Rs s₀) using (∑-cong; ∑-*ʳ)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s₀)) using (∑; ∑ᶠ; δ)
import Linear.Shape as Sh
open import Linear.Sum.Ordered field′ using (δ-view; δ-≡)
open import Data.Real.Abstract.Derivative.Rules isOrderedHeytingField isLattice
  using (derivative-resp-f; derivative-resp-f′)
open import Data.Real.Abstract.Derivative.Base isOrderedHeytingField isLattice using (derivative-unique)
open import Linear.Deriv (Rs s₀) isOrderedHeytingField isLattice isArchimedean l u l<u public
  using (Der; DerT)
open import AD.Body.Deriv.Prim law dlaw l u l<u using (In)
open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (combine)
open import AD.Share (λ s → Semiring.rawSemiring (Rs s)) ops using (share; count; tied)
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)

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
-- Folds of ⊔ (at one point t): the join, by the tie laws

private
  finF : ∀ n → (Fin n → A) → A
  finF = foldFin ninf _⊔_

  fold : ∀ S → (P S → A) → A
  fold = foldᴾ ninf _⊔_

  ⊔-≤ : ∀ {x y m} → x ≤ m → y ≤ m → (x ⊔ y) ≤ m
  ⊔-≤ x≤m y≤m m<j = irrefl (reflexive refl) (⊔-lub (≤-<-trans x≤m m<j) (≤-<-trans y≤m m<j))

  foldFin-≤ : ∀ n {f : Fin n → A} {m} → ninf ≤ m → (∀ i → f i ≤ m) → finF n f ≤ m
  foldFin-≤ zero    n≤m h = n≤m
  foldFin-≤ (suc n) n≤m h = ⊔-≤ (h zero) (foldFin-≤ n n≤m (λ i → h (suc i)))

  fold-≤ : ∀ S {f : P S → A} {m} → ninf ≤ m → (∀ p → f p ≤ m) → fold S f ≤ m
  fold-≤ 𝟏       n≤m h = h tt
  fold-≤ (ι n)   n≤m h = foldFin-≤ n n≤m h
  fold-≤ (S ⊗ T) n≤m h = fold-≤ S n≤m (λ s → fold-≤ T n≤m (λ t → h (s , t)))

  foldFin-≥ : ∀ n (f : Fin n → A) (i : Fin n) → f i ≤ finF n f
  foldFin-≥ (suc n) f zero    = ⊔-ubˡ (f zero) _
  foldFin-≥ (suc n) f (suc i) = ≤-trans (foldFin-≥ n (λ i → f (suc i)) i) (⊔-ubʳ (f zero) _)

  fold-≥ : ∀ S (f : P S → A) (p : P S) → f p ≤ fold S f
  fold-≥ 𝟏       f tt      = ≤-refl
  fold-≥ (ι n)   f i       = foldFin-≥ n f i
  fold-≥ (S ⊗ T) f (s , t) = ≤-trans (fold-≥ T (λ t → f (s , t)) t) (fold-≥ S (λ s → fold T (λ t → f (s , t))) s)

------------------------------------------------------------------------
-- A sum of non-negative terms is at least each of them

private
  x≤x+y : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
  x≤x+y {x} {y} 0≤y lt =
    irrefl (reflexive refl)
      (<-respˡ-≈ (+-identityˡ (x + y))
        (<-respʳ-≈ (IsOrderedHeytingField.+-comm isOrderedHeytingField y x) (+-mono-≤-< 0≤y lt)))

  y≤x+y : ∀ {x y} → 0# ≤ x → y ≤ (x + y)
  y≤x+y 0≤x = ≤-respʳ-≈ (IsOrderedHeytingField.+-comm isOrderedHeytingField _ _) (x≤x+y 0≤x)

  0≤+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
  0≤+ 0≤x 0≤y = ≤-trans 0≤x (x≤x+y 0≤y)

  ∑ᶠ-0≤ : ∀ n {f : Fin n → A} → (∀ i → 0# ≤ f i) → 0# ≤ ∑ᶠ n f
  ∑ᶠ-0≤ zero    h = ≤-refl
  ∑ᶠ-0≤ (suc n) h = 0≤+ (h zero) (∑ᶠ-0≤ n (λ i → h (suc i)))

  ∑-0≤ : ∀ S {f : Sh.Pos S → A} → (∀ p → 0# ≤ f p) → 0# ≤ ∑ S f
  ∑-0≤ Sh.𝟘       h = ≤-refl
  ∑-0≤ Sh.𝟏       h = h tt
  ∑-0≤ (Sh.ι n)   h = ∑ᶠ-0≤ n h
  ∑-0≤ (S Sh.⊗ T) h = ∑-0≤ S (λ s → ∑-0≤ T (λ t → h (s , t)))
  ∑-0≤ (S Sh.⊕ T) h = 0≤+ (∑-0≤ S (λ s → h (inj₁ s))) (∑-0≤ T (λ t → h (inj₂ t)))

  ∑ᶠ-≥ : ∀ n {f : Fin n → A} → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ ∑ᶠ n f
  ∑ᶠ-≥ (suc n) h zero    = x≤x+y (∑ᶠ-0≤ n (λ i → h (suc i)))
  ∑ᶠ-≥ (suc n) h (suc i) = ≤-trans (∑ᶠ-≥ n (λ i → h (suc i)) i) (y≤x+y (h zero))

  ∑-≥ : ∀ S {f : Sh.Pos S → A} → (∀ p → 0# ≤ f p) → ∀ p → f p ≤ ∑ S f
  ∑-≥ Sh.𝟏       h tt       = ≤-refl
  ∑-≥ (Sh.ι n)   h i        = ∑ᶠ-≥ n h i
  ∑-≥ (S Sh.⊗ T) h (s , t)  =
    ≤-trans (∑-≥ T (λ t → h (s , t)) t) (∑-≥ S (λ s → ∑-0≤ T (λ t → h (s , t))) s)
  ∑-≥ (S Sh.⊕ T) h (inj₁ s) = ≤-trans (∑-≥ S (λ s → h (inj₁ s)) s) (x≤x+y (∑-0≤ T (λ t → h (inj₂ t))))
  ∑-≥ (S Sh.⊕ T) h (inj₂ t) = ≤-trans (∑-≥ T (λ t → h (inj₂ t)) t) (y≤x+y (∑-0≤ S (λ s → h (inj₁ s))))

------------------------------------------------------------------------
-- Max reductions

-- For every output o, an entry of its fibre that every entry is either
-- below or equal to, throughout [l, u].
-- (Equality is written as ≤ both ways, which keeps the predicate at the
-- level of <.)
Equal : A → A → Set ℓ₂
Equal x y = x ≤ y ∧ₚ y ≤ x

UniformMax : ∀ {Z T} → Z ⇒ⁱ T → (A → P Z → A) → Set (c ⊔ˡ ℓ₂)
UniformMax {Z} {T} g w =
  ∀ o → Σ[ z* ∈ P Z ] (I.⟦ g ⟧ z* ≡ o
                      ∧ₚ (∀ t → In t → ninf ≤ w t z*)
                      ∧ₚ (∀ z → I.⟦ g ⟧ z ≡ o →
                            (∀ t → In t → w t z < w t z*) ⊎ (∀ t → In t → Equal (w t z) (w t z*))))

private
  if-true : ∀ {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true refl = refl

module _ {Z T} (g : Z ⇒ⁱ T) (w : A → P Z → A) (o : P T) (z* : P Z) (go : I.⟦ g ⟧ z* ≡ o)
         (t : A) (n≤m : ninf ≤ w t z*)
         (below : ∀ z → I.⟦ g ⟧ z ≡ o → w t z ≤ w t z*) where

  private
    m = w t z*
    f : P Z → A
    f z = if eqᴾ T o (I.⟦ g ⟧ z) then w t z else ninf

    at* : f z* ≈ m
    at* = reflexive (if-true (≡.trans (cong (eqᴾ T o) go) (eqᴾ-refl T o)))

    each : ∀ z → (b : Bool) → eqᴾ T o (I.⟦ g ⟧ z) ≡ b → (if b then w t z else ninf) ≤ m
    each z true  e = below z (≡.sym (eqᴾ-sound T o _ e))
    each z false e = n≤m

  -- the reduction is the maximiser's entry
  max≈ : combine s₀ maxᶜ g (w t) o ≈ m
  max≈ = ≤-antisym (fold-≤ Z n≤m (λ z → each z (eqᴾ T o (I.⟦ g ⟧ z)) refl))
                   (≤-respˡ-≈ at* (fold-≥ Z f z*))

private
  one≈ : fromℕ s₀ 1 ≈ 1#
  one≈ = trans (+-congˡ (+-identityʳ _)) (+-identityʳ _)

module _ {Z T} (g : Z ⇒ⁱ T) (w w′ : A → P Z → A) (o : P T) (z* : P Z) (go : I.⟦ g ⟧ z* ≡ o)
         (t : A) (n≤m : ninf ≤ w t z*)
         (cases : ∀ z → I.⟦ g ⟧ z ≡ o → w t z < w t z* ⊎ (w t z ≈ w t z* ∧ₚ w′ t z ≈ w′ t z*)) where

  private
    y : P T → A
    y = combine s₀ maxᶜ g (w t)

    ge : P Z → A
    ge = tied s₀ g (w t) y

    below : ∀ z → I.⟦ g ⟧ z ≡ o → w t z ≤ w t z*
    below z e = pick (cases z e)
      where pick : _ → w t z ≤ w t z*
            pick (inj₁ lt)      = <⇒≤ lt
            pick (inj₂ (eq , _)) = ≤-respˡ-≈ (sym eq) ≤-refl

    y≈ : ∀ z → o ≡ I.⟦ g ⟧ z → y (I.⟦ g ⟧ z) ≈ w t z*
    y≈ z e = trans (reflexive (cong y (≡.sym e))) (max≈ g w o z* go t n≤m below)

    -- on the fibre: [w z ≥ y] is 0 or 1, and either way [w z ≥ y] · w′ z
    -- is [w z ≥ y] · w′ z*
    onFibre : ∀ z → o ≡ I.⟦ g ⟧ z → 0# ≤ ge z ∧ₚ ge z * w′ t z ≈ ge z * w′ t z*
    onFibre z e = by (cases z (≡.sym e))
      where
      by : _ → _
      by (inj₁ lt) = ≤-respʳ-≈ (sym ge0) ≤-refl , trans (*-congʳ ge0) (trans (zeroˡ _) (sym (trans (*-congʳ ge0) (zeroˡ _))))
        where ge0 = ≥ᶜ-< (<-respʳ-≈ (sym (y≈ z e)) lt)
      by (inj₂ (eq , d)) = ≤-respʳ-≈ (sym (≥ᶜ-≈ (trans eq (sym (y≈ z e))))) (<⇒≤ 0<1) , *-congˡ d

    n : A
    n = count s₀ g (w t) y o

    term≥0 : ∀ z → 0# ≤ (δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * ge z)
    term≥0 z = by (δ-view ⌜ T ⌝ o (I.⟦ g ⟧ z))
      where
      by : δ ⌜ T ⌝ o (I.⟦ g ⟧ z) ≈ 0# ⊎ o ≡ I.⟦ g ⟧ z → _
      by (inj₁ d) = ≤-respʳ-≈ (sym (trans (*-congʳ d) (zeroˡ _))) ≤-refl
      by (inj₂ e) = ≤-respʳ-≈ (sym (trans (*-congʳ (δ-≡ ⌜ T ⌝ e)) (*-identityˡ _))) (proj₁ (onFibre z e))

    -- z* reaches the max, so n is at least 1
    1≤n : 1# ≤ n
    1≤n = ≤-respˡ-≈ at* (∑-≥ ⌜ Z ⌝ term≥0 z*)
      where
      at* : δ ⌜ T ⌝ o (I.⟦ g ⟧ z*) * ge z* ≈ 1#
      at* = trans (*-congʳ (δ-≡ ⌜ T ⌝ (≡.sym go)))
              (trans (*-identityˡ _) (≥ᶜ-≈ (sym (y≈ z* (≡.sym go)))))

    D : A
    D = n ⊔ fromℕ s₀ 1

    D≈n : D ≈ n
    D≈n = ≤-antisym (⊔-≤ ≤-refl (≤-respˡ-≈ (sym one≈) 1≤n)) (⊔-ubˡ n _)

    D#0 : D # 0#
    D#0 = 0<⇒#0 (<-≤-trans 0<1 (≤-respʳ-≈ (sym D≈n) 1≤n))

    r : A
    r = proj₁ (#⇒invertible D#0)

    D*r : D * r ≈ 1#
    D*r = proj₂ (#⇒invertible D#0)

    ÷≈ : ∀ a → O._÷_ s₀ a D ≈ a * r
    ÷≈ a = trans (sym (*-identityʳ′ _))
             (trans (*-congˡ (sym D*r)) (trans (sym (*-assoc _ D r)) (*-congʳ (÷-def a D#0))))
      where *-identityʳ′ : ∀ x → x * 1# ≈ x
            *-identityʳ′ x = trans (*-comm x 1#) (*-identityˡ x)

    swap : ∀ a b c d → a * ((b * c) * d) ≈ (a * b) * (c * d)
    swap a b c d = trans (*-congˡ (*-assoc b c d)) (sym (*-assoc a b (c * d)))

    term : ∀ z → δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * (share s₀ g (w t) y z * w′ t z)
               ≈ (δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * ge z) * (r * w′ t z*)
    term z = by (δ-view ⌜ T ⌝ o (I.⟦ g ⟧ z))
      where
      by : δ ⌜ T ⌝ o (I.⟦ g ⟧ z) ≈ 0# ⊎ o ≡ I.⟦ g ⟧ z → _
      by (inj₁ d) = trans (*-congʳ d) (trans (zeroˡ _)
                      (sym (trans (*-congʳ (trans (*-congʳ d) (zeroˡ _))) (zeroˡ _))))
      by (inj₂ e) = trans (*-congˡ inner) (swap _ _ _ _)
        where
        share≈ : share s₀ g (w t) y z ≈ ge z * r
        share≈ = trans (reflexive (cong (λ k → O._÷_ s₀ (ge z) (count s₀ g (w t) y k ⊔ fromℕ s₀ 1)) (≡.sym e)))
                       (÷≈ (ge z))
        move : ∀ a b c → (a * b) * c ≈ (a * c) * b
        move a b c = trans (*-assoc a b c) (trans (*-congˡ (*-comm b c)) (sym (*-assoc a c b)))
        inner : share s₀ g (w t) y z * w′ t z ≈ (ge z * r) * w′ t z*
        inner = trans (*-congʳ share≈)
                  (trans (move _ _ _) (trans (*-congʳ (proj₂ (onFibre z e))) (sym (move _ _ _))))

  -- the tangent of the reduction is the maximiser's
  dmax≈ : scatter g (λ z → share s₀ g (w t) y z * w′ t z) o ≈ w′ t z*
  dmax≈ = trans (∑-cong ⌜ Z ⌝ term)
            (trans (sym (∑-*ʳ ⌜ Z ⌝ (r * w′ t z*) (λ z → δ ⌜ T ⌝ o (I.⟦ g ⟧ z) * ge z)))
              (trans (sym (*-assoc n r (w′ t z*)))
                (trans (*-congʳ (trans (*-congʳ (sym D≈n)) D*r)) (*-identityˡ _))))

-- The theorem.
d-maxred : ∀ {Z T} (g : Z ⇒ⁱ T) {w w′ : A → P Z → A} → DerT w w′ → UniformMax g w →
           DerT (λ t → combine s₀ maxᶜ g (w t))
                (λ t → scatter g (λ z → share s₀ g (w t) (combine s₀ maxᶜ g (w t)) z * w′ t z))
d-maxred g {w} {w′} dw um o =
  derivative-resp-f (λ t t∈ → sym (max≈ g w o z* go t (n≤m t t∈) (below t t∈)))
    (derivative-resp-f′ (λ t t∈ → sym (dmax≈ g w w′ o z* go t (n≤m t t∈) (cases t t∈))) (dw z*))
  where
  z*  = proj₁ (um o)
  go  = proj₁ (proj₂ (um o))
  n≤m = proj₁ (proj₂ (proj₂ (um o)))
  alt = proj₂ (proj₂ (proj₂ (um o)))

  -- entries equal throughout have the same derivative
  eq≈ : ∀ {x y} → Equal x y → x ≈ y
  eq≈ (x≤y , y≤x) = ≤-antisym x≤y y≤x

  same′ : ∀ z → (∀ t → In t → w t z ≈ w t z*) → ∀ t → In t → w′ t z ≈ w′ t z*
  same′ z eq = derivative-unique isArchimedean l<u (dw z) (derivative-resp-f (λ t t∈ → sym (eq t t∈)) (dw z*))

  cases : ∀ t → In t → ∀ z → I.⟦ g ⟧ z ≡ o → w t z < w t z* ⊎ (w t z ≈ w t z* ∧ₚ w′ t z ≈ w′ t z*)
  cases t t∈ z e = pick (alt z e)
    where pick : (∀ t → In t → w t z < w t z*) ⊎ (∀ t → In t → Equal (w t z) (w t z*)) → _
          pick (inj₁ lt) = inj₁ (lt t t∈)
          pick (inj₂ eq) = inj₂ (eq≈ (eq t t∈) , same′ z (λ t t∈ → eq≈ (eq t t∈)) t t∈)

  below : ∀ t → In t → ∀ z → I.⟦ g ⟧ z ≡ o → w t z ≤ w t z*
  below t t∈ z e = pick (alt z e)
    where pick : (∀ t → In t → w t z < w t z*) ⊎ (∀ t → In t → Equal (w t z) (w t z*)) → w t z ≤ w t z*
          pick (inj₁ lt) = <⇒≤ (lt t t∈)
          pick (inj₂ eq) = proj₁ (eq t t∈)
