{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tape operations on linear-fibre vectors `Vec (TanO (Tape n A))`
-- and their inner-product laws (`dot-tape-zero`, `dot-tape-snoc`,
-- `dot-tape-addLast`), for arbitrary objects `A : Obj`.
--
-- Used by `AD.Scan.Lin.Adjoint`, `AD.Scan.Lin.Correct`, and
-- `AD.Scan.Lin.EvalSem`.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.TapeVec {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base as Fin using (Fin; zero; suc; fromℕ; inject₁)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; i1; i32; i64; index; f32; f64)
open import Syntax.DecEq using (_≟ˢ_)
open import Linear.Index using (Prod; P; ι; _⊗_; ⌜_⌝)
open import Linear.Sum (Rs s₀) using (∑; ∑-cong; ∑-+)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s₀)) using (∑ᶠ)
open import AD.Tan using (TanO; TanSig)
open import Signature.Scan using (Tape; TapeTy)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import Algebra.Properties.CommutativeSemigroup
  (CommutativeMonoid.commutativeSemigroup K) using (interchange)
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; zeroV; plusV; dot)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (Car)
open Semiring (Rs s₀)
  using (Carrier; _≈_; _+_; _*_; 0#; +-cong; +-identityˡ; +-identityʳ;
         +-assoc; +-comm; distribʳ; reflexive)
  renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)

------------------------------------------------------------------------
-- snoc on Fin

snocF : ∀ {a} {B : Set a} {m} → (Fin m → B) → B → Fin (suc m) → B
snocF {m = zero}  _ x Fin.zero    = x
snocF {m = suc _} f _ Fin.zero    = f Fin.zero
snocF {m = suc _} f x (Fin.suc i) = snocF (λ j → f (Fin.suc j)) x i

snocF-inject₁ : ∀ {a} {B : Set a} {m} (f : Fin m → B) (x : B) (j : Fin m) →
                snocF f x (inject₁ j) ≡ f j
snocF-inject₁ {m = suc _} f x Fin.zero    = refl
snocF-inject₁ {m = suc _} f x (Fin.suc j) = snocF-inject₁ (λ k → f (Fin.suc k)) x j

snocF-fromℕ : ∀ {a} {B : Set a} {m} (f : Fin m → B) (x : B) →
              snocF f x (fromℕ m) ≡ x
snocF-fromℕ {m = zero}  f x = refl
snocF-fromℕ {m = suc _} f x = snocF-fromℕ (λ k → f (Fin.suc k)) x

------------------------------------------------------------------------
-- Tape operations on Vec (TanO (Tape n A))

private
  atSig : ∀ {n} s t → Vec (TanSig s (TapeTy n t)) → Fin n → Vec (TanSig s t)
  atSig f32   (scalar f32)   t i = t i
  atSig f32   (tensor Z f32) t i = λ z → t (i , z)
  atSig f64   (scalar f64)   t i = t i
  atSig f64   (tensor Z f64) t i = λ z → t (i , z)
  atSig f32   (scalar _)     t i = t i
  atSig f32   (tensor Z _)   t i = λ z → t (i , z)
  atSig f64   (scalar _)     t i = t i
  atSig f64   (tensor Z _)   t i = λ z → t (i , z)
  atSig i1    _              _ _ = tt
  atSig i32   _              _ _ = tt
  atSig i64   _              _ _ = tt
  atSig index _              _ _ = tt

  mkSig : ∀ {n} s t → (Fin n → Vec (TanSig s t)) → Vec (TanSig s (TapeTy n t))
  mkSig f32   (scalar _)     f i       = f i
  mkSig f32   (tensor Z _)   f (i , z) = f i z
  mkSig f64   (scalar _)     f i       = f i
  mkSig f64   (tensor Z _)   f (i , z) = f i z
  mkSig i1    _              _         = tt
  mkSig i32   _              _         = tt
  mkSig i64   _              _         = tt
  mkSig index _              _         = tt

  addLastF : ∀ {m} s → (Fin (suc m) → Car s) → Car s → Fin (suc m) → Car s
  addLastF {zero}  s f d Fin.zero    = Semiring._+_ (Rs s) (f Fin.zero) d
  addLastF {suc m} s f d Fin.zero    = f Fin.zero
  addLastF {suc m} s f d (Fin.suc j) = addLastF {m} s (λ k → f (Fin.suc k)) d j

  addLastFZ : ∀ {m Z} s → (P (ι (suc m) ⊗ Z) → Car s) → (P Z → Car s) → P (ι (suc m) ⊗ Z) → Car s
  addLastFZ {zero}  s f d (Fin.zero  , z) = Semiring._+_ (Rs s) (f (Fin.zero , z)) (d z)
  addLastFZ {suc m} s f d (Fin.zero  , z) = f (Fin.zero , z)
  addLastFZ {suc m} s f d (Fin.suc j , z) =
    addLastFZ {m} s (λ { (k , z′) → f (Fin.suc k , z′) }) d (j , z)

  addLastSig : ∀ {m} s t → Vec (TanSig s (TapeTy (suc m) t)) → Vec (TanSig s t) → Vec (TanSig s (TapeTy (suc m) t))
  addLastSig f32   (scalar s)   t d = addLastF s t d
  addLastSig f32   (tensor Z s) t d = addLastFZ s t d
  addLastSig f64   (scalar s)   t d = addLastF s t d
  addLastSig f64   (tensor Z s) t d = addLastFZ s t d
  addLastSig i1    _            _ _ = tt
  addLastSig i32   _            _ _ = tt
  addLastSig i64   _            _ _ = tt
  addLastSig index _            _ _ = tt

atVecT : ∀ {n} t → Vec (TanO (‵ TapeTy n t)) → Fin n → Vec (TanO (‵ t))
atVecT (scalar s)   = atSig s (scalar s)
atVecT (tensor Z s) = atSig s (tensor Z s)

atVec : ∀ {n} A → Vec (TanO (Tape n A)) → Fin n → Vec (TanO A)
atVec 𝟙       _       _ = tt
atVec (‵ t)   x       i = atVecT t x i
atVec (A × B) (a , b) i = atVec A a i , atVec B b i

mkVecT : ∀ {n} t → (Fin n → Vec (TanO (‵ t))) → Vec (TanO (‵ TapeTy n t))
mkVecT (scalar s)   = mkSig s (scalar s)
mkVecT (tensor Z s) = mkSig s (tensor Z s)

mkVec : ∀ {n} A → (Fin n → Vec (TanO A)) → Vec (TanO (Tape n A))
mkVec 𝟙       _ = tt
mkVec (‵ t)   f = mkVecT t f
mkVec (A × B) f = mkVec A (λ i → proj₁ (f i)) , mkVec B (λ i → proj₂ (f i))

tailVec : ∀ {m} A → Vec (TanO (Tape (suc m) A)) → Vec (TanO (Tape m A))
tailVec 𝟙       _       = tt
tailVec (‵ t)   x       = mkVecT t (λ j → atVecT t x (inject₁ j))
tailVec (A × B) (a , b) = tailVec A a , tailVec B b

headLastVec : ∀ {m} A → Vec (TanO (Tape (suc m) A)) → Vec (TanO A)
headLastVec {m} A t = atVec A t (fromℕ m)

snocVec : ∀ {m} A → Vec (TanO (Tape m A)) → Vec (TanO A) → Vec (TanO (Tape (suc m) A))
snocVec 𝟙       _         _         = tt
snocVec (‵ t)   t′        x         = mkVecT t (snocF (atVecT t t′) x)
snocVec (A × B) (t₁ , t₂) (x₁ , x₂) = snocVec A t₁ x₁ , snocVec B t₂ x₂

addLastVecT : ∀ {m} t → Vec (TanO (‵ TapeTy (suc m) t)) → Vec (TanO (‵ t)) → Vec (TanO (‵ TapeTy (suc m) t))
addLastVecT (scalar s)   = addLastSig s (scalar s)
addLastVecT (tensor Z s) = addLastSig s (tensor Z s)

addLastVec : ∀ {m} A → Vec (TanO (Tape (suc m) A)) → Vec (TanO A) → Vec (TanO (Tape (suc m) A))
addLastVec 𝟙       _       _         = tt
addLastVec (‵ t)   x       d         = addLastVecT t x d
addLastVec (A × B) (a , b) (da , db) = addLastVec A a da , addLastVec B b db

------------------------------------------------------------------------
-- Inner-product laws on tapes

private
  ∑ᶠ-snoc : ∀ n (f : Fin (suc n) → Carrier) →
            ∑ᶠ (suc n) f ≈ ∑ᶠ n (λ j → f (inject₁ j)) + f (fromℕ n)
  ∑ᶠ-snoc zero    f = +-comm (f Fin.zero) 0#
  ∑ᶠ-snoc (suc n) f =
    ≈trans (+-cong ≈refl (∑ᶠ-snoc n (λ j → f (Fin.suc j))))
           (≈sym (+-assoc (f Fin.zero) _ _))

  ∑ᶠ-cong : ∀ n {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → ∑ᶠ n f ≈ ∑ᶠ n g
  ∑ᶠ-cong zero    _ = ≈refl
  ∑ᶠ-cong (suc n) e = +-cong (e Fin.zero) (∑ᶠ-cong n (λ j → e (Fin.suc j)))

  sum-snoc-S : ∀ m (b v : Fin (suc m) → Carrier) (x : Carrier) →
               ∑ᶠ (suc m) (λ i → b i * snocF (λ j → v (inject₁ j)) x i)
               ≈ ∑ᶠ m (λ j → b (inject₁ j) * v (inject₁ j)) + b (fromℕ m) * x
  sum-snoc-S zero    b v x = +-comm (b Fin.zero * x) 0#
  sum-snoc-S (suc m) b v x =
    ≈trans (+-cong ≈refl (sum-snoc-S m (λ j → b (Fin.suc j)) (λ j → v (Fin.suc j)) x))
           (≈sym (+-assoc (b Fin.zero * v Fin.zero) _ _))

  sum-snoc-S′ : ∀ m (b : Fin (suc m) → Carrier) (v : Fin m → Carrier) (x : Carrier) →
                ∑ᶠ (suc m) (λ i → b i * snocF v x i)
                ≈ ∑ᶠ m (λ j → b (inject₁ j) * v j) + b (fromℕ m) * x
  sum-snoc-S′ zero    b v x = +-comm (b Fin.zero * x) 0#
  sum-snoc-S′ (suc m) b v x =
    ≈trans (+-cong ≈refl (sum-snoc-S′ m (λ j → b (Fin.suc j)) (λ j → v (Fin.suc j)) x))
           (≈sym (+-assoc (b Fin.zero * v Fin.zero) _ _))

  sum-snoc-Z : ∀ m {Z} (b : P (ι (suc m) ⊗ Z) → Carrier)
               (v : P (ι m ⊗ Z) → Carrier) (x : P Z → Carrier) →
               ∑ ⌜ ι (suc m) ⊗ Z ⌝ (λ { (i , z) → b (i , z) * snocF (λ j z′ → v (j , z′)) x i z })
               ≈ ∑ ⌜ ι m ⊗ Z ⌝ (λ { (j , z) → b (inject₁ j , z) * v (j , z) })
                 + ∑ ⌜ Z ⌝ (λ z → b (fromℕ m , z) * x z)
  sum-snoc-Z m {Z} b v x =
    ≈trans (∑ᶠ-snoc m (λ i → ∑ ⌜ Z ⌝ (λ z → b (i , z) * snocF (λ j z′ → v (j , z′)) x i z)))
           (+-cong
             (∑ᶠ-cong m (λ j → ∑-cong ⌜ Z ⌝ (λ z →
               reflexive (cong (λ u → b (inject₁ j , z) * u z) (snocF-inject₁ (λ k z′ → v (k , z′)) x j)))))
             (∑-cong ⌜ Z ⌝ (λ z →
               reflexive (cong (λ u → b (fromℕ m , z) * u z) (snocF-fromℕ (λ k z′ → v (k , z′)) x)))))

  sum-addLast-S : ∀ m (b v : Fin (suc m) → Carrier) (d : Carrier) →
                  ∑ᶠ (suc m) (λ i → addLastF s₀ b d i * v i)
                  ≈ ∑ᶠ (suc m) (λ i → b i * v i) + d * v (fromℕ m)
  sum-addLast-S zero    b v d =
    ≈trans (+-identityʳ _)
           (≈trans (distribʳ (v Fin.zero) (b Fin.zero) d)
                   (+-cong (≈sym (+-identityʳ _)) ≈refl))
  sum-addLast-S (suc m) b v d =
    ≈trans (+-cong ≈refl (sum-addLast-S m (λ j → b (Fin.suc j)) (λ j → v (Fin.suc j)) d))
           (≈sym (+-assoc (b Fin.zero * v Fin.zero) _ _))

  sum-addLast-Z : ∀ m {Z} (b v : P (ι (suc m) ⊗ Z) → Carrier) (d : P Z → Carrier) →
                  ∑ ⌜ ι (suc m) ⊗ Z ⌝ (λ { (i , z) → addLastFZ s₀ b d (i , z) * v (i , z) })
                  ≈ ∑ ⌜ ι (suc m) ⊗ Z ⌝ (λ { (i , z) → b (i , z) * v (i , z) })
                    + ∑ ⌜ Z ⌝ (λ z → d z * v (fromℕ m , z))
  sum-addLast-Z zero {Z} b v d =
    let s1 = ∑-cong ⌜ Z ⌝ (λ z → distribʳ (v (Fin.zero , z)) (b (Fin.zero , z)) (d z))
        s2 = ∑-+ ⌜ Z ⌝ (λ z → b (Fin.zero , z) * v (Fin.zero , z)) (λ z → d z * v (Fin.zero , z))
    in ≈trans (+-identityʳ _)
              (≈trans s1 (≈trans s2 (+-cong (≈sym (+-identityʳ _)) ≈refl)))
  sum-addLast-Z (suc m) {Z} b v d =
    ≈trans (+-cong ≈refl (sum-addLast-Z m {Z} (λ { (j , z) → b (Fin.suc j , z) })
                                              (λ { (j , z) → v (Fin.suc j , z) }) d))
           (≈sym (+-assoc (∑ ⌜ Z ⌝ (λ z → b (Fin.zero , z) * v (Fin.zero , z))) _ _))

  open import AD.Body.Semantics Rs ops s₀ law using (dotS)
  open import AD.Body.Lin.Adjoint Rs ops s₀ law using (dotTE)

  dot-snoc-scalar : ∀ m s (e : Dec (s ≡ s₀)) (b : Fin (suc m) → Car s) (v : Fin m → Car s) (x : Car s) →
                    dotTE s (ι (suc m)) e b (snocF v x)
                    ≈ dotTE s (ι m) e (λ j → b (inject₁ j)) v + dotS s e (b (fromℕ m)) x
  dot-snoc-scalar m s (yes refl) b v x = sum-snoc-S′ m b v x
  dot-snoc-scalar m s (no _)     b v x = ≈sym (+-identityˡ 0#)

  dot-snoc-tensor : ∀ m s Z (e : Dec (s ≡ s₀))
                    (b : P (ι (suc m) ⊗ Z) → Car s) (v : P (ι m ⊗ Z) → Car s) (x : P Z → Car s) →
                    dotTE s (ι (suc m) ⊗ Z) e b (λ { (i , z) → snocF (λ j z′ → v (j , z′)) x i z })
                    ≈ dotTE s (ι m ⊗ Z) e (λ { (j , z) → b (inject₁ j , z) }) v
                      + dotTE s Z e (λ z → b (fromℕ m , z)) x
  dot-snoc-tensor m s Z (yes refl) b v x = sum-snoc-Z m b v x
  dot-snoc-tensor m s Z (no _)     b v x = ≈sym (+-identityˡ 0#)

  dot-addLast-scalar : ∀ m s (e : Dec (s ≡ s₀)) (b v : Fin (suc m) → Car s) (d : Car s) →
                       dotTE s (ι (suc m)) e (addLastF s b d) v
                       ≈ dotTE s (ι (suc m)) e b v + dotS s e d (v (fromℕ m))
  dot-addLast-scalar m s (yes refl) b v d = sum-addLast-S m b v d
  dot-addLast-scalar m s (no _)     b v d = ≈sym (+-identityˡ 0#)

  dot-addLast-tensor : ∀ m s Z (e : Dec (s ≡ s₀))
                       (b v : P (ι (suc m) ⊗ Z) → Car s) (d : P Z → Car s) →
                       dotTE s (ι (suc m) ⊗ Z) e (addLastFZ s b d) v
                       ≈ dotTE s (ι (suc m) ⊗ Z) e b v
                         + dotTE s Z e d (λ z → v (fromℕ m , z))
  dot-addLast-tensor m s Z (yes refl) b v d = sum-addLast-Z m b v d
  dot-addLast-tensor m s Z (no _)     b v d = ≈sym (+-identityˡ 0#)

  dot-zero-tensor : ∀ s Z (e : Dec (s ≡ s₀)) (b v : P (ι zero ⊗ Z) → Car s) →
                    dotTE s (ι zero ⊗ Z) e b v ≈ 0#
  dot-zero-tensor s Z (yes refl) b v = ≈refl
  dot-zero-tensor s Z (no _)     b v = ≈refl

  dot-zero-scalar : ∀ s (e : Dec (s ≡ s₀)) (b v : Fin zero → Car s) →
                    dotTE s (ι zero) e b v ≈ 0#
  dot-zero-scalar s (yes refl) b v = ≈refl
  dot-zero-scalar s (no _)     b v = ≈refl

------------------------------------------------------------------------
-- Public inner-product laws on arbitrary objects A : Obj

dot-tape-zero : ∀ A (b v : Vec (TanO (Tape zero A))) →
                dot (TanO (Tape zero A)) b v ≈ 0#
dot-tape-zero 𝟙                     _         _         = ≈refl
dot-tape-zero (‵ scalar f32)        b         v         = dot-zero-scalar f32 (f32 ≟ˢ s₀) b v
dot-tape-zero (‵ scalar f64)        b         v         = dot-zero-scalar f64 (f64 ≟ˢ s₀) b v
dot-tape-zero (‵ scalar i1)         _         _         = ≈refl
dot-tape-zero (‵ scalar i32)        _         _         = ≈refl
dot-tape-zero (‵ scalar i64)        _         _         = ≈refl
dot-tape-zero (‵ scalar index)      _         _         = ≈refl
dot-tape-zero (‵ tensor Z f32)      b         v         = dot-zero-tensor f32 Z (f32 ≟ˢ s₀) b v
dot-tape-zero (‵ tensor Z f64)      b         v         = dot-zero-tensor f64 Z (f64 ≟ˢ s₀) b v
dot-tape-zero (‵ tensor Z i1)       _         _         = ≈refl
dot-tape-zero (‵ tensor Z i32)      _         _         = ≈refl
dot-tape-zero (‵ tensor Z i64)      _         _         = ≈refl
dot-tape-zero (‵ tensor Z index)    _         _         = ≈refl
dot-tape-zero (A × B)               (b₁ , b₂) (v₁ , v₂) =
  ≈trans (+-cong (dot-tape-zero A b₁ v₁) (dot-tape-zero B b₂ v₂)) (+-identityˡ 0#)

dot-tape-snoc : ∀ {m} A (b : Vec (TanO (Tape (suc m) A)))
                (v : Vec (TanO (Tape m A))) (x : Vec (TanO A)) →
                dot (TanO (Tape (suc m) A)) b (snocVec A v x)
                ≈ dot (TanO (Tape m A)) (tailVec A b) v + dot (TanO A) (headLastVec A b) x
dot-tape-snoc {m} 𝟙                   _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ scalar f32)      b         v         x         = dot-snoc-scalar m f32 (f32 ≟ˢ s₀) b v x
dot-tape-snoc {m} (‵ scalar f64)      b         v         x         = dot-snoc-scalar m f64 (f64 ≟ˢ s₀) b v x
dot-tape-snoc {m} (‵ scalar i1)       _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ scalar i32)      _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ scalar i64)      _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ scalar index)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ tensor Z f32)    b         v         x         = dot-snoc-tensor m f32 Z (f32 ≟ˢ s₀) b v x
dot-tape-snoc {m} (‵ tensor Z f64)    b         v         x         = dot-snoc-tensor m f64 Z (f64 ≟ˢ s₀) b v x
dot-tape-snoc {m} (‵ tensor Z i1)     _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ tensor Z i32)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ tensor Z i64)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (‵ tensor Z index)  _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-snoc {m} (A × B)             (b₁ , b₂) (v₁ , v₂) (x₁ , x₂) =
  ≈trans (+-cong (dot-tape-snoc A b₁ v₁ x₁) (dot-tape-snoc B b₂ v₂ x₂))
         (interchange _ _ _ _)

dot-tape-addLast : ∀ {m} A (b v : Vec (TanO (Tape (suc m) A))) (d : Vec (TanO A)) →
                   dot (TanO (Tape (suc m) A)) (addLastVec A b d) v
                   ≈ dot (TanO (Tape (suc m) A)) b v + dot (TanO A) d (headLastVec A v)
dot-tape-addLast {m} 𝟙                   _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ scalar f32)      b         v         d         = dot-addLast-scalar m f32 (f32 ≟ˢ s₀) b v d
dot-tape-addLast {m} (‵ scalar f64)      b         v         d         = dot-addLast-scalar m f64 (f64 ≟ˢ s₀) b v d
dot-tape-addLast {m} (‵ scalar i1)       _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ scalar i32)      _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ scalar i64)      _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ scalar index)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ tensor Z f32)    b         v         d         = dot-addLast-tensor m f32 Z (f32 ≟ˢ s₀) b v d
dot-tape-addLast {m} (‵ tensor Z f64)    b         v         d         = dot-addLast-tensor m f64 Z (f64 ≟ˢ s₀) b v d
dot-tape-addLast {m} (‵ tensor Z i1)     _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ tensor Z i32)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ tensor Z i64)    _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (‵ tensor Z index)  _         _         _         = ≈sym (+-identityˡ 0#)
dot-tape-addLast {m} (A × B)             (b₁ , b₂) (v₁ , v₂) (d₁ , d₂) =
  ≈trans (+-cong (dot-tape-addLast A b₁ v₁ d₁) (dot-tape-addLast B b₂ v₂ d₂))
         (interchange _ _ _ _)
