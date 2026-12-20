{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Dense layers and stacks over any batch shape Z (PLAN.md §4, "Set,
-- graph and attention models", step 1).
--
--   denseᶻ x (W , b)   x : Tsr (Z ⊗ ι m), W : m × n, b : n;  the result
--                      has entries  b k + Σⱼ x(z, j) W(j, k).
--                      A pointwise product on the iteration shape
--                      (Z ⊗ ι n) ⊗ ι m, then sum[ π₁ⁱ ] over j, then the
--                      bias broadcast along Z.  NN.MLP's `denseᵗ` is a
--                      named matmul and needs Z = ι b; this one works
--                      for every Z (the messages of a graph have the
--                      batch shape ι n ⊗ ι n, which cannot be reshaped).
--   denseˡ, stackᶻ    the layer, and the stack with an activation f
--                      between dense layers (stackOf: any family of
--                      dense layers)
--
-- The side condition of sum[_] (the reduced axes are distinct) depends
-- on the rank of Z, so for a Z that is not closed it is a hypothesis,
-- `Valid Z`; for a closed Z it is solved by computation, `(λ _ _ → _)`.
--
-- Laws (Laws.denseᶻ-entry): each entry is the bias plus a dot product,
-- in any semiring, as NN.MLP.Laws.dense-entry.
------------------------------------------------------------------------

module NN.Stack where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (lift)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (Prod; ι; _⊗_; π₁ⁱ; π₂ⁱ; _∘ⁱ_; results; idⁱ; P)
  renaming (_,_ to _,ⁱ_)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr; distinct; module Reference)
open import Signature.Real using (RealOps)
open import Surface.Linalg
  using (Tm; Cx; Body₁; body₁; fun₂; fst; snd; map₂; id′; sum[_]; _+_; _*_)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_; model; zerosᴿ)
open import NN.MLP using (Dense)
open import NN.Activation using (actᵗ)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR

-- The reduction of denseᶻ, (z, k, j) ↦ (z, k), reduces distinct axes
-- when Z does.
Valid : Prod → Set
Valid Z = ∀ n m → True (distinct (results (π₁ⁱ {Z ⊗ ι n} {ι m})))

module _ {s : Scalar} {Γ : Cx} where

  -- The products x(z, j) W(j, k), on the iteration shape (z, k), j.
  prodᶻ : ∀ {Z m n} → Tm Γ (Tsr (Z ⊗ ι m) s) → Tm Γ (Tsr (ι m ⊗ ι n) s) →
          Tm Γ (Tsr ((Z ⊗ ι n) ⊗ ι m) s)
  prodᶻ x W = map₂ (fromⁱ (π₁ⁱ ∘ⁱ π₁ⁱ ,ⁱ π₂ⁱ)) (fromⁱ (π₂ⁱ ,ⁱ π₂ⁱ ∘ⁱ π₁ⁱ))
                   (λ a b → a * b) x W

  -- x W, summing over j.
  sumᶻ : ∀ {Z m n} → .(Valid Z) → Tm Γ (Tsr (Z ⊗ ι m) s) → Tm Γ (Tsr (ι m ⊗ ι n) s) →
         Tm Γ (Tsr (Z ⊗ ι n) s)
  sumᶻ {Z} {m} {n} v x W = sum[ π₁ⁱ ] {v n m} (prodᶻ x W)

  -- x W + b on a batch of any shape.
  denseᶻ : ∀ {Z m n} → .(Valid Z) → Tm Γ (Tsr (Z ⊗ ι m) s) → Tm Γ (Dense m n s) →
           Tm Γ (Tsr (Z ⊗ ι n) s)
  denseᶻ v x p = map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c) (sumᶻ v x (fst p)) (snd p)

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- A dense layer m → n on batches of shape Z, with NN.MLP's
  -- initialisation (He, fan-in m; zero bias).
  denseˡ : ∀ Z m n → .(Valid Z) → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)
  denseˡ Z m n v = record
    { Par  = Dense m n s
    ; fwd  = denseᶻ v
    ; init = FR.⟨ Rnd.he (ι m ⊗ ι n) s {fl} m , zerosᴿ s (ι n) ⟩
    }

-- Stacks: dense layers (any family DL) with the activation f between
-- them, for hidden widths ws.
module _ {s : Scalar} {Z : Prod} (f : Body₁ s)
         (DL : ∀ m n → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)) where

  stackOf : ∀ m {D} → Vec ℕ D → ∀ n → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)
  stackOf m []       n = DL m n
  stackOf m (w ∷ ws) n = DL m w ⊳ actᵗ f ▹ stackOf w ws n

module _ (s : Scalar) .(fl : True (isFloat s)) (f : Body₁ s) (Z : Prod) .(v : Valid Z) where

  stackᶻ : ∀ m {D} → Vec ℕ D → ∀ n → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)
  stackᶻ = stackOf f (λ m n → denseˡ s fl Z m n v)

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ)
            (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh
  open import Linear.Index using (⟦⟧-π₁; ⟦⟧-π₂; ⟦⟧-∘) renaming (⟦_⟧ to ⟦_⟧ⁱ)
  open import Linear.Index.Affine using (⟦⟧-fromⁱ)
  open import Linear.Index using (⟦⟧-id)
  open import Linear.Einsum using (scatter-π₁)
  open import Surface.Linalg using (compile; ⟪_⟫)
  import Relation.Binary.PropositionalEquality.Core as ≡

  private
    module R s = Semiring (Rs s)

  -- x(z, j) W(j, k) at the point ((z, k), j) of the iteration shape.
  prodᶻ-entry : ∀ {Γ} s {Z m n} (x : Tm Γ (Tsr (Z ⊗ ι m) s)) (W : Tm Γ (Tsr (ι m ⊗ ι n) s))
                (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z k j →
                ⟦ compile (prodᶻ x W) ⟧ ρ ((z , k) , j)
                ≡.≡ R._*_ s (⟦ compile x ⟧ ρ (z , j)) (⟦ compile W ⟧ ρ (j , k))
  prodᶻ-entry s {Z} x W ρ z k j =
    ≡.cong₂ (λ a b → R._*_ s (⟦ compile x ⟧ ρ a) (⟦ compile W ⟧ ρ b))
            (≡.trans (⟦⟧-fromⁱ (π₁ⁱ ∘ⁱ π₁ⁱ ,ⁱ π₂ⁱ) ((z , k) , j))
                     (≡.cong₂ _,_ (≡.trans (⟦⟧-∘ π₁ⁱ π₁ⁱ ((z , k) , j))
                                           (≡.trans (≡.cong ⟦ π₁ⁱ ⟧ⁱ (⟦⟧-π₁ (z , k) j)) (⟦⟧-π₁ z k)))
                                  (⟦⟧-π₂ (z , k) j)))
            (≡.trans (⟦⟧-fromⁱ (π₂ⁱ ,ⁱ π₂ⁱ ∘ⁱ π₁ⁱ) ((z , k) , j))
                     (≡.cong₂ _,_ (⟦⟧-π₂ (z , k) j)
                                  (≡.trans (⟦⟧-∘ π₂ⁱ π₁ⁱ ((z , k) , j))
                                           (≡.trans (≡.cong ⟦ π₂ⁱ ⟧ⁱ (⟦⟧-π₁ (z , k) j)) (⟦⟧-π₂ z k)))))

  -- The sum alone: Σⱼ x(z, j) W(j, k).
  sumᶻ-entry : ∀ {Γ} s {Z m n} .(v : Valid Z) (x : Tm Γ (Tsr (Z ⊗ ι m) s))
               (W : Tm Γ (Tsr (ι m ⊗ ι n) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z k →
               R._≈_ s (⟦ compile (sumᶻ v x W) ⟧ ρ (z , k))
                       (∑ (R.rawSemiring s) (Sh.ι m)
                          (λ j → R._*_ s (⟦ compile x ⟧ ρ (z , j)) (⟦ compile W ⟧ ρ (j , k))))
  sumᶻ-entry s {Z} {m} {n} v x W ρ z k =
    R.trans s (scatter-π₁ (Rs s) (Z ⊗ ι n) (ι m) _ (z , k))
              (∑-cong (Sh.ι m) (λ j → R.reflexive s (prodᶻ-entry s x W ρ z k j)))
    where open import Linear.Sum (Rs s) using (∑-cong)

  -- Each entry of a dense layer: the bias plus a dot product, for the
  -- term form (any context) and any batch shape.
  denseᶻ-entry : ∀ {Γ} s {Z m n} .(v : Valid Z) (x : Tm Γ (Tsr (Z ⊗ ι m) s))
                 (p : Tm Γ (Dense m n s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z k →
                 R._≈_ s (⟦ compile (denseᶻ v x p) ⟧ ρ (z , k))
                         (R._+_ s (∑ (R.rawSemiring s) (Sh.ι m)
                                    (λ j → R._*_ s (⟦ compile x ⟧ ρ (z , j))
                                                   (proj₁ (⟦ compile p ⟧ ρ) (j , k))))
                                  (proj₂ (⟦ compile p ⟧ ρ) k))
  denseᶻ-entry {Γ} s {Z} {m} {n} v x p ρ z k =
    R.+-cong s (R.trans s (R.reflexive s (≡.cong (⟦ compile (sumᶻ v x (fst p)) ⟧ ρ)
                                                 (≡.trans (⟦⟧-fromⁱ (idⁱ (Z ⊗ ι n)) (z , k)) (⟦⟧-id (Z ⊗ ι n) (z , k)))))
                          (R.trans s (scatter-π₁ (Rs s) (Z ⊗ ι n) (ι m) _ (z , k))
                                     (∑-cong (Sh.ι m) (λ j → R.reflexive s (prodᶻ-entry s x (fst p) ρ z k j)))))
                (R.refl s)
    where open import Linear.Sum (Rs s) using (∑-cong)

  ----------------------------------------------------------------------
  -- Row equivariance: a layer that acts on each row of the batch by
  -- itself.  RowEq L π says that feeding it a batch whose row z is the
  -- row π z of another gives the output row π z of that one's output.
  -- It is stated for terms (so that it composes), up to the scalars' ≈.

  RowEq : ∀ {s Z m n} (L : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)) → (P Z → P Z) → Set _
  RowEq {s} {Z} {m} L π =
    ∀ {Γ} (x x′ : Tm Γ (Tsr (Z ⊗ ι m) s)) (p : Tm Γ (Par L)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) →
    (∀ z j → R._≈_ s (⟦ compile x′ ⟧ ρ (z , j)) (⟦ compile x ⟧ ρ (π z , j))) →
    ∀ z k → R._≈_ s (⟦ compile (fwd L x′ p) ⟧ ρ (z , k)) (⟦ compile (fwd L x p) ⟧ ρ (π z , k))

  denseˡ-rowEq : ∀ s .(fl : True (isFloat s)) Z m n .(v : Valid Z) π → RowEq (denseˡ s fl Z m n v) π
  denseˡ-rowEq s fl Z m n v π x x′ p ρ h z k =
    R.trans s (denseᶻ-entry s v x′ p ρ z k)
      (R.trans s (R.+-cong s (∑-cong (Sh.ι m) (λ j → R.*-congʳ s (h z j))) (R.refl s))
                 (R.sym s (denseᶻ-entry s v x p ρ (π z) k)))
    where open import Linear.Sum (Rs s) using (∑-cong)

  -- Reading through id′ is the identity on positions.
  actᵗ-entry : ∀ {Γ} s {Z} (f : Body₁ s) (u : Tm Γ (Tsr Z s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) q →
               ⟦ compile (actᵗ f u) ⟧ ρ q
               ≡.≡ Ar.⟦ body₁ f ⟧ (⟦ compile u ⟧ ρ q , lift _)
  actᵗ-entry s {Z} f u ρ q =
    ≡.cong (λ r → Ar.⟦ body₁ f ⟧ (⟦ compile u ⟧ ρ r , lift _))
           (≡.trans (⟦⟧-fromⁱ (idⁱ Z) q) (⟦⟧-id Z q))

  -- The activation is applied entry by entry: it keeps row equivariance
  -- if it respects ≈.
  ⊳-rowEq : ∀ {s Z m n} {L : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)} {π} (f : Body₁ s) →
            (∀ {a b} → R._≈_ s a b → R._≈_ s (Ar.⟦ body₁ f ⟧ (a , lift _)) (Ar.⟦ body₁ f ⟧ (b , lift _))) →
            RowEq L π → RowEq (L ⊳ actᵗ f) π
  ⊳-rowEq {s} {L = L} {π} f f-cong E x x′ p ρ h z k =
    R.trans s (R.reflexive s (actᵗ-entry s f (fwd L x′ p) ρ (z , k)))
      (R.trans s (f-cong (E x x′ p ρ h z k))
                 (R.sym s (R.reflexive s (actᵗ-entry s f (fwd L x p) ρ (π z , k)))))

  ▹-rowEq : ∀ {s Z m n o} {L₁ : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)}
            {L₂ : Layer (Tsr (Z ⊗ ι n) s) (Tsr (Z ⊗ ι o) s)} {π} →
            RowEq L₁ π → RowEq L₂ π → RowEq (L₁ ▹ L₂) π
  ▹-rowEq {L₁ = L₁} E₁ E₂ x x′ p ρ h =
    E₂ (fwd L₁ x (fst p)) (fwd L₁ x′ (fst p)) (snd p) ρ (E₁ x x′ (fst p) ρ h)

  stackᶻ-rowEq : ∀ s .(fl : True (isFloat s)) (f : Body₁ s) Z .(v : Valid Z) π →
                 (∀ {a b} → R._≈_ s a b → R._≈_ s (Ar.⟦ body₁ f ⟧ (a , lift _)) (Ar.⟦ body₁ f ⟧ (b , lift _))) →
                 ∀ m {D} (ws : Vec ℕ D) n → RowEq (stackᶻ s fl f Z v m ws n) π
  stackᶻ-rowEq s fl f Z v π f-cong m []       n = denseˡ-rowEq s fl Z m n v π
  stackᶻ-rowEq s fl f Z v π f-cong m (w ∷ ws) n =
    ▹-rowEq {L₁ = denseˡ s fl Z m w v ⊳ actᵗ f} {L₂ = stackᶻ s fl f Z v w ws n}
      (⊳-rowEq {L = denseˡ s fl Z m w v} f f-cong (denseˡ-rowEq s fl Z m w v π)) (stackᶻ-rowEq s fl f Z v π f-cong w ws n)

  ----------------------------------------------------------------------
  -- The same with the two batches in different contexts and
  -- environments (the parameters are equal as values): what the
  -- residual combinator needs, since it binds its inputs in a context
  -- of its own.

  RowEq₂ : ∀ {s Z m n} (L : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)) → (P Z → P Z) → Set _
  RowEq₂ {s} {Z} {m} L π =
    ∀ {Γ Γ′} (x : Tm Γ (Tsr (Z ⊗ ι m) s)) (x′ : Tm Γ′ (Tsr (Z ⊗ ι m) s))
    (p : Tm Γ (Par L)) (p′ : Tm Γ′ (Par L)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (ρ′ : ⟦ ⟪ Γ′ ⟫ ⟧ₒ) →
    ⟦ compile p′ ⟧ ρ′ ≡.≡ ⟦ compile p ⟧ ρ →
    (∀ z j → R._≈_ s (⟦ compile x′ ⟧ ρ′ (z , j)) (⟦ compile x ⟧ ρ (π z , j))) →
    ∀ z k → R._≈_ s (⟦ compile (fwd L x′ p′) ⟧ ρ′ (z , k)) (⟦ compile (fwd L x p) ⟧ ρ (π z , k))

  denseˡ-rowEq₂ : ∀ s .(fl : True (isFloat s)) Z m n .(v : Valid Z) π → RowEq₂ (denseˡ s fl Z m n v) π
  denseˡ-rowEq₂ s fl Z m n v π x x′ p p′ ρ ρ′ hP h z k =
    R.trans s (denseᶻ-entry s v x′ p′ ρ′ z k)
      (R.trans s (R.+-cong s (∑-cong (Sh.ι m) (λ j → R.trans s (R.*-congʳ s (h z j))
                                  (R.*-congˡ s (R.reflexive s (≡.cong (λ P → proj₁ P (j , k)) hP)))))
                             (R.reflexive s (≡.cong (λ P → proj₂ P k) hP)))
                 (R.sym s (denseᶻ-entry s v x p ρ (π z) k)))
    where open import Linear.Sum (Rs s) using (∑-cong)

  ⊳-rowEq₂ : ∀ {s Z m n} {L : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)} {π} (f : Body₁ s) →
            (∀ {a b} → R._≈_ s a b → R._≈_ s (Ar.⟦ body₁ f ⟧ (a , lift _)) (Ar.⟦ body₁ f ⟧ (b , lift _))) →
            RowEq₂ L π → RowEq₂ (L ⊳ actᵗ f) π
  ⊳-rowEq₂ {s} {L = L} {π} f f-cong E x x′ p p′ ρ ρ′ hP h z k =
    R.trans s (R.reflexive s (actᵗ-entry s f (fwd L x′ p′) ρ′ (z , k)))
      (R.trans s (f-cong (E x x′ p p′ ρ ρ′ hP h z k))
                 (R.sym s (R.reflexive s (actᵗ-entry s f (fwd L x p) ρ (π z , k)))))

  ▹-rowEq₂ : ∀ {s Z m n o} {L₁ : Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)}
            {L₂ : Layer (Tsr (Z ⊗ ι n) s) (Tsr (Z ⊗ ι o) s)} {π} →
            RowEq₂ L₁ π → RowEq₂ L₂ π → RowEq₂ (L₁ ▹ L₂) π
  ▹-rowEq₂ {L₁ = L₁} E₁ E₂ x x′ p p′ ρ ρ′ hP h =
    E₂ (fwd L₁ x (fst p)) (fwd L₁ x′ (fst p′)) (snd p) (snd p′) ρ ρ′
       (≡.cong proj₂ hP) (E₁ x x′ (fst p) (fst p′) ρ ρ′ (≡.cong proj₁ hP) h)

  stackᶻ-rowEq₂ : ∀ s .(fl : True (isFloat s)) (f : Body₁ s) Z .(v : Valid Z) π →
                 (∀ {a b} → R._≈_ s a b → R._≈_ s (Ar.⟦ body₁ f ⟧ (a , lift _)) (Ar.⟦ body₁ f ⟧ (b , lift _))) →
                 ∀ m {D} (ws : Vec ℕ D) n → RowEq₂ (stackᶻ s fl f Z v m ws n) π
  stackᶻ-rowEq₂ s fl f Z v π f-cong m []       n = denseˡ-rowEq₂ s fl Z m n v π
  stackᶻ-rowEq₂ s fl f Z v π f-cong m (w ∷ ws) n =
    ▹-rowEq₂ {L₁ = denseˡ s fl Z m w v ⊳ actᵗ f} {L₂ = stackᶻ s fl f Z v w ws n}
      (⊳-rowEq₂ {L = denseˡ s fl Z m w v} f f-cong (denseˡ-rowEq₂ s fl Z m w v π)) (stackᶻ-rowEq₂ s fl f Z v π f-cong w ws n)
