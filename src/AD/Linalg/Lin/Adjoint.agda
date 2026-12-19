{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The adjoint law of every Linalg linear generator, and the transpose
-- theorem for every linear term over Linalg (ADPlan.md, Stage 3):
--
--   Defᴸ l q → ⟨ ⟦ Λᵀ l ⟧ q b , v ⟩ ≈ ⟨ b , ⟦ l ⟧ q v ⟩        (adjΛ)
--   DefL f x → ⟨ ⟦ fᵀ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩         (adjoint)
--
-- with the pairing of AD.Body.Lin.Adjoint: at tensors of s₀ the sum over
-- positions of the products, 0 at the other scalar types.
--
-- The tangents of a float type are the type itself and of an integer
-- type nothing, so each case is first read through `fromVec`/`toVec`
-- (`dot-Tan`: the pairing of tangents is the pairing of their entries),
-- after which the tensors of the generators are plain functions.  The
-- cases:
--   lscatter, lreduce  the gather and the scatter are adjoint
--                      (Linear.Einsum.Adjoint, the lemma that proves
--                      reverse mode of reduce in AD.Full.Correct)
--   lgather            the same, the other way round (the pairing is
--                      symmetric)
--   lmask              a diagonal
--   lmap, ltrans       the transposes of each other.  The weighted
--                      scatter is the adjoint of the map: the pairing of
--                      the scatter of the weights, with a tangent vᵢ per
--                      input, is a sum over the iteration points z of the
--                      pairing at z of the body's transposed linear
--                      part with the arguments of v, and at each z the
--                      adjoint law of the scalar body (AD.Body.Lin.
--                      Adjoint) turns it into the pairing of the weight
--                      with the body's tangent, which is the entry of
--                      lmap (AD.Body.Lin.Link).  It needs the body's
--                      domain at every z (a divisor apart from 0).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring; CommutativeRing)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Linalg.Lin.Adjoint {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
import Data.List.Base as List
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Unit.Base as U
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; subst)
  renaming (trans to ≡trans; sym to ≡sym)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (Space; module Vec)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Linear.Index using (P; ⌜_⌝)
import Linear.Index as I
open import Linear.Index.Affine using (_⇒ᵃ_; ⟦_⟧ᵃ; fromⁱ; ⟦⟧-fromⁱ)
import Linear.Einsum.Base
open import AD.Tan using (TanSig; TanO)
open import AD.Linalg.Lin
open import AD.Linalg.Lin.Transpose using (Λᵀ)
open import AD.Body.Lin.Tangent using () renaming (tan to tanᴮ)
import Syntax.Free Body as B
open import AD.Body.Lin using (ΛBSig) renaming (Λᵀ to Λᵀᴮ)
import Syntax.Lin.Dagger Body ΛBSig as BD
open BD.Transpose Λᵀᴮ using (_ᵀ)
import Syntax.Lin.Simplify Body ΛBSig as BSimp
open BSimp.Transposeˢ Λᵀᴮ using (_ᵀˢ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
module LR = Signature.Linalg.Reference Raw ops
import AD.Forward.Body Rs ops s₀ law as FB
open import AD.Body.Semantics Rs ops s₀ law using (dotS)
open import AD.Body.Lin.Adjoint Rs ops s₀ law
  using (space; K; zeroᵇ; dotTE; dotᵗ) renaming (module Sem to BSem; adjoint to adjointᴮ; adjointˢ to adjointˢᴮ)
open import AD.Body.Lin.Link Rs ops s₀ law using (Rel; T-link)
open Vec K Ty space using (Vec; dot; zeroV)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law
  using (fromVec; toVec; fromVec-toVec; fvt; gatherT; fromVecA; toVecA; weight; contrib; scatterIns;
         ⟦_⟧ᴸ; Defᴸ; module Sem)

module Sm s = Semiring (Rs s)
module O = RealOps ops

private
  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing (LawfulReal.isOrderedHeytingField law) }
    where open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open CommutativeRing CR
  using (Carrier; _≈_; _+_; _*_; 0#; sym; trans; setoid;
         +-cong; *-cong; *-congˡ; *-congʳ; *-comm; *-assoc; +-identityˡ; reflexive;
         commutativeSemiring)
  renaming (refl to ≈refl)
open import Linear.Sum (Rs s₀) using (∑; ∑-cong; ∑-0; ∑-zero; ∑-+)
import Linear.Einsum.Adjoint (Rs s₀) *-comm as Adj
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  using (solve; _:*_; _:=_)
import Relation.Binary.Reasoning.Setoid setoid as SR

------------------------------------------------------------------------
-- The pairing: symmetric, and on tangents the pairing of the entries

dotᵗ-comm : ∀ t (a b : ⟦ t ⟧ᵀ) → dotᵗ t a b ≈ dotᵗ t b a
dotᵗ-comm (scalar s)   a b = go s (s ≟ˢ s₀) a b
  where go : ∀ s e (a b : Car s) → dotS s e a b ≈ dotS s e b a
        go s (yes refl) a b = *-comm a b
        go s (no _)     a b = ≈refl
dotᵗ-comm (tensor Z s) a b = go s Z (s ≟ˢ s₀) a b
  where go : ∀ s Z e (a b : P Z → Car s) → dotTE s Z e a b ≈ dotTE s Z e b a
        go s Z (yes refl) a b = ∑-cong ⌜ Z ⌝ (λ p → *-comm (a p) (b p))
        go s Z (no _)     a b = ≈refl

dotC : ∀ X (a b : Vec X) → dot X a b ≈ dot X b a
dotC 𝟘       a b = ≈refl
dotC ⌈ t ⌉   a b = dotᵗ-comm t a b
dotC (X ⊕ Y) (a₁ , a₂) (b₁ , b₂) = +-cong (dotC X a₁ b₁) (dotC Y a₂ b₂)

-- The pairing of tangents of a float type is that of the type; of an
-- integer type both sides are 0.
dot-Tan : ∀ s t (a b : Vec (TanSig s t)) → dot (TanSig s t) a b ≈ dotᵗ t (fromVec s t a) (fromVec s t b)
dot-Tan f32   t a b = ≈refl
dot-Tan f64   t a b = ≈refl
dot-Tan i1    t a b = sym (Space.dot-0ˡ space t (zeroᵇ t))
dot-Tan i32   t a b = sym (Space.dot-0ˡ space t (zeroᵇ t))
dot-Tan i64   t a b = sym (Space.dot-0ˡ space t (zeroᵇ t))
dot-Tan index t a b = sym (Space.dot-0ˡ space t (zeroᵇ t))

-- The same on the arguments of a body.
dotA : ∀ s Ss → Dec (s ≡ s₀) → LR.⟦ Args Ss s ⟧ₒ → LR.⟦ Args Ss s ⟧ₒ → Carrier
dotA s List.[]       e _        _        = 0#
dotA s (_ List.∷ Ss) e (x , xs) (y , ys) = dotS s e x y + dotA s Ss e xs ys

dot-TanA : ∀ s Ss (a b : Vec (TanO (Args Ss s))) →
           dot (TanO (Args Ss s)) a b ≈ dotA s Ss (s ≟ˢ s₀) (fromVecA s Ss a) (fromVecA s Ss b)
dot-TanA s List.[]       a b = ≈refl
dot-TanA s (_ List.∷ Ss) (a₁ , a) (b₁ , b) = +-cong (dot-Tan s (scalar s) a₁ b₁) (dot-TanA s Ss a b)

fromVecA-toVecA : ∀ s .(fl : True (isFloat s)) Ss (x : LR.⟦ Args Ss s ⟧ₒ) →
                  fromVecA s Ss (toVecA s Ss x) ≡ x
fromVecA-toVecA s fl List.[]       x        = refl
fromVecA-toVecA s fl (_ List.∷ Ss) (x , xs) =
  cong₂ _,_ (fromVec-toVec s (scalar s) fl x) (fromVecA-toVecA s fl Ss xs)

-- The arguments of a body are related to their own tangent vector.
relA : ∀ s Ss (x : LR.⟦ Args Ss s ⟧ₒ) → Rel (Args Ss s) x (toVecA s Ss x)
relA s List.[]       x        = _
relA s (_ List.∷ Ss) (x , xs) = (λ fl → ≡sym (fromVec-toVec s (scalar s) fl x)) , relA s Ss xs

-- Pairing of tensors, as a sum of the pairings of the entries.
dotTE≈∑ : ∀ s Z e (a b : P Z → Car s) → dotTE s Z e a b ≈ ∑ ⌜ Z ⌝ (λ z → dotS s e (a z) (b z))
dotTE≈∑ s Z (yes refl) a b = ≈refl
dotTE≈∑ s Z (no _)     a b = sym (∑-0 ⌜ Z ⌝)

-- Entry-wise equal tensors have the same pairing.
dotTE-cong : ∀ s Z e {a a′ b b′ : P Z → Car s} → (∀ p → a p ≡ a′ p) → (∀ p → b p ≡ b′ p) →
             dotTE s Z e a b ≈ dotTE s Z e a′ b′
dotTE-cong s Z (yes refl) ea eb =
  ∑-cong ⌜ Z ⌝ (λ p → *-cong (reflexive (ea p)) (reflexive (eb p)))
dotTE-cong s Z (no _)     ea eb = ≈refl

-- Gather and scatter are adjoint.
gs-core : ∀ s {Z T} e (φ : P Z → P T) (b : P T → Car s) (v : P Z → Car s) →
          dotTE s Z e (λ z → b (φ z)) v ≈ dotTE s T e b (Linear.Einsum.Base.scatterᶠ (Raw s) φ v)
gs-core s (yes refl) φ b v = sym (Adj.adjˡᶠ φ b v)
gs-core s (no _)     φ b v = ≈refl

-- A scatter paired with a tensor, as a sum over the source.
scatter-core : ∀ s {Z T} e (φ : P Z → P T) (c : P Z → Car s) (v : P T → Car s) →
               dotTE s T e (Linear.Einsum.Base.scatterᶠ (Raw s) φ c) v
               ≈ ∑ ⌜ Z ⌝ (λ z → dotS s e (c z) (v (φ z)))
scatter-core s (yes refl) φ c v = Adj.adjʳᶠ φ c v
scatter-core s {Z} (no _) φ c v = sym (∑-0 ⌜ Z ⌝)

-- At an integer type the pairing of the tangents of the inputs is 0
-- (their tangent is the zero object).
zeroIns : ∀ s Ss → (∀ t (a b : Vec (TanSig s t)) → dot (TanSig s t) a b ≈ 0#) →
          (a b : Vec (TanO (Ins Ss s))) → dot (TanO (Ins Ss s)) a b ≈ 0#
zeroIns s List.[]       h a b = ≈refl
zeroIns s (Q List.∷ Ss) h (a₁ , a) (b₁ , b) = trans (+-cong (h _ a₁ b₁) (zeroIns s Ss h a b)) (+-identityˡ 0#)

------------------------------------------------------------------------
-- The weighted scatter is the adjoint of the map

scatterIns-dot : ∀ s .(fl : True (isFloat s)) {Z Ss} (fs : Maps Z Ss)
                 (c : P Z → LR.⟦ Args Ss s ⟧ₒ) (vs : Vec (TanO (Ins Ss s))) →
                 dot (TanO (Ins Ss s)) (scatterIns s fs c) vs
                 ≈ ∑ ⌜ Z ⌝ (λ z → dotA s Ss (s ≟ˢ s₀) (c z) (gatherT s fs vs z))
scatterIns-dot s fl {Z} [] c vs = sym (∑-0 ⌜ Z ⌝)
scatterIns-dot s fl {Z} {Q List.∷ Ss} (f ∷ fs) c (v₁ , vs) = begin
  dot (TanO (Ins (Q List.∷ Ss) s)) (scatterIns s (f ∷ fs) c) (v₁ , vs)
    ≈⟨ +-cong (dot-Tan s (tensor Q s) _ v₁) (scatterIns-dot s fl fs _ vs) ⟩
  dotTE s Q e (fromVec s (tensor Q s) (toVec s (tensor Q s) sc)) (fromVec s (tensor Q s) v₁)
    + ∑ ⌜ Z ⌝ (λ z → dotA s Ss e (proj₂ (c z)) (gatherT s fs vs z))
    ≈⟨ +-cong (trans (dotTE-cong s Q e (fvt s Q fl sc) (λ _ → refl))
                     (scatter-core s e ⟦ f ⟧ᵃ (λ z → proj₁ (c z)) (fromVec s (tensor Q s) v₁)))
              ≈refl ⟩
  ∑ ⌜ Z ⌝ (λ z → dotS s e (proj₁ (c z)) (fromVec s (tensor Q s) v₁ (⟦ f ⟧ᵃ z)))
    + ∑ ⌜ Z ⌝ (λ z → dotA s Ss e (proj₂ (c z)) (gatherT s fs vs z))
    ≈⟨ sym (∑-+ ⌜ Z ⌝ _ _) ⟩
  ∑ ⌜ Z ⌝ (λ z → dotA s (Q List.∷ Ss) e (c z) (gatherT s (f ∷ fs) (v₁ , vs) z))  ∎
  where
    open SR
    e = s ≟ˢ s₀
    sc = Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ f ⟧ᵃ (λ z → proj₁ (c z))

lmap-adj : ∀ s .(fl : True (isFloat s)) {Z Ss} (fs : Maps Z Ss) (bd : Args Ss s B.⇒ S s)
           (xs : LR.⟦ Ins Ss s ⟧ₒ) (w : Vec (TanO (Tsr Z s))) (vs : Vec (TanO (Ins Ss s))) →
           (∀ z → BSem.DefL (tanᴮ bd) (LR.gatherAll fs xs z)) →
           dot (TanO (Ins Ss s)) (⟦ ltrans s fs bd ⟧ᴸ xs w) vs
           ≈ dot (TanO (Tsr Z s)) w (⟦ lmap s fs bd ⟧ᴸ xs vs)
lmap-adj s fl {Z} {Ss} fs bd xs w vs dl =
  trans (scatterIns-dot s fl fs (contrib s Ss fs bd xs w) vs)
 (trans (∑-cong ⌜ Z ⌝ pt) (sym rhs))
  where
    e = s ≟ˢ s₀
    t : P Z → Car s
    t z = FB.T bd (LR.gatherAll fs xs z) (gatherT s fs vs z)

    rhs : dot (TanO (Tsr Z s)) w (toVec s (tensor Z s) t)
          ≈ ∑ ⌜ Z ⌝ (λ z → dotS s e (fromVec s (tensor Z s) w z) (t z))
    rhs = trans (dot-Tan s (tensor Z s) w (toVec s (tensor Z s) t))
         (trans (dotTE-cong s Z e (λ _ → refl) (fvt s Z fl t))
                (dotTE≈∑ s Z e _ t))

    pt : ∀ z → dotA s Ss e (contrib s Ss fs bd xs w z) (gatherT s fs vs z)
               ≈ dotS s e (fromVec s (tensor Z s) w z) (t z)
    pt z = begin
      dotA s Ss e (fromVecA s Ss a) g
        ≈⟨ reflexive (cong (dotA s Ss e (fromVecA s Ss a)) (≡sym (fromVecA-toVecA s fl Ss g))) ⟩
      dotA s Ss e (fromVecA s Ss a) (fromVecA s Ss ν)
        ≈⟨ sym (dot-TanA s Ss a ν) ⟩
      dot (TanO (Args Ss s)) a ν
        ≈⟨ adjointˢᴮ (tanᴮ bd) x ω ν (dl z) ⟩
      dot (TanO (S s)) ω (BSem.⟦ tanᴮ bd ⟧ˡ x ν)
        ≈⟨ dot-Tan s (scalar s) ω _ ⟩
      dotS s e (fromVec s (scalar s) ω) (fromVec s (scalar s) (BSem.⟦ tanᴮ bd ⟧ˡ x ν))
        ≈⟨ reflexive (cong₂ (dotS s e) (fromVec-toVec s (scalar s) fl _)
                            (≡sym (T-link bd x g ν (relA s Ss g) fl))) ⟩
      dotS s e (fromVec s (tensor Z s) w z) (t z)  ∎
      where
        open SR
        x = LR.gatherAll fs xs z
        g = gatherT s fs vs z
        ν = toVecA s Ss g
        ω = weight s w z
        a = BSem.⟦ (tanᴮ bd) ᵀˢ ⟧ˡ x ω

------------------------------------------------------------------------
-- Gather and scatter, and the mask

-- The gather through φ and the scatter through ψ (equal maps) are
-- adjoint, at a float type.
gs-float : ∀ s .(fl : True (isFloat s)) {Z T} (φ ψ : P Z → P T) → (∀ z → φ z ≡ ψ z) →
           (b : Vec (TanO (Tsr T s))) (v : Vec (TanO (Tsr Z s))) →
           dot (TanO (Tsr Z s)) (toVec s (tensor Z s) (λ z → fromVec s (tensor T s) b (φ z))) v
           ≈ dot (TanO (Tsr T s)) b
               (toVec s (tensor T s) (Linear.Einsum.Base.scatterᶠ (Raw s) ψ (fromVec s (tensor Z s) v)))
gs-float s fl {Z} {T} φ ψ eq b v =
  trans (dot-Tan s (tensor Z s) _ v)
 (trans (dotTE-cong s Z e (fvt s Z fl _) (λ _ → refl))
 (trans (dotTE-cong s Z e (λ p → cong b̃ (eq p)) (λ _ → refl))
 (trans (gs-core s e ψ b̃ ṽ)
 (trans (dotTE-cong s T e (λ _ → refl) (λ p → ≡sym (fvt s T fl _ p)))
        (sym (dot-Tan s (tensor T s) b _))))))
  where
    e = s ≟ˢ s₀
    b̃ = fromVec s (tensor T s) b
    ṽ = fromVec s (tensor Z s) v

gatherScatterAdj : ∀ s {Z T} (g : Z ⇒ᵃ T) (q : LR.⟦ 𝟙 ⟧ₒ)
                   (b : Vec (TanO (Tsr T s))) (v : Vec (TanO (Tsr Z s))) →
                   dot (TanO (Tsr Z s)) (⟦ lgather s g ⟧ᴸ q b) v
                   ≈ dot (TanO (Tsr T s)) b (⟦ lscatter s g ⟧ᴸ q v)
gatherScatterAdj f32   g q b v = gs-float f32 U.tt ⟦ g ⟧ᵃ ⟦ g ⟧ᵃ (λ _ → refl) b v
gatherScatterAdj f64   g q b v = gs-float f64 U.tt ⟦ g ⟧ᵃ ⟦ g ⟧ᵃ (λ _ → refl) b v
gatherScatterAdj i1    g q b v = ≈refl
gatherScatterAdj i32   g q b v = ≈refl
gatherScatterAdj i64   g q b v = ≈refl
gatherScatterAdj index g q b v = ≈refl

reduceAdj : ∀ s {Z T} (g : Z I.⇒ⁱ T) (q : LR.⟦ 𝟙 ⟧ₒ)
            (b : Vec (TanO (Tsr T s))) (v : Vec (TanO (Tsr Z s))) →
            dot (TanO (Tsr Z s)) (⟦ lgather s (fromⁱ g) ⟧ᴸ q b) v
            ≈ dot (TanO (Tsr T s)) b (⟦ lreduce s g ⟧ᴸ q v)
reduceAdj f32   g q b v = gs-float f32 U.tt ⟦ fromⁱ g ⟧ᵃ I.⟦ g ⟧ (⟦⟧-fromⁱ g) b v
reduceAdj f64   g q b v = gs-float f64 U.tt ⟦ fromⁱ g ⟧ᵃ I.⟦ g ⟧ (⟦⟧-fromⁱ g) b v
reduceAdj i1    g q b v = ≈refl
reduceAdj i32   g q b v = ≈refl
reduceAdj i64   g q b v = ≈refl
reduceAdj index g q b v = ≈refl

-- The mask is a diagonal.
maskPt : ∀ s e (m b v : Car s) → dotS s e (Sm._*_ s m b) v ≈ dotS s e b (Sm._*_ s m v)
maskPt s (yes refl) m b v = solve 3 (λ m b v → (m :* b) :* v := b :* (m :* v)) ≈refl m b v
maskPt s (no _)     m b v = ≈refl

mask-float : ∀ s .(fl : True (isFloat s)) {Z T} (g : Z I.⇒ⁱ T) (x : P Z → Car s) (y : P T → Car s)
             (b v : Vec (TanO (Tsr Z s))) →
             dot (TanO (Tsr Z s)) (⟦ lmask s g ⟧ᴸ (x , y) b) v
             ≈ dot (TanO (Tsr Z s)) b (⟦ lmask s g ⟧ᴸ (x , y) v)
mask-float s fl {Z} g x y b v =
  trans (dot-Tan s (tensor Z s) _ v)
 (trans (dotTE-cong s Z e (fvt s Z fl _) (λ _ → refl))
 (trans (dotTE≈∑ s Z e _ ṽ)
 (trans (∑-cong ⌜ Z ⌝ (λ z → maskPt s e (m z) (b̃ z) (ṽ z)))
 (trans (sym (dotTE≈∑ s Z e b̃ _))
 (trans (dotTE-cong s Z e (λ _ → refl) (λ p → ≡sym (fvt s Z fl _ p)))
        (sym (dot-Tan s (tensor Z s) b _)))))))
  where
    e = s ≟ˢ s₀
    b̃ = fromVec s (tensor Z s) b
    ṽ = fromVec s (tensor Z s) v
    m : P Z → Car s
    m z = O._≥ᶜ_ s (x z) (y (I.⟦ g ⟧ z))

maskAdj : ∀ s {Z T} (g : Z I.⇒ⁱ T) (q : LR.⟦ Tsr Z s × Tsr T s ⟧ₒ)
          (b v : Vec (TanO (Tsr Z s))) →
          dot (TanO (Tsr Z s)) (⟦ lmask s g ⟧ᴸ q b) v
          ≈ dot (TanO (Tsr Z s)) b (⟦ lmask s g ⟧ᴸ q v)
maskAdj f32   g (x , y) b v = mask-float f32 U.tt g x y b v
maskAdj f64   g (x , y) b v = mask-float f64 U.tt g x y b v
maskAdj i1    g q b v = ≈refl
maskAdj i32   g q b v = ≈refl
maskAdj i64   g q b v = ≈refl
maskAdj index g q b v = ≈refl

-- The map, at every scalar type.
mapAdj : ∀ s {Z Ss} (fs : Maps Z Ss) (bd : Args Ss s B.⇒ S s) (xs : LR.⟦ Ins Ss s ⟧ₒ)
         (w : Vec (TanO (Tsr Z s))) (vs : Vec (TanO (Ins Ss s))) →
         (∀ z → BSem.DefL (tanᴮ bd) (LR.gatherAll fs xs z)) →
         dot (TanO (Ins Ss s)) (⟦ ltrans s fs bd ⟧ᴸ xs w) vs
         ≈ dot (TanO (Tsr Z s)) w (⟦ lmap s fs bd ⟧ᴸ xs vs)
mapAdj f32   fs bd xs w vs dl = lmap-adj f32 U.tt fs bd xs w vs dl
mapAdj f64   fs bd xs w vs dl = lmap-adj f64 U.tt fs bd xs w vs dl
mapAdj i1    {Ss = Ss} fs bd xs w vs dl = zeroIns i1    Ss (λ _ _ _ → ≈refl) _ _
mapAdj i32   {Ss = Ss} fs bd xs w vs dl = zeroIns i32   Ss (λ _ _ _ → ≈refl) _ _
mapAdj i64   {Ss = Ss} fs bd xs w vs dl = zeroIns i64   Ss (λ _ _ _ → ≈refl) _ _
mapAdj index {Ss = Ss} fs bd xs w vs dl = zeroIns index Ss (λ _ _ _ → ≈refl) _ _

------------------------------------------------------------------------
-- adjΛ: every generator

adjΛ : ∀ {P X Y} (l : ΛL P X Y) (q : LR.⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
       Defᴸ l q → dot X (Sem.⟦ Λᵀ l ⟧ˡ q b) v ≈ dot Y b (⟦ l ⟧ᴸ q v)
adjΛ (lmap s fs bd)   q b v dl = mapAdj s fs bd q b v dl
adjΛ {X = X} {Y} (ltrans s fs bd) q b v dl =
  trans (dotC X _ _) (trans (sym (mapAdj s fs bd q v b dl)) (dotC Y _ _))
adjΛ (lreduce s g)    q b v _  = reduceAdj s g q b v
adjΛ (lscatter s g)   q b v _  = gatherScatterAdj s g q b v
adjΛ {X = X} {Y} (lgather s g) q b v _ =
  trans (dotC X _ _) (trans (sym (gatherScatterAdj s g q v b)) (dotC Y _ _))
adjΛ (lmask s g)      q b v _  = maskAdj s g q b v

-- The transpose theorem for every linear term over Linalg, on its domain:
--   DefL f x → ⟨ ⟦ fᵀ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩.
open Sem.Adjoint Λᵀ adjΛ public using (adjoint)
