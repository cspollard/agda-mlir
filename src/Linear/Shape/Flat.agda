{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The MLIR boundary for shapes.
--
--   dims : Shape → List ℕ      the tensor<…> dimensions MLIR sees
--   encode / decode            Pos S ≅ Semantics.Tensor.Pos (dims S)
--
-- ⊗ concatenates dimensions (row-major), so a ⊕-free shape keeps one
-- axis per ι.  A ⊕ (or 𝟘) is flattened into a single axis of size
-- size S, using the row-major linear index toFin.
------------------------------------------------------------------------

module Linear.Shape.Flat where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; combine; remQuot; splitAt; join)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.List.Base using (List; []; _∷_; [_]; _++_)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base as × using (_×_; _,_; uncurry)
open import Data.Sum.Base as ⊎ using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Linear.Shape
import Semantics.Tensor as Tensor

------------------------------------------------------------------------
-- Row-major linear index

toFin : ∀ S → Pos S → Fin (size S)
toFin 𝟏       tt       = zero
toFin (ι n)   i        = i
toFin (S ⊗ T) (a , b)  = combine (toFin S a) (toFin T b)
toFin (S ⊕ T) (inj₁ a) = toFin S a ↑ˡ size T
toFin (S ⊕ T) (inj₂ b) = size S ↑ʳ toFin T b

fromFin : ∀ S → Fin (size S) → Pos S
fromFin 𝟏       _ = tt
fromFin (ι n)   i = i
fromFin (S ⊗ T) i = ×.map (fromFin S) (fromFin T) (remQuot (size T) i)
fromFin (S ⊕ T) i = ⊎.map (fromFin S) (fromFin T) (splitAt (size S) i)

fromFin-toFin : ∀ S (p : Pos S) → fromFin S (toFin S p) ≡ p
fromFin-toFin 𝟏       tt       = refl
fromFin-toFin (ι n)   i        = refl
fromFin-toFin (S ⊗ T) (a , b)  =
  trans (cong (×.map (fromFin S) (fromFin T)) (remQuot-combine (toFin S a) (toFin T b)))
        (cong₂ _,_ (fromFin-toFin S a) (fromFin-toFin T b))
fromFin-toFin (S ⊕ T) (inj₁ a) =
  trans (cong (⊎.map (fromFin S) (fromFin T)) (splitAt-↑ˡ (size S) (toFin S a) (size T)))
        (cong inj₁ (fromFin-toFin S a))
fromFin-toFin (S ⊕ T) (inj₂ b) =
  trans (cong (⊎.map (fromFin S) (fromFin T)) (splitAt-↑ʳ (size S) (size T) (toFin T b)))
        (cong inj₂ (fromFin-toFin T b))

toFin-fromFin : ∀ S (i : Fin (size S)) → toFin S (fromFin S i) ≡ i
toFin-fromFin 𝟏       zero = refl
toFin-fromFin (ι n)   i    = refl
toFin-fromFin (S ⊗ T) i    =
  trans (pair (remQuot (size T) i)) (combine-remQuot {size S} (size T) i)
  where
    pair : ∀ q → toFin (S ⊗ T) (×.map (fromFin S) (fromFin T) q) ≡ uncurry combine q
    pair (x , y) = cong₂ combine (toFin-fromFin S x) (toFin-fromFin T y)
toFin-fromFin (S ⊕ T) i    =
  trans (either (splitAt (size S) i)) (join-splitAt (size S) (size T) i)
  where
    either : ∀ q → toFin (S ⊕ T) (⊎.map (fromFin S) (fromFin T) q) ≡ join (size S) (size T) q
    either (inj₁ x) = cong (_↑ˡ size T) (toFin-fromFin S x)
    either (inj₂ y) = cong (size S ↑ʳ_) (toFin-fromFin T y)

------------------------------------------------------------------------
-- Positions of a concatenation

module _ where
  open Tensor using () renaming (Pos to TPos)

  append : ∀ xs {ys} → TPos xs → TPos ys → TPos (xs ++ ys)
  append []       tt      q = q
  append (x ∷ xs) (i , p) q = i , append xs p q

  split : ∀ xs {ys} → TPos (xs ++ ys) → TPos xs × TPos ys
  split []       q       = tt , q
  split (x ∷ xs) (i , r) = ×.map₁ (i ,_) (split xs r)

  split-append : ∀ xs {ys} (p : TPos xs) (q : TPos ys) → split xs (append xs p q) ≡ (p , q)
  split-append []       tt      q = refl
  split-append (x ∷ xs) (i , p) q = cong (×.map₁ (i ,_)) (split-append xs p q)

  append-split : ∀ xs {ys} (r : TPos (xs ++ ys)) → uncurry (append xs) (split xs r) ≡ r
  append-split []       q       = refl
  append-split (x ∷ xs) (i , r) = trans (lemma (split xs r)) (cong (i ,_) (append-split xs r))
    where
      lemma : ∀ pq → uncurry (append (x ∷ xs)) (×.map₁ (i ,_) pq) ≡ (i , uncurry (append xs) pq)
      lemma (p , q) = refl

------------------------------------------------------------------------
-- Dimensions and the encoding

  dims : Shape → List ℕ
  dims 𝟘       = [ 0 ]
  dims 𝟏       = []
  dims (ι n)   = [ n ]
  dims (S ⊗ T) = dims S ++ dims T
  dims (S ⊕ T) = [ size S + size T ]

  encode : ∀ S → Pos S → TPos (dims S)
  encode 𝟏       tt      = tt
  encode (ι n)   i       = i , tt
  encode (S ⊗ T) (a , b) = append (dims S) (encode S a) (encode T b)
  encode (S ⊕ T) p       = toFin (S ⊕ T) p , tt

  decode : ∀ S → TPos (dims S) → Pos S
  decode 𝟘       (() , _)
  decode 𝟏       tt      = tt
  decode (ι n)   (i , _) = i
  decode (S ⊗ T) r       = ×.map (decode S) (decode T) (split (dims S) r)
  decode (S ⊕ T) (i , _) = fromFin (S ⊕ T) i

  decode-encode : ∀ S (p : Pos S) → decode S (encode S p) ≡ p
  decode-encode 𝟏       tt      = refl
  decode-encode (ι n)   i       = refl
  decode-encode (S ⊗ T) (a , b) =
    trans (cong (×.map (decode S) (decode T)) (split-append (dims S) (encode S a) (encode T b)))
          (cong₂ _,_ (decode-encode S a) (decode-encode T b))
  decode-encode (S ⊕ T) p       = fromFin-toFin (S ⊕ T) p

  encode-decode : ∀ S (r : TPos (dims S)) → encode S (decode S r) ≡ r
  encode-decode 𝟘       (() , _)
  encode-decode 𝟏       tt       = refl
  encode-decode (ι n)   (i , tt) = refl
  encode-decode (S ⊗ T) r        =
    trans (pair (split (dims S) r)) (append-split (dims S) r)
    where
      pair : ∀ pq → encode (S ⊗ T) (×.map (decode S) (decode T) pq) ≡ uncurry (append (dims S)) pq
      pair (p , q) = cong₂ (append (dims S)) (encode-decode S p) (encode-decode T q)
  encode-decode (S ⊕ T) (i , tt) = cong (_, tt) (toFin-fromFin (S ⊕ T) i)
