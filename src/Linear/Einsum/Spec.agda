{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Named-axis einsum specifications, e.g. "ij,jk->ik".
--
-- A spec and a size for each letter determine
--   the iteration space  Z = Out ⊗ Red:  Out = ι d₁ ⊗ … over the
--     output letters, Red over the other letters (in order of first
--     appearance); the output map is π₁ⁱ : Z ⇒ⁱ Out;
--   each operand's shape (one ι per label) and its index map, reading
--     each label at its letter's axis of Z.
-- Shapes are computed from the sizes, never compared, so a spec works
-- for symbolic sizes (`einsumˢ "ij,jk->ik"` is matmul for all m n p).
-- The spec itself is closed and checked by computation.
--
-- For closed shapes, `envOf` reads the sizes off the operands (first
-- occurrence of each letter); Signature.Linalg.Einsum then checks the
-- operands are the computed shapes.
------------------------------------------------------------------------

module Linear.Einsum.Spec where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Char.Base using (Char; _≈ᵇ_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; maybe′)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; toList)

open import Linear.Index using (Prod; 𝟏; ι; _⊗_; Axis; here; left; right; _⇒ⁱ_; unit; ax; dimsᴾ)
  renaming (_,_ to _,ⁱ_)

------------------------------------------------------------------------
-- Parsing "ab,bc->ac" into operand labels and output labels.

Labels : Set
Labels = List Char

private
  splitOn : Char → List Char → List (List Char)
  splitOn c []       = [] ∷ []
  splitOn c (x ∷ xs) = if x ≈ᵇ c then [] ∷ rest else cons x rest
    where
    rest = splitOn c xs
    cons : Char → List (List Char) → List (List Char)
    cons x []         = (x ∷ []) ∷ []
    cons x (ys ∷ yss) = (x ∷ ys) ∷ yss

  arrow : List Char → Maybe (List Char × List Char)
  arrow []                = nothing
  arrow ('-' ∷ '>' ∷ out) = just ([] , out)
  arrow (x ∷ xs)          = arrow xs >>= λ { (l , o) → just (x ∷ l , o) }

  elem : Char → List Char → Bool
  elem c []       = false
  elem c (x ∷ xs) = if c ≈ᵇ x then true else elem c xs

  dedup : List Char → List Char → List Char
  dedup seen []       = []
  dedup seen (x ∷ xs) = if elem x seen then dedup seen xs else x ∷ dedup (x ∷ seen) xs

  concat : List Labels → Labels
  concat []       = []
  concat (l ∷ ls) = l ++ concat ls

  indexOf : Char → List Char → Maybe ℕ
  indexOf c []       = nothing
  indexOf c (x ∷ xs) = if c ≈ᵇ x then just zero else (indexOf c xs >>= λ k → just (suc k))

  lengthL : Labels → ℕ
  lengthL []       = zero
  lengthL (_ ∷ xs) = suc (lengthL xs)

-- The operands' labels, the output letters, the reduced letters.
record Layout : Set where
  constructor layout
  field
    ins  : List Labels
    outL : Labels
    redL : Labels

parse : String → Maybe Layout
parse spec = arrow (toList spec) >>= λ { (lhs , out) →
  just (layout (splitOn ',' lhs) out (dedup out (concat (splitOn ',' lhs)))) }

------------------------------------------------------------------------
-- Sizes and shapes

Sizes : Set
Sizes = List (Char × ℕ)

sizeOf : Sizes → Char → ℕ
sizeOf []             c = zero
sizeOf ((x , d) ∷ xs) c = if c ≈ᵇ x then d else sizeOf xs c

-- The flat product of a list of sizes.
flat : List ℕ → Prod
flat []           = 𝟏
flat (d ∷ [])     = ι d
flat (d ∷ e ∷ ds) = ι d ⊗ flat (e ∷ ds)

nthD : List ℕ → ℕ → ℕ
nthD []       _       = zero
nthD (d ∷ ds) zero    = d
nthD (d ∷ ds) (suc k) = nthD ds k

-- Where a letter lives in Z.
data Slot : Set where
  out red : ℕ → Slot

module _ (env : Sizes) (lay : Layout) where
  open Layout lay

  outZs redZs : List ℕ
  outZs = map (sizeOf env) outL
  redZs = map (sizeOf env) redL

  Out Red : Prod
  Out = flat outZs
  Red = flat redZs

  -- (A letter in neither list cannot occur; it gets a slot past the
  -- end, so the plan fails.)
  slotOf : Char → Slot
  slotOf c = maybe′ out (maybe′ red (red (lengthL redL)) (indexOf c redL)) (indexOf c outL)

  dimOf : Slot → ℕ
  dimOf (out k) = nthD outZs k
  dimOf (red k) = nthD redZs k

  shapeOf : Labels → Prod
  shapeOf l = flat (map dimOf (map slotOf l))

  inShapesL : List Prod
  inShapesL = map shapeOf ins

-- For a spec (one that does not parse is never used: the plan fails).
inShapes : String → Sizes → List Prod
inShapes spec env = maybe′ (inShapesL env) [] (parse spec)

outShape : String → Sizes → Prod
outShape spec env = maybe′ (Out env) 𝟏 (parse spec)

redShape : String → Sizes → Prod
redShape spec env = maybe′ (Red env) 𝟏 (parse spec)

------------------------------------------------------------------------
-- Index maps

-- The axis of flat zs at position k.
axisAt : ∀ zs k → Maybe (Axis (flat zs) (nthD zs k))
axisAt []           _       = nothing
axisAt (d ∷ [])     zero    = just here
axisAt (d ∷ [])     (suc k) = nothing
axisAt (d ∷ e ∷ ds) zero    = just (left here)
axisAt (d ∷ e ∷ ds) (suc k) = axisAt (e ∷ ds) k >>= λ a → just (right a)

data Maps (Z : Prod) : List Prod → Set where
  []  : Maps Z []
  _∷_ : ∀ {S Ss} → Z ⇒ⁱ S → Maps Z Ss → Maps Z (S ∷ Ss)

module _ (env : Sizes) (lay : Layout) where
  private
    Z = Out env lay ⊗ Red env lay

  axisOf : (s : Slot) → Maybe (Axis Z (dimOf env lay s))
  axisOf (out k) = axisAt (outZs env lay) k >>= λ a → just (left a)
  axisOf (red k) = axisAt (redZs env lay) k >>= λ a → just (right a)

  mapOf : (ss : List Slot) → Maybe (Z ⇒ⁱ flat (map (dimOf env lay) ss))
  mapOf []           = just unit
  mapOf (s ∷ [])     = axisOf s >>= λ a → just (ax a)
  mapOf (s ∷ t ∷ ss) = axisOf s >>= λ a → mapOf (t ∷ ss) >>= λ f → just (ax a ,ⁱ f)

  mapsOf : (ls : List Labels) → Maybe (Maps Z (map (shapeOf env lay) ls))
  mapsOf []       = just []
  mapsOf (l ∷ ls) = mapOf (map (slotOf env lay) l) >>= λ f → mapsOf ls >>= λ fs → just (f ∷ fs)

------------------------------------------------------------------------
-- The plan: the operands' index maps out of Out ⊗ Red.

private
  distinctL : Labels → Bool
  distinctL []       = true
  distinctL (c ∷ cs) = not (elem c cs) ∧ distinctL cs

planL : (env : Sizes) (m : Maybe Layout) →
        Maybe (Maps (maybe′ (Out env) 𝟏 m ⊗ maybe′ (Red env) 𝟏 m) (maybe′ (inShapesL env) [] m))
planL env nothing    = nothing
planL env (just lay) = if distinctL (Layout.outL lay) then mapsOf env lay (Layout.ins lay) else nothing

plan : (spec : String) (env : Sizes) →
       Maybe (Maps (outShape spec env ⊗ redShape spec env) (inShapes spec env))
plan spec env = planL env (parse spec)

------------------------------------------------------------------------
-- Sizes from closed operand shapes (first occurrence of each letter).

private
  zipL : Labels → List ℕ → Sizes
  zipL (c ∷ cs) (d ∷ ds) = (c , d) ∷ zipL cs ds
  zipL _        _        = []

  sizesL : List Labels → List Prod → Sizes
  sizesL (l ∷ ls) (S ∷ Ss) = zipL l (dimsᴾ S) ++ sizesL ls Ss
  sizesL _        _        = []

envOf : String → List Prod → Sizes
envOf spec Ss = maybe′ (λ lay → sizesL (Layout.ins lay) Ss) [] (parse spec)

-- Every output letter occurs in an input (needed when the sizes come
-- from the operands: a letter only in the output would have none).
outInInputs : String → Bool
outInInputs spec = maybe′ (λ lay → within (Layout.outL lay) (concat (Layout.ins lay))) false (parse spec)
  where
  within : Labels → Labels → Bool
  within []       _  = true
  within (c ∷ cs) ds = elem c ds ∧ within cs ds
