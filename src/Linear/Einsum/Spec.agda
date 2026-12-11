{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Named-axis einsum specifications, e.g. "ij,jk->ik".
--
-- Given the operand shapes Ss, a spec determines
--   the iteration space Z: one axis per letter, the output letters
--     first, then the others in order of first appearance, as a flat
--     product ι d₁ ⊗ (ι d₂ ⊗ …);
--   one index map Z ⇒ⁱ S per operand, reading each leaf (in dimsᴾ
--     order) at its letter's axis;
--   the output map g : Z ⇒ⁱ T, onto T = outShape spec Ss.
-- A letter's size is taken from its first occurrence; every other
-- occurrence (and every arity) is checked, so a spec that does not
-- fit the shapes gives nothing.  `plan` computes all of this, and is
-- meant to be run by the type checker on a closed spec.
------------------------------------------------------------------------

module Linear.Einsum.Spec where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Char.Base using (Char; _≈ᵇ_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filterᵇ; length)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; maybe′)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; toList)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Linear.Index using (Prod; 𝟏; ι; _⊗_; Axis; here; left; right; _⇒ⁱ_; unit; ax)
  renaming (_,_ to _,ⁱ_)

------------------------------------------------------------------------
-- Parsing "ab,bc->ac" into operand labels and output labels.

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

Labels : Set
Labels = List Char

parse : String → Maybe (List Labels × Labels)
parse spec = arrow (toList spec) >>= λ { (lhs , out) → just (splitOn ',' lhs , out) }

------------------------------------------------------------------------
-- Letters and their sizes

private
  elem : Char → List Char → Bool
  elem c []       = false
  elem c (x ∷ xs) = if c ≈ᵇ x then true else elem c xs

  dedup : List Char → List Char → List Char
  dedup seen []       = []
  dedup seen (x ∷ xs) = if elem x seen then dedup seen xs else x ∷ dedup (x ∷ seen) xs

  concat : List Labels → Labels
  concat []         = []
  concat (l ∷ ls)   = l ++ concat ls

  -- (letter, size) for every leaf of every operand.
  zipL : Labels → List ℕ → List (Char × ℕ)
  zipL (c ∷ cs) (d ∷ ds) = (c , d) ∷ zipL cs ds
  zipL _        _        = []

  sizes : List Labels → List Prod → List (Char × ℕ)
  sizes (l ∷ ls) (S ∷ Ss) = zipL l (Linear.Index.dimsᴾ S) ++ sizes ls Ss
  sizes _        _        = []

  sizeOf : List (Char × ℕ) → Char → ℕ
  sizeOf []             c = zero
  sizeOf ((x , d) ∷ xs) c = if c ≈ᵇ x then d else sizeOf xs c

  indexOf : Char → List Char → Maybe ℕ
  indexOf c []       = nothing
  indexOf c (x ∷ xs) = if c ≈ᵇ x then just zero else (indexOf c xs >>= λ k → just (suc k))

-- The flat product of a list of sizes.
flat : List ℕ → Prod
flat []           = 𝟏
flat (d ∷ [])     = ι d
flat (d ∷ e ∷ ds) = ι d ⊗ flat (e ∷ ds)

-- All letters, output ones first.
letters : List Labels → Labels → Labels
letters ins out = dedup [] (out ++ concat ins)

private
  env : String → List Prod → List (Char × ℕ)
  env spec Ss = maybe′ (λ p → sizes (proj₁ p) Ss) [] (parse spec)

  outLabels : String → Labels
  outLabels spec = maybe′ proj₂ [] (parse spec)

-- The output shape (𝟏 if the spec does not parse; plan then fails).
outShape : String → List Prod → Prod
outShape spec Ss = flat (map (sizeOf (env spec Ss)) (outLabels spec))

------------------------------------------------------------------------
-- Index maps

private
  sameSize : ∀ m n → Maybe (Axis (ι m) n)
  sameSize m n = case′ (m ≟ n)
    where
    case′ : _ → Maybe (Axis (ι m) n)
    case′ (yes refl) = just here
    case′ (no _)     = nothing

-- The axis of flat ds at position k, if it has size n.
axisAt : ∀ ds → ℕ → (n : ℕ) → Maybe (Axis (flat ds) n)
axisAt []           _       n = nothing
axisAt (d ∷ [])     zero    n = sameSize d n
axisAt (d ∷ [])     (suc k) n = nothing
axisAt (d ∷ e ∷ ds) zero    n = sameSize d n >>= λ a → just (left a)
axisAt (d ∷ e ∷ ds) (suc k) n = axisAt (e ∷ ds) k n >>= λ a → just (right a)

-- The index map reading S's leaves at the given letters' axes of
-- Z = flat zs (letter order ls), with the unused labels.
mapFor : (zs : List ℕ) (ls : Labels) (S : Prod) → Labels → Maybe (flat zs ⇒ⁱ S × Labels)
mapFor zs ls 𝟏       cs       = just (unit , cs)
mapFor zs ls (ι n)   []       = nothing
mapFor zs ls (ι n)   (c ∷ cs) =
  indexOf c ls >>= λ k → axisAt zs k n >>= λ a → just (ax a , cs)
mapFor zs ls (S ⊗ T) cs       =
  mapFor zs ls S cs >>= λ { (f , cs′) →
  mapFor zs ls T cs′ >>= λ { (g , cs″) → just ((f ,ⁱ g) , cs″) } }

-- Exactly all the labels.
mapExact : (zs : List ℕ) (ls : Labels) (S : Prod) → Labels → Maybe (flat zs ⇒ⁱ S)
mapExact zs ls S cs = mapFor zs ls S cs >>= λ { (f , []) → just f ; (_ , _ ∷ _) → nothing }

------------------------------------------------------------------------
-- The plan

data Maps (Z : Prod) : List Prod → Set where
  []  : Maps Z []
  _∷_ : ∀ {S Ss} → Z ⇒ⁱ S → Maps Z Ss → Maps Z (S ∷ Ss)

record Plan (Ss : List Prod) (T : Prod) : Set where
  constructor mkPlan
  field
    Z   : Prod
    fs  : Maps Z Ss
    out : Z ⇒ⁱ T

private
  mapsFor : (zs : List ℕ) (ls : Labels) → List Labels → (Ss : List Prod) → Maybe (Maps (flat zs) Ss)
  mapsFor zs ls []       []       = just []
  mapsFor zs ls (l ∷ ln) (S ∷ Ss) =
    mapExact zs ls S l >>= λ f → mapsFor zs ls ln Ss >>= λ fs → just (f ∷ fs)
  mapsFor zs ls _        _        = nothing

  -- Output letters must be distinct, and each must occur in an input.
  distinctL : Labels → Bool
  distinctL []       = true
  distinctL (c ∷ cs) = not (elem c cs) ∧ distinctL cs

  within : Labels → Labels → Bool
  within []       _  = true
  within (c ∷ cs) ds = elem c ds ∧ within cs ds

plan : (spec : String) (Ss : List Prod) → Maybe (Plan Ss (outShape spec Ss))
plan spec Ss = go (parse spec)
  where
  e  = env spec Ss
  go : Maybe (List Labels × Labels) → Maybe (Plan Ss (outShape spec Ss))
  go nothing            = nothing
  go (just (ins , out)) =
    if distinctL out ∧ within out (concat ins) then
      (mapsFor zs ls ins Ss >>= λ fs →
       mapExact zs ls (outShape spec Ss) out >>= λ g →
       just (mkPlan (flat zs) fs g))
    else nothing
    where
    ls = letters ins out
    zs = map (sizeOf e) ls
