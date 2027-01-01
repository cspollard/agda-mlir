{-# OPTIONS --without-K --safe #-}

-- Shapes, multi-indices, finite sums/products, einsum, and linear maps.
module Linear.Prelude where

import Linear.Deriv         -- componentwise tensor derivatives (DerT, sum/pullback rules)
import Linear.Einsum        -- binary contraction along a span, properties
import Linear.Einsum.Adjoint -- gather/scatter adjunction over index and affine maps
import Linear.Einsum.Base   -- contraction g_! (f₁* x · f₂* y) over raw semirings
import Linear.Einsum.Spec   -- named-axis einsum specs ("ij,jk->ik") for symbolic sizes
import Linear.Idx           -- shapes and arbitrary position maps
import Linear.Index         -- index maps over Prod, IndexCC, affineMap printing
import Linear.Index.Affine  -- affine index maps (projections + strided windows)
import Linear.Index.DecEq   -- decidable equality of axes and index maps
import Linear.Lin           -- category Lin R of matrices over a semiring
import Linear.NatDiv        -- ℕ division/modulo without NonZero instances
import Linear.Prod          -- product shapes Prod (𝟏, ι, _⊗_), dimsᴾ, positions
import Linear.Prod.Fold     -- monoid folds over Prod (fold-ε, fold-pick, fold-π₁)
import Linear.Reindex       -- reindexing along product-shape maps
import Linear.Shape         -- general shapes Shape (𝟘, 𝟏, ι, _⊗_, _⊕_) and Pos
import Linear.Shape.Flat    -- row-major flattening Pos S ≅ Tensor.Pos (dims S)
import Linear.Sum           -- finite sums ∑ and Kronecker δ over shapes
import Linear.Sum.Base      -- core definitions for finite sums
import Linear.Sum.Ordered   -- sums and δ over ordered Heyting fields
