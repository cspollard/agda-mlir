{-# OPTIONS --without-K --safe #-}

-- Forward and reverse CHAD-style AD, linear fibre, and derivative proofs.
module AD.Prelude where

import AD.Body.Deriv          -- true derivatives along paths for scalar bodies
import AD.Body.Deriv.Prim     -- IsDerivative proofs for each scalar body primitive
import AD.Body.Lin            -- linear fibre generators for scalar bodies
import AD.Body.Lin.Adjoint    -- transposes and adjΛ for scalar linear generators
import AD.Body.Lin.Correct    -- D-correctness for scalar bodies
import AD.Body.Lin.Domain     -- domain preservation for scalar linear AD
import AD.Body.Lin.Eval       -- evaluation of scalar linear tangents
import AD.Body.Lin.EvalSem    -- semantic correctness of scalar linear evaluation
import AD.Body.Lin.Forward    -- forward-mode functor D⃗ for scalar bodies
import AD.Body.Lin.Link       -- link between CHAD and scalar forward/reverse AD
import AD.Body.Lin.Reverse    -- reverse-mode transposed functor for scalar bodies
import AD.Body.Lin.Scalar     -- scalar linear fibre specialisation
import AD.Body.Lin.ScalarS    -- simplified scalar linear fibre
import AD.Body.Lin.Tangent    -- tangent map tan for scalar body generators
import AD.Body.Semantics      -- AD specification (Tᴳ, Defᴳ, dot) for scalar bodies
import AD.Forward             -- forward-mode AD interface
import AD.Forward.Body        -- forward-mode AD for scalar bodies
import AD.Forward.Body.Syntax -- syntactic forward-mode body transformation
import AD.Forward.Correct     -- forward-mode AD correctness
import AD.Forward.CorrectRel  -- relational forward-mode AD correctness
import AD.Forward.Linalg      -- forward-mode AD for linalg operations
import AD.Forward.Linalg.Syntax -- syntactic forward-mode linalg transformation
import AD.Forward.Linalg.Theory -- equational theory for forward-mode linalg AD
import AD.Forward.Tangent     -- tangent construction for forward-mode AD
import AD.Full.Deriv          -- true gradient theorems (deriv, gradient, gradient¹)
import AD.Full.Deriv.Max      -- max-reduction derivatives under UniformMax
import AD.Full.EndToEnd       -- end-to-end AD correctness over the full signature
import AD.Full.Lin            -- full-signature CHAD linear fibre
import AD.Full.Lin.Adjoint    -- transposes for full-signature linear generators
import AD.Full.Lin.Correct    -- D-correctness for the full signature
import AD.Full.Lin.Cotangent  -- cotangent spaces and projections
import AD.Full.Lin.Domain     -- domain preservation for full-signature AD
import AD.Full.Lin.Emit       -- grad (Rᵉ): emission of the transposed forward mode
import AD.Full.Lin.EmitCorrect -- rev-adjointᵉ: Rᵉ is the transpose of T on Def
import AD.Full.Lin.Eval       -- linear evaluation (including lscatterIx / structural ops)
import AD.Full.Lin.EvalSem    -- semantic correctness of full linear evaluation
import AD.Full.Lin.Forward    -- forward-mode functor D⃗ for the full signature
import AD.Full.Lin.Reverse    -- reverse-mode functor for the full signature
import AD.Full.Semantics      -- AD specification (Tᴳ, Defᴳ, dot) for the full signature
import AD.Full.Theory         -- equational theory of full-signature AD
import AD.Lin.Forward         -- generic forward-mode functor D⃗ from Universal
import AD.Lin.Reverse         -- generic reverse-mode functor from linear transpose
import AD.Lin.Tangent         -- generic tangent map tan f
import AD.Linalg.Lin          -- linear fibre generators (lmap, lreduce, lscatter, lmask)
import AD.Linalg.Lin.Adjoint  -- transposes for linalg linear generators
import AD.Linalg.Lin.Correct  -- D≡E: D-correctness and T-rel for linalg
import AD.Linalg.Lin.Forward  -- forward-mode functor D⃗ for linalg
import AD.Linalg.Lin.Reverse  -- reverse-mode functor for linalg
import AD.Linalg.Lin.Semantics -- semantic evaluation of linalg linear maps
import AD.Linalg.Lin.Tangent  -- tangent map tan for linalg generators
import AD.Linalg.Lin.Transpose -- transpose constructions for linalg linear generators
import AD.Model               -- generic AD model specification (dot, T, Def)
import AD.Model.Deriv         -- generic deriv & domain proofs over AD.Model
import AD.Scan.Deriv          -- true gradient theorems (deriv, reverse-deriv, gradient¹) over Σˢ
import AD.Scan.EndToEnd       -- end-to-end compiled gradient theorem over Σˢ
import AD.Scan.Lin            -- linear fibre generators for Σˢ = Full ⊕ Scan
import AD.Scan.Lin.Adjoint    -- transposes and adjΛ for scan linear generators
import AD.Scan.Lin.Correct    -- T-rel correctness over Σˢ
import AD.Scan.Lin.Domain     -- domain preservation (rev-adjoint-Def) over Σˢ
import AD.Scan.Lin.Emit       -- Rᵉ and gradᵉ emission over Σˢ
import AD.Scan.Lin.EmitCorrect -- rev-adjointᵉ over Σˢ
import AD.Scan.Lin.Eval       -- linear evaluation over Σˢ
import AD.Scan.Lin.EvalSem    -- semantic correctness of linear evaluation over Σˢ
import AD.Scan.Lin.TapeVec    -- vector-space tape ops and dot-tape lemmas
import AD.Scan.Semantics      -- AD specification (Tᴳ, Defᴳ, AD.Model M) for Σˢ
import AD.Select              -- tangent/cotangent selection helpers for Rᵉ
import AD.Share               -- sharing-aware AD helpers
import AD.Tan                 -- tangent type (itself at float, 𝟘 at integer)
