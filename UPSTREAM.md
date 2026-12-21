# UPSTREAM: lemmas for agda-reals

The ledger of what this repository could contribute to agda-reals (the
pinned submodule `lib/agda-reals`), and of what it has dropped because
agda-reals already had it. `make upstream` checks the ledger against
the code. Factorization.md §2 and UAT.md §6 point here.

## How it works

- **Staging.** A lemma that is only about agda-reals' structures (ordered
  Heyting fields, pseudo-orders, pseudo-ordered lattices, `∣_∣`, `Σ[<]`)
  goes in `src/Upstream/`, not in the module that first needs it. The
  staging modules mirror agda-reals': `Upstream.Lattice.Properties L`
  is staged for `Data.Real.Abstract.Lattice.Properties L`, with the same
  parameters. Each module's header names its target.
- **Dependency rule.** `Upstream.*` imports only the standard library,
  agda-reals and `Upstream.*`, so a module can be pasted into its target
  as it is.
- **Names** follow agda-reals' conventions (`0<+0≤` beside its `0<+0<`,
  `x≤y⇒x⊔y≈y`), so that nothing is renamed on the way up.
- **The ledger.** Every staged lemma is one row of "Staged" below:
  name, staging module, target module, users, notes. Code that is a
  candidate but not yet separable goes under "Proposals" instead.
- **The check** (`make upstream`, `test/upstream.py`; on the STYLE.md
  checklist): the dependency rule; every staged name is in the ledger
  and every ledger row is in the code; every target module exists; and
  no staged name is already defined in its target. The last catches
  agda-reals gaining a lemma, for example after a submodule bump: then
  use agda-reals' lemma, delete ours, and move the row to "Already in
  agda-reals".
- **Upstreaming.** Never edit `lib/agda-reals` from this repository
  (CLAUDE.md). Ask the user first; agda-reals is a separate project
  with its own maintainer. Offer a batch per target module, then bump
  the submodule, delete the staged copies, switch the imports to the
  target module, and move the rows to "Upstreamed".

## Staged

| Name | Staged in | Target in agda-reals | Used by | Notes |
|---|---|---|---|---|
| `0<+0≤` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `Linear.Sum.Ordered`, `NN.Loss.Def` | completes agda-reals' `0<+0<`, `0≤+0<`, `0≤+0≤` |
| `*1/[1+]-⊗≤` | `Upstream.Field.Modulus` | `Data.Real.Abstract.Field.Modulus` | `UAT.Act.Transfer`, `UAT.Act.Sigmoidal`, `UAT.Act.ReLULike` | c ≤ k ⇒ c · 1/[1+ n ⊗ k ] ≤ 1/[1+ n ]: a quantity bounded by a natural number is made small by the modulus n ⊗ k |
| `*-cancelʳ` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `AD.Body.Lin.Adjoint`, `AD.Body.Deriv.Prim`, `NN.Softmax.Stable` | x·k ≈ y·k, k # 0 ⇒ x ≈ y; from `*-⁻¹-cancelʳ` |
| `≤⇒-≤0` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.PL.Interval` | x ≤ y ⇒ x − y ≤ 0; the dual of `≤⇒0≤-` (in `Field.Abs`) |
| `x[1-x]≤1` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Poly.Bernstein` (`Var≤`) | 0 ≤ x ≤ 1 ⇒ x·(1 − x) ≤ 1 |
| `0<+⇒0<⊎0<` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `Upstream.Series.Base` (`0<Σ⇒0<`) | 0 < x + y ⇒ 0 < x ∨ 0 < y; from cotransitivity and `+-reflects-<` |
| `0<*0<` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Act.Leshno` | 0 < x ⇒ 0 < y ⇒ 0 < x · y; from `*-mono-<-pos` |
| `⁻¹-anti-≤` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Act.Logistic` | 0 < x ≤ y ⇒ y⁻¹ ≤ x⁻¹ (agda-reals has only the point-free `inv-antimono-<` in `Categories.Object.OrderedField`) |
| `convex` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Interval` | ∣(1−ρ)p + ρq∣ ≤ ε for ρ ∈ [0, 1], ∣p∣, ∣q∣ ≤ ε |
| `0≤⇒∣x∣≈x` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` | 0 ≤ x ⇒ ∣ x ∣ ≈ x |
| `≈0⇒∣∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`bounded`) | x ≈ 0, 0 ≤ c ⇒ ∣ x ∣ ≤ c |
| `[y-x]²≈∣x-y∣²` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`term-bound`) | (y − x)² ≈ ∣ x − y ∣² |
| `∣x-t⊓u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Lattice` (`bound`) | x ≤ u, ∣x − t∣ ≤ c ⇒ ∣x − t ⊓ u∣ ≤ c: clamping into the box keeps a grid point close |
| `∣x⊓u-y⊓u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Poly.Bernstein` (`stretch-close`) | ∣x − y∣ ≤ c ⇒ ∣x ⊓ u − y ⊓ u∣ ≤ c: clamping is nonexpansive |
| `∣x⊔u-y⊔u∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.PL.Histogram` (`clamp-lip`) | ∣x − y∣ ≤ c ⇒ ∣x ⊔ u − y ⊔ u∣ ≤ c |
| `∣x-clamp∣≤` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.MPNN` (`round`) | l ≤ x ≤ u, ∣x − t∣ ≤ c ⇒ ∣x − (t ⊔ l) ⊓ u∣ ≤ c: clamping a node state into its box keeps it close |
| `∣-∣-tri` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.MPNN` | ∣x − y∣ ≤ a, ∣y − z∣ ≤ b ⇒ ∣x − z∣ ≤ a + b |
| `#0⇒0<∣x∣` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Act.Smooth` | x # 0 ⇒ 0 < ∣ x ∣; the converse of `0<∣x∣⇒#0` |
| `mvi-ε` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `mvi` | IsDerivative l u g g′, ∣ g′ ∣ ≤ M on [ l , u ], x ≤ y there ⇒ ∣ g y − g x ∣ ≤ (M + 1/[1+ n ]) · (y − x), for every n; by induction on a grid, as in `Derivative.Increasing` |
| `mvi` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.DiffEst` (through `mvi-abs`) | the mean-value inequality ∣ g y − g x ∣ ≤ M · (y − x): the ε is dropped by the Archimedean property; agda-reals has only the local `derivative⇒lip` |
| `mvi-abs` | `Upstream.Derivative.MeanValue` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.DiffEst` | ∣ g y − g x ∣ ≤ M · ∣ y − x ∣ for any x, y ∈ [ l , u ] (¬¬ split on the order) |
| `antiderivative` | `Upstream.Derivative.Primitive` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.Smoothing` | Archimedean, Cauchy-complete: l < u and `IsUniformlyContinuous l u f` give G, respecting ≈, with `IsDerivative l u G f`; the limit of piecewise-linear primitives of step approximations (ramps `(z ⊔ 0) ⊓ h`), Cauchy by the local estimate and `Local.global` (a local Lipschitz bound is global; the grid induction of `mvi-ε`, refactored out of it) |
| `≤-lim` | `Upstream.Derivative.Primitive` | `Data.Real.Abstract.Archimedean` | `antiderivative` | x ≤ y + (1/[1+ j ] + 1/[1+ j ]) for every j ≥ J ⇒ x ≤ y |
| `riemann-est` | `Upstream.Derivative.Riemann` | `Data.Real.Abstract.Derivative.Theorems` | `UAT.Act.Smoothing` | `IsDerivative p q Q Q′`, n points x + c τ in [ p , q ] with ∣ τ ∣ ≤ 1/[1+ ω m ] ⇒ ∣ (Q (x + n τ) − Q x) − τ Σ_{c<n} Q′ (x + c τ) ∣ ≤ n · (1/[1+ m ] · ∣ τ ∣): a Riemann sum of the derivative approximates the increment (telescoping the cell estimates) |
| `Within-all⇒≈` | `Upstream.Complete` | `Data.Real.Abstract.Complete` | `UAT.Graph.WL` (`mp-wl`) | in an Archimedean field, x within every 1/(n+1) of y ⇒ x ≈ y |
| `x⊔0-[-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`id-layer`, `max-layer`, `min-layer`) | x ⊔ 0 − (−x) ⊔ 0 ≈ x |
| `[-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Act.ReLULike` | (− x) ⊔ 0 ≈ x ⊔ 0 − x; from `x⊔0-[-x]⊔0` |
| `[c*x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Act.ReLULike` | 0 ≤ c ⇒ (c · x) ⊔ 0 ≈ c · (x ⊔ 0); from `⊔-*-distribʳ-nonneg` |
| `x+[y-x]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`max-layer`) | x + (y − x) ⊔ 0 ≈ x ⊔ y |
| `x-[x-y]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `UAT.Net.Deep` (`min-layer`) | x − (x − y) ⊔ 0 ≈ x ⊓ y; by agda-reals' `-‿⊔` |
| `x-x⊓y` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `cut-⊔0` | x − x ⊓ y ≈ (x − y) ⊔ 0 |
| `[x⊔0-c]⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `cut-⊔0` | ((x ⊔ 0) − c) ⊔ 0 ≈ (x − c) ⊔ 0 for 0 ≤ c |
| `cut-⊔0` | `Upstream.Field.Lattice` | `Data.Real.Abstract.Field.Lattice` | `Σ-cut-length` | t ≤ t′: the length of [a, b) ∩ [t, t′) is that of [a, b) ∩ (−∞, t′) minus that of [a, b) ∩ (−∞, t) (lengths (q − p) ⊔ 0); by distributivity, no case split |
| `Σ-swap` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`aff-∘`) | finite double sums commute |
| `Σ-cut-length` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Lattice` (`Σᵛ-cut`) | the cells of a monotone grid covering [a, b] split its length (telescoping `cut-⊔0`) |
| `Σ-0*` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`constᵈ`), `Σ-δ` | Σᵢ 0 · x i ≈ 0 |
| `δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`coordᵈ`) | the Kronecker delta on ℕ, as 0# and 1# |
| `Σ-δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Net.Deep` (`coordᵈ`) | Σⱼ<m δ i j · x j ≈ x i for i < m |
| `δ-refl` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`δ-perm`), `UAT.Poly.Ryser` | δ i i ≈ 1 |
| `δ-≢` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`δ-perm`), `UAT.Poly.Ryser` | i ≢ j ⇒ δ i j ≈ 0 |
| `Σ-single≤` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Series` (`single-Σ`) | one term of a sum of nonnegative terms is at most the sum |
| `Σ-const` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Sigmoidal`, `Σ-bound-const` | Σᵢ<m c ≈ m · c, with m as `fromℕ m` |
| `0<Σ⇒0<` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Leshno` | 0 < Σᵢ<n f i ⇒ some i < n has 0 < f i |
| `Σ-bound-const` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Act.Sigmoidal` | ∣ Σᵢ<m e i ∣ ≤ m · c when every ∣ e i ∣ ≤ c |
| `Π[<_]_` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product`, `UAT.SetD` | finite products, first factor first: g 0 · (g 1 · (⋯ · g (n − 1))) |
| `Π-cong<` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` | congruence on the first n indices |
| `Π-cong` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser` | pointwise congruence |
| `Π-1` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` | Πᵢ 1 ≈ 1 |
| `Π-*` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `Π-swap` | Πᵢ f i · g i ≈ Πᵢ f i · Πᵢ g i |
| `Π-swap` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `Π-fiber` | finite double products commute |
| `Π-nonneg` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Product` (`W-nonneg`), `Π-lip` | a product of nonnegative factors is nonnegative |
| `Π-zero` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser`, `UAT.PL.Product` | one factor ≈ 0 ⇒ the product ≈ 0 |
| `Π-δ` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.PL.Product`, `Π-fiber` | Πⱼ<n (1 + δ k j · (a j − 1)) ≈ a k for k < n |
| `Π-fiber` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.Poly.Ryser` (`sum-s`), `UAT.PL.Product` (`Σᵗ-W`) | Πᵢ<n G i (g i) ≈ Πⱼ<m Πᵢ<n (1 + δ (g i) j · (G i j − 1)) for g into [m]: factors grouped by the value of g |
| `Π-∣∣≤` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `Π-lip` | ∣ Πᵢ a i ∣ ≤ Bⁿ when every ∣ a i ∣ ≤ B |
| `Π-lip` | `Upstream.Series.Base` | `Data.Real.Abstract.Series.Base` | `UAT.SetD` (`prod-uc`) | ∣ Πᵢ a i − Πᵢ b i ∣ ≤ n·δ·Bⁿ for ∣ a i ∣, ∣ b i ∣ ≤ B, 1 ≤ B, ∣ a i − b i ∣ ≤ δ |
| `x≤y⇒x⊔y≈y` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` (`relu-neg`) | |
| `y≤x⇒x⊔y≈x` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` (`relu-pos`) | |
| `x≤y⇒x⊓y≈x` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.PL.Interval` | |
| `y≤x⇒x⊓y≈y` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | — | completes the four |
| `⊔-unique` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `Semantics.Lawful.⊔≈∨` | an upper bound below every strict upper bound is the join |
| `≤⊎>-¬¬` | `Upstream.Order.Properties` | `Data.Real.Abstract.Order.Properties` | `UAT.PL.Interval` | ¬¬ (x ≤ y ⊎ y < x), for any pseudo-order |
| `¬¬-≤` | `Upstream.Order.Properties` | `Data.Real.Abstract.Order.Properties` | `UAT.PL.Interval` | a ≤ goal may use a ¬¬ hypothesis |
| `≤-shift` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.Ref`, `UAT.Graph.ConverseNet` | ∣ x − y ∣ ≤ c ⇒ x ≤ y + c |
| `≤-shift⁻¹` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.Ref` (`∣x-y∣≤⇐`) | x ≤ y + c ⇒ x − y ≤ c |
| `∣x-y∣≤⇐` | `Upstream.Field.Abs` | `Data.Real.Abstract.Field.Abs` | `UAT.Graph.RefMP`, `UAT.Graph.ConverseNet` | x ≤ y + c and y ≤ x + c ⇒ ∣ x − y ∣ ≤ c |
| `x≤x+y` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.Match`, `UAT.Graph.ConverseNet` | 0 ≤ y ⇒ x ≤ x + y |
| `x-y≤x` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.ConverseNet` | 0 ≤ y ⇒ x − y ≤ x |
| `x-y≤x-z+c` | `Upstream.Field.Properties` | `Data.Real.Abstract.Field.Properties` | `UAT.Graph.ConverseNet` | z ≤ y + c ⇒ x − y ≤ (x − z) + c |
| `⊔-mono-≤` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.Graph.Match` | x ≤ y ⇒ u ≤ v ⇒ x ⊔ u ≤ y ⊔ v (agda-reals has it only for its Bishop reals) |
| `⊓-mono-≤` | `Upstream.Lattice.Properties` | `Data.Real.Abstract.Lattice.Properties` | `UAT.Graph.Match` | likewise for ⊓ |

`Upstream.Order.Properties` takes an `IsPseudoOrder`, while agda-reals'
`Order.Properties` has no module parameter; on the way up its lemmas go
in a `module _ (P : IsPseudoOrder _≈_ _<_)` there.

## Proposals

Not staged: each needs a decision, or more than moving code.

- **Box continuity** (`UAT.Base`: boxes, `Close`, `IsUniformlyContinuousᴮ`).
  agda-reals' continuity is one-dimensional. Prove the box version
  agrees with agda-reals' at d = 1 first (UAT.md §5), then propose it
  for `Data.Real.Abstract.Continuity`.
- **Piecewise-linear interpolation and, later, Bernstein polynomials**
  (`UAT.PL`, `UAT.Poly`): a possible `Data.Real.Abstract.Approximation`
  (UAT.md §6), decided when UAT is spun off.
- **Derivative rules** (`AD.Body.Deriv.Prim`): add, mul, quotient, sqrt,
  sin, cos and max away from ties as `IsDerivative` facts. Separate the
  calculus from the AD path conditions (`Apart`, `Pos`, `NoTie`) first.
- **Lattice hypotheses** behind `LawfulDeriv` / `LawfulTies`
  (pseudo-ordered `_∨_`/`_∧_`; agda-reals states `∣x∣` with different
  hypotheses): an issue rather than code.
- *Not for agda-reals:* `UAT.Family` (`pick`, `drop`: ℕ-indexed
  families side by side) is about families, not reals; `¬¬-bind` and
  `¬¬-return` (`UAT.PL.Interval`) are covered by stdlib's `¬¬-Monad`.

## Already in agda-reals

Local copies dropped in favour of agda-reals' own.

| Ours (deleted) | agda-reals | Dropped |
|---|---|---|
| `Algebra.Ordered.Lemmas.pos⇒#0` | `Data.Real.Abstract.Field.Properties.0<⇒#0` | 2026-12-19 |
| `Algebra.Ordered.Lemmas.nonneg+pos` | `Data.Real.Abstract.Field.Properties.0≤+0<` | 2026-12-19 |
| `Algebra.Ordered.Lemmas.nonneg+nonneg` | `Data.Real.Abstract.Field.Properties.0≤+0≤` | 2026-12-19 |

(`Algebra.Ordered.Lemmas` itself was deleted on 2026-12-19; its other
two lemmas are staged as `0<+0≤` and `*-cancelʳ`.)

## Upstreamed

None yet.
