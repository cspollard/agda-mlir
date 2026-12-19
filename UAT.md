# UAT plan: universal approximation theorems

Proposed 2026-12-19. This is the plan for proving universal
approximation theorems (UATs) for the architectures this project
builds: MLPs, deep sets, graph networks and transformers. The proofs
live in this repository under `src/UAT/` for now. The goal is to spin
them off as their own library once the first theorems stand
(§6, "Spinning off"). PLAN.md §4 points here and records progress in
its status section.

Before any change read [CLAUDE.md](CLAUDE.md) and
[docs/STYLE.md](docs/STYLE.md). They are binding:
- no `with`, no `rewrite`, no instance arguments, no postulates;
- every module is `--without-K --safe`;
- type-checking stays within 4 GB of heap, and every module checks in
  under 60 s.

## 0. Where we are (2026-12-19)

**Phase 0 is done.** It provides the setting, the network model and
the first statement, all type-checked:
- `UAT.Base`: points, boxes, ℓ∞ closeness, uniform continuity on a
  box with a modulus (`IsUniformlyContinuousᴮ`), approximation to
  1/[1+ n ] (`Within`), and `Universal`, the shape of every theorem.
- `UAT.Net.Shallow`: one-hidden-layer networks, their semantics for
  an activation σ, `relu x = x ⊔ 0`, and the statement
  `ReLU-UAT d l u : Set`.

**Phase 1 is done.** The one-dimensional theorem is proved:
- `UAT.PL.Interval` interpolates piecewise-linearly on a grid of step
  h = 1/[1+ M ], written with ramps relu (x − tₖ) − relu (x − tₖ₊₁) and
  so with no division. Its `bound` turns closeness to the grid values
  into an error bound.
- `UAT.ReLU.Interval` gives `relu-uat : IsArchimedean → ∀ l u →
  ReLU-UAT 1 l u`. Every uniformly continuous f on [l, u] is within
  1/[1+ n ] of a one-hidden-layer ReLU network of width
  2 + 2K·(1 + ω n), where u − l ≤ K and ω is f's modulus. No hypothesis
  l < u is needed.

**Phase 2 is done.** The theorem is about the networks we compile:
- `UAT.Link.MLP.mlp-link`: a `Shallow` network N gives parameters for
  `NN.MLP`'s `mlp₂` (batch 1, one output), whose reference semantics
  at the point p equals `⟦ N ⟧ˢ d relu p`, in any model with
  `LawfulDeriv` and `LawfulTies`.
- `mlp-universal` transfers any `ReLU-UAT d l u` to `mlp₂`, and
  `relu-uat-mlp` is phase 1's theorem for `NN.MLP`.
- The program's `relu` is its `max` with 0. Two new tie laws
  (`LawfulTies.⊔-ubˡ`, `⊔-ubʳ`: `max` is an upper bound) make it the
  lattice join (`Semantics.Lawful.⊔≈∨`). IEEE `maximumf` satisfies
  them away from NaN.

**Phase 3 is done, on the lattice route** (§4). `UAT.Net.Deep`
is done: deep networks (`Deep m D n`, D hidden layers), the embedding
of `Shallow`, networks side by side (`diag`, `∥`), composition of
affine maps and an appended layer (`∘ᵃ`, `snoc`), and the max, min and
identity of networks one layer deeper (`maxᵈ`, `minᵈ`, `padᵈ`), each
with its semantics. `UAT.PL.Lattice` is done: the Freudenthal hat
functions, their partition of unity and the interpolation error.
`UAT.ReLU.Box` is done: `relu-uat-box : IsArchimedean → ∀ d l u →
DeepReLU-UAT d (suc d) l u`, ReLU networks with d + 1 hidden layers are
universal on every box in Aᵈ. `UAT.Link.Deep` carries it to the
compiler: every `Deep` network is a stack of `NN.Layer` dense layers
with ReLU between them (`deep-link`), so `relu-uat-deep` holds for
those stacks with d + 1 hidden layers. Balanced trees of `maxᵈ` and
`minᵈ` give depth ⌈log₂(d+1)⌉ + 1 as well (`relu-uat-box-log`,
`relu-uat-deep-log`).

**Phase 7 is planned (2026-12-19): general activations** (§4). The
full theorem of Leshno, Lin, Pinkus and Schocken, constructively: a
continuous σ gives universal one-hidden-layer networks on every box if
and only if σ is not a polynomial, with "not a polynomial" stated
positively. On the way: ReLU-like and sigmoidal activations, deep σ
networks by replacing each ReLU, and the shallow theorem `ReLU-UAT d`
for every d.

Lemmas about agda-reals' structures alone are staged in `src/Upstream/`
for agda-reals and listed in [UPSTREAM.md](UPSTREAM.md) (§2).

## 1. Conventions

- **The setting.** Every module is parametrised like agda-reals'
  analysis modules: an ordered Heyting field `F` and a pseudo-ordered
  lattice `L` (`Data.Real.Abstract`).
  - The lattice join `_⊔_` is total and gives both `∣ x ∣` and
    `relu x = x ⊔ 0`. ReLU therefore has no tie case, unlike the
    program's `max` in `Semantics.Lawful`; see §5, "The link".
  - No `Float` appears anywhere, and nothing here depends on the
    compiler.
- **Errors are 1/[1+ n ].** A precision is a natural number n, and a
  modulus is a function ℕ → ℕ, as in agda-reals'
  `IsUniformlyContinuous` and `Derivative.Base`. That keeps the
  statements constructive and the bounds quantitative.
- **Families are indexed by ℕ.** Points (`Point = ℕ → A`), weights and
  biases are ℕ-indexed families. Only the first d coordinates or h
  units count, and boxes and closeness quantify over `i < d`. This
  lets agda-reals' finite sums `Σ[< n ] f` (`Series.Base`) and their
  lemmas apply directly (linearity, order, splitting, the triangle
  inequality).
- **Scalar outputs.** The theorems are stated for targets Aᵈ → A. For
  Aᵈ → Aᵐ, approximate each output separately and stack the networks
  in parallel. That is one lemma per architecture (width adds up),
  done once the scalar theorem stands.
- **The domain.**
  - Compact boxes Πᵢ<d [ lᵢ , uᵢ ], and the sup norm over them. Lᵖ
    versions need integration, which agda-reals lacks, so they are
    out of scope.
  - For deep sets, graphs and sequences, the domain is the finite
    multisets, graphs or sequences built over such a box.
- **Statements before proofs.** A theorem's statement is a definition
  of type `Set` (e.g. `ReLU-UAT`), written and type-checked before its
  proof. `--safe` forbids postulates, so an unproved statement is a
  type, never an assumption.
- **Constructive proofs.** The network is computed from n and the
  target's evidence, its modulus. Classical proofs are not usable as
  they stand: Cybenko uses Hahn–Banach and Riesz, and Leshno et al. use
  distributions. Prefer explicit constructions: interpolation,
  Bernstein polynomials, quantisation.
- **Case splits on the order.** `x ≤ y` is defined as `¬ (y < x)`, so
  every bound `∣ f x - g x ∣ ≤ ε` is a negative statement. Inside its
  proof, the case split "x below or above a grid point" is available:
  `¬¬ (t < x ⊎ x ≤ t)` holds constructively, and a negative goal can
  eliminate double negation. Use this when a proof needs to know which
  segment x lies in. That is not decidable over constructive reals,
  but it is never needed outside a ≤ goal. The other tool is
  cotransitivity of `<`, as in agda-reals' `uc⇒bounded`.

## 2. Hierarchy

Modules and what each holds. *Done* marks what exists.

```
UAT
├── Base                 setting, boxes, continuity, Within, Universal   (done)
├── Family               ℕ-indexed families side by side (pick)        (done)
├── Net
│   ├── Shallow          one hidden layer, ⟦_⟧ˢ, relu, ReLU-UAT            (done)
│   ├── Deep             ReLU networks of any depth; side by side, an
│   │                    appended layer, max, min, identity, balanced
│   │                    max/min trees                                    (done)
│   ├── Set              ρ (Σ φ xᵢ), sum over a multiset axis
│   ├── Graph            message passing with a readout
│   └── Transformer      attention (softmax, hardmax), feed-forward blocks
├── PL                   piecewise-linear functions
│   ├── Interval         interpolation by ramps on a grid of step 1/[1+ M ];
│   │                    the error bound                                   (done)
│   └── Lattice          Freudenthal hat functions on a grid in a box:
│                        support, partition of unity, the error bound    (done)
├── ReLU
│   ├── Interval         relu-uat : ReLU-UAT 1 l u                        (done)
│   └── Box              deep ReLU networks on Πᵢ<d [lᵢ, uᵢ], depth d + 1
│                        and ⌈log₂(d+1)⌉ + 1                               (done)
├── Poly
│   ├── Bernstein        Weierstrass via Bernstein polynomials, with the
│   │                    modulus (1-D, then on boxes)
│   └── Symmetric        power sums, Newton's identities, symmetrisation
├── Act                  general activations                                (phase 7)
│   ├── Base             Shallow-UAT σ, DeepUAT σ; the hypotheses ReLULike,
│   │                    Sigmoidal, Smooth, NonPoly; finite differences Δₕᵏ
│   ├── Transfer         σ-nets approximating relu ⇒ the ReLU theorems for σ
│   ├── ReLULike         ∣σ − relu∣ ≤ C ⇒ σ(λx)/λ → relu, uniformly on A
│   ├── Sigmoidal        staircases: bounded σ with limits 0 and 1
│   ├── Ridge            monomials as sums of ridge powers (β·x)ᵏ;
│   │                    one hidden layer, 1-D ⇒ boxes
│   ├── Smooth           σ⁽ᵏ⁾(bₖ) # 0 ⇒ xᵏ by finite differences in the weight
│   ├── Smoothing        Riemann sums of σ against B-splines; continuous ⇒ smooth
│   ├── Leshno           NonPoly σ ⇔ shallow σ-networks are universal
│   └── Instances        logistic, tanh, softplus, SiLU, ELU, leaky ReLU
├── Set                  deep sets universal for invariant targets          (phase 4)
├── Graph
│   ├── WL               colour refinement (1-WL)
│   └── MPNN             dense in the targets constant on 1-WL classes      (phase 5)
├── Transformer
│   ├── Quantise         feed-forward quantisation of the input
│   ├── Context          contextual mapping by attention; softmax → hardmax
│   └── Theorem          Yun et al.'s theorem                               (phase 6)
└── Link                 the only part that imports the compiler
    ├── MLP              UAT.Net.Shallow as NN.MLP (done)
    ├── Deep             UAT.Net.Deep as NN.Layer stacks (done)
    └── …                one module per architecture, as NN gains them
```

The dependency rule is the spin-off boundary:
- `UAT.*` except `UAT.Link.*` imports only the standard library,
  agda-reals, and `Upstream.*` (lemmas staged for agda-reals, which
  obey the same rule; [UPSTREAM.md](UPSTREAM.md)).
- `UAT.Link.*` may import anything.
- A lemma that is only about agda-reals' structures goes in
  `Upstream.*` with a ledger row, not in a `UAT` module (STYLE.md).
  Phase 1's order, lattice and `∣_∣` lemmas moved there on 2026-12-19.

Check the rule with a grep of the `UAT/` imports, outside `UAT/Link/`,
for every module of this repository (`Syntax.`, `Semantics.`, `NN.`, …);
`make upstream` checks `Upstream.*`.

## 3. Theorems to state

Each target is a `Set`, in the module named. Phase 0 has the first.

| Statement | Module | Phase |
|---|---|---|
| `ReLU-UAT d l u`: shallow ReLU networks are universal for uniformly continuous targets on the box | `UAT.Net.Shallow` | 1 (d = 1) |
| `relu-uat`: `ReLU-UAT 1 l u` holds in every Archimedean field, with width 2 + 2K·(1 + ω n) for u − l ≤ K | `UAT.ReLU.Interval` (done) | 1 |
| Every such network is an `NN.MLP` (batch 1) whose lawful semantics is `⟦_⟧ˢ`; so `NN.MLP` is universal wherever `Shallow` is | `UAT.Link.MLP` (done) | 2 |
| Every `Deep` network is an `NN.Layer` stack (batch 1) whose lawful semantics is `⟦_⟧ᵈ`; `relu-uat-deep`: such stacks with d + 1 hidden layers are universal on boxes; `relu-uat-deep-log`: with ⌈log₂(d+1)⌉ + 1 | `UAT.Link.Deep` (done) | 3 |
| `relu-uat-box`: `DeepReLU-UAT d (suc d) l u`, ReLU networks with d + 1 hidden layers are universal on boxes in every Archimedean field; (N + 1)ᵈ hats, N = K·(1 + ω n) for Σᵢ ∣uᵢ − lᵢ∣ ≤ K. `relu-uat-box-tree`: depth k + 1 whenever d < 2ᵏ; `relu-uat-box-log`: depth ⌈log₂(d+1)⌉ + 1 | `UAT.ReLU.Box` (done) | 3 |
| Bernstein polynomials converge uniformly, at a rate given by the modulus | `UAT.Poly.Bernstein` | 4 |
| Deep sets ρ(Σ φ) (φ, ρ ReLU networks, latent dimension N) are universal for permutation-invariant targets on N-element multisets of A | `UAT.Set` | 4 |
| `Shallow-UAT σ d l u` and `DeepUAT σ d D l u`: the ReLU statements with σ in place of relu (`ReLU-UAT d = Shallow-UAT relu d`) | `UAT.Act.Base` | 7 |
| Transfer: if shallow σ-networks approximate relu on every interval, then `DeepReLU-UAT d D ⇒ DeepUAT σ d D` (same depth, widths times the approximant's) and `ReLU-UAT 1 ⇒ Shallow-UAT σ 1` | `UAT.Act.Transfer` | 7 |
| ReLU-like σ (∣σ x − relu x∣ ≤ C for all x: softplus, SiLU, GELU, ELU, Mish): σ(λx)/λ is within C/λ of relu everywhere; leaky ReLU gives relu exactly | `UAT.Act.ReLULike` | 7 |
| Sigmoidal σ (bounded, within 1/[1+ n ] of 0 below −Yₙ and of 1 above Yₙ; no continuity needed): `Shallow-UAT σ 1 l u` by staircases (Cybenko's and Hornik's activations, Heaviside, hard sigmoid) | `UAT.Act.Sigmoidal` | 7 |
| Ridge: xᵅ = (1/k!) Σ_{β≤α} (−1)^{∣α−β∣} C(α,β) (β·x)ᵏ for ∣α∣ = k; with Bernstein on boxes, `Shallow-UAT σ 1 ⇒ Shallow-UAT σ d` for every d; so `ReLU-UAT d` for every d | `UAT.Act.Ridge` | 7 |
| Leshno et al., constructive: for σ uniformly continuous on intervals, `NonPoly σ ⇔ ∀ d l u → Shallow-UAT σ d l u`, where `NonPoly σ` = for every k, some x₀ and h with Δₕᵏσ(x₀) # 0 | `UAT.Act.Leshno` | 7 |
| Message-passing networks are dense in the invariant targets constant on 1-WL classes (n nodes, features in a box) | `UAT.Graph.MPNN` | 5 |
| Transformers with positional encodings are universal for continuous sequence-to-sequence targets (fixed length) | `UAT.Transformer.Theorem` | 6 |

## 4. Phases

Each phase ends with every module type-checked under the binding
limits, and with PLAN.md's status section updated.

**Phase 1: one dimension, ReLU.** *Done 2026-12-19.* The exit was that
`ReLU-UAT 1 l u` is proved. The plan changed in two ways while
writing it:
- *The grid does not divide [l, u].* Its step is h = 1/[1+ ω n ],
  whose inverse is the natural number 1 + ω n, so no division is
  needed. It has N = 1 + K·(1 + ω n) segments (with u − l ≤ K, from the
  Archimedean property), which reach past u. The target is sampled at
  the clamped points tₖ ⊓ u, which stay in the box.
- *Ramps, not hinges.* The interpolant is
  v₀ + Σₖ Dₖ · (relu (x − tₖ) − relu (x − tₖ₊₁)), Dₖ = (vₖ₊₁ − vₖ)·(1 + ω n),
  so the planned `UAT.PL.Hinge` (an Abel summation) was not needed.
  Each ramp is two hidden units, giving width 2N.

The modules:
1. *`UAT.PL.Interval`.* The grid, the ramps (full below the segment of
   x, empty above it, linear on it), `locate` (the segment of x, under
   ¬¬), `interp-seg` (on segment j, the interpolant is
   vⱼ + (vⱼ₊₁ − vⱼ)·ρ with ρ ∈ [0, 1]), and `bound` (a convex
   combination of the errors at the segment's two ends).
2. *`UAT.ReLU.Interval`.* `pick` places two families side by side as
   the hidden units. `Net.net≈interp` shows the network computes the
   interpolant, and `relu-uat` assembles the theorem from the modulus,
   the Archimedean bound and `bound`.

**Phase 2: the link to the compiler (done).** Do this early: it
checks the spin-off boundary, and it makes the theorem about networks
we run.
- `UAT.Link.MLP`: a `Shallow` network of width h on Aᵈ gives
  parameters for `NN.MLP` (`dense ⊳ relu ▹ dense`, batch 1), and the
  reference semantics of that `mlp`, in a model with
  `Semantics.Lawful.LawfulDeriv`, equals `⟦ N ⟧ˢ d relu`.
- This needs a law relating the program's `max` with 0 to the lattice
  join at ties (§5). Corollary: the phase-1 theorem for `NN.MLP`.

As done:
- *The tie laws.* `LawfulTies` already bounded `max` above at ties
  (`⊔-lub`); it now also asks that `max` is an upper bound (`⊔-ubˡ`,
  `⊔-ubʳ`). Together they make `max` the lattice join, by uniqueness of
  joins (`Semantics.Lawful.⊔≈∨`), so no continuity argument is needed.
- *Points and batches.* `fromPoint d p` is the batch of one row
  (p 0, …, p (d − 1)); `params d N` sets W₁ (i, j) = wⱼᵢ, b₁ = b,
  W₂ (j, 0) = cⱼ, b₂ = c₀. The MLP's semantics unfolds by computation
  to its entries (`matmul-entry`); `∑-Σ` turns the compiler's sums over
  `Fin n` into agda-reals' `Σ[< n ]`.
- *The statement.* `MLP d` is a hidden width with its parameters, and
  `mlp-universal : ReLU-UAT d l u → Universal d (MLP d) ⟦_⟧ᵐ l u …`.
  Phase 3's box theorem for `Shallow`, should it come, transfers the
  same way; deep networks will need `NN.Layer` stacks (`UAT.Link`
  grows with phase 3).

**Phase 3: boxes, deep ReLU.** `UAT.Net.Deep` (layers, composition,
parallel sum), then `UAT.PL.Lattice` and `UAT.ReLU.Box`. The routes
considered:
- (a) *Lattice route.* Continuous piecewise-linear interpolation on a
  triangulated grid (Kuhn/Freudenthal). Then the max–min
  representation of CPWL functions (Arora et al.), giving depth
  ⌈log₂(d+1)⌉ + 1.
- (b) *Polynomial route.* Approximate x² by sawtooth compositions
  (Yarotsky), hence products, then use phase 4's Bernstein polynomials.
  This reuses more of phase 4, but the networks are larger.

Chosen (2026-12-19): the lattice route, through hat functions rather
than a general max–min representation, which needs only the max and
min of networks:
1. *`UAT.Net.Deep` (done).* `Deep m D n`; `fromShallow`; `diag` and
   `∥` (side by side, by `UAT.Family.pick`); `∘ᵃ` and `snoc` (an
   affine map after the output, by `Σ-swap`); `maxᵈ`, `minᵈ`, `padᵈ`
   (one layer deeper; x ⊔ y = x + (y − x) ⊔ 0, x ⊓ y = x − (x − y) ⊔ 0,
   x = x ⊔ 0 − (−x) ⊔ 0). The lemmas about reals alone are staged in
   `Upstream.Field.Lattice` and `Upstream.Series.Base`.
2. *`UAT.PL.Lattice` (done).* The grid t i k = l i + k·h
   (h = 1/[1+ M ], vertices v : ℕ → ℕ, v i ≤ N) and the hat at v,
   written as the length of an interval cut by one grid cell per
   coordinate:
   φᵥ(x) = s · ((h ⊓ minᵢ (t i (vᵢ+1) − xᵢ)) − (0 ⊔ maxᵢ (t i vᵢ − xᵢ))) ⊔ 0
   (s = 1 + M). This is the Freudenthal hat: s times the length of the
   τ ∈ [0, h) for which x + τ·(1, …, 1) lies in the cube at v. Proved:
   0 ≤ φᵥ (`hat-nonneg`); a nonzero hat has x within h of tᵥ
   (`hat-near`); the partition of unity Σᵥ φᵥ(x) = 1 on the box
   (`Σᵛ-hat`); and the error bound (`bound`), a convex combination.
   *Plan change:* the partition of unity needs no sorting of
   coordinates. Sum over vertices one coordinate at a time (`Σᵛ`): the
   first coordinate's cell shrinks the interval, induction adds up the
   rest, and the first coordinate's cells add up by telescoping
   (`Σ-cut-length`, from the lattice identity `cut-⊔0`). The only ¬¬
   split is "the cut is empty or x is near v", once per vertex in
   `bound`.
3. *`UAT.ReLU.Box` (done).* Each term φᵥ·f(pt v) is a `Deep` network
   (`termᵈ`): the max of 0 and the d maps t i vᵢ − xᵢ by a chain of
   `maxᵈ` (`loᵈ`), the min likewise (`hiᵈ`), side by side, then one
   layer for s·f(pt v)·relu (hi − lo). The terms are summed by `Σᵈ`
   over the vertices (`Σᵛᵈ`, following `Σᵛ`). The grid has
   N = K·(1 + ω n) steps per coordinate, with Σᵢ ∣uᵢ − lᵢ∣ ≤ K.
   *Plan changes:* chains instead of balanced trees, since a chain
   follows `PL.Lattice`'s left fold step by step and needs no
   associativity; the price is depth d + 1 instead of
   ⌈log₂(d+1)⌉ + 1. Vertices are summed one coordinate at a time
   (`Σᵛ`), not by mixed radix. New in `UAT.Net.Deep`: `post`,
   `constᵈ`, `coordᵈ`, `padTo`, `zeroᵈ`, `⊕ᵈ`, `Σᵈ`, `castᵈ`, `+ᵗ`
   (a depth addition under which a chain's depth computes), and the
   statement `DeepReLU-UAT`.
4. *`UAT.Link.Deep` (done).* `stackᴸ m ws n` is the `NN.Layer`
   stack `dense ⊳ relu ▹ … ▹ dense` for hidden widths ws; `widths` and
   `paramsᵈ` read a `Deep` network's. `fwd-link` is by induction on
   the network, for a forward pass in any context whose input and
   parameters have the network's values (`Match`); the reference
   semantics of each layer unfolds by computation, so no substitution
   lemma is needed. `deep-universal` transfers `DeepReLU-UAT`, and
   `relu-uat-deep` is the box theorem for `NN.Layer` stacks.
5. *Log depth (done).* `maxTᵈ k P`/`minTᵈ k P` are balanced trees over
   the leaves P 0, …, P (2ᵏ − 1), at depth k. For d < 2ᵏ the leaves are
   the seed and the d grid maps, the index clamped to d so the last one
   repeats (a repeat does not change a max). *Plan change:* a tree is
   not proved equal to the chain by associativity and commutativity.
   Instead both are the least upper (greatest lower) bound of the same
   values (`maxT-ub`, `maxT-lub`; `PL.Lattice.lo-lub`, `hi-glb`), so they
   agree by antisymmetry, and no leaf needs padding. The chain and
   tree networks share one proof, `box-theorem`:
   `relu-uat-box-tree` (depth k + 1 for d < 2ᵏ) and `relu-uat-box-log`
   (k = ⌈log₂(d+1)⌉, with n ≤ 2 ^ ⌈log₂ n⌉ proved by halving);
   `relu-uat-deep-log` for `NN.Layer` stacks.

**Phase 4: polynomials and deep sets.** `UAT.Poly.Bernstein` (1-D,
then boxes), `UAT.Poly.Symmetric`, `UAT.Net.Set`, `UAT.Set`.
- Elements in A first: power sums with latent dimension N.
- Elements in Aᵈ after that: multisymmetric power sums.

**Phase 5: graphs.** `UAT.Graph.WL` and `UAT.Graph.MPNN`, by deep sets
at each node and at the readout. Fix the node count n.

**Phase 6: transformers.** Once NN has attention ("Reach and impact"
item 4 in PLAN.md), follow Yun et al.:
- quantise the input;
- build the contextual mapping with hardmax, then softmax as its
  limit, with ties excluded by the quantisation;
- map values with feed-forward layers.

**Phase 7: general activations (planned 2026-12-19).** The goal is the
full one-hidden-layer theorem of Leshno, Lin, Pinkus and Schocken
(§7.1): a continuous σ gives universal networks if and only if σ is
not a polynomial. The classical proof is not constructive in three
places, and each has a replacement:
- *"Not a polynomial"* is negative. State it positively, as
  `NonPoly σ`: for every k there are x₀ and h with Δₕᵏσ(x₀) # 0 (the
  k-th forward difference, apart from 0). For continuous σ this is
  classically equivalent (a continuous σ whose k-th differences all
  vanish is a polynomial of degree < k).
- *Baire's theorem* finds one b at which every derivative of a smooth
  non-polynomial σ is nonzero. The proof only needs, for each k
  separately, some bₖ with σ⁽ᵏ⁾(bₖ) # 0, which `NonPoly` gives
  directly.
- *Mollifying* a continuous σ by convolution needs an integral.
  Convolve with B-splines instead, by Riemann sums: each Riemann sum
  is itself a shallow σ-network, and the uniform convergence comes
  from σ's modulus. The derivatives of σ * Bₘ are finite differences of
  σ against lower-order splines, so no derivative of σ is needed.

The statements generalise phase 0's: `Shallow-UAT σ d l u` (so
`ReLU-UAT d = Shallow-UAT relu d`) and `DeepUAT σ d D l u`, with `Deep`'s
semantics parametrised by σ (`⟦_⟧ᵈ` stays the relu instance, so phase
3's proofs are untouched). The steps, in order; 1–4 need nothing from
phase 4, 5–8 need Bernstein on boxes:
1. *`UAT.Act.Base`.* The statements, the hypotheses, and forward
   differences Δₕᵏ with their algebra (linearity, Δ of a translate and
   a dilate, Δₕᵏ of a polynomial of degree < k is 0, Σ ∣coefficients∣ =
   2ᵏ). Generalise `⟦_⟧ᵈ` to `⟦_⟧ᵈ⟨ σ ⟩`.
2. *`UAT.Act.Transfer`.* Suppose shallow σ-networks approximate relu
   on every [−R, R] (`ApproxReLU σ`). In a ReLU network, replace each
   unit relu (a x) by the approximant at a x: its hidden layer is
   affine in x and its output layer merges into the next affine map,
   so the depth is unchanged. The error propagates layer by layer:
   each layer is Lipschitz with the largest ℓ¹ norm of its weight
   rows, and the pre-activations stay within a bound R computed from
   the box and the weights (plus 1, for the errors). This gives
   `DeepUAT σ d (suc ⌈log₂ (suc d)⌉)` from `relu-uat-box-log`, and `Shallow-UAT σ 1`
   from `relu-uat`.
3. *`UAT.Act.ReLULike`.* If ∣σ x − relu x∣ ≤ C for every x, then
   σ(λx)/λ is within C/λ of relu on all of A: one unit, no range bound.
   This covers softplus (C = log 2), SiLU, GELU, ELU and Mish. Leaky
   ReLU with slope α ≠ 1 gives relu exactly: relu x = (σ x − α x)/(1 − α),
   with x = (σ x − σ (−x))/(1 + α).
4. *`UAT.Act.Sigmoidal`.* For bounded σ that is within 1/[1+ n ] of 0
   below −Yₙ and of 1 above Yₙ (a modulus, as everywhere here), the
   staircase f(t₀) + Σₖ (f(tₖ₊₁) − f(tₖ)) σ(λ(x − tₖ − h/2)) is within ε
   of f on [l, u]: on segment j the terms below j are near 1, those
   above near 0, and term j is at most B·ε. Locating x on the grid is
   the ¬¬ split of phase 1. This needs no continuity of σ, so it
   covers the logistic function, tanh (an affine image of it),
   Heaviside and the hard sigmoid. Gives `Shallow-UAT σ 1`, hence
   `ApproxReLU σ` and step 2.
5. *`UAT.Act.Ridge`.* For ∣α∣ = k,
   xᵅ = (1/k!) Σ_{0≤β≤α} (−1)^{∣α−β∣} C(α,β) (β·x)ᵏ
   (apply the α-th difference in β to the multinomial expansion: only
   the γ = α term survives, with value α!). So a polynomial on a box is
   a finite sum of univariate polynomials of β·x, each approximated on
   the interval that β·x ranges over. With phase 4's Bernstein
   polynomials on boxes, `Shallow-UAT σ 1` for all intervals implies
   `Shallow-UAT σ d` for all boxes, widths adding up. In particular
   `ReLU-UAT d` holds for every d, phase 0's statement in full.
6. *`UAT.Act.Smooth`.* If σ is k times uniformly differentiable
   (agda-reals' `Derivative`, with a modulus) and σ⁽ᵏ⁾(b) # 0, then the
   k-th difference in the weight,
   Σⱼ (−1)^{k−j} C(k,j) σ(jδx + b) / (δᵏ σ⁽ᵏ⁾(b)),
   is within ε of xᵏ on [−R, R] for δ small, by the induction
   ∣Δ_ηᵏ g(y) − ηᵏ g⁽ᵏ⁾(y)∣ ≤ k·ηᵏ·ω(kη) from the first-order bound. So
   every monomial, hence (Bernstein) every target in 1-D. This covers
   smooth activations that are neither ReLU-like nor sigmoidal: sin,
   exp, the Gaussian.
7. *`UAT.Act.Smoothing`.* For σ uniformly continuous on intervals:
   Riemann sums of σ(x − t)·Bₘ(t) are shallow σ-networks in x and
   converge uniformly on [−R, R], so g = σ * Bₘ is approximable; g is
   m − 1 times differentiable with g⁽ᵏ⁾ = Δᵏσ * Bₘ₋ₖ (unit step, up to
   scaling); and from Δₕᵏσ(x₀) # 0, with the spline scaled to width
   below σ's modulus at h, g⁽ᵏ⁾ is apart from 0 near x₀. Then step 6
   applies to g. This needs a Riemann integral for uniformly continuous
   functions on an interval (a Cauchy sequence of sums, using
   agda-reals' completeness), which agda-reals lacks: stage it in
   `Upstream`.
8. *`UAT.Act.Leshno`.* ⇒: steps 7, 6, then 5. ⇐ (also constructive):
   a polynomial of degree < k has Δₕᵏ = 0, while Δ_{1/k}ᵏ(xᵏ) = k!/kᵏ;
   since Δ has coefficients of total size 2ᵏ, a network within
   k!/(2k)ᵏ of xᵏ on [0, 1] has some k-th difference apart from 0, and
   a finite sum apart from 0 has a term apart from 0 (cotransitivity),
   so some Δᵏσ(x₀) # 0. The same bound shows a polynomial σ of degree
   k gives no universal networks of any fixed depth D (they are
   polynomials of degree ≤ kᴰ).
9. *`UAT.Act.Instances`.* The logistic function is sigmoidal and
   softplus, SiLU and ELU are ReLU-like, from agda-reals' `Exp` and
   `Log` (tails from eʸ ≥ 1 + y). GELU and Mish need erf and tanh;
   state them by hypothesis until agda-reals has them.
10. *`UAT.Link`.* Per activation the compiler offers (sigmoid and
   softplus from its exp and log), a lawful link as in phase 3, with
   the activation's float deviations in PLAN.md §1.8.

**Later:** minimal-width results (Kidger–Lyons, Park et al.); rates
(Barron, Yarotsky); vector outputs for every architecture; polynomial
activations with growing depth (x² gives products, so Bernstein; the
converse in step 8 is for fixed depth).

## 5. Risks and open questions

- **Locating x on the grid** is not decidable. Every use must sit
  inside a ≤ goal, or go through cotransitivity (§1). If a proof
  needs it elsewhere, restate the lemma as a bound.
- **Gaps in agda-reals.** The analysis there is mostly one-dimensional
  (`IsUniformlyContinuous` on [l, u]). The box versions live in
  `UAT.Base`. At d = 1 they should agree with agda-reals'; prove that
  as a lemma, and upstream the box versions if they prove useful.
- **Checking cost.** Ring-solver proofs are heavy. Keep lemmas small,
  and measure with `make profile` after each module (60 s limit).
- **The link (resolved in phase 2).** `NN.MLP`'s `relu` is the
  program's `max` with 0, which `LawfulReal` leaves unconstrained at
  ties. `LawfulTies` now asks that `max` is an upper bound of its
  arguments, which with `⊔-lub` makes it the lattice join. IEEE
  `maximumf` returns one of its arguments (−0 and +0 are equal in a
  model), so it satisfies the law away from NaN (PLAN.md §1.8).
- **Floats.** The theorems are about abstract reals. For emitted f32
  code, they hold only up to the rounding of PLAN.md §1.8.

## 6. Spinning off

When phases 1 and 2 stand, decide where UAT goes:
- *Its own library* (e.g. `agda-uat`), depending on the standard
  library and agda-reals, with `UAT.Link.*` staying here. This is the
  default.
- *Upstream into agda-reals,* as `Data.Real.Abstract.Approximation`.
  This suits `PL`, `Poly` and the box continuity, and less so the
  network models. Ask the maintainer first.

Before moving:
- check the dependency rule (§2);
- give the library its own `Everything.agda`;
- move the docs (this file) with it.

[Factorization.md](Factorization.md) lists UAT among the candidates.

## 7. Literature and proof routes

Citations are from memory: check each against the paper before relying
on it. Look for existing formalisations (Lean, Isabelle, Coq) before
starting a phase.

### 7.1 MLPs

**MLPs** (fully connected, one input in ℝⁿ):
- Cybenko (1989): one hidden layer with a continuous sigmoidal
  activation is dense in C([0,1]ⁿ) under the sup norm.
- Hornik, Stinchcombe and White (1989): the same holds for any
  squashing activation, and also in Lᵖ(μ). Hornik (1991): for any
  bounded, nonconstant activation.
- Leshno, Lin, Pinkus and Schocken (1993): with a continuous
  activation (more generally, locally bounded and a.e. continuous),
  one hidden layer is dense in C(K) if and only if the activation is
  not a polynomial. This covers ReLU. Pinkus (1999, Acta Numerica)
  surveys these results.
- Deep and narrow: Lu et al. (2017), ReLU nets of width n+4 are dense
  in L¹. Hanin and Sellke (2017), ReLU width n+m suffices for uniform
  approximation on compacts. Kidger and Lyons (2020), width n+m+2 for
  continuous nonpolynomial activations that are differentiable at
  some point with nonzero derivative. Park, Yun, Lee and Shin (2021),
  minimal width max(n+1, m) for ReLU in Lᵖ.
- Rates: Barron (1993), O(1/√N) in L² for N hidden units, for targets
  with a finite Barron (Fourier moment) norm. Yarotsky (2017), rates
  for deep ReLU nets on Sobolev balls.
- *Constructive route (proposed first target).* ReLU, one dimension:
  the piecewise-linear interpolant of f on a grid of mesh δ(ε) (from
  the modulus) is within ε of f, and it is exactly a one-hidden-layer
  ReLU net, a sum of hinges. That is elementary and explicit. n
  dimensions: continuous piecewise-linear interpolation on a
  triangulated grid. Every continuous piecewise-linear function is a
  ReLU net of depth ⌈log₂(n+1)⌉+1 (Arora, Basu, Mianjy and Mukherjee,
  2018), via max/min lattice formulas. This gives a deep-ReLU UAT
  with explicit size, and our `NN.MLP` (dense layers and ReLU) is the
  architecture. Other activations are phase 7: ReLU-like and sigmoidal
  ones by approximating the ReLU, then Leshno's theorem, made
  constructive (§4).

### 7.2 Deep sets

**Deep sets** (functions of finite multisets, invariant under
permutation):
- Zaheer et al. (2017): every permutation-invariant function on sets
  from a countable universe has the form ρ(Σᵢ φ(xᵢ)). Equivariant
  layers have the form λI + γ11ᵀ.
- Wagstaff, Fuchs, Engelcke, Posner and Osborne (2019): for continuous
  ρ, φ and sets of N reals, a latent dimension of N suffices (power
  sums, by Newton's identities) and is necessary. A smaller latent
  dimension is not enough for continuous decompositions.
- Maron, Fetaya, Segol and Lipman (2019, "On the universality of
  invariant networks"), and Segol and Lipman (2020, "On universal
  equivariant set networks"): invariant and equivariant set networks,
  DeepSets and PointNet, are universal for continuous invariant and
  equivariant functions on compacts.
- Dym and Gortler ("Low-dimensional invariant embeddings for universal
  geometric learning"): injective invariant embeddings of dimension
  about 2·(intrinsic dimension)+1, for multisets in ℝᵈ, d > 1.
- *Constructive route.* Elements in ℝ, set size N: the power sums
  pₖ = Σ xᵢᵏ for k ≤ N determine the multiset (Newton's identities,
  algebraic). A continuous invariant f is uniformly approximated by
  symmetric polynomials (Weierstrass via Bernstein polynomials is
  constructive; then symmetrise by averaging). These are polynomials
  in the pₖ. Then approximate φ = (x ↦ xᵏ)ₖ and the outer polynomial
  ρ by MLPs, using the MLP theorem twice. For d > 1, multisymmetric
  power sums take the place of the pₖ, with a larger latent dimension.
  The architecture needs a sum over a set axis: our `sum`/reduction
  over a Naperian index, with permutation invariance a lemma over the
  index's automorphisms.

### 7.3 Graph networks

**Graph networks** (invariant or equivariant under relabelling the
nodes):
- Expressivity bound: message-passing networks distinguish no more
  graphs than the 1-WL (colour refinement) test (Xu, Hu, Leskovec and
  Jegelka, 2019, GIN; Morris et al., 2019, k-GNNs match k-WL). So no
  MPNN is universal over all graphs.
- Chen, Villar, Chen and Bruna (2019): approximating every invariant
  function is equivalent to distinguishing all non-isomorphic graphs.
- Universality up to WL: Azizian and Lelarge (2021, ICLR): MPNNs are
  dense in the continuous invariant functions that are constant on
  1-WL classes, with the analogue for higher-order (k-WL) networks.
  The proof uses a Stone–Weierstrass theorem for separating classes.
- Full universality needs high-order tensors: Maron et al. (2019) and
  Keriven and Peyré (2019, NeurIPS) show invariant/equivariant
  networks with tensors of order up to n (the number of nodes) are
  universal. That is exponential in size, as expected: a polynomial
  universal architecture would decide graph isomorphism.
- *Constructive route.* Fix the node count n and features from a
  compact set. Colour refinement is a fixed-point iteration of a
  deep-sets aggregation, so each round is the deep-sets theorem with
  a node's neighbourhood as the multiset. After n rounds the colours
  are stable, and the readout is one more deep-sets step. The result
  is "dense in functions constant on 1-WL classes". The architecture:
  an adjacency tensor over `ι n ⊗ ι n`, aggregation as a matmul with
  it, and the deep-sets pieces above.

### 7.4 Transformers

**Transformers** (sequences of fixed length n, tokens in ℝᵈ):
- Yun, Bhojanapalli, Rawat, Reddi and Kumar (2020, ICLR): transformers
  without positional encodings are dense, in Lᵖ on compacts, in the
  continuous permutation-equivariant sequence-to-sequence functions.
  With positional encodings, they are dense in all continuous
  sequence-to-sequence functions. The proof is constructive in
  spirit:
  - quantise the input with feed-forward layers;
  - give each quantised sequence a unique "contextual mapping" using
    attention (with hardmax in the construction, then softmax as its
    limit);
  - map values with feed-forward layers.
- Later refinements (check before citing): one-layer, single-head
  attention with low-rank weights already gives universality (Kajitsuka
  and Sato, 2024), and there are results with sparse attention (Yun
  et al., 2020, NeurIPS).
- Turing completeness (Pérez, Marinković and Barceló, 2019/2021) is a
  different claim, about computation with unbounded precision and
  length. It is not approximation; record it as such if stated.
- *Constructive route.* Follow Yun et al. with the hardmax-as-limit
  step made explicit: softmax with temperature β → ∞ converges to
  hardmax uniformly away from ties, so ties must be excluded by the
  quantisation. This step needs care with the modulus. Needed
  architecture: attention, layer norm (optional for the theorem),
  positional encodings (PLAN.md, "Reach and impact" item 4, builds these).
