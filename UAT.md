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

## 0. Where we are (2026-12-21)

Every phase, 0–7, is done, each with its link to the compiled networks
(`UAT.Link.*`). What remains open is listed under "Next steps" below.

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

**Phase 4 is done** (including the link to the compiler, `UAT.Link.Set`, 2026-12-20). `UAT.Poly.Bernstein` proves Bernstein's
theorem on the unit box [0, 1]ᵈ with an explicit degree: `bernstein`
gives, for every uniformly continuous f and n, a degree m + 1, computed
from the modulus, a bound on f and d, at which the Bernstein polynomial
is within 1/[1+ n ] of f. `bernstein-box` extends it to every box
Πᵢ [lᵢ, uᵢ], with no division by uᵢ − lᵢ and no assumption lᵢ ≤ uᵢ.
`UAT.PL.Histogram` (`histogram`) puts every uniformly continuous
symmetric f of N elements of [l, u] in the deep-sets form ρ(Σᵢ φ xᵢ):
φ is a vector of soft counts (clamped ramps), and ρ is f composed with
a piecewise-linear decoder of order statistics. `UAT.Set` makes both
networks: `relu-deep-sets : IsArchimedean → ∀ N l u → l ≤ u →
DeepSets-UAT 1 N l u`, deep sets ρ(Σᵢ φ xᵢ) (`UAT.Net.Set`) with φ
exact at depth 1 and ρ from `relu-uat-box-log`, universal for the
uniformly continuous symmetric targets on [l, u]ᴺ. Every deep-sets
network is symmetric by construction (`⟦⟧ˢᵉᵗ-symmetric`). `UAT.SetD`
does elements in Aᵈ: `relu-deep-setsᵈ : IsArchimedean → ∀ d N l u →
DeepSetsᵈ-UAT d (suc ⌈log₂ (suc d)⌉ + 1) N l u`, with no hypothesis on
the box. It needs no decoder: product hats on N-tuples interpolate f,
Ryser's formula (`UAT.Poly.Ryser`) rewrites their symmetric sum as
signed products Πᵢ c(xᵢ) of exact scalar features, and one copy of
`relu-deep-sets` approximates the product Πᵢ zᵢ on [0, N]ᴺ.

**Phase 5 is done (2026-12-20).** Graphs with real features: n nodes,
edge features E v w in a box in Aᶜ, node features in a box in Aᵈ
(`UAT.Graph.Base`). The statement avoids colours of real features: the
targets are *message-passing targets* (`UAT.Graph.MPNN.MP`), R exact
rounds h′ v = G (E v w, h w)_{w<n} with G symmetric and uniformly
continuous, then a symmetric readout. `UAT.Net.Graph` has the networks
(`MPNN`: a deep set per round and output coordinate, then a deep-set
readout), invariant under relabelling by construction. `relu-mpnn :
IsArchimedean → ∀ c n lE uE d l u → MPNN-UAT c n lE uE d l u`: every
target is approximated by an MPNN with as many rounds, by induction
on rounds with `relu-deep-setsᵈ` at each, the states clamped back into
their boxes. `UAT.Graph.WL` defines colour refinement as a relation
(exact, no hashing) and proves the expressivity bound: MPNNs, and so
all message-passing targets, are constant on refinement classes
(`⟦⟧ᵍ-wl`, `mp-wl`). The converse is open (§5).

**Phase 6 is done (2026-12-20).** Transformers with mean-pooling attention
(W_Q = W_K = 0) are universal in the sup norm: `UAT.Transformer.Equivariant`
proves `relu-transformer-equivariant` for uniformly continuous equivariant
targets (marked deep sets, `relu-deep-setsᵈ`), `UAT.Transformer.Positional`
proves `relu-transformer-pos` for all uniformly continuous targets with
one-hot positions, and `UAT.Link.Transformer` carries both to the compiled
`NN.Transformer` models (`transformer-equivariant-nn`, `transformer-pos-nn`).
Hypotheses: `IsArchimedean` only (plus a well-formed box `l e ≤ u e` for the
positional one, and n > 0 in the compiled link). See "As built" in §4.

**Phase 7, steps 1–10 are done (2026-12-20): general activations, and their link to the compiler.**
`UAT.Act.Base` states `Shallow-UAT σ d l u` and `DeepUAT σ d D l u`
(`ReLU-UAT d` is `Shallow-UAT relu d`), with the σ-semantics
`⟦ N ⟧ᵈ⟨ σ ⟩` of phase 3's `Deep`; `⟦⟧ᵈ⟨relu⟩` shows that `⟦ N ⟧ᵈ` is
its instance, so phase 3 is untouched. It also has the hypotheses
`ApproxReLU σ` and `NonPoly σ`, and forward differences Δₕᵏ with
linearity, translation and dilation. `UAT.Act.Layer` and
`UAT.Act.Transfer` prove the transfer: if shallow σ-networks
approximate relu on every [−R, R] (σ respecting ≈), then
`DeepReLU-UAT d D l u → DeepUAT σ d D l u` at the same depth, and so
`ReLU-UAT d l u → Shallow-UAT σ d l u` and `DeepUAT σ d (suc ⌈log₂
(suc d)⌉) l u`. `UAT.Act.ReLULike` gives `ApproxReLU σ` for σ within a
constant of relu (one unit, no range bound) and for leaky ReLU (two
units, exactly). `UAT.Act.Sigmoidal` proves `Shallow-UAT σ 1 l u`
directly for bounded σ with limits 0 and 1 (staircases, no continuity),
hence `ApproxReLU σ`. Step 9 instantiates them (below).

Step 5 (`UAT.Act.Ridge`, with `Diff`, `Sum`, `RidgeSum`, `Shallow`):
`ridge-uat : IsArchimedean → ∀ σ → Cong σ → (∀ l u → Shallow-UAT σ 1 l u) →
∀ d l u → Shallow-UAT σ d l u`, so shallow universality in dimension one
gives it in every dimension. Bernstein polynomials on boxes (phase 4) are
sums of ridge powers c·(w·x + β)ᵏ (`RS`, `RS-Bernᴮ`; the product of two
ridge powers is such a sum by polarization, `UAT.Act.Diff.polar`), and
each ridge power is approximated by the one-dimensional theorem composed
with the form. Corollaries (`UAT.Act.Shallow`): `relu-uat-all :
IsArchimedean → ∀ d l u → ReLU-UAT d l u` (phase 0's statement in
full), and `shallow-uat : ApproxReLU σ → ∀ d l u → Shallow-UAT σ d l u`
with the ReLU-like, leaky and sigmoidal instances.
`UAT.Act.Diff` also proves the facts about Δₕᵏ that step 8 needs.

Step 6 (`UAT.Act.Smooth`, with `UAT.Act.DiffEst` and the staged
`Upstream.Derivative.MeanValue`): `smooth-uat : IsArchimedean → ∀ σ →
Cong σ → SmoothNonPoly σ → ∀ d l u → Shallow-UAT σ d l u`. Smooth
activations that are neither ReLU-like nor sigmoidal (sin, exp, Gaussian)
give universal shallow networks in every dimension. `SmoothNonPoly σ`:
for every k there are b, a radius 1/[1+ r ] and a chain σ = f 0, …, f k
of derivatives (agda-reals' `IsDerivative`) on [b − 1/[1+ r ], b +
1/[1+ r ]], with f k b # 0. The k-th difference in the weight is within
ε(δR)ᵏ of (δt)ᵏ f k b on ∣t∣ ≤ R, so a scaled copy is a (k+1)-unit
network within ε·Rᵏ/∣f k b∣ of tᵏ (`mono-approx`); step 5 was
refactored so that monomials are all it needs (`ApproxPow σ`,
`pow-uat`; `ridge-uat` is the corollary through `approx-pow`).

Step 7 and step 8 (`UAT.Act.Smoothing`, `Tower`, `SmoothApprox`, `Substitute`,
`UAT.Act.Leshno`, with `Upstream.Derivative.Primitive` and `Riemann`):
`leshno : IsArchimedean → IsCauchyComplete → ∀ σ → Cong σ → (∀ l u →
IsUniformlyContinuous l u σ) → NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)`,
the constructive theorem of Leshno, Lin, Pinkus and Schocken: a σ that is
uniformly continuous on every interval gives universal shallow networks, in
every dimension, if and only if it is not a polynomial (`NonPoly σ`: for
every k some Δ[ k ] h σ x₀ # 0). The forward half `leshno-⇒` is
`UAT.Act.Smoothing.smoothing-uat`. The plan's B-spline convolution with a
Riemann integral is replaced by differences of antiderivatives (§4, "As
built, steps 7 and 8"); the one new analysis is the antiderivative of a
uniformly continuous function (`Upstream.Derivative.Primitive.antiderivative`),
which needs Cauchy completeness of the field: the only place in UAT that
does (a hypothesis, `IsCauchyComplete`). The converse `leshno-⇐ :
IsArchimedean → Shallow-UAT σ 1 0ᵖ 1ᵖ → NonPoly σ` (σ respecting ≈) was
done before steps 6 and 7, which it does not need.

Step 9 (concrete activations, `UAT.Act.{Rescale, Logistic, Piecewise, Gated,
SiLU, ELU, Softplus, ExpSmooth, SinSmooth}`), each corollary `Shallow-UAT σ d l u`
for every d, l, u (module parameters: F, L, and the structure named):
logistic, tanh, hard sigmoid (sigmoidal; `IsNaturalExp`, lattice); SiLU, GELU
(for any Φ with `SymGate`), ELU, softplus, leaky ReLU (ReLU-like or leaky); exp,
sin, cos (`smooth-nonpoly-∞`; `IsNaturalExp`, `IsTrig`). Softplus is stated for any
`IsLog` of the exponential (step 10), so it needs no completeness. Not done: Mish
and the Gaussian (§4, step 9).

Step 10 (`UAT.Link.{ActMLP, ActDeep, Activations}`, `NN.Activation`,
`Surface.Derived`): the links of phases 2 and 3 are generalised from relu to
any program activation f : `Body₁ s` (as `map₁` takes it) whose reference
semantics is an abstract σ (`sem : v ≈ x → ⟦ f ⟧ (v , tt) ≈ σ x`), in any
model with `LawfulReal` and `LawfulDeriv`: `ActMLP.Act.mlp-link` and
`mlp-universal` (from `Shallow-UAT σ d l u`), `ActDeep.Act.deep-link` and
`deep-universal` (from `DeepUAT σ d D l u`). The relu links are the instances
(`UAT.Link.MLP` and `Deep` keep their names and types; `mlp₂` and the stack
are the same terms as before). `UAT.Link.Activations` proves `sem` for the
compiler's logistic, tanh, SiLU, hard sigmoid, leaky ReLU, ELU, softplus, exp,
sin and cos, and with it `<name>-uat-mlp` (shallow, every dimension) and
`<name>-uat-deep` (⌈log₂ (d + 1)⌉ + 1 hidden layers). GELU, Mish and the Gaussian
have no program (no erf in the compiler).

**Phase 8 is done (2026-12-21): the WL converse.** The statement is
settled and type-checked in `UAT.Graph.Converse`; the necessity half
(`wl-modulus-mp`), R = 0 (`converse-0`), R > 0 given nets of the boxes
(`converse-net`, `UAT.Graph.ConverseNet`) and the grid nets
(`UAT.Graph.GridNet`) are proved, so `wl-converse` holds for every R
(§4, phase 8).

**Next steps** (all open; details in §4 and §5):
1. *The WL converse is done* (§4, phase 8): `wl-converse`
   (`UAT.Graph.GridNet`) proves `WL-Converse` for every R, with no net
   hypothesis. What could still be done: the same for the activations
   of relu-mpnn (a target within the MPNN class, not only `MP`), and
   the quantitative size of the target (§5).
2. *Open from phase 7* (§4): that a polynomial σ of degree k gives no
   universal networks at any fixed depth (step 8); Mish and the Gaussian
   (step 9); deep links at the other depths (d + 1 hidden layers) for the
   concrete activations, and GELU's program once the compiler has an erf
   (step 10).
3. *Deep sets with latent dimension N* (`UAT.Poly.Symmetric`: power sums,
   Newton's identities), and vector-valued outputs for the scalar
   theorems (§1, "Scalar outputs"; graph rounds and transformers already
   have them).
4. *Transformers with small width*: contextual mappings (Yun et al.,
   Kajitsuka and Sato) instead of mean pooling, and blocks with layer
   norm or masked attention (§4, phase 6).
5. *The spin-off* (§6).

**Phase 7 is done (planned 2026-12-19; steps 1–10 done 2026-12-20): general
activations** (§4). The full theorem of Leshno, Lin, Pinkus and Schocken, constructively: a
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
│   ├── Set              deep sets ρ (Σᵢ φ xᵢ): SetNet, ⟦_⟧ˢᵉᵗ, symmetric by
│   │                    construction, DeepSets-UAT; elements in Aᵈ
│   │                    (SetNetᵈ), and sums of blocks                   (done)
│   ├── Graph            message passing: a deep set per round and output
│   │                    coordinate over (E v w, h w), a deep-set readout;
│   │                    invariant by construction; clampˢ              (done)
│   └── Transformer      TNet: residual mean-pooling attention and residual
│                        token-wise ReLU layers, ⟦_⟧ᵗ, equivariant       (done)
├── PL                   piecewise-linear functions
│   ├── Interval         interpolation by ramps on a grid of step 1/[1+ M ];
│   │                    the error bound                                   (done)
│   ├── Lattice          Freudenthal hat functions on a grid in a box:
│   │                    support, partition of unity, the error bound    (done)
│   ├── Histogram        symmetric f ≈ ρ (Σᵢ φ xᵢ): soft counts φ, order
│   │                    statistics decoded from them (no polynomials)  (done)
│   └── Product          product hats Πᵢ hat (V (g i)) (xᵢ) on N-tuples:
│                        partition of unity, the error bound            (done)
├── ReLU
│   ├── Interval         relu-uat : ReLU-UAT 1 l u                        (done)
│   └── Box              deep ReLU networks on Πᵢ<d [lᵢ, uᵢ], depth d + 1
│                        and ⌈log₂(d+1)⌉ + 1                               (done)
├── Poly
│   ├── Bernstein        Weierstrass via Bernstein polynomials on [0, 1]ᵈ,
│   │                    with the degree from the modulus             (done)
│   ├── Ryser            Ryser's formula for the permanent; surjections
│   │                    of [N] are permutations (pigeonhole)            (done)
│   └── Symmetric        power sums, Newton's identities (later: latent N)
├── Act                  general activations                                (done)
│   ├── Base             Shallow-UAT σ, DeepUAT σ, ⟦⟧ᵈ⟨σ⟩; the hypotheses
│   │                    ApproxReLU, NonPoly; finite differences Δₕᵏ        (done)
│   ├── Layer            a relu net with each relu replaced by a shallow
│   │                    σ-net: same depth, exact semantics                (done)
│   ├── Transfer         σ-nets approximating relu ⇒ the ReLU theorems for σ,
│   │                    by layerwise error propagation                    (done)
│   ├── ReLULike         ∣σ − relu∣ ≤ C ⇒ σ(λx)/λ → relu, uniformly on A;
│   │                    leaky ReLU gives relu exactly                     (done)
│   ├── Sigmoidal        staircases: bounded σ with limits 0 and 1          (done)
│   ├── Gated            x · g x within a constant of relu (SiLU, GELU)     (done)
│   ├── Sum, RidgeSum    sums and ridge precomposition of shallow nets;
│   │                    sums of ridge powers c·(w·x + β)ᵏ                 (done)
│   ├── Ridge            monomials from ridge powers; one hidden layer,
│   │                    1-D ⇒ boxes (pow-uat, ridge-uat)                  (done)
│   ├── Shallow          relu-uat-all, shallow-uat and its instances       (done)
│   ├── Diff             differences of polynomials, polarization          (done)
│   ├── DiffEst, Smooth  σ⁽ᵏ⁾(bₖ) # 0 ⇒ xᵏ by finite differences in the weight,
│   │                    via the mean-value inequality (smooth-uat)        (done)
│   ├── Tower, Smoothing, SmoothApprox, Substitute
│   │                    continuous ⇒ smooth by differences of
│   │                    antiderivatives (smoothing-uat)                   (done)
│   ├── Leshno           NonPoly σ ⇔ shallow σ-networks are universal       (done)
│   └── Rescale, Logistic, Piecewise, SiLU, ELU, Softplus, ExpSmooth, SinSmooth
│                        logistic, tanh, hard sigmoid, SiLU, GELU, ELU,
│                        softplus, leaky ReLU, exp, sin, cos               (done)
├── Series               sums over families of indices (subsets, maps,
│                        N-tuples of vertices), sums over permutations   (done)
├── Set                  relu-deep-sets: deep sets universal for symmetric
│                        targets, elements in A                           (done)
├── SetD                 relu-deep-setsᵈ: elements in Aᵈ                 (done)
├── Graph
│   ├── Base             graphs as edge and node features, cat, relabelling,
│   │                    Invariant                                       (done)
│   ├── MPNN             relu-mpnn: MPNNs universal for message-passing
│   │                    targets                                          (done)
│   └── WL               colour refinement as a relation; MPNNs and the
│                        targets are constant on its classes             (done)
├── Transformer
│   ├── Layout           reading and writing coordinates of the residual
│   │                    stream                                           (done)
│   ├── Embed            deep nets on each token as blocks, exact         (done)
│   ├── Mark             marking a token: Σⱼ φ (xⱼ, [i = j])                (done)
│   ├── Chain            a marked deep set as a chain of blocks, exact     (done)
│   ├── Bounded          uniformly continuous ⇒ bounded on the box         (done)
│   ├── Target           Equivariant, IsUCᵗ, the marked target             (done)
│   ├── Equivariant      relu-transformer-equivariant (marked deep sets)   (done)
│   ├── Positional       relu-transformer-pos (one-hot positions)          (done)
│   └── Width            feed-forward nets padded to one hidden width      (done)
└── Link                 the only part that imports the compiler
    ├── ActMLP           shallow σ-networks as NN.MLP with any program activation (done)
    ├── ActDeep          deep σ-networks as NN.Layer stacks, any program activation (done)
    ├── MLP              UAT.Net.Shallow as NN.MLP: relu, the instance of ActMLP (done)
    ├── Deep             UAT.Net.Deep as NN.Layer stacks: relu, the instance of ActDeep (done)
    ├── Activations      logistic, tanh, SiLU, clamp, leaky ReLU, ELU, softplus, exp,
    │                    sin, cos as programs, ≈ UAT.Act.* (done)
    ├── ActRows          the link lemma row by row, for any batch shape (done)
    ├── Set              SetNet, SetNetᵈ as NN.Set models (done)
    ├── Graph            MPNN as NN.Graph models, by wide rounds (done)
    └── Transformer      TNets as NN.Transformer blocks, W_Q = W_K = 0 (done)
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
| The same for any program activation f with reference semantics σ (`ActMLP.Act`, `ActDeep.Act`), and for the compiler's logistic, tanh, SiLU, clamp, leaky ReLU, ELU, softplus, exp, sin, cos (`<name>-uat-mlp`, `<name>-uat-deep`) | `UAT.Link.{ActMLP, ActDeep, Activations}` (done) | 7 |
| `relu-uat-box`: `DeepReLU-UAT d (suc d) l u`, ReLU networks with d + 1 hidden layers are universal on boxes in every Archimedean field; (N + 1)ᵈ hats, N = K·(1 + ω n) for Σᵢ ∣uᵢ − lᵢ∣ ≤ K. `relu-uat-box-tree`: depth k + 1 whenever d < 2ᵏ; `relu-uat-box-log`: depth ⌈log₂(d+1)⌉ + 1 | `UAT.ReLU.Box` (done) | 3 |
| `bernstein`: on [0, 1]ᵈ, the Bernstein polynomial of degree m + 1 is within 1/[1+ n ] of f, for m computed from ω (n ⊗ 1), a bound M on ∣f∣ and d (error ε + 2M·W²·d/(m + 1), W = 1 + ω) | `UAT.Poly.Bernstein` (done) | 4 |
| `bernstein-box`: on every box Πᵢ [lᵢ, uᵢ], f is within 1/[1+ n ] of `Bernᴮ`, the unit-box Bernstein polynomial of f((l + K·y) ⊓ u) at y = (x − l)/K, K ≥ uᵢ − lᵢ; no lᵢ ≤ uᵢ assumed | `UAT.Poly.Bernstein` (done) | 4 |
| `histogram`: a uniformly continuous symmetric f of N elements of [l, u] is within 1/[1+ n ] of f (decodeᴴ (Σᵢ φᴴ xᵢ)), with φᴴ k y = σ k ((y − l)·S) the soft count of y ≤ l + k/S and decodeᴴ the order statistics read off the counts; latent dimension K + 1 ≈ S·(u − l), S = (1 + ω)(N + 1) | `UAT.PL.Histogram` (done) | 4 |
| `relu-deep-sets`: `DeepSets-UAT 1 N l u` for l ≤ u, deep sets ρ(Σᵢ φ xᵢ) are universal for uniformly continuous symmetric targets on [l, u]ᴺ; φ exact (one hidden layer, 2(K + 1) units), ρ by `relu-uat-box-log` on the box [0, N]ᴷ⁺¹ of soft counts (depth 1 + ⌈log₂(K + 2)⌉) | `UAT.Set` (done) | 4 |
| Every deep-sets network is symmetric (`⟦⟧ˢᵉᵗ-symmetric`) | `UAT.Net.Set` (done) | 4 |
| Deep sets for elements in Aᵈ: f ≈ Σᵥ f(v) Πᵢ Hᵥᵢ(xᵢ) (product hats), rewritten by Ryser's formula as signed sums of products Πᵢ c(xᵢ) of scalar features, each by `relu-deep-sets` | `UAT.PL.Product`, `UAT.Poly.Ryser`, `UAT.SetD` (done) | 4 |
| Deep-sets networks are `NN` models (φ on a batch of N elements, a sum over that axis, ρ), so the theorem holds for them | `UAT.Link.Set` (done) | 4 |
| MPNNs are `NN.Graph` models (φ on the n × n messages, a sum over w, ρ on the nodes; a deep-set readout), so `relu-mpnn` holds for them | `UAT.Link.Graph` (done) | 5 |
| Deep sets with latent dimension N (power sums, Newton's identities) | `UAT.Poly.Symmetric` | later |
| `Shallow-UAT σ d l u` and `DeepUAT σ d D l u`: the ReLU statements with σ in place of relu (`ReLU-UAT d = Shallow-UAT relu d`) | `UAT.Act.Base` (done) | 7 |
| Transfer: if shallow σ-networks approximate relu on every interval (`ApproxReLU σ`) and σ respects ≈, then `deep-transfer`: `DeepReLU-UAT d D ⇒ DeepUAT σ d D` (same depth, widths times the approximant's), `shallow-transfer`: `ReLU-UAT d ⇒ Shallow-UAT σ d`, and `deep-uat-log`; conversely `approxReLU`: `Shallow-UAT σ 1` on every interval gives `ApproxReLU σ` | `UAT.Act.Layer`, `UAT.Act.Transfer` (done) | 7 |
| ReLU-like σ (∣σ x − relu x∣ ≤ C for all x: softplus, SiLU, GELU, ELU, Mish): σ(λx)/λ is within C/λ of relu everywhere (`relu-like-approx`); leaky ReLU gives relu exactly (`leaky-approx`); with Transfer, `relu-like-shallow-1`, `relu-like-deep-log` and the leaky versions | `UAT.Act.ReLULike` (done) | 7 |
| Sigmoidal σ (bounded, within 1/[1+ n ] of 0 below −Yₙ and of 1 above Yₙ; no continuity needed): `sigmoidal-uat`: `Shallow-UAT σ 1 l u` by staircases (Cybenko's and Hornik's activations, Heaviside, hard sigmoid), and `sigmoidal-approx : ApproxReLU σ` | `UAT.Act.Sigmoidal` (done) | 7 |
| Ridge: xᵅ = (1/k!) Σ_{β≤α} (−1)^{∣α−β∣} C(α,β) (β·x)ᵏ for ∣α∣ = k; with Bernstein on boxes, `Shallow-UAT σ 1 ⇒ Shallow-UAT σ d` for every d; so `ReLU-UAT d` for every d | `UAT.Act.Ridge`, `UAT.Act.Shallow` (done) | 7 |
| Leshno et al., constructive: for σ uniformly continuous on intervals, `NonPoly σ ⇔ ∀ d l u → Shallow-UAT σ d l u`, where `NonPoly σ` = for every k, some x₀ and h with Δₕᵏσ(x₀) # 0 (the forward half needs `IsCauchyComplete`) | `UAT.Act.Leshno` (done) | 7 |
| `relu-mpnn`: `MPNN-UAT c n lE uE d l u`, MPNNs are universal for message-passing targets (R rounds of symmetric uniformly continuous updates of (E v w, h w)_{w<n}, a symmetric readout) on n-node graphs with features in boxes, with R rounds | `UAT.Graph.MPNN` (done) | 5 |
| `⟦⟧ᵍ-wl`, `mp-wl`: MPNNs and message-passing targets with R rounds are constant on R-round colour-refinement classes (exact, relational) | `UAT.Graph.WL` (done) | 5 |
| `WL-Converse c n lE uE d l u R`: every F with `WLModulus … R F` (a modulus ω: graphs in the boxes that agree up to 1/[1+ ω m ] after R rounds, with every comparison of features "within δ", have targets within 1/[1+ m ]) is within 1/[1+ m ] of a message-passing target with R rounds, on the boxes, for every m | `UAT.Graph.Converse` (statement; `wl-modulus-mp`: every message-passing target has a modulus; `modulus-wl`: a modulus gives constancy on exact classes; `converse-0`: R = 0) | 8 |
| `converse-net`: `WL-Converse` for R = suc R′, given `Net` δ for every δ = 1/[1+ k ] (reference graphs in the boxes with a layout of their nodes, and every graph in the boxes within δ of one, in a double negation); the target is R′ + 1 rounds of matching distances to the reference nodes and a readout max over the reference graphs of F a − Λ · D_a | `UAT.Graph.ConverseNet` (done; with `UAT.Graph.{Perm, Match, Ref, RefRounds, RefMP}`) | 8 |
| `wl-converse`: `WL-Converse c n lE uE d l u R` for every R, from `IsArchimedean`, lE ≤ uE and l ≤ u; the grid `Net` of every mesh 1/[1+ k ] (reference graphs: base-(K + 1) digits on a grid of the boxes, the layout idx a u = a·n + u with division and remainder proved without `NonZero`) | `UAT.Graph.GridNet` (with `UAT.Graph.{Digits, GridArr}`) | 8 (done) |
| Transformers (mean-pooling attention, Q = K = 0) are universal in the sup norm for uniformly continuous equivariant sequence-to-sequence targets (fixed length n); with positional encodings, for all such targets | `UAT.Transformer.{Equivariant, Positional}` (done: `relu-transformer-equivariant`, `relu-transformer-pos`) | 6 |
| The same for the compiled `NN.Transformer` models | `UAT.Link.Transformer` (done: `transformer-equivariant-nn`, `transformer-pos-nn`) | 6 |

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

**Phase 4: polynomials and deep sets.** `UAT.Poly.Bernstein`,
`UAT.PL.Histogram`, `UAT.Net.Set`, `UAT.Set` (steps 1–4 done
2026-12-19); `UAT.Series`, `UAT.PL.Product`, `UAT.Poly.Ryser`,
`UAT.SetD` (step 5 done 2026-12-20); `UAT.Link.Set` (step 6, done 2026-12-20).
- Elements in A first: soft histograms (plan change, step 3). Done.
- Elements in Aᵈ next (step 5): products over the set and Ryser's
  formula (plan change: no decoder exists for d ≥ 2). Done.
- The link to the compiler last (step 6), once NN has the model. Done.

The steps:
1. *`UAT.Poly.Bernstein` (done).* Directly on the unit box [0, 1]ᵈ,
   with no separate 1-D theorem first. *Plan changes:*
   - The basis is defined by de Casteljau's recursion,
     b (n+1) k = (1 − y)·b n k + y·b n (k − 1), so no binomial
     coefficients appear. One lemma (`S-step`) gives every moment:
     Σₖ bₙₖ = 1, Σₖ k·bₙₖ = n·y, Σₖ k²·bₙₖ = (n² − n)·y² + n·y, hence
     the variance Σₖ (k·h − y)²·bₙₖ = h·y·(1 − y) for n·h = 1.
   - The box basis is the product Πᵢ b n vᵢ xᵢ, summed by
     `PL.Lattice`'s `Σᵛ`. Its variance is Σᵢ h·xᵢ(1 − xᵢ) ≤ d·h.
   - The error is bounded without splitting the sum into near and far
     vertices. Every vertex satisfies
     ∣f x − f (v·h)∣ ≤ ε + 2M·W²·Σᵢ(vᵢh − xᵢ)², by a ¬¬ split on whether
     x and v·h are δ-close (W·δ = 1). Summing against the basis gives
     ε + 2M·W²·d·h.
   - `bounded`: a uniformly continuous f on [0, 1]ᵈ is bounded, by a
     chain from 0 to z in 1 + ω 0 steps.
2. *General boxes (done).* For f on Πᵢ [lᵢ, uᵢ], take K ∈ ℕ with
   uᵢ − lᵢ ≤ K and g(y) = f((l + K·y) ⊓ u) on [0, 1]ᵈ. Clamping is
   nonexpansive, so g has the modulus ω n ⊗ (K − 1), and
   Bern g ((x − l)/K) is a polynomial in x (`Bernᴮ`, `bernstein-box`).
   Nothing divides by uᵢ − lᵢ, so degenerate boxes need no case.
   *Plan change:* g lands in the box only if lᵢ ≤ uᵢ, which is not
   assumed. Each x of the box gives it, so the unit-box theorem is split
   (`bernstein′`): the degree is computed from ω alone, and the
   estimate `Est` is an argument of the bound, supplied at x.
3. *`UAT.PL.Histogram` (done).* *Plan change (2026-12-19):* the power-sum
   route (latent dimension N) needs Newton's identities, coefficient
   extraction by finite differences, multisets of grid vertices with a
   symmetry argument, and rewriting high power sums through p₁, …, p_N:
   several times the work. Instead, soft histograms:
   - φ k y = σ k (z y), z y = (y − l)·S, where σ k w = clamp₀¹(k + 1 − w)
     is the soft indicator of w ≤ k. Σᵢ φ k xᵢ is a soft count of the
     xᵢ ≤ t k on the grid t k = l + k/S. Each φ k is exactly a ReLU
     network (two ramps).
   - decode C j = (l + (1/S)·Σₖ σ j (C k)) ⊓ u. For a sorted list s of
     naturals, Σₖ σ j (Cnt k s) = s j (`ostat`): the k with at most j
     entries ≤ k are those below s j.
   - The proof quantises x to grid points m under ¬¬ (`cells`), sorts m
     with stdlib's verified sort on ℕ lists (`Symmetric` is stated with
     stdlib's `_↭_`), and compares histograms: each element moves one
     soft count by at most 1, so the histograms of x and m differ by at
     most N in ℓ¹ and the decoded points by N/S. Error: two moduli at
     1/[1+ n ⊗ 1 ], with S = 1 + ω (n ⊗ 1) ⊗ N.
   - The latent dimension is K + 1 ≈ S·(u − l), growing with precision.
     Latent dimension N (power sums) moves to "Later"; it becomes cheap
     once phase 7 has finite differences and Newton's identities.
4. *`UAT.Net.Set`, `UAT.Set` (done).*
   - `UAT.Net.Set`: `SetNet Dφ` holds the latent dimension K, φ :
     `Deep 1 Dφ K` and ρ : `Deep K Dρ 1`, with
     ⟦ net ⟧ˢᵉᵗ N x = ρ (Σᵢ<N φ (x i)). `⟦⟧ˢᵉᵗ-symmetric`: every such
     network is `Symmetric N` (a sum over a list respects `_↭_`).
     `DeepSets-UAT Dφ N l u` is `Universal` for the symmetric uniformly
     continuous targets.
   - φ is exact: clamp₀¹ w = relu w − relu (w − 1) (`rampᵈ`, from the
     staged `x-[x-y]⊔0` and `[x⊔0-c]⊔0`), and the K + 1 ramps sit
     side by side (`UAT.Net.Deep.stackᵈ`).
   - ρ approximates g = f ∘ decode on the box [0, N]ᴷ⁺¹ of soft counts
     (each count is a sum of N values in [0, 1]). When every count
     moves by δ, each decoded point moves by at most h·(K + 1)·δ ≤
     (K + 1)·δ (σ j and ⊓ u are nonexpansive), so g has the modulus
     ω m ⊗ K. Errors: 1/[1+ n ⊗ 1 ] from `histogram` and from
     `relu-uat-box-log`.
   - *Plan change:* `l ≤ u` is a hypothesis. decode lands in [l, u]ᴺ
     only then, and g needs a modulus on all of its box before any x
     is given (`bernstein-box` avoided this because its estimate is
     used only at x; `relu-uat-box` takes the modulus whole). For
     N ≥ 1 the box is empty otherwise, so nothing is lost classically.
5. *Elements in Aᵈ (done 2026-12-20; how it went is after the plan).*
   *Plan change (2026-12-19): no decoder exists for d ≥ 2.* The plan
   was lexicographic histograms: soft orthant counts, then the j-th
   point in lexicographic order read off their cumulative sums, as in
   step 3. That fails:
   - *Counterexample (d = 2, N = 2).* Let a lie on a column boundary,
     so its mass splits between cells (m₁, 5) and (m₁ + 1, 5). Let b
     lie in cell (m₁, 9), between those two cells in lexicographic
     order. The decoder then returns two points whose second
     coordinate is 7, while the true values are 5 and 9. The error can
     reach u − l.
   - *No route of this kind can work.* The proof of step 3 compares
     decode (hist x) with an ordering of x. So the continuous map
     decode ∘ hist would be within δ of some ordering of every x. On
     the configurations whose points are more than 3δ apart, that
     ordering is then locally constant. But for d ≥ 2, two such
     points can be moved around each other and back to the start,
     with their labels swapped. In topological terms, the ordered
     configuration space is a connected N!-sheeted cover of the
     unordered one, so it has no section. Step 3 works only because A
     is ordered.
   So ρ must use f's symmetry itself, as power sums do. The route,
   with every constant explicit:
   1. *`UAT.PL.Product`: product hats.* Let H_w, for w on a grid in
      [l, u]ᵈ, be `UAT.PL.Lattice`'s hats, a partition of unity that is
      exact as ReLU networks. Over N-tuples v of grid points, the
      products Πᵢ H_vᵢ(xᵢ) are again nonnegative and sum to 1, and a
      nonzero term has every xᵢ within h of vᵢ. So
      T x = Σᵥ f(v)·Πᵢ H_vᵢ(xᵢ) is within ε of f, by the argument of
      `PL.Lattice.bound`, and T is symmetric when f is. The sums over
      N-tuples are nested `Σᵛ`, one element at a time.
   2. *`UAT.Poly.Ryser`: Ryser's formula,*
      Σ_{S ⊆ [N]} (−1)^(N − ∣S∣) Πᵢ (Σ_{j ∈ S} Yᵢⱼ) = Σ_{π bijective} Πᵢ Yᵢ,πᵢ.
      Subsets are {0, 1}-vectors, and products of sums expand to sums
      over functions g : [N] → [N]. Inclusion–exclusion keeps the
      surjective g, which are the bijections (pigeonhole on `Fin`).
      With Yᵢⱼ = H_vⱼ(xᵢ) and f symmetric (reindex the tuple by π):
      T x = (1/N!)·Σᵥ f(v)·Σ_S (−1)^(N − ∣S∣)·Πᵢ c_{v,S}(xᵢ), with
      c_{v,S}(y) = Σ_{j ∈ S} H_vⱼ(y) ∈ [0, N]. It is pure algebra, so
      it is a candidate for agda-reals or the stdlib.
   3. *`UAT.SetD`: the networks.* Πᵢ c(xᵢ) is a symmetric, uniformly
      continuous function of N scalars in [0, N] (modulus from
      ∣Πc − Πc′∣ ≤ N·N^(N−1)·max∣cᵢ − c′ᵢ∣), so `relu-deep-sets`
      approximates it to any ε′. The features are c_{v,S} (exact)
      followed by the scalar features (exact). ρ is the signed sum of
      the scalar readouts, so its error is ε′ times the total
      coefficient mass ≤ M·∣grid∣ᴺ·2ᴺ/N!, which is fixed before ε′ is
      chosen. This needs a composition of `Deep` networks and a
      block-diagonal sum of many readouts (`diag`, iterated).
   - *Latent dimension.* It is exponential, about ∣grid∣ᴺ·2ᴺ scalar
     blocks: this is an existence proof. Power sums (`UAT.Poly.Symmetric`,
     "Later") would give a polynomial latent dimension, but they need
     the generation theorem for multisymmetric functions.
   - *Risks.* Sums over N-tuples of grid points, and reindexing them by
     a permutation (`Σ-swap`, applied along a list permutation). The
     index bookkeeping of (v, S) blocks in φ and ρ.

   *As built (2026-12-20).* Plan changes, all simplifications:
   - *No reindexing of sums by a permutation.* The interpolation bound
     is proved for W g V x = Πᵢ hat (V (g i)) (xᵢ) for every permutation
     g at once (`PL.Product.bound-W`): the factors grouped by the value
     of g (staged `Π-fiber`) are one hat each, so Σ_V W g V x = 1, and
     f (pt ∘ V) ≈ f (pt ∘ V ∘ g) by symmetry is used only at the vertices
     near x. Then Ryser's right-hand side Σ_g ε g · X g is a sum of
     interpolants, each within ε of f x.
   - *1/N! is c⁻¹, c = Σ_g ε g.* Counting permutations is not needed:
     c ≥ ε id = 1 (`Σᶠ-single≤`), so c is invertible, and R = c⁻¹·Σ_g ε g·X g
     is a weighted mean of the X g.
   - *Symmetry is stated with permutations of [N]* (`Symmetricᵀ`, via
     `IsPerm`: an inverse on [N]) rather than with lists; deep-sets
     networks satisfy it by `Σ-perm`. The ¬¬-free pigeonhole step
     (`Ryser.perm`: a surjection of [N] has an injective section, which
     is onto by stdlib's `pigeonhole` on `Fin`) gives the inverse.
   - *Sums over families* (`UAT.Series`): one `IsSum` record (congruent
     on a domain, linear, monotone, ∣Σ∣ ≤ Σ∣∣) and one recursion `Σᶠ`
     give subsets {0, 1}ᴺ, maps [N] → [N], vertices and N-tuples of
     vertices, with `Σ-Π` (sum of products = product of sums) and
     `Σᶠ-swap`. Networks mirror them (`Net.Set.Σᶠᵇ`).
   - *One product network.* Every (V, s) block shares net′, the deep
     set for Πᵢ zᵢ on [0, N]ᴺ (`prod-uc` from the staged `Π-lip`;
     `prod-symmetric`). Its features are c_{V,s} ▷ φ′ (`Net.Deep._▷_`,
     composition, with φ′'s first layer absorbing c's output layer), so
     every block has the same φ depth and ρ depth, and the blocks add
     up by `⊕ᵇ` (φ side by side, readouts added).
   - *No hypothesis l ≤ u.* Each element x i of the tuple puts the
     clamped vertices in the box (`Lattice.Hats.pt∈`), and the grid
     choice is shared with the box theorem (`ReLU.Box.reach`).
   - *Size.* `UAT.SetD` checks in 8.4 s, the slowest UAT module. 15
     new staged lemmas (44 in all): finite products `Π[<_]_` with their
     algebra, `Π-fiber`, `Π-∣∣≤`, `Π-lip`, and `δ-refl`, `δ-≢`,
     `Σ-single≤` (`Upstream.Series.Base`). Ryser's formula is pure
     algebra over a commutative ring, a proposal rather than staged.
6. *`UAT.Link.Set` (done 2026-12-20, with `NN.Set`; PLAN.md §4,
   "Set, graph and attention models", steps 1–3).* NN's deep-sets
   model is the φ stack on a batch of N elements, a sum over the batch
   axis, then the ρ stack. φ runs on N rows, so the link needs phase 3's
   `fwd-link` row by row, over stacks of dense layers on any batch shape
   (`NN.Stack`). Then every `SetNet` and `SetNetᵈ` is an `NN.Set` model
   with the same semantics, and `relu-deep-sets` and `relu-deep-setsᵈ`
   hold for it.
   As built: `UAT.Link.ActRows` (`module Rows`, the link lemma row by
   row, generic in the dense family; `UAT.Link.ActDeep` is its
   instance at one row, all old names kept) and `UAT.Link.Set`:
   `setnet-link : ⟦ model (netˡ N net) ⟧ (fromTuple N d X , paramsˢ N net) (zero , zero) ≈ ⟦ net ⟧ˢᵉᵗᵈ N X`,
   `relu-deep-setsᵈ-nn : ∀ d N l u → DeepSetsᵈ-NN d (suc ⌈log₂ (suc d)⌉ + 1) N l u` and
   `relu-deep-sets-nn : ∀ N l u → l ≤ u → DeepSets-NN 1 N l u`, the
   models being `SetModel N d Dφ` (latent width, ρ's hidden widths and
   all parameters) with `⟦_⟧ᴹ`.

**Phase 5: graphs.** *Done 2026-12-20.* By deep sets at each node and
at the readout; it needed phase 4, step 5, since after one round node
states are vectors and the messages are multisets in Aᶜ⁺ᵈ. The plan
changed when the statement was settled:
- *Targets are message-passing targets, not "constant on 1-WL
  classes".* The planned statement needed colours of real features
  (refinement on quantised features, with a class of targets that
  must not depend on the grid). Instead a target is given by its
  rounds: G_r symmetric and uniformly continuous on the messages, and
  a readout; that is refinement with continuous, not necessarily
  injective, hashes. Refinement itself is a relation with exact
  equality of features, so no grid enters anywhere. The relation to
  "constant on refinement classes" is the expressivity bound (proved)
  and its converse (open, §5).
- *Edge features, not a Boolean adjacency.* A graph is E v w ∈ Aᶜ for
  all pairs; the adjacency with a self bit is the case c = 2, and a
  sum over all w of φ (E v w, h w) is then a neighbour sum, a global
  sum and a self term (an adjacency matmul). Every node aggregates
  over n elements, so neighbourhoods of different sizes need no
  padding, and the deep-sets theorem for fixed N applies.
- *Rounds are wide deep sets with clamping.* Each output coordinate of
  a round is its own deep set (`relu-deep-setsᵈ` is scalar), and its
  output is clamped into the next state box (two ReLU layers), so the
  next round's deep sets are evaluated where they are accurate. The
  proof (`robust`) carries input errors through the rounds: half of
  each round's budget to the deep sets, half to G's modulus.

As built:
1. *`UAT.Graph.Base`.* Edges, `cat` (an edge feature next to a node
   state, with `cat-ind` for pointwise facts), boxes of edges,
   relabelling, `Invariant`, and `IsUniformlyContinuousᵀᵛ` (maps to Aᵏ
   with one modulus).
2. *`UAT.Net.Graph`.* `MPNN c d`, `step`, `⟦_⟧ᵍ`, congruence,
   `⟦⟧ᵍ-invariant`, `clampˢ`.
3. *`UAT.Graph.MPNN`.* `MP`, `⟦_⟧ᵐᵖ`, `MPNN-UAT`, `relu-mpnn`.
4. *`UAT.Graph.WL`.* `WL`, `WLᴳ`, `WL-step` (a network round turns
   agreement after r + 1 rounds into agreement of the new states after
   r), `⟦⟧ᵍ-wl`, `mp-wl` (by density: `relu-mpnn` gives MPNNs with the
   same number of rounds; `Within-all⇒≈`).

Staged: `∣x-clamp∣≤`, `∣-∣-tri`, `Within-all⇒≈` (47 in all). Slowest
new module `UAT.Graph.MPNN`, 2.2 s.

5. *`UAT.Link.Graph` (done 2026-12-20, with `NN.Graph`; PLAN.md §4,
   "Set, graph and attention models", steps 4–5).* NN's round takes
   edge features E over n × n and states over n. φ runs on the batch
   of n × n messages; its first layer is split as W_E·E + W_h·h, so it
   needs no concatenation. A sum over w follows, then ρ with k outputs
   on the n nodes. A round of `MPNN` has a deep set per output
   coordinate, each with its own K and Dρ. A new wide network in
   `UAT.Net.Graph` makes them one: φ₀ ∥ … ∥ φₖ₋₁, and the ρⱼ padded to
   one depth (`padᵈ`) and put side by side (`diag`). Then every `MPNN`
   is an `NN.Graph` model with the same semantics, and `relu-mpnn`
   holds for it.
   As built: `UAT.Net.Graph` has `WideNet m k Dφ`, `widen`/`toWideNet`
   (with `⟦toWideNet⟧`: coordinate j < k is the j-th deep set),
   `MPNNʷ`, `toWide` and `⟦toWide⟧ : ⟦ toWide g ⟧ʷᵍ n E h ≈ ⟦ g ⟧ᵍ n E h`.
   `UAT.Link.Graph`: `graph-link` (round by round, `split-link` for the
   split first layer, the sum over w by `NN.Aggregate`),
   `⟦⟧ᴳ-link : ⟦ n ⟧ᴳ g E h ≈ ⟦ g ⟧ʷᵍ n E h`, and
   `relu-mpnn-nn : ∀ c n lE uE d l u → MPNN-NN c n lE uE d l u` with
   the round count preserved.

**Phase 6: transformers (planned 2026-12-20; done 2026-12-20, see "As built" below).** NN has attention now
(`NN.Attention`, `NN.Transformer`; entry laws `NN.Attention.Entry.attn-entry`,
`A-sum`; block equivariance `NN.Transformer.Equivariance.block-rowEq₂`).

*Route (decided 2026-12-20): not Yun et al.'s.* Their theorem is density in
Lᵖ: the quantisation is a step function, which no continuous network
approximates uniformly near the steps. We have no integrals, and every
other theorem here is uniform. So phase 6 proves the **uniform** theorem by
a different, simpler route, and attention is used as **mean pooling**: with
W_Q = W_K = 0 every score is 0, the softmax weights of a row are all equal,
and `A-sum` makes them 1/n *exactly* (no limit, no ties, no exp(0) = 1
law needed). A transformer then contains every equivariant deep set:
- *Equivariant targets.* f : (Aᵈ⁰)ⁿ → (Aᵈ¹)ⁿ, uniformly continuous on the
  box, with f (X ∘ π) ≈ f X ∘ π. Mark token i: F (Z) = Σⱼ mⱼ · fⱼ (X) on
  zⱼ = (xⱼ, mⱼ) ∈ Aᵈ⁰ × [0, 1] is symmetric in the zⱼ, uniformly continuous
  on the box, and f_i X = F ((xⱼ, [j = i]))ⱼ. Per output coordinate,
  `relu-deep-setsᵈ` (d = d₀ + 1) gives F ≈ ρ (Σⱼ φ zⱼ), so
  f_i X ≈ ρ (Σⱼ φ (xⱼ, 0) + φ (x_i, 1) − φ (x_i, 0)).
- *A transformer computes that exactly.* Each token-wise ReLU layer is one
  block with V = O = 0 (attention adds 0) and a feed-forward network that
  writes relu (W x + b) into fresh coordinates of the residual stream; the
  last affine map folds into the last W₂, b₂. One block with Q = K = 0, V
  reading the φ (x, 0) coordinates and O writing into fresh ones adds
  (1/n) Σⱼ φ (xⱼ, 0) to every token; ρ absorbs the factor n. The model
  dimension, heads, width and depth are chosen large enough for every
  block (unused parameters 0).
- *Positional encodings are a corollary.* For any uniformly continuous
  F : (Aᵈ⁰)ⁿ → (Aᵈ¹)ⁿ, pad each token with n coordinates and let the
  positional encoding put eᵢ there. On tokens zⱼ = (xⱼ, pⱼ) the target
  f̃_i Z = Σₖ (p_i)ₖ · Fₖ (Σⱼ pⱼ ⊗ xⱼ) is equivariant and uniformly
  continuous on the box (p ∈ [0, 1]ⁿ), and on one-hot p it is F_i X. So the
  equivariant theorem at d₀ + n gives the positional one.

What this shows and does not: transformers are universal in the sup norm
on boxes, for equivariant targets without positional encodings and for all
targets with them; the construction uses attention only as an average
(Kajitsuka and Sato's and Yun et al.'s constructions use it for contextual
mappings, with far smaller width). Widths are existence-proof sized, as in
`UAT.SetD`. Masked attention and layer norm are not used.

Steps, in order:
1. *`UAT.Net.Transformer`* (pure; no NN imports). The mathematical model:
   tokens in Aᴰ, a block is a residual mean-pooling attention (matrices V,
   O; output (1/n) Σⱼ O V xⱼ added to every token) then a residual one-
   hidden-layer ReLU network on each token; `TNet D n` a list of blocks,
   `⟦_⟧ᵗ`, pad and projection of coordinates. Lemmas: a block with V = O = 0
   is the token-wise residual ReLU layer; a block with zero feed-forward is
   the mean; the semantics is equivariant (`⟦⟧ᵗ-equivariant`, by
   `UAT.Series.Σ-perm`).
2. *Deep nets and deep sets as TNets* (`UAT.Transformer.Embed`). Every
   `Deep m D k` net on each token, written into fresh coordinates, is a
   TNet of D blocks (`deep-tnet`, exact: ≈ on the coordinates, the input
   kept); every `SetNetᵈ` (and the marked form above, one per output
   coordinate) is a TNet (`setnet-tnet`, exact). Reuse `UAT.Net.Set`'s
   block combinators and `UAT.Link.Graph`'s widening idea where they fit.
3. *`UAT.Transformer.Equivariant`.* The statements `Equivariant n f` and
   `Transformer-UAT d₀ d₁ n l u` (for every ε, a TNet with
   ∣proj (⟦ net ⟧ᵗ (pad X)) i c − f X i c∣ ≤ ε on the box) and the theorem
   `relu-transformer-equivariant` by the marking argument and
   `relu-deep-setsᵈ`. Uniform continuity and boundedness of F from f's.
4. *`UAT.Transformer.Positional`.* `PosTransformer-UAT` (a TNet after a
   positional encoding P : n × D, added) and `relu-transformer-pos` from
   step 3 by the one-hot argument above.
5. *`UAT.Link.Transformer`.* `NN.Transformer.blocks` and `transformer` with
   W_Q = W_K = 0 compute `⟦_⟧ᵗ`: the softmax weights of a constant score
   row are equal (congruence), so 1/n by `A-sum`; then `mix-entry`,
   `out-entry` and `UAT.Link.ActRows` for the feed-forward part. Gives
   `transformer-equivariant-nn` and `transformer-pos-nn` for the compiled
   models (with fixed padding and projection, as `padᵈ` in UAT.Link.Graph).
6. Docs: §0, §2, §3, the README rows; PLAN.md's work log (done 2026-12-21).

*As built (2026-12-20).* Modules: `UAT.Net.Transformer` (`Block`, `TNet`,
`⟦_⟧ᵗ`, `Mean`, `padᵗ`/`projᵗ`, `⟦⟧ᵗ-equivariant`), `UAT.Transformer.{Layout,
Embed, Mark, Chain, Bounded, Target, Equivariant, Positional, Width}`,
`UAT.Link.Transformer`. Main statements:
- `relu-transformer-equivariant : IsArchimedean → ∀ n d₀ d₁ l u f →
  Equivariant n d₁ f → IsUCᵗ n d₀ d₁ l u f → ∀ m → Σ D, Σ net : TNet D,
  ∀ μ → Mean n μ → ∀ X ∈ box, ∀ i<n, c<d₁ → ∣ projᵗ d₀ (⟦ net ⟧ᵗ μ n (padᵗ d₀ X)) i c − f X i c ∣ ≤ 1/[1+ m ]`
  (the network works for every μ with n·μ ≈ 1, so for the exact mean).
- `relu-transformer-pos : IsArchimedean → ∀ n d₀ d₁ l u F → (∀ e<d₀, l e ≤ u e) →
  IsUCᵗ n d₀ d₁ l u F → ∀ m → …` on `padᵗ (d₀ + n) (posEnc d₀ X)`.
- `transformer-equivariant-nn`, `transformer-pos-nn`: the same for the compiled
  models, with the existential `(D, L, w, θ)` (model dimension, blocks, hidden
  width, parameters), readout at `toℕ e ≡ d₀ + c` (resp. `(d₀ + n) + c`).
Deviations from the plan:
- *Per-coordinate chains.* Each output coordinate gets its own chain of
  fresh coordinates (frontier layout, `UAT.Transformer.Layout`/`Chain`); the
  final model dimension is the frontier.
- *Per-coordinate moduli.* `IsUCᵗ` carries a modulus `ω c m` per output
  coordinate c < d₁, and `Equivariant` is only required for c < d₁.
- *Boundedness.* The marking argument needs F bounded on the box; this is
  derived from uniform continuity and Archimedes by a Bernstein-style chain
  (`UAT.Transformer.Bounded`), so there is no extra hypothesis.
- *Positional clamp.* The positional target is evaluated at
  `clampT l u (mixT …)`, which needs the well-formed box hypothesis `wf`.
- *Link.* H = 1 and key width k = suc D (so the softmax normaliser is
  apart from 0); all scores are 0, so every weight is `μ₀ n k = e₀ ÷ T₀`, and
  `Mean-μ₀` needs n > 0. Hidden widths of the blocks are padded to a common
  w (`UAT.Transformer.Width`, `padNet-≈`).

**Phase 7: general activations (planned 2026-12-19; steps 1–10 done 2026-12-20).** The goal is the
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

As built, steps 1–4 (*done 2026-12-20*):
1. *`UAT.Act.Base`.* `Shallow-UAT`, `DeepUAT`, `⟦_⟧ᵈ⟨_⟩` (`⟦⟧ᵈ⟨relu⟩ :
   ⟦ N ⟧ᵈ⟨ relu ⟩ x ≡ ⟦ N ⟧ᵈ x`; `DeepReLU⇒DeepUAT`, `DeepUAT⇒DeepReLU`),
   `toShallow` and `Shallow-UAT⇔DeepUAT σ d 1` (so the shallow transfer
   is a corollary of the deep one), `ApproxReLU σ` (R : ℕ), `NonPoly σ`,
   and Δ, Δ[ k ] with congruence, linearity, `Δ[]-translate`,
   `Δ[]-dilate` and `Δ[]-const`. Translation and dilation need the
   function to respect ≈ (`Cong f`), since Δ compares f at x + h and x.
   Changed from the plan: "Δₕᵏ of a polynomial of degree < k is 0" and
   "Σ ∣coefficients∣ = 2ᵏ" are not here. They need the binomial
   expansion of Δ[ k ], and only step 8 uses them, so they go there.
2. *`UAT.Act.Layer` and `UAT.Act.Transfer`.* Proved for deep networks
   (the shallow case is `fromShallow`/`toShallow`). `Layer.tr P N`
   turns a relu network into a σ-network of the same depth, exactly
   equal to N with relu replaced by `ap`, the approximant as a function
   (`tr-sem`); the blocks of units are built by recursion with `stack`
   and `diagAff`, so there is no division or remainder on indices.
   `Transfer.err` bounds the replacement error layer by layer:
   `ρ A` (the sum of all ∣weights∣, at least each row's ℓ¹ norm) is the
   Lipschitz constant of a layer and `pre N S` (a sum over layers of
   ρ A · S + β A, with S + 1 for the next layer) the range R the
   approximant must cover; `Lip N` and `Cst N` give the error
   `Lip N · δ + Cst N · ε`, which is `Cst N · ε` at δ = 0. R and a bound
   on `Cst N` are natural numbers (Archimedean), chosen after N and
   before the approximant. Changed from the plan: the hypothesis `Cong σ`
   (σ respects ≈) is needed here and nowhere else; the shallow transfer
   is a corollary, not a separate proof; `approxReLU` (the converse,
   `Shallow-UAT σ 1` on every interval ⇒ `ApproxReLU σ`) is here too.
3. *`UAT.Act.ReLULike`.* `relu-like-approx` and `leaky-approx` give
   `ApproxReLU σ`; universality is then `Transfer`'s. For ReLU-like σ
   one unit σ(Λ t)/Λ suffices for every t, with Λ = 1 + (n ⊗ K) for a
   natural K ≥ C, so no range R is used (and no `Cong σ`). Leaky ReLU
   `σ x ≈ α x + (1 − α) relu x` with (1 − α²) # 0 has relu t = κ (σ t +
   α σ (−t)), κ = (1 − α²)⁻¹: two units, no error. Corollaries:
   `relu-like-shallow-1` (every interval, one layer, from phase 1),
   `relu-like-deep-log` (every d), and the leaky versions.
4. *`UAT.Act.Sigmoidal`.* The record `Sigmoidal σ` (bound B, modulus
   Y). The staircase uses units σ(Λ(2(x − tₖ) − h)), not
   σ(λ(x − tₖ − h/2)), so no halving is needed; the neighbouring-value
   bound is for every k (all grid points are clamped into the box), and
   the error is (B + 2) ε_f with ε_σ = 1/[1+ N ] (N = the number of
   grid cells). `sigmoidal-uat` does not go through Transfer;
   `sigmoidal-approx` gives `ApproxReLU σ`, and Transfer then gives the
   deep and shallow theorems for σ. No instance (logistic, tanh) is
   proved here: see step 9.

Staged: `*1/[1+]-⊗≤`, `[-x]⊔0`, `[c*x]⊔0`, `Σ-const`, `Σ-bound-const`
(52 in all). Slowest new module `UAT.Act.Sigmoidal`, 3.1 s.

As built, step 5 and the converse of step 8 (*done 2026-12-20*); the plan
text of items 5 and 8 below stays as the statement of intent:
5. *`UAT.Act.Ridge`* (with `Diff`, `Sum`, `RidgeSum`, `Shallow`). Changed
   from the plan: no monomial expansion at all. `RS d f` (`RidgeSum`) is
   an inductive predicate, "f is pointwise a finite sum of ridge powers
   c·(w·x + β)ᵏ", closed under sums, scalars and products. The product of
   two ridge powers is a sum of ridge powers by polarization,
   n!·sᵖ·tᵠ = Σ_b Σ_c Sg p b · Sg q c · (b·s + c·t)ⁿ (n = p + q), whose
   proof is Δ[ p ] s (Δ[ q ] t xⁿ) at 0 = n!·sᵖ·tᵠ (`Diff.polar-Δ`) and the
   expansion Δ[ k ] h f x = Σⱼ Sg k j · f (x + j h) (`Diff.Δ[]-expand`),
   with Sg k j = (−1)^(k−j) C(k, j) by Pascal's rule, so no binomial
   theorem is used. The univariate theory has no coefficient lists: `Lt r f`
   (degree < r, Horner form: zero, c + x·g, sums, scalars); Δ lowers the
   degree; Δ[ k ] kills degree < k and takes xᵏ to k!·hᵏ; Δ h xⁿ⁺¹ =
   (n+1)·h·xⁿ + (degree < n). Bernstein polynomials are ridge sums by
   induction on de Casteljau's recursion (`RS-b`, `RS-Bᵈ`, `RS-Σᵛ`,
   `RS-Bernᴮ`). `Ridge.approx-ridge` approximates c·(w·x + β)ᵏ: R is a
   natural bound for the form on the box (`Bd`, `lin-bound`), the target
   c·tᵏ on [−R, R] has modulus n ⊗ Λ (`Diff.pow-lip`: ∣sᵏ − tᵏ∣ ≤ k·Rᵏ·∣s − t∣
   for R ≥ 1), and `Sum.precomp` composes the one-dimensional network
   with the form; `Sum.⊕` adds networks (`pick` of units). `ridge-uat`
   splits 1/[1+ n ] as the Bernstein error at n ⊗ 1 and the network error
   at n ⊗ 1; no l ≤ u is needed. It needs `Cong σ` (the composed unit
   applies σ to an argument only ≈ to the original). `UAT.Act.Shallow`:
   `relu-uat-all`, `shallow-uat`, and the instances.
8⇐. *`UAT.Act.Leshno.leshno-⇐`.* As planned, with k-th differences at
   step 1/k: the network within 1/[1+ n ] of xᵏ on [0, 1] has k-th
   difference at least ½ k!/kᵏ at 0 (the bound 2ᵏ/[1+ n ] is
   `Diff.Δ[]-bound`, from Σⱼ ∣Sg k j∣ ≤ 2ᵏ, `Diff.Sg-abs`), a positive sum
   over the units (`net-diff`), so one unit gives a positive term and
   T # 0 (`0<Σ⇒0<`, `0<*⇒#0ʳ`). The hypothesis is only `Shallow-UAT σ 1 0ᵖ 1ᵖ`.
   NonPoly 0 comes from k = 1 and cotransitivity of #. The polynomial of
   fixed depth D (no universality for polynomial σ at any depth) is not
   done.

Staged: `0<+⇒0<⊎0<`, `0<*0<` (`Upstream.Field.Properties`), `0<Σ⇒0<`
(`Upstream.Series.Base`): 55 in all. `make profile`: 119.7 s from scratch,
peak 2.5 GB; slowest new modules `UAT.Act.Diff` 2.9 s, `UAT.Act.Leshno` 1.5 s.

Plan correction for step 6. The induction sketched there (the k-th
difference Δ_ηᵏ g(y) is within k·ηᵏ·ω(kη) of ηᵏ g⁽ᵏ⁾(y) "from the
first-order bound") does not go through: writing Δ_η g = η g′ + r, the
remainder r is only o(η), and Δ_ηᵏ⁻¹ r is not o(ηᵏ) without more
smoothness. The proof that works uses the mean-value inequality: with
g_k = Δ_ηᵏ⁻¹ f − ηᵏ⁻¹ f⁽ᵏ⁻¹⁾, the induction hypothesis for f′ bounds g_k′
by ε·ηᵏ⁻¹, so ∣g_k(y + η) − g_k(y)∣ ≤ ε·ηᵏ; add ηᵏ⁻¹ times the
first-order estimate for f⁽ᵏ⁻¹⁾. That needs (a) the mean-value inequality
(∣g′∣ ≤ M on [x, y] ⇒ ∣g(y) − g(x)∣ ≤ M∣y − x∣, by subdividing; agda-reals
has only the local `derivative⇒lip`), (b) derivatives of a difference
(shift, sum, scalar: `Derivative.Rules`), (c) uniform continuity of
f⁽ᵏ⁾ as an assumption on the chain. Step 6 should be stated for a chain
f₀, …, f_k with IsDerivative at each link and f_k uniformly continuous.

As built, step 6 (*done 2026-12-20*):
6. *`UAT.Act.Smooth`* (with `UAT.Act.DiffEst`, `Upstream.Derivative.MeanValue`,
   and the step 5 refactor of `UAT.Act.Ridge`).
   - *Refactor.* `Ridge.ApproxPow σ = ∀ k R n → Σ[ N ] ∀ t, ∣t∣ ≤ fromℕ R →
     ∣ pow t k − ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]` is all that
     `approx-ridge` needs (it uses `scaleˢ c N`, new, for the constant c, and
     `Sum.precomp`); `pow-uat : ApproxPow σ → ∀ d l u → Shallow-UAT σ d l u`.
     `approx-pow` derives `ApproxPow σ` from `Shallow-UAT σ 1` on every
     interval (`pow-lip`), and `ridge-uat` keeps its type, as
     `pow-uat ∘ approx-pow`.
   - *Mean-value inequality* (`Upstream.Derivative.MeanValue`, staged for
     `Derivative.Theorems`): `mvi-ε`, `mvi`, `mvi-abs`. For `IsDerivative l u g g′`
     and `∣ g′ x ∣ ≤ M` on [l, u]: `∣ g y − g x ∣ ≤ (M + 1/[1+ n ]) (y − x)` for
     x ≤ y, then `≤ M (y − x)` (the ε is dropped by Archimedes, `small-modulus`
     with `*1/[1+]-⊗≤`), then `≤ M ∣ y − x ∣` for any x, y (a ¬¬ split on the
     order). The proof is the grid induction of `Derivative.Increasing`.
   - *Differences* (`UAT.Act.DiffEst`). `Δ-derivative`, `Δ[]-derivative`: if
     `IsDerivative l u h h′` and `∣ η ∣ ≤ ρ`, then Δ[ j ] η h has derivative
     Δ[ j ] η h′ on [p, q] when l + jρ ≤ p and q + jρ ≤ u (the modulus of Δ η is
     n ↦ ω (n ⊗ 1): two remainders, each at half). `Chain l u k f` (f 0, …,
     f k, each the derivative of the one before) and
     `est : Chain l u k f → ∀ n → Σ[ m ] ∀ ρ η y, 0 ≤ ρ ≤ 1/[1+ m ] → ∣ η ∣ ≤ ρ →
     l + kρ ≤ y → y + kρ ≤ u → ∣ Δ[ k ] η (f 0) y − ηᵏ · f k y ∣ ≤ 1/[1+ n ] · ρᵏ`,
     by induction on k with the chain shifted. Two simplifications on the plan's
     correction: (i) no uniform continuity of f_k is needed, since the
     first-order term is estimated by the derivative estimate of f_{k−1}
     itself, whose derivative is f_k; (ii) the step η is of either sign, and
     the bound is stated for a ball of radius ρ ≥ ∣ η ∣ (the window
     [y − ρ, y + ρ] contains y and y + η), which avoids a case split on the
     sign of η and so negative weights.
   - *Monomials and the theorem* (`Smooth`): `SmoothNonPoly σ`, `mono-approx`,
     `smooth-approx-pow : SmoothNonPoly σ → ApproxPow σ`, `smooth-uat`. The
     network is q · Σⱼ Sg k j · σ(jδt + b) with q = Λ κ⁻¹, Λ = (1 + J)ᵏ,
     δ = 1/[1+ J ], κ = f k b: no division by δᵏ (Λ δᵏ = 1, `pow-inv`) and
     only κ⁻¹, bounded by `inv-bound` from 1/[1+ K ] ≤ ∣ κ ∣ (`small-ℕ` and the
     staged `#0⇒0<∣x∣`). k = 0 is the output bias. The parameters are chosen
     backwards: Q ≥ (1+K)·Rᵏ, ε = 1/[1+ n ⊗ Q ], then m from `est`, then
     J = (r + m) ⊗ (k·R) so that the ball k δ R lies in the interval and below
     1/[1+ m ]. `smooth-nonpoly-∞` is the case "derivatives of all orders on
     every interval, none vanishing at one b". No concrete σ is an instance
     here: see step 9.
   Staged: `mvi-ε`, `mvi`, `mvi-abs` (`Upstream.Derivative.MeanValue`) and
   `#0⇒0<∣x∣` (`Upstream.Field.Abs`): 59 in all. `make profile`: 133 s from
   scratch, peak 2.6 GB; slowest new modules `UAT.Act.DiffEst` 2.3 s,
   `UAT.Act.Smooth` 2.1 s, `Upstream.Derivative.MeanValue` 1.8 s (slowest
   overall still `UAT.SetD`, 8.8 s).

As built, steps 7 and 8 (*done 2026-12-20*): the B-spline convolution and Riemann
integral of the plan are replaced by differences of antiderivatives.
7. *`UAT.Act.Smoothing`* (with `Tower`, `SmoothApprox`, `Substitute`, and
   `Upstream.Derivative.Primitive`, `Upstream.Derivative.Riemann`). For σ
   uniformly continuous on every interval and Δ[ k ] h σ x₀ # 0, let f 0, …,
   f k = σ be a tower of antiderivatives on [x₀ − E, x₀ + E], E = 1 + k∣h∣, and
   g = h⁻ᵏ Δ[ k ] h (f 0).
   - *Antiderivative* (`Upstream.Derivative.Primitive.antiderivative :
     IsArchimedean → IsCauchyComplete → l < u → IsUniformlyContinuous l u f →
     Σ[ G ] (IsDerivative l u G f × Cong G)`; `primitive` is an Agda keyword).
     G is the limit, by completeness, of the piecewise-linear primitives
     Gₙ x = Σᵢ f tᵢ · cl (x − tᵢ) of step approximations of f (cl z = (z ⊔ 0) ⊓ h
     is a ramp, cl z = relu z − relu (z − h), so the ramps telescope: Σᵢ cl (x − tᵢ)
     = x − l, `Clamp.part`); tᵢ = l + i h, h = 1/[1+ N ], K(1 + N) cells with
     u − l ≤ K. The local estimate ∣ Gₙ b − Gₙ a − f p (b − a) ∣ ≤ ε (b − a) for
     p ∈ [a, b] needs only that the weights are ≥ 0, sum to b − a, and vanish
     unless the cell meets [a − h, b] (a ¬¬ split: the goal is a ≤). For two
     grids it makes D = Gₙ − Gₘ locally 2ε-Lipschitz, hence globally (`Local.global`,
     the grid induction of `mvi-ε` refactored out of `Upstream.Derivative.MeanValue`),
     and D l = 0, so Gₙ x and Gₘ x differ by at most 1/[1+ k ] once both grids are
     fine enough; with S j increasing and S j ≥ j the sequence Gₛ₍ⱼ₎ x is regular.
     G x is its limit at the clamp (x ⊔ l) ⊓ u (so G is defined on all of A and
     respects ≈, by uniqueness of limits). The derivative estimate for G passes
     to the limit by `≤-lim` (x ≤ y + 2/[1+ j ] for all large j ⇒ x ≤ y). No
     division into cases on where x lies. The uniform continuity of G is
     agda-reals' `derivative⇒uc` (it needs l < u).
   - *Tower* (`UAT.Act.Tower.tower`): by recursion on k, each step the
     antiderivative of the top (`Tower`: f k ≡ σ, `Chain l u k f`, every f i
     respects ≈, f 0 uniformly continuous).
   - (a) *The chain of g* (`Smoothing.Mono`): gᵢ = h⁻ᵏ Δ[ k ] h (f i) is a chain on
     [x₀ − 1, x₀ + 1] (`Δ[]-derivative` with η = h, ρ = ∣h∣, scaled by
     `derivative-const-*`) with g k x₀ # 0, so `Smooth.mono-approx-shape` gives a
     g-network within ε of tᵏ on [−R, R]. `mono-approx-shape` is `mono-approx` with
     its shape: the units' arguments stay within 1/[1+ r ] of b, and Σⱼ ∣cⱼ∣ ≤ a
     natural C.
   - (b) *g is a limit of σ-networks* (`SmoothApprox.approx-tower : Approx (E − k∣h∣)
     (Gk k (f 0))`, Approx r g: for every m some σ-network is within 1/[1+ m ] of g
     on [x₀ − r, x₀ + r]): by induction on k over any tower (so no index
     arithmetic). With Q = Gk k (f 0), Qd = Gk k (f 1) (Q′ = Qd on the ball of radius
     r = E − k∣h∣, `Δ[]-derivative`), Gk (k+1) (f 0) x = h⁻¹ (Q (x + h) − Q x) is
     within 1/[1+ m ] of (1/n) Σ_{c<n} Qd (x + c h/n) for n large
     (`Upstream.Derivative.Riemann.riemann-est`, the telescoped cell estimates; the
     points stay in the ball of radius r while x is in that of radius r − ∣h∣); each
     Qd is replaced by the network of the induction hypothesis, translated
     (`Sum.precomp`) and scaled (`scaleˢ`), and the n terms added (`Substitute.sumˢ`).
     Nothing locates x on a grid.
   - (c) *Substitution* (`Substitute.subst`, `subst-err`): replacing the g in each
     unit of the g-network by the σ-network M changes the output by at most
     (Σⱼ ∣cⱼ∣)·ε′, so ε′ is chosen after the g-network (precision (n ⊗ 1) ⊗ C).
   - *h # 0* (`Smoothing.h-apart`): NonPoly gives Δ[ k ] h σ x₀ # 0 but not h # 0.
     By cotransitivity ∣h∣ is above 0 or below a θ at which uniform continuity of σ
     on [x₀ − 1, x₀ + 1] makes all k + 1 points x₀ + j h within ε of σ x₀, so
     ∣ Δ[ k ] h σ x₀ ∣ ≤ 2ᵏ ε (`Δ[]-bound`) is below the bound of the difference:
     contradiction. No sign split on h anywhere (balls of radius ∣h∣).
   Main statements: `smoothing-approx-pow : IsArchimedean → IsCauchyComplete →
   (σ : Op₁ A) → Cong σ → (∀ l u → IsUniformlyContinuous l u σ) → NonPoly σ →
   ApproxPow σ` and `smoothing-uat` (the same hypotheses, `∀ d l u → Shallow-UAT σ d l u`,
   by `pow-uat`). Changed from the plan: no B-splines, no integral, no
   Cong-by-convolution; completeness enters; σ needs uniform continuity on
   every interval (not just continuity: the same thing for continuous σ on
   compact intervals, but here it is the hypothesis); k = 0 is the output bias.
8. *`UAT.Act.Leshno`.* `leshno-⇒ : … → NonPoly σ → ∀ d l u → Shallow-UAT σ d l u`
   (`smoothing-uat`), the equivalences `leshno : NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)`
   and `leshno-1 : NonPoly σ ⇔ Shallow-UAT σ 1 0ᵖ 1ᵖ` under the hypotheses of both
   directions (Archimedean, Cauchy complete, σ respecting ≈ and uniformly
   continuous on every interval). Not done: the fixed-depth polynomial result
   (a polynomial σ of degree k gives no universal networks at any fixed depth).

Staged: `antiderivative`, `≤-lim` (`Upstream.Derivative.Primitive`, target
`Derivative.Theorems` and `Archimedean`), `riemann-est` (`Upstream.Derivative.Riemann`):
62 in all; `Upstream.Derivative.MeanValue` gains `Local.global` (a module, so
not a ledger row). `make profile`: 145 s from scratch, peak 2.5 GB; slowest new
modules `Upstream.Derivative.Primitive` 3.9 s, `UAT.Act.SmoothApprox` 2.9 s,
`UAT.Act.Smoothing` 2.2 s (slowest overall still `UAT.SetD`, 8.6 s).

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
7. *`UAT.Act.Smoothing`.* (*Plan replaced by the route of "As built, steps 7 and 8" below; kept for the record.*) For σ uniformly continuous on intervals:
   Riemann sums of σ(x − t)·Bₘ(t) are shallow σ-networks in x and
   converge uniformly on [−R, R], so g = σ * Bₘ is approximable; g is
   m − 1 times differentiable with g⁽ᵏ⁾ = Δᵏσ * Bₘ₋ₖ (unit step, up to
   scaling); and from Δₕᵏσ(x₀) # 0, with the spline scaled to width
   below σ's modulus at h, g⁽ᵏ⁾ is apart from 0 near x₀. Then step 6
   applies to g. This needs a Riemann integral for uniformly continuous
   functions on an interval (a Cauchy sequence of sums, using
   agda-reals' completeness), which agda-reals lacks: stage it in
   `Upstream`.
8. *`UAT.Act.Leshno`.* ⇒: steps 7, 6, then 5 (done, below). ⇐ (also constructive, done):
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

As built, step 9 (*done 2026-12-20*). Corollaries are stated for module
parameters F, L and the structure named; "arch" is `IsArchimedean`:
- `UAT.Act.Rescale`. `rescale-uat : Cong σ → (∀ x → τ x ≈ a σ(c x) + e) →
  a α ≈ 1 → c κ ≈ 1 → Shallow-UAT σ d l u → Shallow-UAT τ d l u`: the input
  weights and biases times κ, the output weights times α, and e cancelled in
  the output bias (`⟦rescale⟧`: the two networks have equal values).
- `UAT.Act.Logistic` (`IsNaturalExp F exp`): `logistic x = (1 + exp (− x))⁻¹`,
  `logistic-sym : logistic x + logistic (− x) ≈ 1`, `logistic-tail`
  (x ≤ − n ⇒ logistic x ≤ 1/[1+ n ], by 1 + y ≤ exp y and the new staged
  `⁻¹-anti-≤`), `logistic-sigmoidal : Sigmoidal logistic` (B = 1, Y n = n; the
  upper tail is the lower tail of − x), `logistic-uat : arch → ∀ d l u →
  Shallow-UAT logistic d l u`; `tanh x = 2 logistic (2 x) − 1`, `tanh-uat :
  arch → ∀ d l u → Shallow-UAT tanh d l u` by `rescale-uat` (a = c = 2, e = −1).
- `UAT.Act.Piecewise` (lattice only): `hardSigmoid x = (x ⊔ 0) ⊓ 1` (the clamp
  to [0, 1], not (x + 1)/2: no ½ needed; Y n = 1) with `hardSigmoid-uat`;
  `leakyReLU α x = (α x) ⊔ x` with `leakyReLU-leaky` (α ≤ 1: no case split,
  from `x+[y-x]⊔0` and `[c*x]⊔0`) and `leakyReLU-uat : arch → 0 ≤ α → α < 1 →
  ∀ d l u → Shallow-UAT (leakyReLU α) d l u` (1 − α² # 0 from α < 1).
- `UAT.Act.Gated` (F, L only): `Gated C g` (∣ x g x ∣ ≤ C for x ≤ 0,
  ∣ x (1 − g x) ∣ ≤ C for x ≥ 0) gives `ReLULike C (λ x → x * g x)`
  (`gated-like`; the sign split is a ¬¬ split inside the ≤ goal). `SymGate C g`
  (g respects ≈, 0 ≤ g, g x + g (− x) ≈ 1, u g (− u) ≤ C) implies `Gated`, and
  `gelu-uat : arch → SymGate C Φ → ∀ d l u → Shallow-UAT (λ x → x * Φ x) d l u`:
  GELU is stated for any Φ with those properties (agda-reals has no erf; the
  standard normal distribution function has them with C = φ(0)). The brief's
  condition `0 ≤ g` became part of `SymGate`; `Gated` itself does not need it.
- `UAT.Act.SiLU` (`IsNaturalExp`): `logistic-symGate : SymGate 1 logistic`,
  `silu x = x logistic x`, `silu-relu-like : ReLULike 1 silu`, `silu-uat`.
- `UAT.Act.ELU` (`IsNaturalExp`): `elu α x = relu x + α (exp (x ⊓ 0) − 1)`,
  `elu-relu-like : 0 ≤ α → ReLULike α (elu α)`, `elu-uat : arch → 0 ≤ α →
  ∀ d l u → Shallow-UAT (elu α) d l u`.
- `UAT.Act.Softplus` (`IsNaturalExp`; module arguments arch and
  `IsCauchyComplete`, for agda-reals' `Logs`; *since step 10 any `IsLog`, no
  completeness, `softplus-uat arch`*): `softplus x = log (1 + exp x)`,
  `softplus-relu-like : ReLULike 1 softplus` (with t = softplus x,
  exp t = 1 + exp x, so every bound is read off exp: 0 ≤ t ≤ 1 for x ≤ 0, and
  x ≤ t, exp (t − x) = exp (− x) + 1 ≤ 2 ≤ exp 1 for x ≥ 0; `log-≤-x-1` is
  not used) and `softplus-uat : ∀ d l u → Shallow-UAT softplus d l u`.
- `UAT.Act.ExpSmooth` (`IsNaturalExp`): `exp-uat : arch → ∀ d l u →
  Shallow-UAT exp d l u` (every derivative is exp, `exp-derivative`; exp 0 = 1).
  `UAT.Act.SinSmooth` (`IsTrig F L sin cos`): the derivatives cycle (`cyc`: sin,
  cos, − sin, − cos), all apart from 0 at the single point q = ½ (sin q ≥ q² and
  cos q ≥ 1 − q², from `sin-small` and `cos-small`, so no π and no
  Archimedean property is used there); `sin-uat`, `cos-uat` (module argument
  arch) `: ∀ d l u → Shallow-UAT sin d l u`, and cos.
- Not done: Mish (x · tanh (softplus x) is gated, but its gate needs
  tanh (softplus x) = (E² + 2E)/(E² + 2E + 2), E = exp x, from exp (2 t) =
  (1 + E)², and bounds on that rational function: a few hundred lines for one
  more instance of `Gated`) and the Gaussian exp (− x²) (its k-th derivative
  is a Hermite polynomial times the Gaussian, and "a polynomial with no
  non-root" needs the leading coefficient and a point beyond its roots; `leshno`
  also gives it once it is shown not to be a polynomial).
- Staged: `⁻¹-anti-≤` (`Upstream.Field.Properties`): 63 in all. `make profile`:
  142.5 s from scratch, peak 2.48 GB; slowest new modules `UAT.Act.Logistic`
  0.85 s, `UAT.Act.SinSmooth` 0.79 s, `UAT.Act.Softplus` 0.74 s (slowest
  overall `UAT.SetD`, 8.2 s).

As built, step 10 (*done 2026-12-20*). Statements below are in a model
`Rs ops s law dlaw` (`LawfulReal`, `LawfulDeriv`); `ties` (`LawfulTies`) only
where max appears.
- `NN.Activation.actᵗ : Body₁ s → Tm Γ (Tsr Z s) → Tm Γ (Tsr Z s)`, `map₁ id′`
  of a scalar body. `NN.MLP.relu` is `actᵗ (λ a → max a (lit 0))`: the same
  term, so `mlp₂` and the relu stacks are unchanged (the NN code is
  untouched, and the MNIST runs did not move).
- `UAT.Link.ActMLP` (`Rs ops s law dlaw`): `fromPoint`, `params`, `∑-Σ`, `inner`,
  `pre-entry` (moved from `UAT.Link.MLP`), and `module Act (f : Body₁ s)
  (σ : Carrier → Carrier) (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _)
  ≈ σ x)` with `mlpᴬ b n h m = model (dense ⊳ actᵗ f ▹ dense)`,
  `mlp-link d N p : ⟦ mlpᴬ 1 d h 1 ⟧ (fromPoint d p , params d N) (0 , 0) ≈
  ⟦ N ⟧ˢ d σ p`, `MLP`, `⟦_⟧ᵐ`, and `mlp-universal : ∀ d l u → Shallow-UAT σ d
  l u → Universal d (MLP d) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)`.
  `sem` is stated at values ≈ x, so no `Cong σ` is needed in the links.
- `UAT.Link.ActDeep`: `widths`, `denseParams`, `DenseMatch`, `_≗ᵖ_`,
  `dense-link`, and `module Act f σ sem` with `stackᴬ`, `ParD`, `paramsᵈ`,
  `Match`, `fwd-link` (induction on the network), `deep-link : ⟦ model
  (stackᴬ m (widths N) n) ⟧ (fromPoint m y , paramsᵈ N) ≗ᵖ ⟦ N ⟧ᵈ⟨ σ ⟩ y`,
  `DeepMLP`, `⟦_⟧ᴰ` and `deep-universal : ∀ d D l u → DeepUAT σ d D l u →
  Universal d (DeepMLP d D) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)`.
- `UAT.Link.MLP` and `UAT.Link.Deep` are the relu instances: `reluB a = max a
  (lit 0)`, `relu-sem : v ≈ x → ⟦ reluB ⟧ (v , tt) ≈ relu x` (`⊔≈∨`, the only
  place `LawfulTies` is used for relu), then `mlp-link`, `mlp-universal`,
  `relu-uat-mlp`, `deep-link`, `fwd-link`, `deep-universal`, `relu-uat-deep`,
  `relu-uat-deep-log` with the same names and types (`stackᴸ = stackᴬ reluB`,
  `stackᴸ-unfold` checks the recursion by `refl`; ⟦ N ⟧ᵈ⟨ relu ⟩ is turned into
  ⟦ N ⟧ᵈ by `⟦⟧ᵈ⟨relu⟩`, and `DeepReLU⇒DeepUAT` converts the hypothesis).
- `Surface.Derived` (beside `tanh`): `neg`, `min` (− max (− x) (− y), no min
  generator), `abs`, `logistic x = 1 / (1 + exp (0 − x))`, `hardSigmoid`,
  `leakyReLU p q` (slope p / q), `silu`, `elu p q`, `softplus x = max (x, 0) +
  log (1 + exp (− ∣x∣))` (not log (1 + exp x), which overflows).
- `UAT.Link.Activations` (needs `ties`): for each, `sem` against the step-9
  activation: `exp-sem`, `sin-sem`, `cos-sem` (congruence of e^, sine, cosine);
  `logistic-sem` (÷ is `· z⁻¹` for z # 0; `0 − x ≈ − x`; the literal 1 ≈ 1);
  `tanh-sem` (the program's `1 − 2 / (e²ˣ + 1)` against step 9's `2 logistic (2x)
  − 1`: with p = (t + 1)⁻¹, q = (1 + e)⁻¹, t e = 1 one has q = p t by uniqueness of
  inverses, and `tanh-alg` finishes by ring steps); `silu-sem`;
  `min-sem` (`-‿⊔`) and `hardSigmoid-sem`, `leaky-sem`, `elu-sem` (`⊔≈∨`);
  `softplus-sem` (exp-injectivity: both sides have exp = 1 + e^x, by `exp-+`,
  `exp-log` and a ¬¬ split on the sign of x, as the step-9 bound). Corollaries,
  each with the model's `isArchimedean`: `exp-uat-mlp`, `sin-uat-mlp`,
  `cos-uat-mlp`, `logistic-uat-mlp`, `tanh-uat-mlp`, `silu-uat-mlp`,
  `hardSigmoid-uat-mlp`, `softplus-uat-mlp : ∀ d l u → Universal d
  (<Name>Net.MLP d) <Name>Net.⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)`, and for
  slopes `leaky-uat-mlp p q : 0 ≤ slope p q → slope p q < 1 → …`,
  `elu-uat-mlp p q : 0 ≤ slope p q → …` (`slope p q = fromℕ p ÷ fromℕ q`, as the
  program computes it). Deep versions `<name>-uat-deep` (depth ⌈log₂ (d + 1)⌉ + 1,
  from `Transfer.deep-uat-log` and `approxReLU`, `Cong σ` from step 9, and for
  tanh and SiLU proved here) for all of these.
- `UAT.Act.Softplus` is generalised to any `IsLog F exp log` (module arguments
  `N` and `isL`; only `exp-log` and `log-cong` were used): `softplus-uat : arch →
  ∀ d l u → Shallow-UAT softplus d l u`, with no `IsCauchyComplete`. The
  compiler's `ln` is such a logarithm in a lawful model (`LawfulReal.isLog`).
- Tests: `make test-linalg` has 13 activation cases at f32 and f64 (tanh,
  logistic, clamp, leaky 1/100, SiLU, ELU 1/1, softplus on −5 … 5; all but
  softplus again on −100 … 100), against the oracle (relative 1e-5 at f32,
  1e-12 at f64). Checked that it can fail: changing one expected value by 0.1%
  makes the comparison report it. The float deviations are in PLAN.md §1.8.
- Not done: GELU and Mish programs (no erf, and Mish's gate is not proved);
  deep versions at d + 1 hidden layers for the new activations (only the
  log-depth ones, by `deep-log`; the same call with `Transfer.deep-transfer` and
  `relu-uat-box`); a test that fixes the *emitted* `mlpᴬ` network for a non-relu
  activation against `⟦ N ⟧ˢ` end to end (the link is a proof; the activations
  are tested pointwise).
- Staged: none (63 in all). `make profile`: 149.8 s from scratch, peak 2.50 GB;
  new modules `UAT.Link.Activations` 1.6 s, `UAT.Act.Softplus` 0.95 s (was 0.74 s),
  `UAT.Link.ActMLP` 0.50 s, `ActDeep` 0.49 s (slowest overall `UAT.SetD`, 8.6 s).
  `make check`, `upstream`, `test-linalg` (2098 elements), `test-grad`,
  `test-io`, `test-random N=50 SEED=31`, `test-rng` and the MNIST runs pass, with
  the reference numbers unchanged.

**Later:** minimal-width results (Kidger–Lyons, Park et al.); rates
(Barron, Yarotsky); vector outputs for every architecture; polynomial
activations with growing depth (x² gives products, so Bernstein; the
converse in step 8 is for fixed depth); deep sets with latent dimension
N (`UAT.Poly.Symmetric`: power sums p₁, …, p_N, Newton's identities,
coefficients by phase 7's finite differences).

**Phase 8: the WL converse.** *Statement settled and proved for every R, 2026-12-21.*
Phase 5 proved that targets with R rounds are constant on R-round
refinement classes (`mp-wl`). The converse needs a hypothesis that is
usable constructively.

*The statement* (`UAT.Graph.Converse`, quoted):
```
WL~ᴳ n c d R δ E E′ h h′     -- WLᴳ with "‖·‖∞ ≤ δ" in place of "≈", the same δ at every level,
                             -- and without the component "also agreed at the previous level"
WLModulus c n lE uE d l u R G =
  Σ[ ω ∈ (ℕ → ℕ) ] ∀ m E E′ x x′ → E, E′ in the edge box → x, x′ in the state box →
    WL~ᴳ n c d R 1/[1+ ω m ] E E′ x x′ → ∣ G E x - G E′ x′ ∣ ≤ 1/[1+ m ]
WL-Converse c n lE uE d l u R =
  ∀ G → WLModulus … R G → ∀ m → Σ[ T ∈ MP c n lE uE d l u ]
    (roundsᵗ T ≡ R × ∀ E x in the boxes → ∣ G E x - ⟦ T ⟧ᵐᵖ E x ∣ ≤ 1/[1+ m ])
```
*Why this hypothesis.*
- Plain constancy on exact classes is too weak to use: it gives no bound
  from "nearly refinement-equivalent" to "nearly equal values", and a
  uniform approximation needs exactly that. Classically, on compact
  boxes, the two are equivalent (a sequence of δ-related pairs with
  δ → 0 has a convergent subsequence, the bijections being finite).
  Constructively the modulus is the "modulus of injectivity" that §5
  asked for, stated as a hypothesis instead of derived.
- It is the right strength: `wl-modulus-mp` shows every message-passing
  target with R rounds satisfies it (induction on the target;
  `step~`: one round turns agreement up to δ after r + 1 rounds into
  agreement up to 1/[1+ e ] of the new states after r, with δ below
  G's modulus at e and below 1/[1+ e ]; the bijection is the same at
  every round, and G's symmetry absorbs the matching). So the
  statement is sharp.
- It implies the properties one expects (`modulus-wl`: constancy on
  exact classes, as `WL⇒WL~` makes exact agreement agree up to every
  δ; with π = id, uniform continuity; with a relabelling, invariance),
  so none is assumed separately.
- *No self component.* `WL`'s step also asks that v and v′ agreed at
  the previous level. A round of a message-passing target sees only the
  messages (E v w, h w), not v's own state, unless the edge features
  mark the self loop. The refinement that message passing can compute
  is the one without that component, and it is the one the converse
  needs (the distances below carry no self term). It is coarser than
  `WL`, so the hypothesis is stronger and `WL⇒WL~` still holds.
- One δ at every level rather than δ_r per round: equivalent up to the
  composition of moduli, and the induction is simpler. R rounds, not n:
  refinement stabilises after at most n rounds, so R = n covers every
  graph. A hash of colours on a grid is not used: it would make the
  class of targets depend on the grid (phase 5).

*The proof for R = suc R′* (`converse-net`), by distances to reference
graphs; no inverse of a hash, so no injective multiset encoding.
1. `UAT.Graph.Perm`: `goodB n f`, a Boolean test that f is a permutation
   of [n] (into, injective, onto), with `goodB⇒IsPerm` (an inverse is
   found by the bounded search that the test certifies) and
   `IsPerm⇒goodB`, composition and inverse of `IsPerm`.
2. `UAT.Graph.Match`: `matchD n t cost y`, the minimum over all maps
   [n] → [n] (`Fun`: one entry at a time, no lists) of the largest cost
   `cost j (y (f j))`, with maps failing `goodB` counting as t, and the
   value clamped to t. Proved: `match-≤σ` (a permutation bounds it),
   `match-≤t`, `0≤match`, `match-perm`/`match-sym` (symmetric in the
   messages), `match-sound` (matchD < δ ≤ t gives a permutation with
   every cost < δ), `match-lip` (costs within ε give distances within ε).
   Also `maxᵗ`, `supᵗ`, `minᵗ` with their lemmas.
3. `UAT.Graph.Ref`: layouts (`Layout n`: the coordinate idx a u of
   node u of reference graph a, and a decoding), the costs
   `cost¹` (first round: edge and node features against the reference
   node's neighbours) and `cost²` (later rounds: edge feature, and the
   state read at the neighbour's coordinate), both 1-Lipschitz.
4. `UAT.Graph.RefRounds`: the rounds G¹, G² and the states
   `st r E x`; `st-complete`: WL~ (r + 1) δ (Ea a) E … u v ⇒
   st r E x v (idx a u) ≤ δ, and `st-sound`: that coordinate < δ ≤ 1 ⇒
   WL~ (r + 1) δ … u v. So a state coordinate measures refinement up to
   δ against a reference node.
5. `UAT.Graph.RefMP`: G¹ and G² are message-passing rounds (`Gen`:
   symmetric, uniformly continuous with modulus id, into [0, 1]ᵏ), the
   target `Target.full R′ ρ` (round 1, R′ rounds, a readout ρ) with
   `rounds-full` and `sem-full : ⟦ full ⟧ᵐᵖ E x ≡ ρ (st R′ E x)`.
6. `UAT.Graph.ConverseNet`: `Net δ` (a layout, reference graphs in the
   boxes, and `cover`: every graph in the boxes is, under ¬¬, within δ of
   one node for node), the readout
   ρ s = max_a (F(Ea a, xa a) − Λ · D_a s) with D_a the matching
   distance of the final states to the reference nodes of a, a bound
   Mn for F from a coarse net (`bounded`), and `converse-net`. The error
   analysis: a reference term is at most F x + ε when D_a < δ_w (the
   modulus applies) or when D_a > δ_h = δ_w/2 (then Λ·D_a ≥ 2Mn + 1
   makes the term negative enough); and F x ≤ ρ + ε because the net
   point a₀ near x has D_{a₀} ≤ δ_c (`Dg-complete`) and Λ·δ_c ≤ ε. Λ,
   δ_h and the net's fineness are explicit natural-number moduli
   (`_⊗_`). The case split between the two uses cotransitivity; the
   cover is used under `¬¬-≤`.

*Proved (the pieces).* `wl-modulus-mp`, `modulus-wl`, `WL⇒WL~`, `converse-0 : IsArchimedean
→ … → (∀ i < d, l i ≤ u i) → ∀ E₀ in the box → WL-Converse c n lE uE d l u 0`
(T = readoutᵗ (λ x → G E₀ (clampᵀ x)); the clamp makes the readout
symmetric and uniformly continuous on all of Aⁿᵈ), and
```
converse-net : IsArchimedean → (∀ k → Net c n d lE uE l u 1/[1+ k ]) → ∀ R′ →
               WL-Converse c n lE uE d l u (suc R′)
```
*The nets* (`UAT.Graph.{Digits, GridArr, GridNet}`; no hypothesis is left):
- `Digits`: division and remainder by recursion on the dividend
  (`dm d j = (j / suc d, j % suc d)`, `dmz` for any divisor), with
  `dm-at` (`dm d (q·suc d + r) ≡ (q, r)`), `dm-ok`, `dmz-lt`; base
  digits `dig`, `enc` (the number with given digits), `dig-enc` and
  `enc-lt`. No `NonZero`.
- `GridArr`: for an array f r i (rows r < R, columns i < C) with column
  boxes [lo i, hi i], and ε = 1/[1+ k ], the grid points
  `ref i m = (lo i + m·ε) ⊓ hi i` (in the box, by the clamp); `cell-close`
  (a cell of width ε of (z − lo)/ε gives a grid point within ε, with
  `∣x-t⊓u∣≤`); `widths` (a natural number bounding the widths, from
  `IsArchimedean`); and `Arr.arr`: every array in the box is, under ¬¬,
  within ε entrywise of the grid array of a digit string
  a < (K + 1)^(R·C), K = W·(k + 1), by `Histogram.cells` over the
  flattened entries (decoded with `dmz`).
- `GridNet`: the layout `idx a u = a·n + u`, `dec = dmz n`; `net`: the
  reference graph a has edge coordinate (v, w, i) the grid point of digit
  (v·n + w)·c + i of a mod P and node coordinate (v, i) that of digit
  v·d + i of a div P (P = (K_E + 1)^(n·n·c), N = (K_X + 1)^(n·d) · P),
  and the cover is the two array covers with a = aX·P + aE.
  `wl-converse : IsArchimedean → ∀ c n lE uE d l u → (∀ i < c, lE i ≤ uE i) →
  (∀ i < d, l i ≤ u i) → ∀ R → WL-Converse c n lE uE d l u R`: R = 0 is
  `converse-0` with the graph that is lE everywhere, R = suc R′ is
  `converse-net` with `net`.
- The number of reference graphs, and so the state dimension, is
  (K + 1)^(n²c + nd): irrelevant to the theorem, prohibitive to run.

*Other routes, not recommended.* (a) Stone–Weierstrass, as Azizian and
Lelarge: needs the same separation, classically. (b) Factor F through
the refinement map and approximate the factor: needs a continuous
inverse of the multiset encoding with a modulus (power sums and
Newton's identities, phase 4 "later"); more analysis, and no gain,
since the distances already separate.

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
- **The WL converse (phase 8: done, `wl-converse`).** Azizian
  and Lelarge prove that MPNNs are dense in the continuous functions
  constant on 1-WL classes by a Stone–Weierstrass theorem for separating
  classes. Constructively, a target constant on refinement classes
  factors through the refinement map, but a modulus for the factor needs
  a modulus of injectivity on the compact input set. Phase 8 takes that
  modulus as the hypothesis (`WLModulus`), proves it necessary
  (`wl-modulus-mp`), and proves R > 0 by distances to a finite net of
  reference graphs (`converse-net`), which avoids injective multiset
  encodings. The net is a grid of the boxes, enumerated by base-(K + 1)
  digits (`UAT.Graph.GridNet`). Risk: none for the statement; the
  state dimension is (K + 1)^Z · n, which is irrelevant to the theorem
  and prohibitive to run.
- **Activations must respect ≈ (phase 7).** `deep-transfer` asks
  `Cong σ`: the σ-network built from a ReLU network applies σ to
  arguments that are only ≈ to the ones in the proof. Every concrete
  activation respects ≈, and step 9's instances discharge it (`logistic-cong`, …). The
  sigmoidal theorem and the ReLU-like and leaky approximations do not
  need it.
- **Phase 7, step 8 inputs: proved.** Δₕᵏ of a polynomial of degree < k is
  0 (`Diff.Lt-vanish`), Σ ∣coefficients∣ ≤ 2ᵏ (`Diff.Sg-abs`), and the
  expansion Δ[ k ] h f x = Σⱼ Sg k j f (x + j h) (`Diff.Δ[]-expand`) are
  in `UAT.Act.Diff`; `Leshno.leshno-⇐` uses them.
- **Phase 7, steps 6–8: done.** Step 6 needed a mean-value inequality for
  uniformly differentiable functions, which agda-reals lacks; it is staged
  (`Upstream.Derivative.MeanValue`). Step 7 needed the antiderivative of a
  uniformly continuous function, also missing from agda-reals and staged
  (`Upstream.Derivative.Primitive`, and `Riemann` for the Riemann-sum estimate
  of the increment). **Completeness is a new hypothesis**: the antiderivative is
  a limit of piecewise-linear primitives, so `IsCauchyComplete` enters
  `smoothing-uat` and `leshno-⇒`, and nothing before it. Over a field that
  is merely Archimedean the smooth case (`smooth-uat`) and the converse
  (`leshno-⇐`) still hold. The forward direction also asks σ uniformly
  continuous on every interval, as a hypothesis. Still open: a polynomial σ of
  degree k gives no universal networks at any fixed depth.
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
- *Route taken here (2026-12-20):* not Yun et al.'s; see phase 6 in §4.
  Their result is in Lᵖ, which needs integrals and cannot be made uniform
  through a step-function quantisation. Mean-pooling attention over
  marked deep sets gives the uniform theorem.
- *Their constructive route, for reference.* Follow Yun et al. with the hardmax-as-limit
  step made explicit: softmax with temperature β → ∞ converges to
  hardmax uniformly away from ties, so ties must be excluded by the
  quantisation. This step needs care with the modulus. Needed
  architecture: attention, layer norm (optional for the theorem),
  positional encodings (PLAN.md, "Reach and impact" item 4, builds these).
