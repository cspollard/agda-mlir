# AD plan: forward and reverse mode as CHAD-style functors

Status: proposed 2026-12-14; not started.  Supersedes the options table in
[DesignRoadmap.md](DesignRoadmap.md) ("Automatic differentiation:
literature, current state, options", §D).  Background, measurements and
the reading notes stay in DesignRoadmap.md ("Spike: AD as a CHAD-style
functor" and after).

Before any change read [CLAUDE.md](CLAUDE.md), [docs/STYLE.md](docs/STYLE.md)
(binding: no `with`, no `rewrite`, no instance arguments, no postulates,
`--without-K --safe`, ≤ 4 GB heap, < 60 s per module) and
[docs/PERFORMANCE.md](docs/PERFORMANCE.md).

## 1. Goal

One definition of differentiation that is

- **faithful**: the derivative of `f : A → B` at `a` is a *linear* map
  between tangent spaces at `a` and `f a`, and the types say so;
- **generic**: forward and reverse mode both come from the universal
  property of the free category (`Syntax.Free.Universal`); a primitive
  supplies one forward linear derivative and nothing else (reverse is
  derived by transposition);
- **extensible**: users add scalar primitives, linear structural ops,
  reductions and kernels-with-bodies without writing tensor-level or
  reverse-mode rules;
- **fast**: emission still produces the fused code measured in
  DesignRoadmap.md (`MapPair`, `mapReducePair` timings), with no loss.

## 2. The mathematical design

Let `C = 𝓕 Σ` (the free cartesian category on a signature) and let `L` be
a *locally indexed* category over `C`: for each primal object `A`, a
category `L(A)` of linear maps whose objects do not depend on `A`, with
finite biproducts (`0`, `⊕`), and reindexing `h* : L(A) → L(A′)` along
`h : A′ ⇒ A` that preserves the biproducts.

The Grothendieck constructions:

```
Σ_C L      objects (A, X)    morphisms (f : A ⇒ B , f′ : L(A)(X , Y))
Σ_C L^op   objects (A, X)    morphisms (f : A ⇒ B , f′ : L(A)(Y , X))
```

Composition: `(g, g′) ∘ (f, f′) = (g ∘ f, f* g′ ∘ f′)` (reversed order of
the linear parts in `Σ_C L^op`).  Products: `(A, X) × (B, Y) = (A × B, X ⊕ Y)`.
**Both are cartesian categories when the fibres have biproducts**
(CHAD, Vákár–Smeding).  In `Σ_C L^op` pairing is where fan-out becomes `+`
(the biproduct's codiagonal).

With `Tan : Ty → LinObj` per base type (`Tan float = ‵ float`,
`Tan int = 0`, `Tan` of a tensor = a tensor of tangents) and `Cot = Tan`
(finite-dimensional, self-dual), `Universal` gives:

```
D⃗ : 𝓕 Σ → Σ_C L        A ↦ (A , Tan A)    σ ↦ (σ , Dσ)
D⃖ : 𝓕 Σ → Σ_C L^op     A ↦ (A , Cot A)    σ ↦ (σ , (Dσ)ᵀ)
```

where, per generator `σ : A → B`, the user supplies **only**
`Dσ : L(A)(Tan A, Tan B)`, and `(_)ᵀ : L(A)(X, Y) → L(A)(Y, X)` is a
dagger defined once on the linear language (identity, composition
reversed, biproduct injections ↔ projections, copy ↔ add) given a
transpose for each *linear generator* (scale ↔ scale, gather ↔ scatter-sum,
broadcast ↔ sum).

What follows by construction, with no per-program proof:

| law | why |
|---|---|
| chain rule, identity, products (CD3–CD5) | `D⃗`, `D⃖` are functors that preserve products (`Universal`) |
| linear in the direction (CD2) | the derivative is a morphism of `L(A)` |
| reverse = transpose of forward | `D⃖ = ᵀ ∘ D⃗` on generators, both functors, so on every program (by `⟦⟧-unique`) |
| fan-out sums cotangents | products of `Σ_C L^op` |

Correctness (§4, stage 5) is CHAD's: a logical relation (subsconing) whose
base relation is "derivative along paths", which is what
`AD.Reverse.Deriv` / `AD.Body.Deriv` already prove for the generators.

### Why this and not the alternatives

| alternative | why not |
|---|---|
| status quo: `D` on bundles `A × A`, `R` by hand recursion | two rule sets; linearity untyped; `T` is defined on *syntax*, so `x` and `max(x, x)` (same function) get tangents `v` and `2v`; tangent of `int` is `int` |
| Elliott's `D_k` (`a → b × (a ⊸ b)`) | the special case with fibres independent of the point; cannot later express sums, guards or refined domains |
| reverse derivative categories (CRDC) as the implementation | an axiomatic spec (RD.1–RD.7), no typed linearity or dependent tangents; keep as a *semantic check*, not the construction |
| full tangent categories for the syntax | right semantics, too abstract to drive code generation; the locally indexed `Σ_C L` is the concrete instance we need |
| cheap options 0–2 of DesignRoadmap.md §D | leave two rule sets and the tie/semantic problem |

DesignRoadmap.md states that reverse mode "is not a cartesian functor"
(marked unverified).  That is wrong in this formulation: `Σ_C L^op` is
cartesian, so `D⃖` comes from `Universal` like `D⃗`.  Correct the roadmap
when stage 3 lands.

## 3. Mapping onto the repository

| concept | today | after |
|---|---|---|
| primal category `C` | `Syntax.Free Σ` | unchanged |
| universal property | `Syntax.Free.Universal` (has `⟦⟧-unique`, line ~131) | unchanged; targets `Σ_C L`, `Σ_C L^op` |
| fibre `L(A)` | none | new linear language, `Syntax.Lin` (stage 1) |
| semantic fibre | `Linear.Lin` (unused by AD) | model of `Syntax.Lin` |
| forward | `AD.Forward*` (bundle `V t = t × t`) | `D⃗` (stage 2) |
| reverse | `AD.Reverse`, `AD.Body`, `AD.Full` | `D⃖` (stage 3) |
| semantic `T` | written three times by recursion on syntax (`AD.Forward.Correct`, `.CorrectRel`, `AD.Reverse.Correct`) | one interpretation into a semantic `Σ L` |
| logical relation | `Syntax.Free.Relation` | generalised to the subscone (stage 5) |
| path derivatives | `AD.Reverse.Deriv`, `AD.Body.Deriv`, `AD.Full.Deriv` | base relation of stage 5 |
| two-result map | `MapPair` (`Signature.Linalg`) | emission detail of `Σ_C L` morphisms |

## 4. Stages

Each stage adds modules beside the existing ones; nothing is deleted
until its replacement passes the same tests.  At the end of every stage:
`make check`, `make profile` (no module over 60 s, total not regressed by
more than run-to-run noise), and the stage's own tests; then record the
result (files, lines, timings) in a "Result" note at the end of this file.

### Stage 1: the linear fibre language

- `Syntax.Lin` (suggested name): a free category with finite biproducts
  over a *linear signature* `Λ`, locally indexed by a primal context.
  Suggested shape: a judgement `A ⊢ X ⊸ Y` (primal context `A`, linear
  input `X`, output `Y`), with `id`, `∘`, `0`, `+` on homs, biproduct
  injections, projections, copy and add, and linear generators
  `lgen : Λ P X Y → (A ⇒ P) → A ⊢ X ⊸ Y` that read the primal through a
  morphism of `C` (e.g. scaling by `cos x`).
- Reindexing `h* : (A ⊢ X ⊸ Y) → (A′ ⊢ X ⊸ Y)` for `h : A′ ⇒ A`
  (precompose every primal argument), proved functorial and biproduct
  preserving.
- An equality `≈` by the biproduct and commutative-monoid laws (follow
  the pattern of `Syntax.Free.Quotient`).
- The dagger `(_)ᵀ`, defined once by recursion, from a transpose for each
  linear generator; `ᵀᵀ ≈ id`, `(g ∘ f)ᵀ ≈ fᵀ ∘ gᵀ`, and `(h* f)ᵀ ≈ h* (fᵀ)`
  (so `(f, f′) ↦ (f, f′ᵀ)` is a functor `Σ_C L → Σ_C L^op`, used in stage 3).
- A semantic model in `Linear.Lin` / functions linear over an abstract
  semiring, with `⟨fᵀ b , v⟩ ≈ ⟨b , f v⟩` proved once.
- `Tan : Ty → LinObj` with `Tan` of discrete scalar types `= 0`.

Done when: the dagger laws and the model's transpose theorem check;
modules under 60 s.

### Stage 2: forward mode as `D⃗`

- `Σ_C L` as an agda-categories `CartesianCategory` (strict products, as
  `Universal` expects), its laws from stage 1's `≈` and reindexing.
- `D⃗` by `Universal`; the scalar `Body` generators' `Dσ` (formulas as in
  `AD.Forward.Body.Syntax`, now as linear terms in a primal context).
- Emission: a `Σ_C L` morphism `(f, f′)` to a program over the target
  signature: `A × Tan A ⇒ B × Tan B`, `⟨f ∘ π₁ , ⟦f′⟧⟩`, with the primal
  shared through CSE.
- Tensors: `map` and the sum reductions as in the current `AD.Forward.Linalg`
  (a fused pair at emission, the current `MapPair`/`mapReducePair` output).

Done when: `make test-forward` passes with `D⃗` in place of `D`;
`make bench-forward` within 10% of the current variant C on every
workload; `make size-forward` no worse.

### Stage 3: reverse mode as `D⃖`

- `Σ_C L^op` as a `CartesianCategory`; `D⃖` by `Universal`, with
  generators `(σ , (Dσ)ᵀ)`, so no reverse rule is written.
- Theorem: `D⃖ f` and `D⃗ f` have transposed linear parts, for every `f`
  (from `⟦⟧-unique`, both functors agreeing on generators).
- Emission to the current shape `A × Cot B ⇒ Cot A`.  Keep symbolic zeros
  (`Rᵒ` in `AD.Reverse`), now as zeros of the biproduct.

Done when: `make test-grad` passes; `make mnist-train` reaches the current
accuracy (97.5%) at comparable speed (`make bench`); then `AD.Reverse`,
`AD.Body`, `AD.Full` can be retired in a separate change.

### Stage 4: generators with bodies (kernels)

- One `Kernel c fs g b` generator in Linalg (reads `fs`, scalar body `b`,
  write map `g`, possibly affine, combiner `c`) with body and accumulator
  over any product of scalars; `map`, `reduce`, `mapReduce`, `scatterᵃ`,
  `MapPair` become smart constructors.
- Its derivative is a primal kernel and a *linear kernel* in `L` whose
  body is `D b`; the transpose of a linear kernel with `n` linear inputs
  is `n` kernels each writing through its read map (the shape `AD.Full`
  writes by hand).  This is new (CHAD does only `map`); write the
  transpose and its proof first, on paper, in this file.
- Combiners: sum is linear; `max` needs a bundled combiner (value,
  tangent), unit `(−∞, 0)`; prove it a commutative monoid.  Ties: keep
  the current convention and its PLAN.md §1.8 entry; an even split
  (value, tangent sum, count) is the alternative that keeps
  `max(x, x) = x` and should be decided here.
- Second derivatives of tensor programs work (the signature is closed
  under D); add a test.

Done when: every Linalg program differentiates by the single kernel rule;
all tests and benchmarks of stages 2–3 hold.

### Stage 5: correctness by subsconing

- Semantic target: primal `Sets`, fibres from stage 1's model; one
  interpretation `⟦_⟧` of `Σ_C L` (replacing the three syntactic `T`s).
- Logical relation on `𝓕 Σ`: at base types, "path `q` has derivative
  `q′`, and the linear part maps `q′` to the derivative of `f ∘ q`"
  (the `D` relation of `AD.Body.Deriv`); products componentwise.
  Generator obligations are the existing `genD` lemmas.
- Domain conditions (`DI`, `Def`) stay hypotheses inside the relation.
- Also prove CD6 and CD7 in the model (they are not by construction).

Done when: the gradient theorems of `AD.Body.Deriv` / `AD.Full.Deriv`
are restated for `D⃖` and hold.

### Stage 6 (later): fibres that depend on the point

Only when coproducts enter the pure category (DesignRoadmap.md item 2):
`L` becomes genuinely indexed (`Tan (A + B)` depends on the branch), per
Lucatelli Nunes–Vákár.  Guards and ties may then need restriction
structure (Cockett–Cruttwell–Gallagher).  Not in scope now.

## 5. Risks

- **Size of the categorical proofs.**  `Σ_C L` and `Σ_C L^op` as
  `CartesianCategory`s require equality of pairs up to `≈` in both
  components and reindexing laws; split modules early to stay under 60 s.
- **Strict products.**  `Universal` sends products to the target's chosen
  ones on the nose; choose `(A × B, X ⊕ Y)` definitionally.
- **Emission performance.**  The linear part is separate syntax; fusing
  it with the primal is an emission concern.  If stage 2 cannot match
  variant C, stop and report before stage 3.
- **Kernel transposes with affine (window) maps** are not in the
  literature; stage 4 is the research step.
- **Float semantics**: unchanged; every new deviation goes to PLAN.md
  §1.8 in the same change.

## 6. Literature

Verified ids were read in earlier sessions (see DesignRoadmap.md); ids
marked *unverified* are from memory: check before citing.

- Vákár, Smeding, *CHAD: Combinatory Homomorphic Automatic
  Differentiation*, [arXiv:2103.15776](https://arxiv.org/abs/2103.15776).
  The construction above: §§5–7 (targets `Σ_C L`, `Σ_C L^op`, the functors
  by universal property), §8 (subsconing), §10 (arrays: `map`), §11.
- Lucatelli Nunes, Vákár, *CHAD for expressive total languages* (sums,
  (co)inductive types, indexed target),
  [arXiv:2110.00446](https://arxiv.org/abs/2110.00446).
- Smeding, Vákár, *Efficient CHAD* (reverse-mode cost),
  [arXiv:2307.05738](https://arxiv.org/abs/2307.05738) — *unverified*.
- Elliott, *The simple essence of automatic differentiation*,
  [arXiv:1804.00746](https://arxiv.org/abs/1804.00746) (`D_k`, linear
  maps as a category, `Dual` for reverse mode).
- Radul, Paszke, Frostig, Johnson, Maclaurin, *You Only Linearize Once*
  (JAX: reverse = transpose of linearised forward),
  [arXiv:2204.10923](https://arxiv.org/abs/2204.10923) — *unverified*.
- Blute, Cockett, Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22(23), 2009,
  [tac.mta.ca](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html)
  (axioms CD1–CD7) — *link unverified*.
- Cockett, Cruttwell, *Differential structure, tangent structure, and
  SDG*, [arXiv:1310.1478](https://arxiv.org/abs/1310.1478) (tangent
  categories) — *unverified*.
- Cockett, Cruttwell, Gallagher, Lemay, MacAdam, Plotkin, Pronk,
  *Reverse derivative categories*,
  [arXiv:1910.07065](https://arxiv.org/abs/1910.07065).
- Cruttwell, Gallagher, Pronk, *Categorical semantics of a simple
  differential programming language* (conditionals, restriction
  categories), [arXiv:2101.10491](https://arxiv.org/abs/2101.10491).

## 7. Results

(One note per stage: files, line counts, `make profile` times, test and
benchmark results, deviations from this plan.)
