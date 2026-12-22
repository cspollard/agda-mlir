# AD plan: forward and reverse mode as CHAD-style functors

Proposed 2026-12-14, reviewed the same day (§8).  Restructured
2026-12-19: §0 is the current state and the remaining plan.  The stage
texts (§4) are the original specifications, each with a short status
line, and §7 holds the results and the work log.  This plan supersedes the options
table in [DesignRoadmap.md](DesignRoadmap.md) ("Automatic
differentiation: literature, current state, options", §D).  Background,
measurements and reading notes stay in DesignRoadmap.md ("Spike: AD as a
CHAD-style functor" and after).

Text written before 2026-12-19 names the hand-written reverse mode
(`AD.Reverse`, `AD.Body`, `AD.Full` and their `Correct` modules), deleted
that day.  Read §1–§6 as the design as proposed and §7–§8 as a log; only
§0 is kept current.  §7, "Retiring the old reverse mode", maps them to their
replacements (`AD.Model`, `AD.*.Semantics`, `AD.Model.Deriv`).  That text
is kept as written.

Before any change read [CLAUDE.md](CLAUDE.md), [docs/STYLE.md](docs/STYLE.md)
(binding: no `with`, no `rewrite`, no instance arguments, no postulates,
`--without-K --safe`, ≤ 4 GB heap, < 60 s per module) and
[docs/PERFORMANCE.md](docs/PERFORMANCE.md).

## 0. Where we are and the path forward (updated 2026-12-22)

**State.**  `grad` is `Rᵉ`, the emission of the transposed forward mode
(`AD.Full.Lin.Emit`), followed by the fusion pass `fuseˢ` (`AD.Select`).
`Rᵉ` is proved adjoint to the tangent map `T` (`rev-adjointᵉ`,
`AD.Full.Lin.EmitCorrect`), fusion keeps the pairing (`dot-fuseˢ`,
`AD.Full.Theory`), and `compiled-gradient` (`AD.Full.EndToEnd`) states
the result for the generated SSA block.  The tests and MNIST gates pass
(97.51%, 97.43%), about 6–7% slower than the hand-written `Rᵒ` on training.
`Rᵒ` and its proofs were deleted on 2026-12-19 (step 2).

**The gap (closed 2026-12-19).**  The theorem that the gradient is the
true derivative (`reverse-deriv`, `gradient`, `gradient¹` and the `-line`
forms in `AD.Full.Deriv`; `loss-gradient` in `NN.Loss.Deriv`; the
unconditional `loss-correctᵉ` and `softmax-correctᵉ` in `NN.Loss.Def`) is
now stated for `Rᵉ`, the code `grad` emits (step 1).

| stage | what | status |
|---|---|---|
| 0 | design, spikes, go/no-go | done (go) |
| 1 | linear fibre language `Syntax.Lin`, dagger, model | done |
| 2 | forward mode `D⃗`, `E ∘ D⃗ = D` | done: proved for Body and Linalg, closed by decision (finish line, step 3, 2026-12-19) |
| 2b | intrinsics (route C of §2a) | parked |
| 3 | reverse mode `D⃖ = ᵀ ∘ D⃗` for Body and Linalg | done |
| 3b | reverse for `Full`, emission, `grad` = `Rᵉ` | done (3b.5, the old code retired, 2026-12-19) |
| 4 | kernels (generators with bodies) | designed on paper only; parked |
| 5 | derivative theorems for the new reverse mode | the restatement that 3b.5 needs: done (finish line, step 1) |
| 6 | point-dependent fibres (sums, guards) | parked |

**Finish line (reached 2026-12-19).**  The AD restructure ended when these
four steps were done; all four are.  Work returned to the project-level
priorities; the current list is PLAN.md §4, "Open work".  The items below are
parked, each with its trigger.

1. *Derivative theorems for `Rᵉ`* (the part of Stage 5 that 3b.5 needs).
   - (a) *Domain lemma: done 2026-12-19.*  `Def-tan : M.Def f x → DefL
     (tan f) x` for Body (`AD.Body.Lin.Domain`) and Full
     (`AD.Full.Lin.Domain`), and from it `rev-adjoint-Def`: the pairing
     theorem for `Rᵉ` under `M.Def f x` (the hypothesis the derivative
     theorems carry) in place of `DefL (tan f) x`.  See §7, "Domain lemma".
   - (b) *Restatement: done 2026-12-19.*  `AD.Full.Deriv`'s corollaries,
     `NN.Loss.Deriv.loss-gradient` and `NN.Loss.Def`'s `*-correctᵉ` take
     `Rᵉ f ≡ just r` and go through `rev-adjoint-Def`; `AD.Reverse.Deriv`
     is rebased on `AD.Model` (it never mentioned a reverse mode).
     `AD.Body.Deriv`'s `reverse-deriv`, `reverse-derivᴿ`, `gradient` and
     `gradient-line` stay on `Rᵒ`/`R` for bodies: there is no `Rᵉ` for a
     body on its own (bodies are differentiated inside `map`), so they are
     deleted in step 2, not restated.  See §7, "Restatement for `Rᵉ`".
2. *3b.5: delete the old reverse mode: done 2026-12-19.*  `AD.Reverse`,
   `AD.Body`, `AD.Full`, their `Correct` proofs, `AD.Body.Deriv`'s
   body-level corollaries and `fwd-over-rev` are gone; the consumers import
   the `Semantics` modules; `AD.Reverse.Deriv` is `AD.Model.Deriv`.  See
   §7, "Retiring the old reverse mode".
3. *Close Stage 2 by decision: done 2026-12-19.*  The bundle functor
   `D`'s fused Linalg rules are the kernel-family overrides of Stage 0c
   point 5, and `D-correct` (with `T-rel`) is their proof.  Deriving
   default rules adds nothing while every Linalg generator is a kernel
   family, so there is no default rule to test against finite
   differences.  `make bench-forward` baseline recorded (the shipped
   rules, variant C, at 1.6–2.7× the primal).  See §7, "Closing Stage 2".
4. *Merge `dev/AD-restructure` into `main`: done 2026-12-19* (a
   fast-forward, after the STYLE.md checklist passed).  The branch also
   carried the equational-theories phase 4a (`fb7a95b`).

**Parked, each with the trigger that would bring it back.**

| item | trigger |
|---|---|
| Stage 4, kernels (§4, design note; 4–6 weeks) | second derivatives of tensor programs are wanted, or adding a tensor primitive is too costly |
| Stage 2b, intrinsics | the first fused libm op is wanted (`math.tanh` in the gradient's forward pass) |
| `scatterIx` (primal scatter-add by index, makes `ev` total) | something differentiates through a `gather` (an embedding lookup) |
| generator-level fusion `ltrans ∘ lgather` | the 6–7% training gap to `Rᵒ` matters |
| even split of max at ties | a reason to change the `≥` convention (Stage 0d; new MNIST gates) |
| Stage 6, point-dependent fibres | coproducts enter the pure category (DesignRoadmap.md item 2) |
| a differential-category semantic target (§2) | Stage 6 is started |

## 1. Goal

One definition of differentiation that is

- **faithful**: the derivative of `f : A → B` at `a` is a *linear* map
  between tangent spaces at `a` and `f a`, and the types say so;
- **generic**: forward and reverse mode both come from the universal
  property of the free category (`Syntax.Free.Universal`); a primitive
  supplies one forward linear derivative and nothing else (reverse is
  derived by transposition; a new *linear* generator also supplies its
  transpose, once);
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
| status quo: `D` on bundles `A × A`, `R` by hand recursion | two rule sets; linearity untyped; `T` is defined three times; tangent of `int` is `int`.  (The `max(x, x)` tangent `2v` is a tie *convention*, not an architecture problem: any option can choose an even split; see Stage 4.) |
| Elliott's `D_k` (`a → b × (a ⊸ b)`) | the special case with fibres independent of the point; cannot later express sums, guards or refined domains |
| reverse derivative categories (CRDC) as the implementation | an axiomatic spec (RD.1–RD.7), no typed linearity or dependent tangents; keep as a *semantic check*, not the construction |
| full tangent categories for the syntax | right semantics, too abstract to drive code generation; the locally indexed `Σ_C L` is the concrete instance we need |
| cheap options 0–2 of DesignRoadmap.md §D | leave two rule sets and untyped linearity |

DesignRoadmap.md states that reverse mode "is not a cartesian functor"
(marked unverified).  That is wrong in this formulation: `Σ_C L^op` is
cartesian, so `D⃖` comes from `Universal` like `D⃗`.  Corrected in
DesignRoadmap.md on 2026-12-14.

### Considered and deferred: a differential-category (or presheaf) semantic target (2026-12-16)

Idea: take as the semantic target of Stage 5, in place of `Sets` plus the
hand-built "path `q` has derivative `q′`" relation, a category with real
analysis built in: a cartesian (reverse) differential category of
differentiable maps between finite-dimensional spaces, built over
agda-reals' `IsDerivative` and chain rule; or, further, a presheaf topos
over the category of linear operators, using agda-reals' Kripke–Joyal
internal logic (`Categories.Internal.Logic`) for domains.  Then the chain
rule, linearity and products would be functoriality, and the logical
relation would shrink to "the image of a functor".

Assessment: **not worth it now**, for these reasons.

- The generic glue is already small: `AD.Reverse.Deriv` proves `deriv`
  and `domain` in 7 clauses each (composition, pairing and projections
  are free), plus about 15 lines of `D` and `DI`.  That is all a
  differential category would replace.
- The bulk of the correctness proofs is per-generator and stays under
  any target: the analysis lemmas (`AD.Body.Deriv.Prim`: quotient rule,
  `exp′ = exp`, `log`, `sqrt`, `sin`/`cos`, `max` off ties; `AD.Full.Deriv`
  and `.Max`: tensor generators, strict maximisers) and the transpose
  theorem (`AD.Reverse.Correct`, `AD.Full.Correct`: gather/scatter
  adjointness), which is linear algebra with no analysis in it.
- The domain conditions (`Apart`, `Pos`, `NoTie`, `StrictMax`) are
  uniform on `[l, u]` because pointwise conditions are not enough
  constructively without the fan theorem.  Morphisms on open domains
  would carry the same uniform conditions, so they would move, not go.
- agda-reals' internal logic is for regular, extensive categories (no
  exponentials); a presheaf category over linear operators would be new
  infrastructure, and presheaf constructions risk the 4 GB / 60 s limits.
- A first-order language needs a cartesian differential category, not a
  topos.  Presheaves pay off with higher-order functions and sums
  (Lucatelli Nunes–Vákár), which is Stage 6.

What does remove duplication is Stage 5 as written: one interpretation of
`Σ_C L` replacing the three syntactic `T`s, with the gradient theorems
restated for `D⃖`.

Pick this up again if (a) Stage 6 (sums, guards, higher-order) is started,
or (b) a way is found to state the domain conditions locally (on a cover,
via `⊩-local`) without losing the uniform bounds; the latter is
speculative, since gluing local bounds on a compact interval is the fan
theorem again.

## 2a. Adding a function: four routes

What a user writes to add a function `f`, in order of preference.  The
point of the design is that routes A to C cost little and route D costs
what it must.

| route | you write | proof you write | primal emitted | derivative emitted |
|---|---|---|---|---|
| **A. composite** | a surface definition from existing generators (`tanh x = 1 − 2 / (exp (2x) + 1)`) | none | the parts' ops (fused by `--linalg-fuse-elementwise-ops`) | chain rule over the parts |
| **B. analytic primitive** | a generator, its semantics, `Dσ` as a linear term (scale by `f′`, with `f′` a primal term) | one derivative lemma: agda-reals' `IsDerivative` plus `chain` | its own op | `Dσ` |
| **C. intrinsic** (known expansion) | a generator, an *expansion* `e` over core generators, the MLIR op name | none: `⟦σ⟧ := ⟦e⟧`; the claim "the MLIR op agrees with `e` up to rounding" is a §1.8 entry | its own op | linear part of `D⃗ e` |
| **D. linear or kernel primitive** | a `Λ` generator, its transpose, `adjΛ` (Stage 2) | the adjoint law | its own op | itself (linear) |

Route A is always preferred when `f` is definable.  Its cost is numerical
(choose a stable formula: `1 − 2/(e^{2x}+1)` is exact at ±∞ where
`(eˣ−e⁻ˣ)/(eˣ+e⁻ˣ)` gives NaN), not architectural.

**Route C, the mechanism.**  Stratify the signature: `Σ₀` is the core and
`Σ₁ = Σ₀ + Intrinsic`, where each intrinsic `σ : A → B` carries
`expand σ : 𝓕 Σ₀ (A , B)` and an MLIR name.

- `expand : 𝓕 Σ₁ → 𝓕 Σ₀` comes from `Universal`: core generators go to
  themselves, an intrinsic goes to its expansion.
- Semantics: `⟦f⟧₁ := ⟦expand f⟧₀`.  So `⟦σ⟧ = ⟦e⟧` holds by definition,
  and every semantic theorem for `Σ₀` (transpose, derivative, gradient)
  applies to `Σ₁` by precomposition with `expand`.  Nothing is proved per
  intrinsic.
- Differentiation: `D⃗ σ := (σ , snd (D⃗₀ e))`.  The primal part stays the
  intrinsic, so the forward pass of a gradient program emits `math.tanh`;
  the linear part is the derivative of the expansion, with `e`'s
  intermediates recomputed inside it.  This is well typed because `snd (D⃗₀ e)`
  has exactly the type of a hand-written `Dσ`, and its primal context is
  mapped along the inclusion `ι : 𝓕 Σ₀ → 𝓕 Σ₁`.  `Lin` needs a map on its
  primal terms along `ι` (like `reindex`, strict on all constructors);
  this is the one piece of new machinery.
- Override (optional, as in Stage 0c point 5): a hand-written `Dσ` that
  shares the primal result (`1 − t²` with `t = tanh x`), with a proof that
  it is `≈` to `snd (D⃗₀ e)`.  Not needed for correctness.
- Trust: the equation "MLIR op = expansion" is outside the proofs, as
  `exp`'s semantics already are.  Each intrinsic adds a §1.8 entry (libm
  `tanh` against the composite, differing in rounding and at the
  extremes).  `make test-grad` and `make test-forward` check the pair
  against finite differences.
- Shortcut targets.  An intrinsic is a *shortcut*: the expansion stays
  the specification, and each back end may implement the function as a
  single operation instead of the composite.  Two targets: the MLIR
  printer (`math.tanh` for `tanh`, as for the existing primitives) and the
  Float oracle (`Semantics.Float`, libm's `tanh`).  `tanh` is the model
  case: one libm call instead of `exp`, a division and three arithmetic
  operations, in the primal and in the oracle.  A back end with no
  shortcut falls back to emitting or evaluating `expand σ`, so adding an
  intrinsic never requires every back end to know it.  The agreement of
  shortcut and expansion is tested, not proved (§1.8 entry).
- Scope: scalar intrinsics first.  A tensor intrinsic (a fused softmax
  op, say) is the same mechanism at the Linalg level, and is checked
  against the same oracle.
- Not available before Stage 2: in today's pipeline `D` and `R` could
  differentiate `expand f`, but the gradient's forward pass would then
  emit the composite, not the intrinsic.

## 3. Mapping onto the repository

| concept | today | after |
|---|---|---|
| primal category `C` | `Syntax.Free Σ` | unchanged |
| universal property | `Syntax.Free.Universal` (has `⟦⟧-unique`, line ~131) | unchanged; targets `Σ_C L`, `Σ_C L^op` |
| fibre `L(A)` | none | new linear language, `Syntax.Lin` (stage 1) |
| semantic fibre | `Linear.Lin` (unused by AD) | model of `Syntax.Lin` |
| forward | `AD.Forward*` (bundle `V t = t × t`) | `D⃗` is the specification (stage 2); `AD.Forward`'s `D` stays the emission path, its rules defaulted from `Dσ` or fused per kernel family, proved equal to `E ∘ D⃗` up to `zip` |
| reverse | `AD.Reverse`, `AD.Body`, `AD.Full` | `D⃖` (stage 3) |
| semantic `T` | written three times by recursion on syntax (`AD.Forward.Correct`, `.CorrectRel`, `AD.Reverse.Correct`) | one interpretation into a semantic `Σ L` |
| logical relation | `Syntax.Free.Relation` | generalised to the subscone (stage 5) |
| path derivatives | `AD.Reverse.Deriv`, `AD.Body.Deriv`, `AD.Full.Deriv` | base relation of stage 5 |
| two-result map | `MapPair` (`Signature.Linalg`) | emission detail of `Σ_C L` morphisms |

## 3a. Module map and pitfalls (new modules)

**Module map (all `--without-K --safe`; times are with imports).**

| Module | What |
|---|---|
| `Syntax.Lin.*` | linear fibre language: syntax (`Core`), `≈ˡ` (`Quotient`), `ᵀ` (`Dagger`), model and transpose theorem (`Model`), `Σ_C L^op` (`CategoryOp`), embedding along signatures (`Subst`, `SubstSem`) |
| `AD.Lin.{Forward,Reverse,Tangent}` | generic `D⃗`, `D⃖`, `tan` for any primal signature |
| `AD.Body.Lin*`, `AD.Linalg.Lin*` | linear generators, `Dᴸ`, `Λᵀ`, `adjΛ`, `Link` (`T` = `⟦tan⟧ˡ`) for Body and Linalg |
| `AD.Full.Lin`, `.Adjoint`, `.Forward`, `.Reverse`, `.Correct` | 3b.1: the linear signature `ΛF` of Full, `adjoint`, `D⃗`, `D⃖`, `T-rel` |
| `AD.Body.Lin.Eval`, `.Scalar`, `.EvalSem` | 3b.2: scalar-body `ev`, the predicate `okT` (all objects scalar), `ev-sem`, `ev-tan`, `ev-tanᵀ` |
| `Syntax.Lin.Simplify`, `AD.Full.Lin.Cotangent` | 3b.3: `_ᵀˢ`, `adjointˢ` (in `Syntax.Lin.Model`), `cot`, `ev-adjoint` |
| `AD.Model`, `AD.Body.Semantics`, `AD.Full.Semantics` | the specification `dot`, `T`, `Def` (generic), and per signature `⟦_⟧ᴳ`, `Tᴳ`, `Defᴳ`, `dotS`, `DefS`, `M`; no reverse mode in them (split out of the `Correct` modules, which were then deleted, 2026-12-19) |
| `AD.Model.Deriv`, `AD.Body.Deriv`, `AD.Full.Deriv`, `NN.Loss.Deriv` | `T` is the true derivative along paths; `grad` (`Rᵉ`) computes the true gradient (`reverse-deriv`, `gradient¹`, `loss-gradient`) |
| `AD.Full.Lin.Emit`, `.EmitCorrect`, `AD.Select` | 3b.4, 3b.6: `Rᵉ`, `gradᵉ`, `grad`; the theorem `rev-adjointᵉ` (`Rᵉ f` is the transpose of `T f`) |
| `AD.Body.Lin.Domain`, `AD.Full.Lin.Domain` | §0 step 1a: `Def-tan` (`M.Def f x → DefL (tan f) x`), `rev-adjoint-Def` |
| `AD.Full.Lin.Eval`, `.EvalSem` | 3b.2: `ev : Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y)` over `Signature.Full`, and `ev-sem : EvSem t (ev t)` |

**Facts a newcomer will trip over.**
- `ev` for Full is `Maybe`-valued: `nothing` exactly on terms mentioning
  `lscatterIx` (the transpose of `gather`, no primal generator).  The
  deferred fix is `scatterIx` (§0, parked; the "Later option" under 3b.2
  in §7).  `ev-sem` says nothing about
  `nothing`.
- `ev-sem` for Full relates by `Eq` (entry by entry on tensors), never
  `≡` on tensors (no extensionality).  `lobj` at a float type is the type
  itself; at an integer type the tangent is `𝟘`, so `lobj` is `𝟙`.
- `AD.Body.Lin.Eval.ev` treats a tensor object as `𝟙` (placeholder) and
  is right only on terms with `okT`; it is used only for scalar bodies
  (`tan b`, `(tan b)ᵀ`, with `scO` source).  `Full.Lin.Eval` has proper
  tensor zeros/sums (`zeroT`, `plusT`).
- Generators at a variable scalar type `s` are stuck: split on `s`
  (`byS`, `byFloat`, `byWord` in `AD.Body.Lin.Scalar`; `fromTanSc`,
  `toTanSc` in `AD.Full.Lin.Eval`, then `from-eq`, `to-eq` in the
  proofs).  Predicates that must be `tt` at each generator are `Bool`s
  (`okT`) for that reason.
- Agda pitfalls met: unresolved implicit `Γ`/objects of `0ˡ`, `π₁ˡ`,
  `idˡ` (pass `{Γ = Γ} {X = …} {Y = …}` explicitly); irrelevant
  `{fl}`/`{w}` flags must be pattern-bound in generator clauses
  (`ge s {fl}`), or the term does not reduce; `where`-local helpers
  cannot be referred to from another module (hence `transGo` etc. are
  top-level).
- Tests that must be able to fail: STYLE.md applies.  Mutating `ev`
  (e.g. swapping the arguments in `negl`) makes `EvalSem` fail; keep
  that property.

## 4. Stages

Stage 0 is a design and spike stage with a go/no-go decision.  Each
later stage adds modules beside the existing ones; nothing is deleted
until its replacement passes the same tests.  At the end of every stage:
`make check`, `make profile` (no module over 60 s, total not regressed by
more than run-to-run noise), and the stage's own tests; then record the
result (files, lines, timings) in a "Result" note at the end of this file.

### Stage 0: design on paper and two spikes (go/no-go)

*Status: done 2026-12-14, go (§7, "Stage 0 result").*

Nothing in `src/` changes except scratch spikes under `build/scratch/`.
Outputs are written into §7 of this file.

**0a. Grammar, for scalar `Body` only.**  Fix, for a primal context
`Γ` (an object of `C`) the judgement `Γ ⊢ X ⊸ Y` with `X, Y : LinObj`,
`LinObj ::= 𝟘 | ⌈t⌉ | X ⊕ Y` (so `Tan` is a recursion on `Obj`, with
`Tan` of integer and boolean scalars `= 𝟘`; decide the `Tan` of an
integer tensor here).  Terms: `idˡ`, `_∘ˡ_`, `0ˡ`, `_+ˡ_` (homs form
commutative monoids, `∘ˡ` bilinear), `⟨_,_⟩ˡ`, `π₁ˡ`, `π₂ˡ`, `[_,_]ˡ`,
`ι₁ˡ`, `ι₂ˡ`, and `lgen λ p` for `λ : Λ P X Y`, `p : Γ ⇒ P` (the linear
generator reads the primal through `p`).  Scalar `Λ`: `scale : Λ S ⌈t⌉ ⌈t⌉`
(`v ↦ p · v`).  Reindexing `h*` substitutes `p ↦ p ∘ h`.  `≈` is the
least congruence containing the category, biproduct and bilinearity laws
**and congruent for `≈` of the primal morphisms inside `lgen`** (equal
primal arguments give equal terms).  Semantic facts (`scale p + scale q
= scale (p + q)`) are not in `≈`; they are in the model.  Write the
dagger on this grammar and check its laws on paper, including that `ᵀ`
sends projections to injections and pairing to copairing (this is what
makes `ᵀ` a *cartesian* functor `Σ_C L → Σ_C L^op`).  Also write `ev`
(0c).

**0b. Agda feasibility spike (scratch).**  `Σ_Body L` as an
agda-categories `CartesianCategory` over the grammar of 0a, with `Body`
as `C`; check the 60 s / 4 GB limits on this one module.  If it is
beyond the limits, find the split (hom equality as a record, reindexing
in its own module) or stop.  The spike also states `D f ∘ zip ≈ zip ∘ E
(D⃗ f)` (0c, point 3) over scalar `Body` and proves the product,
projection and composition cases, including `zip` on products and
`Tan = 𝟘` components, and the functoriality of `E` (`ev` of a
composite, `ev` of a reindexed term).  Those are where the induction
could fail; the go decision is not made from reading alone.

**0c. The emission question (the go/no-go).**  The forward emission
must keep the fused pair kernels (variant C: `mapPair`, `mapReducePair`).
The composite `(g,g′) ∘ (f,f′) = (g ∘ f, f* g′ ∘ f′)` separates primal
and linear parts, and the layer structure that told us to fuse them is
lost, so emitting the composite will not recover variant C (MLIR does
not fuse multi-result producers: measured).  The proposed resolution,
*to be checked here*:

1. define `ev : (Γ ⊢ X ⊸ Y) → (Γ × ⟦X⟧ ⇒ ⟦Y⟧)` in the target
   signature (evaluate a linear term at a direction; `ev (scale p) =
   mul ∘ ⟨p ∘ π₁ , π₂⟩`), with `ev (g ∘ˡ f) = ev g ∘ ⟨π₁ , ev f⟩` and
   `ev (h* f) = ev f ∘ (h × id)`;
2. `E (f , f′) = ⟨ f ∘ π₁ , ev f′ ⟩` is then a cartesian functor
   `Σ_C L → 𝓕 Σ′` *up to semantic equality*, and **emission of forward
   mode stays the existing bundle functor `D`** (generators map to pair
   kernels; the current `AD.Forward`), not `E ∘ D⃗`;
3. the theorem `E ∘ D⃗ ≈ D` *up to `zip`* (in every model):
   `D f ∘ zip_A ≈ zip_B ∘ E (D⃗ f)`, where `zip_A : A × Tan A ⇒ Bun A` is
   a morphism of `𝓕 Σ′` by recursion on `A` (interleave values and
   tangents; insert `0` where `Tan` is `𝟘`).  It does **not** follow from
   `⟦⟧-unique`: that compares functors with the same object map, and
   `D` (`Bun (A × B) = Bun A × Bun B`) and `E ∘ D⃗` (`(A × B) × (Tan A ⊕
   Tan B)`) differ, and neither can be changed while keeping products
   strict.  Prove it by direct induction on `f`, as `D-correct` is proved
   today (seven cases; composition by the hypothesis on each side).  The
   generator case is the per-generator lemma: `Dᴳ σ ∘ zip ≈ zip ∘
   ⟨σ ∘ π₁ , ev (Dσ)⟩` (for a kernel family, a fusion lemma of the kind
   `Fuse` and `MapFuse` already prove; for the default rule of
   point 5, immediate from `unzip ∘ zip ≈ id`).  Integer tangents need one more lemma:
   `D` keeps zero integer tangents zero (true of the current rules);
4. reverse needs no pair kernels (a primal pass then a transposed linear
   pass at the cotangent), so its emission is `E^op (f , f′) =
   ⟨ f ∘ π₁ , ev (f′ᵀ) ⟩` on composites, with the primal shared by CSE as
   `AD.Reverse` already does;
5. **one rule per generator, with an optional fused override.**  `D`'s
   generator rule defaults to `Dᴳ σ := zip ∘ E (σ , Dσ) ∘ unzip`: correct
   by definition, unfused.  Only the kernel families (map, the sum and
   max reductions, later `Kernel`) override it with a fused pair kernel,
   built generically from the scalar `D b`, and one fusion lemma *per
   family*, not per generator.  A user adding an opaque op writes only
   `Dσ` (and a transpose if it is linear).

Spike on matmul (`mapReduce sum` with `mulBody`) and a two-layer MLP at
the scalar-plus-kernel level on paper: write `Dσ` as a linear kernel
with body `D b`, write the pair kernel, and state the lemma of point 3.
**Go** if the lemma is a pointwise equality of the reference semantics,
the scratch proof of 0b went through, and the emitted forward code is no
worse (`make test-forward` identical; `make size-forward` and
`make bench-forward` not worse); **no-go** (fall back to
DesignRoadmap.md options 1, 2, 3) if the forward path would need a
horizontal-fusion pass over arbitrary programs.

**0d. Decide the tie convention: keep `≥`** (every maximiser receives
the tangent) through Stages 2 to 4.  `relu = max(x, 0)`, so ties at 0 are
common and the MNIST gates (97.55%, 97.42%) depend on it.  A change
(even split, with a count in the bundle for folds) is a separate change
with its own MNIST gates and a PLAN.md §1.8 entry.

**0e. Two-level structure.**  A tensor `map`'s linear part is a linear
kernel whose body is a scalar linear term (`D b` in `Σ_Body L`).  State
the tensor-level `Λ` entries (`lmap fs b′`, `lreduce`, `lscatter`) and how
`Tan (Tsr Z s) = Tsr Z (Tan s)` lifts the scalar fibre.

Done when: 0a to 0e are written into §7, 0b has a measured time, and 0c
has an explicit **go** or **no-go**.  The decision also asks whether
`D⃖` (Stage 3) pays for the machinery: Stage 2 itself adds no capability
and leaves emitted forward code as it is; its value is the single source
of `Dσ` and the transpose.

### Stage 1: the linear fibre language

*Status: done 2026-12-14 (§7, "Stage 1 result").*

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

*Status: done 2026-12-19.  The theorem is proved for Body and Linalg (below, and §7 "Stage 2 progress"); the rest was closed by decision (§0, finish line step 3; §7, "Closing Stage 2").*

Scope: scalar `Body` first, then the Linalg constructors entered as
hand-written linear generators of `Λ` (`lmap`, `lreduce`, `lscatter`)
whose bodies are scalar linear terms.  The unified `Kernel` is Stage 4.
Emission of forward mode stays the bundle functor `D` (with the default
and override rules of Stage 0c, point 5); `D⃗` is its specification, and
the new theorem is `E ∘ D⃗ ≈ D` up to `zip` (Stage 0c, point 3).

- `Σ_C L` as an agda-categories `CartesianCategory` (strict products, as
  `Universal` expects), its laws from stage 1's `≈` and reindexing.
- `D⃗` by `Universal`; the scalar `Body` generators' `Dσ` (formulas as in
  `AD.Forward.Body.Syntax`, now as linear terms in a primal context).
- Emission: `ev`, `E` and `zip` of Stage 0c; `D`'s generator rules as
  default (`zip ∘ E (σ , Dσ) ∘ unzip`) or fused override; the theorem
  `E ∘ D⃗ ≈ D` up to `zip`, by direct induction (one fusion lemma per
  kernel family, semantic, entry by entry).
- Tensors: `map` and the sum reductions as in the current
  `AD.Forward.Linalg` (the current `MapPair`/`mapReducePair` output is
  the emission target); max reductions as today (second pass) until Stage 4.

Done when: `E ∘ D⃗ ≈ D` (up to `zip`) is proved for scalar `Body` and for
every Linalg generator; `D`'s rules for those generators are the
override or default of Stage 0c, with no other hand-written forward
rule; and `make test-forward`, `make bench-forward` (variant C) and
`make size-forward` give results no worse than before the stage
(`make test-forward` identical).  Default rules add pairings and
projections, so term shapes may differ; the semantics and the cost may
not.
Add to `make test-forward` one op that uses the default rule, and check
it against finite differences.

**Status (2026-12-15).**  Proved for scalar `Body` (plain `≡`, syntactic
`ev`) and for every Linalg generator (§7, "Stage 2 progress"), with
three differences from the text above: (1) a fourth linear generator,
`lmask`, for the max reductions; (2) for Linalg the theorem is
`D-correct` plus a relation `T-rel` to the *semantic* evaluation of
`tan f`, up to the tangents of integer tensors, because tensors are
functions (no extensionality) and the tangent `D` computes at an integer
tensor is a sum of zeros; (3) `D`'s Linalg rules are unchanged, not yet
derived as defaults (`zip ∘ E (σ , Dσ) ∘ unzip`), so "no other
hand-written forward rule" is open.  Remaining for Stage 2: the
default-rule test against finite differences, the default-rule
derivation (or a decision to keep the fused rules as the only
overrides, with `D-correct` as their proof), and `make bench-forward`.
The Linalg transposes moved to Stage 3.

### Stage 2b: intrinsics (route C of §2a)

*Status: parked (§0).*

After Stage 2's `D⃗`.  Add `Intrinsic`, `expand`, the semantics through
`expand`, the `Lin` map along `ι`, and `D⃗ σ = (σ , snd (D⃗₀ e))`.  Then add
`tanh` as the first intrinsic.

Done when: `tanh` is added by (a) one `Intrinsic` entry with its expansion
and `math.tanh`, (b) the surface name, (c) a §1.8 entry, (d) test cases
(gradient and forward, finite differences); no AD file and no proof
change; the gradient program's forward pass emits `math.tanh`; and
`make test-grad`, `make test-forward` pass.  Record the files and lines
against the baseline in §7.

### Stage 3: reverse mode as `D⃖`

*Status: done for Body and Linalg (§7, "Stage 3 progress"); emission and Full continued as Stage 3b.*

Carried in from Stages 1–2 (state at 2026-12-15): the dagger `ᵀ`, the
model's transpose theorem and `adjΛ` exist for the scalar `Body`
generators (`AD.Body.Lin.Adjoint`; `subl` is a generator, so `Λᵀ` is
not an involution on `ΛB`, and nothing needs it).  `ΛL` (Linalg, Stage 2)
has no transposes yet.  `AD.Tan` gives integer types the zero tangent, so
their cotangent is `𝟘` and zero cotangents of integer type cost nothing.

- **Linalg transposes and `adjΛ`** (the first task; `AD.Linalg.Lin`):
  - `lreduce g` ↦ the gather through `g`, i.e. `lmap s (fromⁱ g ∷ []) π₁`
    (a broadcast); `lscatter g` ↦ the gather through the affine `g`,
    `lmap s (g ∷ []) π₁`; `lmask` is self-adjoint (a diagonal).
  - `lmap s fs b` ↦ one *weighted scatter* per input `i`:
    `w ↦ (t ↦ Σ_{z : fᵢ z = t} ∂ᵢb(xs at z) · w z)`.  This needs a new
    generator (`lscatterW s fs b i`, the shape `AD.Full` writes by hand)
    and the partials `∂ᵢb`, which come from the body's linear part
    (`tan b` at unit directions).  That requires the link
    `T b a da ≡ ev (tan b) (a , da)` at float scalars, which follows
    from `AD.Body.Lin.Correct.D≡E` and `AD.Forward.Body.D-correct`
    (not yet stated).
  - The pairing on tensors is a real one (`Σ_z x z · y z` at the model's
    float type `s₀`); `AD.Body.Lin.Adjoint.space` uses 0 at tensors,
    which is enough for Body (no tensors) and for the Stage 2 evaluation
    (only `Car`, zero and plus), not for `adjΛ` of `ΛL`.  The proofs
    swap sums (`Linear.Sum`: `∑-comm`, sifting `∑-δˡ`/`∑-δʳ`) and are
    the gather/scatter duality `AD.Full.Correct` already proves for
    `map`, `reduce`, `mapReduce` and `scatterᵃ`; read it first and reuse
    its lemmas.
  - Domains: `Defᴸ` stays `⊤` except `divR` (non-zero divisor).
- `Σ_C L^op` as a `CartesianCategory`; `D⃖` by `Universal`, with
  generators `(σ , (Dσ)ᵀ)`, so no reverse rule is written.  Generic in
  the signature like `AD.Lin.Forward`: the cast lemmas there are the
  template.
- Theorem: `D⃖ f` and `D⃗ f` have transposed linear parts, for every `f`
  (from `⟦⟧-unique`, both functors agreeing on generators).
- Emission `E^op` (Stage 0c) to the current shape `A × Cot B ⇒ Cot A`.
  Keep symbolic zeros (`Rᵒ` in `AD.Reverse`), now as zeros of the
  biproduct.  As in Stage 2, for Linalg the comparison with the emitted
  program is entry by entry (`Signature.Linalg.Pointwise`), and integer
  tensors need the same care (a sum of zeros is not the literal 0).

Done when: `adjΛ` holds for every `ΛL` generator; `make test-grad`
passes; `make mnist-train` reaches the current accuracy (97.5%) at
comparable speed (`make bench`); then `AD.Reverse`, `AD.Body`, `AD.Full`
can be retired in a separate change.

### Stage 3b: reverse mode for the full signature, and emission

*Status: done 2026-12-15 to 2026-12-19 (§7, "Stage 3b results"; 3b.5: §7, "Retiring the old reverse mode").*

Added 2026-12-15 after Stage 3's proofs (§7, "Stage 3 progress" and
"Emission `E^op`: scoping").  Stage 3 proved `adjΛ` and `D⃖` for the Body
and Linalg signatures separately; the programs of the tests and MNIST are
over `Signature.Full`, and an emitted `ev` needs tensor zeros and sums,
so the emission is over `Full`.  Steps, each with its own check, in
order; "Done when" is Stage 3's.

- **3b.1 Linear signature of `Full`** (`AD.Full.Lin`, new): `Λ` for the
  Cmp and Iota generators, and the sum of Body, Cmp, Linalg, Iota.
  `Dᴸ`, `Λᵀ`, `adjΛ`, `D⃗`, `D⃖`, `D⃖≡` for `Full`, and the forward
  agreement for the new generators.  Open points: `lt` (derivative 0),
  `cast` between floats (the `DefCast` restriction of `AD.Full.Correct`:
  no cotangent at `s₀`), `iota`/`uitofpᵀ`/`scalarᵀ` (0), `gather`
  (tangent: the same gather; transpose: a scatter by the data-dependent
  index, a new generator `lscatterIx` with its adjoint law).
- **3b.2 `ev` into `Full`** (done 2026-12-16): the program `ev t`
  (`AD.Full.Lin.Eval`) for every linear generator and `ev-sem`
  (`AD.Full.Lin.EvalSem`): where `ev t = just e`, `e` computes `⟦ t ⟧ˡ`
  entry by entry.  Consequence: the emitted program is adjoint to `T f`
  (composition of `ev-sem`, `adjoint`, `T-rel`; not yet one theorem).
- **3b.3 Symbolic zeros**: a simplifier on linear terms, sound for `≈ˡ`;
  a PLAN.md §1.8 entry (skipped `0 · y`).
- **3b.4 `E^op`** and `grad` through it behind a flag (done; default since 2026-12-19); `make test-grad`,
  `make mnist-train`, `make mnist-train-cnn`, `make bench` against the
  current `Rᵒ` (accuracies 97.55% and 97.42%, comparable speed).
- **3b.5 Retire** `AD.Reverse`, `AD.Body`, `AD.Full` in a separate
  change, after 3b.4.

Status is recorded under §7 as each step lands.

#### 3b.5: retiring the old reverse mode (done 2026-12-19; §0 steps 1 and 2)

*Done 2026-12-19; the plan as it stood before is kept below.*

Retire `AD.Reverse`, `AD.Body`, `AD.Full` (2026-12-19: the
`useLin` switch and `Old.grad` are gone; the semantic base is split out;
what is left is below).  It is mostly a proof port, not a deletion.
Baseline `make profile` 2026-12-19: 70.6 s in all, slowest
`AD.Full.Correct` 4.9 s.

*Already done.*  The semantic specification (no reverse mode in it) is in
`AD.Model` (`dot`, `T`, `Def`, generic), `AD.Body.Semantics` and
`AD.Full.Semantics` (`dotS`, `DefS`, `⟦_⟧ᴳ`, `Tᴳ`, `Defᴳ`, `M`, ...).  Every
`Lin` module and `AD.Forward.Body` imports those.  `AD.Reverse.Correct`'s
`Model` re-exports `AD.Model`'s, and the two `Correct` modules re-export
the `Semantics` modules, so the files below are unchanged.

*What still depends on the old reverse mode, and what to do with it.*

| Item | Depends on | Plan |
|---|---|---|
| `AD.Reverse`, `.Correct` (the `Proof` half: `correct`, `correctᵒ`), `.Deriv` | `Rᴳ`, `Zᴳ`, `Rᵒ` | delete with the rest; keep nothing but `AD.Model` |
| `AD.Body` (`R`, `Rᴳ`, `Zᴳ`, `Rᵒ` on bodies), `AD.Full` (`Rᵒ`, `Cot`, `embed`, ...) | the rules themselves | delete; no `Lin` module imports them directly (checked 2026-12-19), but `AD.Forward.Body.Syntax` does (next row), so every `Lin` module depends on `AD.Body` through `AD.Forward.Body` until `fwd-over-rev` is decided |
| `AD.Body.Correct`, `AD.Full.Correct` (the proofs `genOK`, `zgOK`, `correctᵒ`; 363 + 865 lines) | `AD.Body`, `AD.Full`, `AD.Reverse.Correct` | delete the proofs; the re-exports go away with them |
| `AD.Body.Deriv` (+ `.Prim`), `AD.Full.Deriv` (+ `.Max`), `AD.Reverse.Deriv`, `NN.Loss.Deriv` (about 1500 lines): "the gradient is the derivative" | was stated for `Rᵒ` | restated for `Rᵉ` 2026-12-19 (§0 step 1b), except `AD.Body.Deriv`'s corollaries `reverse-deriv`, `reverse-derivᴿ`, `gradient`, `gradient-line` (bodies have no `Rᵉ`): delete those, keep `deriv`, `domain`, `D`, `line` |
| `NN.Loss.Def` | imports `AD.Full.Correct` (`FC.dot`, `FC.Sm`, `FC.⟦_⟧ᴳ`), `AD.Body.Correct` (`DefS`) | its `Unc` statements are about `Rᵉ` since 2026-12-19 (`*-correctᵉ`); repoint the imports to the `Semantics` modules |
| `AD.Forward.Body.Syntax` | `fwd-over-rev f = D (R f)` uses `AD.Body.R` | not used anywhere else (re-exported by `AD.Forward.Body` only); DesignRoadmap.md item mentions it.  Either drop it, or define it over the new reverse mode once `Body` has `Rᵉ` (it needs a reverse mode for bodies, `AD.Body.Lin` has `(tan b)ᵀ`) |
| `AD.Forward.Body` | an unused `open import AD.Body using (R)` | removed 2026-12-19 (the dependency stays through `.Syntax`, above) |
| docs | PLAN.md (about 20 references to `Rᵒ`, §1.8's deviation entry), README, PERFORMANCE.md, STYLE.md | reword in the same change |

*Gap in the replacement.*  `AD.Full.Lin.Cotangent` proves `ev (cot f)`
against `T f`, but `grad` is `Rᵉ`, which wraps it in `toCot`/`fromCot`.
The wrapper theorem `rev-adjoint` (module `AD.Full.Lin.EmitCorrect`)
closes that gap (3b.6, §7).  `ev` is `Maybe`-valued: the theorem is
vacuous on `nothing` (a program with `lscatterIx`).

*Order.*  (1) the wrapper theorem; (2) restate the loss theorem
`NN.Loss.Deriv` for `Rᵉ` first (the smallest consumer: it shows what a
restated `reverse-deriv` has to look like); (3) `AD.Body.Deriv`,
`AD.Full.Deriv`, `AD.Reverse.Deriv`; (4) delete.  Check after each step
that nothing in `AD.Full.Lin.*` imports a module about to go.

### Stage 4: generators with bodies (kernels)

*Status: designed on paper (the design note below); parked (§0).*

- One `Kernel c fs g b` generator in Linalg (reads `fs`, write map `g`,
  possibly affine, combiner `c`) whose body returns a *product* of scalars
  and whose result is the matching tuple of tensors, so that `MapPair`
  and `mapReducePair` are instances and the signature is closed under
  `D` (today `D`'s target `Linalg ⊕ MapPair` has no rules for `MapPair`,
  so second derivatives of emitted programs do not exist); `map`, `reduce`, `mapReduce`, `scatterᵃ`,
  `MapPair` become smart constructors.
- Its derivative is a primal kernel and a *linear kernel* in `L` whose
  body is `D b`; the transpose of a linear kernel with `n` linear inputs
  is `n` kernels each writing through its read map (the shape `AD.Full`
  writes by hand).  This is new (CHAD does only `map`); write the
  transpose and its proof first, on paper, in this file.
- Combiners: sum is linear; `max` needs a bundled combiner (value,
  tangent), unit `(−∞, 0)`; prove it a commutative monoid.  Ties: keep
  the current `≥` convention (Stage 0d).  An even split needs a count in
  the bundle (value, tangent sum, count): pairwise halves would give
  `((a′+b′)/2 + c′)/2`, not `(a′+b′+c′)/3`.
- Second derivatives of tensor programs: add a test (needs the product
  body above).

Done when: every Linalg program differentiates by the single kernel rule;
all tests and benchmarks of stages 2–3 hold.

**Stage 4 design note (2026-12-19, on paper; nothing implemented).**

*What exists.*  `Linalg` has four generators (`map`, `reduce`, `mapReduce`,
`scatterᵃ`) and a separate two-result signature `MapPair` (`mapPair`,
`mapReducePair`, the target of `D`).  The linear fibre has one family per
primal generator (`lmap`, `lreduce`, `lscatter`, `lmask`, `lgather`,
`ltrans`), each with a hand-written transpose and its own adjointness
proof (`AD.Linalg.Lin.Adjoint`, 367 lines), a case in `ev`
(`AD.Full.Lin.Eval`, 320 lines) and in `ev-sem`
(`AD.Full.Lin.EvalSem`).  A new primitive over tensors still costs a
forward rule, a transpose, an `ev` case and an adjointness proof;
Stage 4 is about making the tensor part as uniform as the scalar part.

*The kernel.*  `kernel s c ps fs g b` reads primal tensors through `ps`,
reads input tensors through `fs`, writes through `g : Z ⇒ᵃ T` (an index
map or an affine map, so windows are in) with combiner `c`; the body
`b : Args (Ps ++ Ss) s ⇒ S s × … × S s` returns a product of `n` scalars
and the result is the matching tuple of tensors.  `map`, `reduce`,
`mapReduce`, `scatterᵃ` and `mapPair`, `mapReducePair` are instances.

*The linear kernel and its transpose* (the new mathematics, as the plan
asked, written first).  A linear kernel has primal reads `ps`, linear reads
`fs` and a body `β` linear in its `Ss`-arguments, that is
`β(p, x) = Σᵢ βᵢ(p)·xᵢ`; the βᵢ are the components of the body's own
transpose (`(tan b)ᵀ` of `AD.Body.Lin`, which exists).  With sum combiner,
at `t`: `(L v)(t) = Σ_{z : g z = t} Σᵢ βᵢ(p z)·vᵢ(fᵢ z)`.  Then
```
(Lᵀ w)ᵢ(u) = Σ_{z : fᵢ z = u} βᵢ(p z)·w(g z)
```
that is, `Lᵀ` is `n` linear kernels, the `i`-th reading `w` through `g`
(a linear read), the primals through `ps`, writing through `fᵢ` with the
sum combiner, with body `βᵢ(p)·ω` (one linear input).  They can be one
kernel with a product body.  Adjointness:
`⟨ L v , w ⟩ = Σ_t Σ_{g z = t} Σᵢ βᵢ vᵢ(fᵢ z) w(t) = Σᵢ Σ_z βᵢ(p z) vᵢ(fᵢ z) w(g z) = Σᵢ Σ_u vᵢ(u) Σ_{fᵢ z = u} βᵢ(p z) w(g z) = Σᵢ ⟨ vᵢ , (Lᵀ w)ᵢ ⟩`,
the middle step being the reindexing already proved as
`Linear.Einsum.Adjoint` (`adjʳ`, `adjʳᶠ`), used today separately in
`ltrans` (read through `fs`, write through `id`), `lscatter` (read through
`id`, write through `g`) and `lgather` (read through `g`, write through `id`).  So one proof
replaces the six.  The transposes written to a non-injective `fᵢ` (a
window read) need the sum combiner over an affine write map, which the
primal `mapReduce` does not allow today (`validMapReduce` asks for
distinct results; windows go through `scatterᵃ` and its zero-fill and
accumulate lowering in `Codegen`): that restriction is lifted by
allowing affine `g` with sum combiner in the primal kernel, so the
emitter's `scatterᵃ` path becomes the kernel's general case.

*`max`.*  Not a new combiner: the tangent of a `max` reduction is a **sum**
kernel whose body has the primal result as one more primal read
(`y = max-result`, read through `g`) and the factor `[b(p z) ≥ y(g z)]`,
which is what `lmask` is today; it needs no bundle.  A bundled
combiner `(value, tangent)` with unit `(−∞, 0)` is needed only to
compute primal and tangent in one pass (a forward-mode fusion), and an
even split at ties needs a count in the bundle (the plan's earlier
remark).  Neither is needed for correctness; keep `≥` (0d).

*Cost and order* (estimates from module sizes; none measured).
 1. *4a, the kernel beside the old generators* (about 6 modules:
    `Signature.Linalg`, `.Pointwise`, `.DecEq`, the reference semantics, the
    `Codegen` lowering, the tests): add `kernel`, prove `map … = kernel …`
    by `refl` in the reference semantics, emit it, run `make test-linalg`.
    No deletion.  About a week.
 2. *4b, forward over kernels*: `Dᴳ` for `kernel` in `AD.Forward.Linalg`
    (its `Dᴳ-ok` for `mapReduce` is the template), `D-correct`; closes `D`
    over `MapPair`, which gives second derivatives and the test the plan
    asks for.  About a week.
 3. *4c, the linear kernel and the transpose above*: `lkernel`, its `ev`
    case and `ev-sem`, `adjointness` (one proof, replaces
    `AD.Linalg.Lin.Adjoint`'s six), `T-rel` for it; then `lmap` and the
    rest become smart constructors.  The bulk: about 8 modules and the
    longest proofs.  Two to three weeks.
 4. *4d, `max` through the extra primal read* in place of `lmask`.  A few days.
 5. *4e*, the deletions, the docs, `make profile` (`AD.Full.Lin.EvalSem` is
    already 2.9 s; one general case should be smaller than the six).

*Risks.*  The affine-write sum kernel changes the emitted IR of the
convolution gradients (checked by `make size-forward`, `make test-grad`
and the MNIST gates); `ev` and the emission are tied to the generator
list, so the product-bodied result needs the lowering (`region` in
`Signature.Linalg`) to yield several values; `mapPair` already lowers a
pair body, but I have not read that code to see how much carries over.  The tests that must fail when a
rule is wrong: swap `i`-th and `j`-th write maps in the transpose and
`make test-grad` must fail.


### Stage 5: correctness by subsconing

*Status: the part needed for 3b.5 is §0 step 1; the full subsconing construction is not planned.*

- Semantic target: primal `Sets`, fibres from stage 1's model; one
  interpretation `⟦_⟧` of `Σ_C L` (replacing the three syntactic `T`s).
- Logical relation on `𝓕 Σ`: at base types, "path `q` has derivative
  `q′`, and the linear part maps `q′` to the derivative of `f ∘ q`"
  (the `D` relation of `AD.Body.Deriv`); products componentwise.
  Generator obligations are the existing `genD` lemmas.
- Domain conditions (`DI`, `Def`) stay hypotheses inside the relation.
- Optional: CD6 and CD7 in the model (not by construction; the
  path-derivative relation does not need them).

Done when: the gradient theorems of `AD.Body.Deriv` / `AD.Full.Deriv`
are restated for `D⃖` and hold.

Status (2026-12-19): the pairing theorem for `Rᵉ` exists
(`rev-adjointᵉ`, 3b.6), which is the `OK` half of what `reverse-deriv`
used.  The restatement is done since: `Def-tan` and `rev-adjoint-Def`
(`AD.Full.Lin.Domain`) and the theorems of `AD.Full.Deriv` (§7, "Domain
lemma" and "Restatement for `Rᵉ`").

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

### Stage 0 result (2026-12-14)

**Decision: GO** for Stage 1, with the changes and caveats below.  The
spike is in `build/scratch/spike/` (git-ignored; 526 lines): `LObj`,
`Lin` (syntax, `≈ˡ`, `reindex` and its lemmas), `SigmaL` (`Σ_C L` as an
agda-categories `CartesianCategory`), `BodyL` (Body's linear
generators, `ev`, `tan`), `BodyLCorrect` (the theorem), `Univ` (`D⃗`
from `Universal`).  All are `--without-K --safe`, with no `with`,
`rewrite`, instance, postulate or hole.

**0a. Grammar, as built.**
- `LObj Base ::= 𝟘 | ⌈b⌉ | X ⊕ Y`; `Tan : Obj → LObj` with `Tan 𝟙 = 𝟘`,
  `Tan (A × B) = Tan A ⊕ Tan B`.
- `Lin Γ X Y` (context `Γ : Obj`): `idˡ`, `_∘ˡ_`, `0ˡ`, `_+ˡ_`, `π₁ˡ`,
  `π₂ˡ`, `⟨_,_⟩ˡ`, `[_,_]ˡ`, `lgen l p` (`l : Λ P X Y`, `p : Γ ⇒ P`).
  **Deviation from the plan:** `ι₁ˡ`, `ι₂ˡ` are derived (`⟨idˡ,0ˡ⟩ˡ`,
  `⟨0ˡ,idˡ⟩ˡ`), and pairing and copairing are primitive, so that `ev` of
  a pair is a pair (no `a + 0`).
- `≈ˡ` has 26 constructors: equivalence; congruence for every
  constructor, and `lgen-resp` (primal `≈` inside `lgen`); category;
  commutative monoid and bilinearity; product; coproduct (via `ι`);
  `𝟘` terminal and initial.  `reindex` is strict on all constructors
  and `lgen l p ↦ lgen l (p ∘ h)`.  Proved: it respects `≈ˡ` and the
  primal `≈`, `reindex id ≈ˡ id`, `reindex (g∘k) ≈ˡ reindex k ∘ reindex g`.
- `Σ_C L`: objects `Obj`, `Hom A B = (f : A ⇒ B, f′ : Lin A (Tan A) (Tan B))`,
  `(g,g′) ∘ (f,f′) = (g∘f, reindex f g′ ∘ˡ f′)`, product `A × B` with
  `⟨(f,f′),(g,g′)⟩ = (⟨f,g⟩, ⟨f′,g′⟩ˡ)`, terminal `(𝟙, 𝟘)`.  Cartesian
  *using only the category, product and `𝟘` axioms*; the monoid,
  bilinear and coproduct axioms are for the dagger.
- Scalar `Λ` for Body: `mulL p : v ↦ p·v`, `mulR p : v ↦ v·p`,
  `divR p : v ↦ v÷p`, `negl : v ↦ 0−v`, `subl : (v,w) ↦ v−w`.  Each of
  the 17 Body generators has a linear term `Dᴸ σ`.
- Dagger, on paper (not mechanised): `idᵀ = id`, `(g∘f)ᵀ = fᵀ∘gᵀ`,
  `0ᵀ = 0`, `(f+g)ᵀ = fᵀ+gᵀ`, `π_iᵀ = ι_i`, `⟨f,g⟩ᵀ = [fᵀ,gᵀ]`,
  `[f,g]ᵀ = ⟨fᵀ,gᵀ⟩`, `(lgen l p)ᵀ = reindex p lᵀ` where `Λ` supplies
  `lᵀ : Lin P Y X`.  Scalar `Λ`: `mulL`, `mulR`, `divR`, `negl` are
  self-adjoint; `subl ᵀ = ⟨idˡ, lgen negl !⟩ˡ`.  Checked: each axiom's
  transpose is an axiom of the dual list (product ↔ coproduct, with
  `[idˡ,0ˡ] ≈ˡ π₁ˡ` by `copair-uniq`; monoid and bilinear laws are
  self-dual; `𝟘-term ↔ 𝟘-init`), and `ᵀ` commutes with `reindex` up to
  `≈ˡ` (`reindex-∘`).  So `ᵀ` is a cartesian functor
  `Σ_C L → Σ_C L^op`, strict on products.
- `Tan` of integers: **𝟘** (and integer tensors `𝟘`, float tensors
  `⌈tensor⌉`), as planned.  **The spike used `Tan (scalar s) = ⌈s⌉` for
  every `s`** (as the bundle `D` does today), to avoid a case split on
  `s` in 17 generators; this refinement is not done, see caveat 1.

**0b. Feasibility.**  `Lin` 1.4 s, `SigmaL` 2.4 s, `BodyL` about 4 s,
`BodyLCorrect` 4.0 s, `Univ` 3.6 s (each with its dependencies, cold);
heap negligible.  About 15 times under the 60 s limit.  `D⃗` comes from
`Universal` (`Univ`): `U.Interpret Dgen` with `Dgen σ = (gen σ , Dᴸ σ)`,
cast along `⟦A⟧ₒ ≡ A` (proved by induction; the object map is the
identity only propositionally).

**0c. Emission: GO.**  Statement proved over all of scalar Body
(`D≡E` in `BodyLCorrect`): for every `f : A ⇒ B`,
`⟦ D f ⟧ (zip A x v) ≡ zip B (⟦ f ⟧ x) (⟦ ev (tan f) ⟧ (x , v))`,
where `tan f` is the second component of `D⃗ f` (by recursion on `f`,
the unique cartesian extension of `Dᴸ`) and `ev : Lin Γ X Y → Γ × lobj X ⇒ lobj Y`
evaluates a linear term at a direction.
- Seven structural cases by `refl` / `cong`; composition needs one
  lemma, `ev-reindex` (`ev (reindex h t) (x,v) ≡ ev t (h x, v)`, by
  induction on `t`, `refl` per case).  The 17 generator cases are all
  `refl`: `Dᴸ σ` was chosen to evaluate to the existing `Dᴳ σ`.
- No semiring law is used, and none is needed: `ev` need not respect
  `≈ˡ` for this theorem (it does only semantically, where `+` is
  commutative, which is not needed here).
- `zip` here is *semantic*.  A syntactic `zip` is not needed for
  correctness, as `D-correct` is semantic too.
- **Tensors (paper).**  A kernel's linear part is a linear generator
  `lmapReduce fs g (D b)` of the tensor-level `Λ`, whose `ev` is the same
  `mapReduce` with body `ev (D b)`; the pair kernel `mapReducePair
  (fs ++ fs)` equals `zip ∘ ⟨σ ∘ π₁ , ev (lmapReduce …)⟩` pointwise.
  This is the statement `Dᴳ-ok` for `mapReduce` already proves in
  `AD.Forward.Linalg` (via `mrDup`), so the per-family fusion lemma is
  a restatement, not new mathematics; **not mechanised**.  The MLP is
  composition of such generators and `max`/`mapReduce`, so it adds no
  new case beyond the structural ones above.

**Caveats found.**
1. *Integer tangents.*  With `Tan int = 𝟘`, `D`'s `add`/`mul` at an
   integer `s` give `0 + 0`, `0·y + x·0` on the zero tangents `zip`
   inserts, which is `0` only up to the semiring's laws, not
   definitionally.  Either change `D`'s `add`/`mul` at integer `s` to
   the literal zero (a case on `s`; fewer emitted ops) or state the
   theorem up to the carrier's `≈`.  The first is cheaper; it is a
   change to `Dᴳ` and the emitted code (integer index arithmetic only).
2. *Irrelevant side conditions* `.{True (isFloat s)}` cannot be matched
   on, so for the `𝟘` refinement each generator needs a case on `s`
   (four absurd cases from `isFloat`), or one helper `onFloat`.
3. *Tensor zero and sum* are parameters in the spike (`zeroTen`); at
   Stage 4 they are the Linalg signature's.
4. `Σ_C L` has no `Λ`-level normal form: `≈ˡ` is syntactic.  `D⃖` at
   Stage 3 needs `lᵀ` for every linear generator; that is the obligation
   a user adding a linear op takes on.

**0d.** Tie convention: keep `≥` (no experiment run; unchanged).

**0e. Two-level structure (paper).**  `Tan (Tsr P s) = Tsr P (Tan s)`
for float `s` (so `Tan` of a float tensor is `⌈tensor P s⌉`).  Tensor
`Λ` entries: `lmap fs b′`, `lreduce`, `lscatter` and `lmapReduce fs g b′`
with `b′ : Lin (read types) (⊕ tangents) ⌈s⌉` a *scalar* linear term;
their `ev` is the corresponding Linalg constructor whose body is
`ev b′`; their transposes swap the read maps `fs` with the write map `g`
(gather ↔ scatter), which is what Stage 4 must prove.  Not mechanised.

**Open for Stage 1 (not decided by Stage 0).**  Whether `D⃖` pays for
the machinery: the forward side costs about 500 lines of Agda for the
language, the category and the theorem, none of it in the emitted
code; the reverse side needs the dagger mechanised and the Linalg
transposes (Stage 4).

### Stage 1 result (2026-12-14)

New modules (all `--without-K --safe`; none uses `with`, `rewrite`,
instances, postulates or holes), 560 lines, each under 1 s in
`make profile` (whole project 50.5 s, unchanged):
- `Syntax.Lin.Obj` (`LObj`, `LinSig`), `Syntax.Lin.Core` (`Lin`,
  `reindex`, `ι₁ˡ`, `ι₂ˡ`), `Syntax.Lin.Quotient` (`≈ˡ`, 26
  constructors; `reindex-resp`, `reindex-cong`, `reindex-id`,
  `reindex-∘`): the spike, with the module parameters bundled in
  `LinSig`.
- `Syntax.Lin.Dagger`: `_ᵀ` from `Λᵀ`, one transpose per generator; `ᵀ-resp`,
  `ᵀ-reindex`, and `ᵀᵀ` (given `(Λᵀ l)ᵀ ≈ˡ lgen l id`).  Contravariance
  is by definition.  These are the dagger laws of ADPlan Stage 1, now
  mechanised (they were on paper in Stage 0).
- `Syntax.Lin.Space`, `Syntax.Lin.Model`: `Space K Base` (carrier, zero,
  sum and a bilinear pairing into a commutative monoid per base type,
  lifted to all `LObj`) and the semantic model into Sets, with the
  transpose theorem `adjoint`: `⟨⟦fᵀ⟧ x b , v⟩ ≈ ⟨b , ⟦f⟧ x v⟩` for every
  term, given `adjΛ` (the same equation for each generator).
- `AD.Tan`: `Tan`, `TanO` with `Tan` of integer and boolean types `𝟘`.

Deviations and open points:
- **No soundness theorem** (the model respects `≈ˡ`): it needs each
  generator additive and is not used by the transpose theorem or by
  Stage 2.  Add it if a later stage needs `≈ˡ` to be sound.
- The model's pairing lands in a commutative monoid `K`, not a ring:
  that is all `adjoint` uses.  A `Space` from an abstract commutative
  semiring (`Car b = R`, pairing `*`) is a Stage 2 task, with `adjΛ`
  for the scalar generators (`mulL`, `mulR`, `divR`, `negl`, `subl`).
- `Σ_C L` (the spike's `SigmaL`) is Stage 2's first bullet and is not
  in `src/` yet.
- `AD.Tan` is defined with `if isFloat s`, so `Tan (scalar s)` does not
  reduce for a generic `s`: the integer-tangent refinement (Stage 0,
  caveats 1, 2) is a Stage 2 task.

### Stage 2 progress (2026-12-15)

- `Syntax.Lin.Category` (new, 150 lines, about 2.5 s): `Σ_C L` as an
  agda-categories `CartesianCategory` (`SLCC`), moved from the spike and
  parameterised by `tan : Ty → LObj Base`.  Cartesian using only the
  category, product and `𝟘` laws, as in Stage 0.
- `AD.Tan`: `TanSig` is now defined by cases on the scalar (it reduces
  on every closed type and can be matched on), with
  `TanSig-float : True (isFloat s) → TanSig s t ≡ ⌈ t ⌉` for generic code.
  It still does not reduce for a variable `s`, so each Body generator
  case-splits on `s` or uses `TanSig-float`; that is the work of the
  `Dσ` bullet.
- `AD.Body.Lin` (new): `ΛB` with `mulL`, `mulR`, `divR`, `negl`, `subl`
  (as in Stage 0, `subl` a generator so that its `ev` is the primal
  `sub`).  `Λᵀ`: the first four are self-adjoint, `subl ᵀ = ⟨ id , negl ⟩`.
  Consequence, not in Stage 0: `(Λᵀ subl)ᵀ` is not `≈ˡ` to `subl`, so the
  involution `ᵀᵀ` (`Involution`) is not claimed for Body; the transpose
  theorem and the functor `ᵀ` do not need it.
- `Syntax.Lin.Model`: the transpose theorem now carries domains, as the
  derivative theorems do: `Defᴸ l q` per generator, `DefL f x` per term,
  and `adjoint : DefL f x → …`.
- `AD.Body.Lin.Adjoint` (new, 0.5 s): the `Space` for a lawful model
  (carriers `⟦ t ⟧ᵀ`, pairing `dotᵗ` of `AD.Body.Correct`: product at
  `s₀`, 0 elsewhere and at tensors, into the additive monoid at `s₀`),
  the semantics of `ΛB`, `adjΛ` for all four generators (`divR` on
  `q # 0`, via `÷≈`; the rest unconditional) and the transpose theorem
  `adjoint` for every `Lin` term over Body.  `÷≈` and `0−≈` are copied
  from `AD.Body.Correct`, where they are private (two small lemmas).
- `make profile`: 52.6 s in all (was 50.5 s), no module over 2 s.
- `AD.Body.Lin.Tangent` (`Dᴸ σ` for all 17 Body generators; float-only
  generators are written at `⌈ s ⌉` and cast along `TanSig-float`, `mul`
  splits on `s`, `add`/`const`/`ge`/bit operations are one term at every
  `s`) and `AD.Body.Lin.Forward` (`D⃗` from `Universal`, with the cast
  along `⟦⟧ₒ-id`).  `TanObj` moved to `Syntax.Lin.Obj`.  Each checks in
  under 0.5 s.
- **`E ∘ D⃗ = D` for scalar Body is proved** (`AD.Body.Lin.Correct`,
  0.7 s; `AD.Body.Lin.Forward.D⃗≡`, 0.2 s):
  - `D⃗≡ : D⃗ f = (f , tan f)` up to the cast along `⟦⟧ₒ-id`, by
    induction on `f` (each cast commutes with the structure of `Σ_C L`;
    lemmas `castId`, `castComp`, `castπ₁`, `castPair`, ...), with `tan`
    the explicit recursion in `AD.Body.Lin.Tangent`.
  - `D≡E : ⟦ D f ⟧ (zip x v) ≡ zip (⟦ f ⟧ x) (⟦ ev (tan f) ⟧ (x , v))`
    for every body, with propositional equality: no law of the scalars
    is used.  The 17 generator cases split on the scalar type
    (`byScalar`, `byFloat`, `byWord`, `byWF`) and are then `refl`;
    composition needs `ev-reindex`.
  - Sanity: replacing the linear term of `exp` by `divR` makes
    `Correct.agda` fail, as it should.
  - `make profile`: 54.5 s.
- Linalg generators (forward mode).
  - `AD.Linalg.Lin`: `ΛL` with four linear generators, typed by AD.Tan's
    tangents so none has a side condition and each is the zero map at an
    integer scalar: `lmap s fs b` (reads the primal inputs; direction
    `vs ↦ z ↦ T b (xs at z) (vs at z)`, `T` the scalar body's forward
    derivative), `lreduce s g` (sum over fibres), `lscatter s g` (the
    same for affine `g`), and `lmask s g` (`v ↦ [x z ≥ y (g z)] · v z`,
    reading `(x , y)`).  `lmask` is not in the Stage 2 text: a max
    reduction's tangent reads the primal input and the max, and a
    sum-reduction generator cannot.  `Dᴸ` (`AD.Linalg.Lin.Tangent`):
    map ↦ `lmap`; reduce sum, scatter ↦ `lreduce`, `lscatter`;
    reduce max ↦ `lreduce ∘ lmask`; mapReduce sum ↦ `lreduce ∘ lmap`;
    mapReduce max ↦ `lreduce ∘ lmask ∘ lmap` (the mask reads the
    tensor `map s fs b` and the max).  This is the decomposition that
    `AD.Forward.Linalg.Syntax` emits fused.
  - `tan` and `D⃗` are now generic (`AD.Lin.Tangent`, `AD.Lin.Forward`:
    any Σ and Λ, given `Dᴸ`); `AD.Body.Lin.{Tangent,Forward}` and
    `AD.Linalg.Lin.{Tangent,Forward}` are their instances, so
    `D⃗≡ : D⃗ f = (f , tan f)` holds for Linalg with no new proof.
  - `AD.Linalg.Lin.Correct`: the semantics `⟦_⟧ᴸ` of `ΛL` (it *is* the
    `Tᴳ` of `AD.Forward.Linalg`, read through `fromVec`/`toVec`, which
    turn the tangent of an integer type into the zero tensor and back),
    and `D≡E`: for every Linalg program `f`, `D-correct` (the emitted `D`
    computes `(f x , T f x v)`) together with `T-rel` (that `T f x v` is
    related to `⟦ tan f ⟧ˡ x u`; the relation is entry-by-entry
    equality at float types and nothing at integer types, whose
    tangent is the zero object).  The statement is a relation, not
    `≡`: tensors are functions (no extensionality), and the tangent of an
    integer-typed tensor that `D` computes is a sum of zeros, which is
    not the literal 0 of a semiring.  So `E ∘ D⃗ = D` is up to the
    integer tangents, which are junk in `D` and absent in `D⃗`.  Unlike
    Body, `E` here is the semantic evaluation (`Mod.Semantics`), not a
    syntactic `ev` into the target signature: a syntactic `ev` for
    tensors would need zero and sum tensors as `Linalg` programs and
    adds nothing the semantic one lacks.
  - Not done in Stage 2 for Linalg: the transposes (gather ↔ scatter with
    weights, broadcast ↔ sum) and their `adjΛ`; they are the Stage 3
    obligation, and `lmap`'s needs the partial derivatives of the body.
  - Checks: `make profile` 58.6 s total, the new modules at most
    1.1 s each (`AD.Linalg.Lin.Correct`); breaking `Dᴸ (reduce max)`
    (dropping the mask) makes `Correct` fail.
- Not yet done: the Stage 2 tests (a default rule checked against finite
  differences) and `make bench-forward` (`D` itself is unchanged by the
  Linalg work).
  **Integer tangents (decided: literal zero).**  `D`'s `add`/`mul` at an
  integer `s` had the tangent `0 + 0` where `D⃗` has none (Stage 0,
  caveat 1).  Now `Dᴳ` (`AD.Forward.Body.Syntax`) gives the literal `0`
  there (`addT`, `mulT`), and `Tᴳ` (`AD.Body.Correct`) the same through
  `onFloat` (identity at `f32`/`f64`, 0 elsewhere), so `D` and
  `E ∘ D⃗` can agree on the nose.  `LawfulReal` gained the field
  `isFloatˢ : True (isFloat s)` (the docs already said "at a float
  type"; no instance exists), used by the `yes refl` cases of
  `AD.Body.Correct.genOK` and `AD.Body.Deriv.genD`.  `Dᴳ-ok` in
  `AD.Forward.Body` splits on `s` for add and mul.  Checked: `make
  profile` 54.1 s; `make test-forward` output byte-identical to before;
  `make size-forward` identical.  `make bench-forward` not re-run: only
  integer add/mul tangents changed, and the unchanged size table
  suggests the benchmarked programs have none (not checked directly).

### Stage 3 progress (2026-12-15)

Done (all checked: `make check`; `make profile` 58.1 s in all, peak 1.9 GB,
no new module over 1.2 s):

- `AD.Linalg.Lin` gained two generators, and `AD.Linalg.Lin.Transpose` has
  `Λᵀ` for all six.  Deviations from the Stage 3 text:
  - `lgather s g` (a broadcast along an affine `g`, reads nothing) is the
    transpose of `lscatter g` and, through `fromⁱ`, of `lreduce g`.  The
    text's `lmap s (fromⁱ g ∷ []) π₁` does not typecheck there: `lreduce`
    is over the primal context 𝟙, which holds no tensor for `lmap` to read.
  - `ltrans s fs b` is *one* generator for the weighted scatter to every
    input (the cotangent of the inputs as a tuple), not `lscatterW` per
    input, so no position index is needed.  Its weights are the components
    of `(tan b)ᵀ` (the Body transpose, `AD.Body.Lin.Adjoint`), not partials
    read off `tan b` at unit directions: that is what lets the Body
    `adjoint` theorem do the per-point work.  `lmap` and `ltrans` are each
    other's transposes; `lmask` is its own.  `Λᵀ` is not an involution
    (the transpose of `lgather` is `lscatter`), and nothing needs it.
- `AD.Body.Lin.Adjoint`: the one `space` now pairs tensors of `s₀` by the
  sum over positions (0 at other scalars), as `AD.Full.Correct` does; it
  was 0 at tensors.  Only one `Space` is used (two would make `Vec`
  differ on stuck types).  `AD.Linalg.Lin.Semantics` (new) holds
  `fromVec`/`toVec`, `⟦_⟧ᴸ` for all six generators and `Defᴸ`, moved out of
  `AD.Linalg.Lin.Correct` (whose theorem is unchanged).  `Defᴸ` is now the
  body's `DefL (tan b)` at every iteration point for `lmap` and `ltrans`
  (a division needs a divisor apart from 0), `⊤` for the rest.
- `AD.Body.Lin.Link` (new, 0.5 s): the link the plan called "not yet
  stated", `T f x v ∼ ⟦ tan f ⟧ˡ x u` for every Body morphism, related as
  in `AD.Linalg.Lin.Correct` (equal at a float scalar, nothing at an
  integer).  By induction on `f`; each generator splits on its scalar and
  is then a computation.  It did not need `D≡E`.
- `AD.Linalg.Lin.Adjoint` (new, 1.2 s): `adjΛ` for **every** `ΛL`
  generator and the transpose theorem `adjoint` for every Linalg linear
  term, on `DefL`.  `lreduce`, `lscatter`: `Linear.Einsum.Adjoint`
  (`adjˡᶠ`, the lemma behind `AD.Full.Correct`'s `reduce`); `lgather`,
  `ltrans`: the other two with the symmetry of the pairing (`dotC`);
  `lmask`: a diagonal; `lmap`: `scatterIns-dot` (a sum over iteration
  points of the pairing of `(tan b)ᵀ` with the gathered arguments) then
  the Body `adjoint` at each point, then `Link`.  The tangent of an
  integer type is the zero object, so integer cases are `≈refl` or a sum
  of zeros; the float cases are written once (`dot-Tan`: the pairing of
  tangents is the pairing of their entries).  Checked to be able to
  fail: `Λᵀ lmask = 0ˡ` makes `Adjoint` fail.
- `Syntax.Lin.CategoryOp` (new, 0.2 s): `Σ_C L^op` as a
  `CartesianCategory` (morphisms `(f , f′ : Lin A (TanO B) (TanO A))`,
  composition `f′ ∘ˡ reindex f g′`, projections `(π , ι)`, pairing
  `[ f′ , g′ ]ˡ`).  It uses the coproduct and `𝟘-init` laws of `≈ˡ`.
- `AD.Lin.Reverse` (new, generic like `AD.Lin.Forward`) with instances
  `AD.Body.Lin.Reverse`, `AD.Linalg.Lin.Reverse`: `D⃖` by `Universal`
  from the generators `(σ , (Dᴸ σ)ᵀ)`, and `D⃖≡ : D⃖ f = (f , (tan f)ᵀ)` up
  to `≋` (so up to `≈ˡ` on the linear part: the transpose commutes with
  reindexing only up to `≈ˡ`, `ᵀ-reindex`).  So the linear parts of `D⃖ f`
  and `D⃗ f` are transposes, for every `f`, in Body and in Linalg.

Not done (Stage 3's "Done when" is not met):

- **Emission `E^op`** to `A × Cot B ⇒ Cot A`, with symbolic zeros, and the
  entry-by-entry comparison with the emitted program.  No pipeline file was
  touched, so `make test-grad`, `make mnist-train` and `make bench` were
  not run and cannot have changed; the claims "same accuracy at comparable
  speed" are untested.  `AD.Reverse`, `AD.Body`, `AD.Full` stay.
- The semantic soundness of `≈ˡ` in the model (the model has the dot laws
  of the space but not the laws of `plusV`): the adjoint theorem is about
  the term `(tan f)ᵀ`, and `D⃖≡` says `D⃖ f` has that linear part only up to
  `≈ˡ`, so "the emitted `D⃖ f` is adjoint to `T f`" is one step from proved.
  Likewise `(tan f)ᵀ` is not yet related to the existing `R` by a theorem.
- Max reductions: `lmask` marks every maximiser (the current `≥`
  convention); the even split is Stage 4.  (Done 2026-12-22: `AD.Share`.)

**Emission `E^op`: scoping (2026-12-15, nothing implemented).**  Reading
`AD.Reverse`, `AD.Full` and the Stage 3 modules, the emission is not a
step but a stage of its own.  What it needs, in the order I would do it:

1. *The target is `Signature.Full`, not Linalg.*  A syntactic `ev` at
   tensors needs a zero tensor and a sum of tensors as programs (`zeroᵗ`,
   `plusᵗ` of `AD.Full`; Linalg alone cannot make a tensor from nothing:
   `AD.Linalg.Lin.Correct` evaluates semantically for this reason), and
   the programs the tests and MNIST use also contain `cast`, `iota`,
   `uitofpᵀ`, `scalarᵀ` and `gather`.  So first a linear signature and
   `Dᴸ`, `Λᵀ`, `adjΛ` for `Signature.Full` as a whole (a sum of the Body,
   Cmp, Linalg and Iota ones).  `gather` has no reverse rule today
   (`AD.Full`); its transpose is a scatter by a data-dependent index, a
   new linear generator.  A cast between floats has no cotangent at `s₀`
   (the `DefCast` restriction of `AD.Full.Correct`).
2. *`ev` for `ΛL` into `Full`*: `lgather` = `map` with one input and body
   `π₁`; `lscatter` = `scatterᵃ`; `lreduce` = `scatterᵃ (fromⁱ g)` (not
   `reduce`, which needs the evidence `validReduce`); `lmask` = a `map`
   over `(x, y through g, v)` with body `ge · mul`; `lmap` = a `map` whose
   body is `ev (tan b)`; `ltrans` = per input one `scatterᵃ` of a `map`
   whose body is a component of `ev ((tan b)ᵀ)`, which is what
   `AD.Full.Cot` writes by hand.  Each is written at `⌈ s ⌉` and cast
   along `TanSig-float`, as `AD.Body.Lin.Tangent` does.
3. *`ev-sem`*: `⟦ ev t ⟧ (x , v) ≡ ⟦ t ⟧ˡ x v`.  For Body this holds only
   for terms whose objects are all scalar (`plusO` at a tensor is `π₁`),
   so it needs a predicate on terms preserved by `reindex`, `ᵀ` and `tan`.
   Then the emitted program is adjoint to `T f` by `AD.Linalg.Lin.Adjoint`
   and `AD.Body.Lin.Link`, with no new analysis.
4. *Symbolic zeros*: a pass on linear terms removing `0ˡ ∘ˡ f`, `f +ˡ 0ˡ`
   and `⟨ 0ˡ , 0ˡ ⟩ˡ` before `ev` (sound by `≈ˡ`, so by the dagger
   laws), replacing `Rᵒ`; `ι₁ˡ`/`ι₂ˡ` of a transposed projection are the
   source of most of the zeros.  The Rᵒ deviation note of `AD.Reverse`
   (skipping `0 · y`) carries over and needs the same PLAN.md §1.8 entry.
5. *Hooking up* `grad` (Surface) to `E^op ∘ D⃖` behind a flag, and
   comparing with `make test-grad` (665 entries), `make mnist-train`
   (97.55%) and `make bench`.  Only then can `AD.Reverse`, `AD.Body`,
   `AD.Full` be retired.

### Stage 3b results and log (2026-12-15 to 2026-12-19)

Moved here from §4 on 2026-12-19.  The handover of 2026-12-16 (the step list
below) said the work was uncommitted; it was committed in `adaf341` and later.

**3b.1 progress (2026-12-15).**  Done, each module checks in under 2 s:
`Syntax.Lin.Subst` (`embL`: embed a linear term along a primal
substitution and a map of linear generators), `Syntax.Lin.SubstSem`
(`embL-sem`, `primal-sem`: the embedding preserves the semantics, so an
embedded generator keeps its adjoint law), `AD.Full.Lin` (`ΛF` = Body ⊕
`ΛC` (`lext`, `ltrunc`) ⊕ Linalg ⊕ `ΛI` (`lgatherIx`, `lscatterIx`),
`Dᴸ`, `Λᵀ`, `tan`) and `AD.Full.Lin.Reverse` (`D⃖`, `D⃖≡` for Full, by
the generic functor).  **Update (later the same day):** `AD.Full.Lin.Adjoint` (1.4 s) gives the
semantics `⟦_⟧ᴸ`, the domain `Defᴸ`, `adjΛ` for every generator of `ΛF`
and the transpose theorem `adjoint` for Full.  The embedded Body and
Linalg generators reuse their laws through `embL-sem`; `lext`/`ltrunc`
are adjoint when neither float is `s₀` (that is their `Defᴸ`, the
restriction of `AD.Full.Correct.DefCast`); `lgatherIx`/`lscatterIx` are
adjoint by `gs-float` with φ (y , z) = (clamp (i y) , z), a function, not
an affine map.

**3b.1 done (2026-12-15).**  `AD.Full.Lin.Forward` (`D⃗` for Full, by the
generic functor) and `AD.Full.Lin.Correct` (1.4 s): for every `f` of
Signature.Full, `T f x v ∼ ⟦ tan f ⟧ˡ x u` (`T-rel`) with `T` the
specification of `AD.Full.Correct` (so the transposed linear part of
`D⃗ f` is adjoint to `T f`: `D⃖` is correct for Full, with `adjoint`).
Body generators go through `AD.Body.Lin.Link`, Linalg ones as in
`AD.Linalg.Lin.Correct` (the body's `T` is `AD.Body.Correct`'s, equal to
`AD.Forward.Body`'s by `T≡`), the casts, `iota`, `uitofpᵀ`, `scalarᵀ` and
`gather` directly (a non-vacuity check: `castD f32 f64 = 0ˡ` is
rejected).  There is no bundle functor `D` for Full (the emitted forward
pipeline is Linalg-only), so `D-correct` is not repeated.  `AD.Full.Lin.Adjoint`
now takes `⟦_⟧ᴳ` from `AD.Full.Correct`, so both speak of one `⟦_⟧`.
Not yet: the relation of `(tan f)ᵀ` to the current `R` of `AD.Full`
(needed only to retire it, 3b.5).  `Everything` checks (62.1 s total;
new modules ≤ 1.4 s each).

**3b.2 progress (2026-12-16): the syntactic `ev` (design choices).**
`AD.Body.Lin.Eval` (the syntactic `ev` of `AD.Body.Lin.Correct` for
bodies: tensors are a placeholder, so it is only right on scalar terms)
and `AD.Full.Lin.Eval` (`ev : Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y)`
over Signature.Full, for every generator of `ΛF`) check.  Choices:
- `lobj` is the tangent object itself; a float's tangent is the float,
  an integer's is `𝟙`, so integer generators evaluate to `!` (and to a
  zero tuple for `ltrans`, whose result object is a tuple).  The
  tangent/value coercions are morphisms (`fromTanSc`, `toTanSc`, and
  their `Ins`/`Args` versions), by cases on the scalar type, not
  `subst`s: the proofs of `ev-sem` split on `s` and compute.
- `lmap`: one `map` over the inputs and their tangents
  (`fs ++ᵐ fs`), body `ev (tan b)`; `ltrans`: per input `fᵢ` one
  `scatterᵃ fᵢ` of a `map` over the inputs and the cotangent, body the
  `i`-th component of `ev ((tan b)ᵀ)` (always scatter-of-map, never
  `mapReduce`: fusion is a 3b.4 concern); `lmask`: `AD.Forward.Linalg.
  Syntax.maskᴮ`; `lreduce`: `scatterᵃ (fromⁱ g)`.
- **`ev` is Maybe-valued**: `lscatterIx` (the transpose of `gather`)
  has no primal generator to evaluate to, so `ev` is `nothing` on terms
  that mention it, as `AD.Full`'s `R` is for `gather`.  Giving it one (a
  scatter-add through a data-dependent index, with its printer, DecEq and
  oracle) is a decision for the user; MNIST and the tests do not
  differentiate a gather.
- **Later option (more elegant, deferred): a primal scatter-add-by-index
  generator** (`scatterIx`, the adjoint of `gather`) in `Signature.Iota`.
  Then `Full` is closed under reverse differentiation, `ev` is total (no
  `Maybe`), and `ev-sem` is uniform; `lscatterIx` already has its adjoint
  law, so only the emission is missing.  Cost: the whole STYLE.md
  generator checklist (reference semantics, float oracle, printer,
  `DecEq`, tests) and a PLAN.md §1.8 entry, since a scatter-add through
  data-dependent indices has no fixed summation order in MLIR (the printer
  is the hard part: not a clean `linalg.generic`).  Do it, in a change of
  its own, when something differentiates through a gather (an embedding
  lookup); then drop the `Maybe` from `ev`.

**3b.2, Body part of `ev-sem` done (2026-12-16).**  `AD.Body.Lin.Scalar`
(`okT t`: a Bool predicate on terms, `tt` at each generator after a case
split on the scalar; holds for `tan f` and `(tan f)ᵀ` of every Body `f`
with scalar source, and is preserved by `reindex` and `ᵀ`) and
`AD.Body.Lin.EvalSem` (`ev-sem`: `⟦ ev t ⟧ (x , cv v) ≡ cv (⟦ t ⟧ˡ x v)`
under `okT t`, with `ev-tan`, `ev-tanᵀ`; no law of the scalars is used).
The predicate had to be on terms, not on their ends: the middle object
of `g ∘ˡ f` is hidden.  `lobj` at a tensor is a placeholder (`𝟙`), so
the predicate is only used at 0, + and copairing.
**3b.2 done (2026-12-16).**  `AD.Full.Lin.EvalSem` (8.7 s with its
imports): `ev-sem t : EvSem t (ev t)`, i.e. wherever `ev t = just e`,
`Eq X v′ v → Eq Y (⟦ e ⟧ (x , v′)) (⟦ t ⟧ˡ x v)` for every linear term over
Full, in any lawful model.  `Eq` is entry by entry on tensors
(`Signature.Linalg.Pointwise.Rᵗ`): not `≡`, because --safe has no function
extensionality, and the emitted `map`/`scatterᵃ` and the semantic
generators agree only entry by entry.  No predicate on terms is needed
here (zeros and sums at tensors are programs in Full); the Body `okT`
is used only through `ev-tan`/`ev-tanᵀ` for the bodies of `lmap` and
`ltrans`.  `lmap` also uses `AD.Body.Lin.Link` (the body's `T` is
`⟦ tan b ⟧ˡ`).  `AD.Full.Lin.Eval`'s `ltrans` helpers were made
top-level (`transInputs`, `transContrib`, `transGo`) to be reasoned about.
Checked to be able to fail: swapping the arguments of `negl`'s subtraction
makes `EvalSem` fail.  Consequence (3b.2's goal): the emitted program of
`(tan f)ᵀ` is adjoint to `T f`, composing `ev-sem` with `adjoint`
(AD.Full.Lin.Adjoint) and `T-rel` (AD.Full.Lin.Correct); not stated as one
theorem yet.  `ev` is `nothing` only on terms that mention `lscatterIx`.

**Steps after the 2026-12-16 handover.**

1. *Done (2026-12-18): the theorem for 3b.2's goal*, `AD.Full.Lin.Cotangent`:
   `ev t = just e`, with `t` adjoint to `tan f` (`adjoint` for `(tan f)ᵀ`,
   `adjointˢ` for `cot f`), gives vectors `a`, `u` with `e (x , b′)` a value
   for `a`, `T f x w` a value for `u` (`T-rel`) and `⟨ a , v ⟩ ≈ ⟨ b , u ⟩`,
   on `DefL (tan f) x` (`ev-adjoint`, `ev-adjointᵀ`, `ev-adjointˢ`).
2. *Done (2026-12-18): 3b.3 symbolic zeros*, as `Syntax.Lin.Simplify`: smart
   constructors `_∘ˢ_`, `_+ˢ_`, `⟨_,_⟩ˢ`, `[_,_]ˢ` that drop the literal `0ˡ`
   (`0ˡ ∘ f`, `f ∘ 0ˡ`, `f + 0ˡ`, `0ˡ + f`, `⟨ 0ˡ , 0ˡ ⟩`, `[ 0ˡ , 0ˡ ]`), and
   the dagger `_ᵀˢ` built from them, with `f ᵀˢ ≈ˡ f ᵀ` (`ᵀˢ≈ᵀ`).  Design
   decision: the zeros come from transposing, so the simplifier *is* the
   dagger, not a pass over terms.  A pass over terms cannot be proved
   sound in the model: dropping `g ∘ 0ˡ` needs `⟦ g ⟧ 0 = 0`, which holds
   only up to `≈` for generators (no `plusV`/`zeroV` laws, no
   extensionality).  The semantic statement is the transpose theorem for
   `_ᵀˢ`, `Sem.AdjointS.adjointˢ` (`Adj t f`: every smart constructor
   preserves it, because a zero adjoint makes every pairing with the
   image vanish; `⟨ 0 , 0 ⟩` is judgmentally `0`, `[ 0 , 0 ]` needs the
   pairing laws).  `cot f = (tan f) ᵀˢ` is in `AD.Full.Lin.Cotangent`,
   with `cot≈ᵀ`.  The 3b.4 measurement showed that the zeros left in
   `ι₁ˡ ∘ g`, `ι₁ ∘ c + ι₂ ∘ c′` and `[ f , 0ˡ ]` (all from `ι₁ˡ = ⟨ idˡ ,
   0ˡ ⟩ˡ`; `ev` turns each into an add of a zero) were about all of the
   extra code of `Rᵉ`, so *fusion rules* were added (2026-12-18; all of them, with a worked example
   and the proof map, are in docs/SIMPLIFY.md), on two
   non-zero operands (the zero views run first): `⟨ a , 0ˡ ⟩ ∘ g = ⟨ a ∘ g ,
   0ˡ ⟩` (and the mirror), `π ∘ ⟨ a , b ⟩ = a`, `[ a , b ] ∘ ⟨ c , d ⟩ = a ∘ c
   + b ∘ d`, `(f ∘ π) ∘ ⟨ a , b ⟩ = f ∘ a`, `⟨ a , b ⟩ + ⟨ c , d ⟩ = ⟨ a + c ,
   b + d ⟩`, `[ f , 0ˡ ] = f ∘ π₁`; and the pairing is eta-expanded against
   an *atom* (a generator under projections), which the chain rule meets as
   `lgen ltrans …`.  A pairing is never pushed into a composite whole (that
   would copy the argument).  Each rule is a law of `≈ˡ` (`compN-sound`, ...)
   and holds at the level of pairings in the model (`_≃_` in
   `Sem.AdjointS`, `compN-dot`, ...: not an equation of functions, as the
   model has no unit laws), which is all `Adj` sees, so `adjointˢ` stands.
   The scalar fragment of the Body evaluator is closed under them
   (`AD.Body.Lin.ScalarS`, `okT-ᵀˢ`); `cotBody`, `contrib` and the Linalg
   adjoint now use `ᵀˢ` (`ev-tanᵀˢ`, `adjointˢ`).  Mutations of three rules
   fail to check.  A second step (2026-12-18, same day): the transpose of a
   `mapReduce` is `ltrans ∘ lgather`, so the input pair's transpose met
   `D ∘ (ltrans ∘ lgather)`, neither a pair nor an atom.  Rule R,
   `f ∘ (h ∘ r) = (f ∘ h) ∘ r` with `f ∘ h` simplified first (`compR`, used by
   `∘ˢ`), fixes it; it is the sound direction of reassociation (the simplified
   part is applied last, to the genuine `⟦ r ⟧ b`; the converse is not), and it
   needs no copying (the inner `f ∘ h` is itself done by `compR`: the
   `ltrans ∘ lmask` of g7 needs that).  With it g8 and g9 equal `Rᵒ` (4 ops/3
   generics, 7/4) and g7 has its generics and fewer ops (9 ops/4 generics
   against 13/4); g4 is 38 ops against 34.  The Full-level term of g4 has no
   zero left; what remains is inside the scalar bodies (see below).  Then
   two small changes (same day): `f ∘ idˡ = f` in `compR`, and *cheap* terms
   (`size ≤ 32`) are eta-expanded by the atom rules instead of atoms only.
   Together: the `mnist-train` step 500 → 487 scalar ops (`Rᵒ` 469), ops with a
   literal `0.0` operand 26 → 15 (`Rᵒ` 5), g4 38 → 36; training time unchanged
   (2.5 s, 9.1 s).  Then rule I′: `⟨ a , b ⟩ ∘ g = ⟨ a ∘ g , b ∘ g ⟩` for a cheap
   `g` (`injP`), so that the accumulated cotangent of a parameter tuple stays a
   literal pair and rule S merges the contributions without a zero.  The
   earlier diagnosis below (that only sharing or a zero-aware `ev` could help)
   was wrong: the right operand of each composition is one small transposed
   piece, so the copy is bounded.  Result, `mnist-train` step after fusion:
   473 scalar ops (`Rᵒ` 469), 7 ops with a literal `0.0` (5), g4 33 ops (34);
   training 2.3 s against 2.1–2.2 s and 8.7 s against 8.1–8.3 s (three and two
   runs each).  Emitted, before fusion, the terms are larger (g4 84 → 112
   ops); fusion and CSE remove the copies.  What is left: one `x + 0` per
   update, and one extra generic that materialises the broadcast of a
   cotangent (`lgather`, `100×10×128`) consumed by two reductions, which
   `linalg-fuse-elementwise-ops` does not inline into a multi-use consumer
   pair.  Duplicating that generic per consumer and fusing before CSE (done
   by hand on the emitted MLIR, then the unchanged pipeline) gives 27
   generics (`Rᵒ` 29) and 2.1–2.3 s: parity.  Doing it for every broadcast does
   *not* work (tried 2026-12-19, reverted): `eqLinalg` refusing to merge
   `map s (g ∷ []) π₁` and `FUSE_PIPELINE` fusing before `--cse` gave 25
   generics and 451 scalar ops after fusion, but `mnist-train` took 7.5 s
   (2.3 s before).  With the broadcasts unshared, the elementwise producer of
   the activation gradient (a 5-op mask and product) becomes single-use, so
   fusion pulls it into the weight-gradient reduction, where it is
   recomputed on every iteration of the contraction.  The multi-use rule of
   the fusion was protecting against that.  What remains is generator-level
   fusion `ltrans ∘ lgather` (one new generator, an `ltrans` whose cotangent is
   read through an affine map, with its adjointness proof and a signature hook
   for the rewrite; the quotient would also need the equation, which
   weakens `ᵀˢ≈ᵀ`), or leaving the 6–7%.
   Training is unchanged (2.5 s, 97.51%; 9.0 s, 97.43%).
   The float deviation (skipped `0 · y`, dropped `x + 0`) is the existing
   PLAN.md §1.8 entry for `Rᵒ`, extended.
3. *3b.4 `E^op`: done; the default `grad` since 2026-12-19 (about 6–7%
   slower than `Rᵒ` on training, correct on every test).*  `AD.Full.Lin.Emit`: `Rᵉ f = fromCot ∘ ev (cot f) ∘ ⟨ π₁ ,
   toCot ∘ π₂ ⟩` (`toCot`/`fromCot` drop the cotangent at integer types
   and put the literal 0 back), `gradᵉ`.  `AD.Select.grad` is `gradᵉ`
   (until 2026-12-19 the constant `useLin` chose between it and `Rᵒ`; the
   switch is removed).  Results of `Rᵉ` against `Rᵒ` (measured while `Rᵒ` was
   the default), one run each on one machine:

   First measurement (before the fusion rules above):

   | | `Rᵒ` | `Rᵉ` |
   |---|---|---|
   | `make test-grad` | 665 entries, 17 programs ok | same, same |
   | grad-check (oracle vs finite differences) | 17 cases ok | 17 cases ok |
   | `mnist-train` | 2.3 s, 97.55% | 3.5 s, 97.53% (NumPy replay 97.53%) |
   | `mnist-train-cnn` | 8.5 s, 97.42% | 10.4 s, 97.43% (NumPy replay 97.42%) |
   | gradient programs, linalg.generic as emitted | 230 | 667 |
   | after fusion (`make size-forward`), generics | 1–4 | 1–6 |
   | after fusion, scalar ops (g0…g9) | 1, 10, 14, 27, 34, 39, 5, 13, 4, 7 | 3, 18, 26, 44, 70, 62, 7, 19, 14, 16 |

   Correct, but 1.5–2× the scalar ops after fusion and 20–50% slower
   training.  Diagnosis (2026-12-18): 224 of its 315 `addf` had a literal
   `0.0` operand (4 of 111 for `Rᵒ`), and the excess over `Rᵒ` after
   fusion was those adds (g0: `((x+0)+(x+0))+0` for `x+x`) plus an add of a
   zero tensor; the scatter/`mapReduce` and repeated-primal-term suspicions
   were not borne out on these cases.  After the fusion rules, with
   `useLin = true` (same session as the `Rᵒ` runs, one run each):

   | | `Rᵒ` | `Rᵉ` |
   |---|---|---|
   | `make test-grad` | 665 entries, 17 programs ok | same, same |
   | `mnist-train` | 2.2 s, 97.55% | 2.5 s, 97.51% (NumPy replay 97.53%) |
   | `mnist-train-cnn` | 8.3 s, 97.42% | 9.0 s, 97.43% (NumPy replay 97.42%) |
   | after fusion (`make size-forward`), scalar ops g0…g9 | 1, 10, 14, 27, 34, 39, 5, 13, 4, 7 | 1, 10, 14, 27, 38, 39, 5, 11, 4, 7 (before R: …, 6, 9) |
   | after fusion, generics | 1, 1, 3, 3, 3, 4, 2, 4, 3, 4 | 1, 1, 3, 3, 3, 4, 2, 5, 3, 4 (before R: …, 4, 6) |

   g0–g3, g5, g6 equal `Rᵒ` (ops and generics), g7 has fewer ops.  The
   g7, g8, g9 match `Rᵒ` since rule R (see above); the training rows are
   from after it.  What is left (the whole `mnist-train` step after fusion:
   500 scalar ops and 30 generics against 469 and 29, before the two small
   changes): chains of `x + 0` of length 3–5.  Two causes.  (1) Scalar
   bodies: the Body-level `cot` of `tanhB` ends in a sum `f + ⟨ ⟨ 0 , a ⟩ , 0 ⟩`
   of a composite and a pair with zero components, which only an
   eta-expansion of the composite (a copy) removes; the size bound handles
   the small ones.  (2) The weight updates: the fused SGD generic is
   `w − (g + 0 + 0 + 0 + 0)/N` where `Rᵒ` has `w − g/N`, because every use of
   the parameter tuple contributes `⟨ 0 , … , g , … , 0 ⟩` and the sum of the
   uses is a composite plus such a pair.  (I first thought only sharing, a
   `let` in `Lin`, or a zero-aware sum in `ev` could remove it; rule I′
   above did, with a bounded copy.)  It cost about 0.3 s of the 2.5 s (4
   extra adds over 100k weights per step); the other difference in the step
   is one extra generic that materialises the broadcast `lgather` as a
   `100×10×128` tensor.  `mnist-train` ends at a different
   accuracy from `Rᵒ` (97.58% against 97.55%): float reassociation, as
   the replay differs from both at the 1e-2 level in the parameters.
   `make bench` (the matmul benchmark, which does not go through `grad`) is
   unaffected.  Decision (2026-12-19): the 6–7% is accepted for the gain in
   how primitives are added (a forward rule and a transpose, no separate
   reverse rule or its proof; `gather` gets one), so `useLin` was `true`.
   `Rᵒ` stayed behind `useLin = false` as a cross-check; the switch was
   removed (2026-12-19) and `Rᵒ` is no longer reachable from `grad`.  The reference accuracies become 97.51% and 97.43%
   (docs/STYLE.md).  Nothing yet proves `Rᵉ` itself against
   `T f` (the wrappers `toCot`/`fromCot`); `AD.Full.Lin.Cotangent` proves
   it for `ev (cot f)`.
5. *3b.6, the wrapper theorem: done (2026-12-19)*, `AD.Full.Lin.EmitCorrect`
   (about 270 lines, checks in under 2 s, no new assumption):
   ```
   rev-adjointᵉ : Rᵉ f ≡ just r → DefL (tan f) x →
                  M.dot A (⟦ r ⟧ (x , b)) v ≈ M.dot B b (T f x v)
   ```
   (`rev-adjoint` is the same for the term `fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘
   π₂ ⟩` given `ev (cot f) ≡ just e`.)  This is exactly the `OK` statement
   `AD.Reverse.Correct` proved for `Rᵒ`, with `M.dot` the pairing of
   `AD.Full.Semantics` (product at s₀, summed over a tensor; 0 at every
   other scalar type), so the derivative theorems restate from it.  Proof:
   `ev-adjointˢ` at `toCot b ∼ toVecO b` and `v ∼ toVecO v` (`toCot-eq`,
   `rel-self`), then two pairing lemmas by induction on the object, one per
   side (`L1`: the value `fromCot` returns pairs like the vector it stands
   for; `L2`: a value related to a vector pairs like it), with the four
   float cases by `dotF`/`dotF′` (`Rᵗ` is `≡`, so entry-wise equal tensors
   pair equally, `dotTE-cong`) and the integer cases by the pairing being 0
   at any scalar type other than s₀ (`notS₀`: s₀ is a float).  Two
   definitions of the tensor pairing exist (`AD.Full.Semantics.dotTE` and
   `AD.Body.Lin.Adjoint.dotTE`); `dotTE≡` says they agree (by cases on the
   decision, `refl`), and deleting one would remove that lemma.
   Limits: the hypothesis is `ev (cot f) ≡ just e`, so programs whose cotangent
   mentions `lscatterIx` have no theorem (and no program); `DefL (tan f) x`
   is the domain condition of the linear part, not yet related to
   `M.Def f x` (the relation is needed to restate `reverse-deriv`, whose
   hypothesis is `DI f q`: Stage 5).

### Domain lemma (2026-12-19; §0 step 1a)

`Def-tan : M.Def f x → Sem.DefL (tan f) x`, by induction on `f`, in
`AD.Body.Lin.Domain` (0.4 s) and `AD.Full.Lin.Domain` (0.9 s).  The full
`make profile` takes 74.3 s (was 71.7 s), peak 2.2 GB.  Two generic lemmas were
added: `reindex-Def` (`Syntax.Lin.Model`; the composition case is
reindexing, and holds by definition at each generator) and `embL-Def`
(`Syntax.Lin.SubstSem`; the domain is carried along the embedding of the
Body and Linalg linear generators into Full, transported along
`primal-sem`).  The generator cases are trivial, except these:
- `div`: `divR`'s condition is `div`'s own (`y # 0`).
- `log`, `sqrt`: the linear parts divide by `x` and by `√x + √x`, and `Def`
  gives `0 < x`.  `pos⇒#0` closes `log`; for `sqrt`, `0<√ law` and
  `0<+0<` give `0 < √x + √x`.
- Float casts: the same condition on both sides (neither float is s₀).
- `map`, `mapReduce`: the body's `Def-tan` at every iteration point.

Corollary `rev-adjoint-Def`: `Rᵉ f ≡ just r → M.Def f x → ⟨ ⟦ r ⟧ (x , b) , v ⟩
≈ ⟨ b , T f x v ⟩`.  Checked to be able to fail: removing `log`'s domain from
`AD.Body.Semantics.Defᴳ` makes `AD.Body.Lin.Domain` fail.

### Restatement for `Rᵉ` (2026-12-19; §0 step 1b)

Each restated theorem has the hypothesis `Rᵉ f ≡ just r` in place of
`Rᵒ f ≡ just r`, and its transpose half is `rev-adjoint-Def` applied to
`domain` (the path's domain gives `M.Def f (q t)`).  Before, it was
`subst OK e correctᵒ`.  No new lemma was needed.  `FC.dot`, `FC.T` and
`M.dot`, `M.T` (`AD.Full.Semantics`) are copies of the same `AD.Model`
application and agree definitionally.
- `AD.Full.Deriv`: `reverse-deriv`, `gradient`, `gradient¹`,
  `gradient-line`, `gradient¹-line`.
- `NN.Loss.Deriv.loss-gradient`: only the import changed.
- `NN.Loss.Def`: `total-correctᵉ` (one line, in place of the `go` helper),
  `loss-correctᵉ`, `softmax-correctᵉ` (renamed from `ᵒ`).
- `AD.Reverse.Deriv`: now parameterised by `K` and `⟦_⟧ᵀ` only, on
  `AD.Model` (it took `zeroᵗ plusᵗ Rᴳ Zᴳ` just to reach `T` and `Def`
  through `AD.Reverse.Correct`).
- `AD.Body.Deriv`: not restated (§0 step 1b); its body-level `Rᵒ`
  corollaries go in step 2.

`AD.Full.Deriv`, `NN.Loss.Deriv` and `NN.Loss.Def` still import
`AD.Full.Correct` and `AD.Body.Correct`, but only for re-exports of the
`Semantics` modules (and `Tcast`, `DefCast`).  Repointing those imports is
part of step 2.  `make profile`: 74.0 s, `AD.Full.Deriv` 4.0 s,
`NN.Loss.Deriv` 3.1 s.  Checked to be able to fail: seeding
`loss-gradient`'s cotangent with 0 instead of 1 makes `NN.Loss.Deriv` fail.

### Retiring the old reverse mode (2026-12-19; §0 step 2, 3b.5)

Deleted: `AD.Reverse`, `AD.Reverse.Correct`, `AD.Body`, `AD.Body.Correct`,
`AD.Full`, `AD.Full.Correct` (about 2000 lines); `AD.Body.Deriv`'s
`reverse-deriv`, `reverse-derivᴿ`, `gradient`, `gradient-line`; and
`fwd-over-rev` (`AD.Forward.Body.Syntax`, unused).  `AD.Reverse.Deriv` is
now `AD.Model.Deriv` (it is generic over `AD.Model` since step 1b).
`AD.Body.Deriv`, `AD.Full.Deriv`, `NN.Loss.Def` and `NN.Loss.Deriv` import
`AD.Body.Semantics` / `AD.Full.Semantics` in place of the `Correct`
modules, whose exports they used were all re-exports of those (`T`, `Def`,
`dot` through `M`).  No proof changed.  Comments naming the deleted modules
were reworded (about 40, in `src`); STYLE.md's "New primitives are
generators" now lists the specification and linear-fibre cases; README,
PLAN.md (module table, §1.8, M6 header), PERFORMANCE.md, test script
headers, and dated notes in DesignRoadmap.md and Factorization.md.
Dated log entries in PLAN.md and in this file still name the old modules,
as history.

`make profile`: 64.7 s (was 74.0 s), slowest module `AD.Full.Deriv`
3.9 s, peak resident 1.9 GB.

### Closing Stage 2 (2026-12-19; §0 step 3)

Decision: `D`'s Linalg rules (`AD.Forward.Linalg`: `mapPair`,
`mapReducePair`, the second pass for max reductions) are the fused
overrides of Stage 0c, point 5, one per kernel family, and `D-correct`
with `T-rel` (`AD.Linalg.Lin.Correct`) is their proof.  Every Linalg
generator is a kernel family, so no default rule (`zip ∘ E (σ , Dσ) ∘
unzip`) is emitted, and the Stage 2 items that assumed one (the default
rule's finite-difference test, the derivation of the rules as defaults)
are dropped.  They return with the first generator that has no fused
rule.  Emitted forward code is unchanged by Stage 2 (`make test-forward`,
`make size-forward` identical since 2026-12-15), so "no worse than
before the stage" holds by construction; the numbers below are the
baseline for later changes to `D`.

`make bench-forward` (Apple M2 Pro, single thread, LLVM 23.1.7; ms per
call, ratio to the primal; A, B, C as in `test/forward-bench.sh`; all
variants agree on the first result):

| workload | primal | A | B | C (shipped) |
|---|---|---|---|---|
| sum of sqrt(x²+1)·sin y + cos(xy) | 2.19 | 3.85 (1.76×) | 3.51 (1.61×) | 3.51 (1.61×) |
| matmul n×n | 5.09 | 12.07 (2.37×) | 41.52 (8.15×) | 12.57 (2.47×) |
| row max of x⊙y | 0.30 | 0.80 (2.72×) | 1.24 (4.20×) | 0.80 (2.72×) |
| softmax along rows | 1.71 | 3.48 (2.03×) | 2.72 (1.59×) | 2.79 (1.63×) |
| two-layer MLP logits | 7.12 | 17.42 (2.45×) | 60.67 (8.52×) | 17.32 (2.43×) |

C is within 5% of the best of A and B on every workload.  B (one
two-result map) is 3.3–3.5× slower than C on the contractions, as Stage 0c measured
(MLIR does not fuse multi-result producers).

### `tanh` baseline: adding a primitive the current way (2026-12-14)

Measured to compare with Stage 3 and Stage 2b.  `tanh` was added as a
full scalar primitive through today's path, then reverted (it is
definable from `exp`, so route A is the right way to add it; see §2a).
The patch is `build/scratch/tanh-current-path.patch` (git-ignored).

Cost: 15 files, +96/−25 lines (including a PLAN.md §1.8 note); `make check`,
`make test-grad` (665 entries) and `make test-forward` passed.

| layer | files | what |
|---|---|---|
| signature, oracle, surface | `Signature/Real`, `Signature/DecEq`, `Semantics/Float`, `Surface/Linalg` | constructor, `RealOps` field, semantics clause, `math.tanh` printer, decidable equality, oracle, surface name |
| reverse mode | `AD/Body`, `AD/Body/Correct`, `AD/Full/Correct` | rule `Rᴳ`; semantic tangent `Tᴳ` and `genOK`; `bodyDot` and `zgOK` cases |
| forward mode | `AD/Forward/Body/Syntax`, `AD/Forward/Body` | rule `Dᴳ`; agreement lemma |
| derivative proof | `AD/Body/Deriv`, `AD/Body/Deriv/Prim`, `Semantics/Lawful` | `genD` case, `d-tanh` through `chain`, `defᴳ`; a new `LawfulDeriv` field `tanh′ = 1 − tanh²` (agda-reals has no hyperbolic functions) |
| tests | `Testing/Grad`, `Testing/Forward` | one body, two cases |

Friction: the formula `1 − tanh²` is written three times (`Rᴳ`, `Dᴳ`,
`Tᴳ`), tied together only by definitional equality; `const s 1` evaluates to
`1 + (0 + 0)`, not `1#`, so a lemma `lit1` was needed; the
`go s (s ≟ˢ s₀)` case split appears in both `genOK` and `genD`; nothing
lists the sites, only missing-case errors lead from one to the next.

Expected after the plan: route A, 0 files in AD; route C, no AD file and no
proof; route B, `Dσ` and one derivative lemma (reverse rule, `Tᴳ`, `genOK`
and the `Full/Correct` cases go).  Remaining overhead for B and C: the
signature sites (about 25 lines in 4–5 files), `lit1`, and the
scalar-type case split, which a `UnaryPrim` record (op, `f′` term,
agda-reals derivative proof) should absorb in Stage 2.  Not yet measured.

### `tanh` as route A (2026-12-14)

`tanh x = 1 − 2 / (exp (2x) + 1)` added as `Surface.Derived.tanh` (a
user-level definition; first tried inside `Surface.Linalg.Float`, which was
unnecessary and caused a scoping clash), with one gradient case
(`Testing.Grad`) and one forward case (`Testing.Forward`).  3 files, no AD
file, no proof, no law field, no §1.8 entry.  `make check`, `make
test-grad` (665 entries, `tanh` case relative error about 1e-10) and
`make test-forward` pass.  Against the 15 files of the baseline above.

Ergonomic findings: a derived function is one definition in its own
module, inside `module _ (s) .(fl : True (isFloat s))` (the float
evidence is the only plumbing); a test needs a
body in `Testing.Grad` and a line in `Testing.Forward`.  Possible
improvement: a single list of pointwise test bodies shared by both test
programs.  Route C is not
yet implemented (it needs Stage 2).

## 8. Review notes (2026-12-14)

Review of the first draft of this plan.  The in-place edits above
follow from it; this is the record.

**Sound.**  `Σ_C L` and `Σ_C L^op` are cartesian (CHAD §§5–6, noted in
DesignRoadmap.md as Thm B; biproducts in the fibres).  In arXiv
2103.15776 (checked against `chad.txt`): finite products are in the
paragraph before Thm B, Thm B (Cor. 7.1) is the universal property, and
Thm C (Thms 6.1, 6.2) is the cartesian closure of `Σ_C L` and
`Σ_C L^op`.  The sums theorem is a different "Thm C", in arXiv
2110.00446; `Universal` already takes a `CartesianCategory` target
and has `⟦⟧-unique`; the `genD` lemmas exist in `AD.Body.Deriv`,
`AD.Reverse.Deriv`, `AD.Full.Deriv`; reverse `= ᵀ ∘ D⃗` holds provided
`ᵀ` preserves products strictly.

**Problems found, and where they are handled.**

1. The `max(x, x) = 2v` motivation conflated a tie convention with the
   architecture: removed from §2; convention fixed in Stage 0d.
2. The tie decision interacted with the MNIST gates (`relu` is
   `max(x, 0)`): keep `≥`, Stage 0d.
3. Stage 2's acceptance test (tensors) needed Stage 4 machinery: Stage 2
   scope rewritten.
4. Emission of forward mode would not recover the fused pair kernels
   from composites: Stage 0c, with a proposed resolution (bundle
   functor stays the emission path; `E ∘ D⃗ ≈ D` by `⟦⟧-unique`) and a
   go/no-go.
5. `D`'s signature is not closed under itself (no rules for `MapPair`):
   Stage 4's `Kernel` has a product body.

**Gaps closed by Stage 0a.**  Grammar of the linear language; `LinObj`
and `Tan` of integers and integer tensors; `≈` congruent for the primal
morphisms inside `lgen`; dagger closed over the generator set; new
linear generators supply a transpose.

**Second review (2026-12-14), fixed in place.**

6. Theorem labels: the second review took Thm C of 2103.15776 for the
   sums theorem.  It is the cartesian closure; the sums theorem is the
   other paper's Thm C (the roadmap's "Sums" bullet).  §8's "Sound"
   paragraph now says which is which.
7. `E ∘ D⃗ ≈ D` cannot come from `⟦⟧-unique`: the object maps differ
   (interleaved `Bun` against `A × Tan A`).  Now stated up to `zip` and
   proved by direct induction (Stage 0c, point 3).
8. Stage 2's gates tested nothing new once emission stayed `D`; now the
   theorem is the gate and the tests must show no change (Stage 2).  §3's
   forward row updated to match.
9. Keeping `D` for emission brought back two forward rules per
   generator; now `D`'s rule defaults to `zip ∘ E (σ , Dσ) ∘ unzip`, and
   only kernel families override it (Stage 0c, point 5).

**Open at the time of the review** (the last two were settled by stages
0 and 3):
- *Efficient CHAD* (arXiv 2307.05738, unverified) addresses the
  asymptotic cost of reverse mode for gather and indexing; read it before
  Stage 3.
- Whether `Σ_C L` over the real `Body` fits the 60 s / 4 GB limits
  (Stage 0b).
- Reverse emission recomputes primal arguments inside transposed linear
  terms; CSE shares them today, and the Stage 3 gate (`make bench`,
  MNIST) is what checks this stays true.
