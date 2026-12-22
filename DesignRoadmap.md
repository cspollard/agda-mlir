# Design roadmap: using categorical semantics and logic more fully

**Historical document (noted 2026-12-22).** The audit and the plans here
were written before the equational-theories work and the AD restructure.
"Gaps", "Suggested order" and "What we have" describe the code as it was,
and name modules that no longer exist. Current state and open work are in
[PLAN.md](PLAN.md) §4 and [ADPlan.md](ADPlan.md) §0. The literature notes
and spike results are kept as a record. Splitting them out is planned
(PLAN.md §4, "Keeping the documents current").

An audit of where the library under-uses its categorical foundation,
and what to do about it. The aim of the library is high-level,
powerful abstractions that compile to fast code, so the test for each
item is: does it give the user leverage?

Method and confidence: written from module headers and a few
definitions (`Syntax.Free`, `Syntax.Term`, `Syntax.Prog`,
`Signature.Linalg*`, `Codegen.*`, `AD.*`, `Linear.Lin`), not from the
proofs. Each point below is a hypothesis to confirm before acting on
it. Any change to `Syntax.Free` touches every interpretation, so each
needs a plan against the limits in docs/STYLE.md (4 GB, 60 s per
module). See also [Factorization.md](Factorization.md) for what could
be split out.

## What is already used well

- **Interpretation by universal property.** The reference semantics,
  `emit` and AD all come from `Syntax.Free.Universal`.
- **Code as a category.** `Codegen.Category` quotients SSA blocks by
  "same dataflow", so α-equivalence, dead code, op order and sharing
  are equalities, and CSE needs no separate bookkeeping.
- **Effects.** `Syntax.Prog` is a free monad over the I/O commands with
  Freyd structure over the pure category, and its semantics is proven
  functorial (`Semantics.Prog`).
- **Linear algebra.** `Linear.Lin` is a category with biproducts.

## Gaps, in priority order

*Status 2026-12-22 (the text below is the original audit, kept as written):
item 1 is done; item 3's functors into `Σ_C L` / `Σ_C L^op` are done
(ADPlan.md), loops are not; item 5 is done (`Syntax.Free.Rewrite`,
`Share`). Items 2, 4 and 6 are in PLAN.md §4, "Future possibilities".
The same applies to "Suggested order" below.*

### 1. The theory of a signature is not first-class

- `_≈_` in `Syntax.Free` has only the cartesian laws.
- Fusion (`Signature.Linalg.Fuse`), map-into-map fusion (`MapFuse`) and
  CSE are each proven as "equal in every model" for one hand-written
  pass.
- Consequence: a user cannot state a rewrite of their own as an
  equation; the pipeline cannot compose or reuse rewrites.
- Direction: the free category is quotiented by a theory, given as a
  parameter of the one definition (not a second relation beside it).
  The fusion laws (`Signature.Linalg.Laws`) become axioms. A rewrite
  is an oriented axiom, proved sound once. A user op gets fusion by
  declaring its laws, not by writing a pass.
- Detailed plan: see "Plan for item 1" below.

### 2. No exponentials or coproducts in the pure category

- `Obj` is `𝟙`, base types and `×`. There are no function values, no
  sums, and no `Bool` as `1 + 1`.
- `Surface` uses Agda's own λ for binders, and a variable must not be
  used inside a nested `fun`. So a user-written higher-order combinator
  (a `mapT f` taking a morphism) does not stay first-class.
- Conditionals and loops exist only in `Prog` (`scf.if`, `scf.for`,
  `scf.while`), on the effectful side.
- Direction:
  - Add coproducts (and distributivity) so branching in pure code is
    a morphism.
  - Give iteration a categorical treatment (iteration or trace
    structure) instead of treating it as an effect.
  - Add exponentials only if the compiler can defunctionalise them
    away before emission; otherwise they cost performance.
- Possibly deliberate: a first-order language is what compiles cleanly
  to MLIR. Decide that explicitly and record it in PLAN.md.

### 3. AD stops at the pure free category, and is not a functor

- `AD.Reverse` covers `∘`, `⟨,⟩`, projections and generators, and does
  not cover `Prog`, so it cannot differentiate through `for` or `if`.
  Training loops are written by hand.
- `R f` is a syntax transformation, with transposition proved against
  a separately defined forward derivative `T`. It is not presented as
  a functor into a derivative category, which would give composition,
  products and reuse from the universal property.
- `Linear.Lin` is a category, but AD does not visibly target it as the
  codomain of the linear part of a derivative.
- Direction: forward and reverse derivatives as functors into a
  (reverse) derivative category; reverse is then the dual of forward
  by construction. See "Literature" below: the sources support a
  CHAD-style construction (separate tangent and cotangent types per
  base type) for refined domains, not a plain CRDC. Together with items 2's iteration, differentiate
  loops. This overlaps with the AD library extraction
  ([Factorization.md](Factorization.md) §3).
- **Chosen plan: [ADPlan.md](ADPlan.md)** (2026-12-14; for the current state and the remaining steps see its §0). Forward and
  reverse mode as the functors into `Σ_C L` and `Σ_C L^op` (CHAD) over a
  typed linear fibre language, both from `Universal`; reverse derived by
  transposition. It supersedes the AD options below where they differ.

### 4. Monoidal structure is implicit

- Tensor shapes (`⊗`, `⊕`), einsum and index maps behave like
  (symmetric) monoidal structure, but are encoded by hand
  (`Linear.Shape`, `Linear.Index`, `Linear.Prod`).
- The compiler does not know that `map` is natural, or how `reduce`
  and `map` interact.
- Direction: state shapes as a monoidal category with `map` as a
  strong functor, so fusion, scatter/gather duality and einsum
  rewrites follow from naturality and coherence instead of
  per-pattern proofs.

### 5. Rewrites are a fixed pipeline, not a rewrite system

- `fuse`, `mfuse` and CSE are separate proven passes, matched through
  views and tied to `Linalg`. (2026-12-21: `fuse` and `mfuse` are now
  rules of one generic engine; phase 5 below.)
- Direction: after (1), a rewrite engine over a theory, with soundness
  checked once, so a new signature gets optimisation by supplying
  axioms.

### 6. Pointwise equality in tensor proofs

- `Signature.Linalg.Pointwise` and `≋` stop at extensionality of a
  hand-built tensor type, not at equality in a category of shapes.
  Compositional laws are harder to state than they need to be.
- Direction: follows from (4).

## Plan for item 1: equational theories, incrementally

Status (2026-12-22): phases 1–3, 4a, 4a′, 5 and 6 are done and on `main`;
4b is deferred. The design held up; the notes are under each phase.

### Design

- **Split syntax from equality.** `Syntax.Free.Core Σ` holds the
  morphism syntax (`_⇒_`, `id`, `∘`, `gen`, `!`, `π₁`, `π₂`, `⟨,⟩`) and
  the derived combinators that do not mention `≈`. The equality `_≈_`
  takes a theory `Th : ∀ {A B} → A ⇒ B → A ⇒ B → Set` as a parameter:
  the current cartesian laws plus one constructor,
  `axiom : Th f g → f ≈ g`.
- **A theory is any family of equations.** Side conditions (such as
  `validReduce`, `validMapReduce`, `proj?`) go in the indices of the
  family, so conditional rewrites need no extra machinery.
- **One set of morphisms for every theory.** Programs are typed once.
  A larger theory only enlarges `≈`; comparing theories is inclusion
  (a monotone map `≈[Th] → ≈[Th′]`), never coercion.
- **Keep the existing name.** `Syntax.Free Σ` is defined as the general
  module applied to the empty theory and re-exported, so the ~24
  importers and every `open import Syntax.Free Σ` stay as they are.
  There is one concept, not two.

### Phases

Each phase is one commit that passes the docs/STYLE.md checklist, done
on a branch.

1. **Refactor, no change in behaviour.** The Core split and the `Th`
   parameter, with `Free Σ` as the empty-theory instance. Done when
   `make check` passes and `make profile` times are essentially
   unchanged. Riskiest for name resolution (`hiding (Δ)`, the
   `Category` instances in `Syntax.Free.Category`, derived `≈`
   lemmas), but confined to `Syntax/Free*`.
   **Done.** Only `Universal` matched on `≈` constructors. `make
   profile` total 46.4 s against a 47.2 s baseline.
2. **Generalise `Universal`.** `⟦⟧-resp-≈` gets one new case, `axiom`,
   taking the obligation `∀ ax → ⟦ lhs ⟧ ≈ ⟦ rhs ⟧`. The current
   `Universal` is the empty-theory case (no obligation), so there is no
   second version. Uniqueness is unchanged.
   **Done**, as a submodule: `Interpret.Over Th ⟦⟧-axiom` holds
   `⟦⟧-resp-≈`, `⟦_⟧F`, `⟦⟧-isCartesian` and `⟦_⟧CF`, and
   `Syntax.Free.Category.Over Th` holds `Free` and `FreeCC`. Each
   module re-exports the empty-theory instance (`open Over noAxioms …
   public`), so no importer changed. `⟦⟧-unique` does not depend on the
   theory. Checked with a non-empty theory in a scratch file. `Theory`
   is at `Set`, so a theory cannot be the kernel of an interpretation
   into a category with equality at a higher level (`e`); real
   theories are syntactic, so this should not matter.
3. **First real theory: `fusion`.** It is `refl` in the reference
   semantics. Delete the duplicate statement in
   `Signature.Linalg.Laws.Raw` and state `Fuse` as "oriented axiom plus
   soundness proof". Codegen is not asked to respect the theory (see
   below).
   **Done.** `Signature.Linalg.Theory` has `LinalgTh` with the
   `fusion` axiom. `Laws.Raw.th-sound` proves it for the reference
   semantics (`refl`). `Fuse.fuse-≈ : fuse f ≈ f` is proved in the
   quotient (an oriented axiom), and the semantic `fuse-sound` is now
   a one-liner through `Interpret.Over LinalgTh th-sound`: the
   per-constructor soundness proof is gone, and soundness holds in any
   model of the axioms. One surprise: `⟦⟧-resp-≈` in `Sets` takes the
   argument explicitly. The `Fuse` view machinery stays; it is what
   the engine in phase 5 replaces.
4. **Setoid-valued pointwise semantics.** Scoped in "Phase 4 in detail"
   below: a `Setoids` model with pointwise equality on tensors, so
   `mfuse` becomes an axiom. The lawful (`≈`) model for the sum laws is
   deferred.
5. **Generic rewrite engine.** Orient the axioms; matching and
   soundness are proved once against the theory. It replaces `fuse`,
   `mfuse` and their per-pass `View`s. CSE stays as it is: it is a
   quotient on code (`Codegen.Category`), not on the free category.
   **Done 2026-12-21** (`Syntax.Free.Rewrite`). A rule takes a composite
   `f ∘ g` and may return `h` with an axiom `Th (f ∘ g) h`; `pass r` runs
   it bottom up, and `pass-≈` proves `pass r f ≈ f` once, for every rule
   and theory. `fuse` and `mfuse` are now `pass fusionRule` and
   `pass mfusionRule`; the views and per-pass inductions are gone. Two
   choices differ from "orient the axioms, match generically": the
   axioms are families indexed by maps, bodies and side conditions, so
   there is no first-order pattern language, and each rule matches by
   Agda pattern matching (its type is its correctness condition, so it
   carries no proof); and only composites are rewritten, which both
   axioms are. The engine also matches modulo associativity on the right
   (`f ∘ (g₁ ∘ g₂)` tries `f ∘ g₁`), which the views did not. The
   emitted `linalg.mlir` is unchanged. Not done: iteration to a fixed
   point (no pass needs it).
6. **AD and codegen.** Show that AD preserves the theory (easier once
   AD is a functor, item 3). Codegen needs no change if it only sees
   the already-rewritten term.
   **Done 2026-12-21 for forward mode on `Linalg`.** The statement is
   semantic: `AD.Forward.Tangent` proves once, for any signature and
   theory, that `f ≈ g` gives `T f x v ≋ T g x v` when each axiom does
   (the cartesian laws are the chain rule and need nothing);
   `AD.Forward.Linalg.Theory` proves it for `fusion` and `mfusion`, with
   the corollaries for `fuse`, `mfuse` and the emitted forward program
   (`D-≈`). Not done: the syntactic statement (`D f ≈ D g` in a theory
   on the target, which would need pair-fusion axioms for `MapPair`).
   **Also done 2026-12-21: the full signature and reverse mode**
   (`Signature.Full.Theory`, `AD.Full.Theory`): the same two axioms at
   the linalg generators of Σ, and `grad-≈`: equal programs have
   gradients that pair the same with every direction (by adjointness,
   `rev-adjoint-Def`). `grad` fuses its own output
   through shared values (`Syntax.Free.Share`); what is left, and the
   other audit items as future possibilities, are in PLAN.md §4.

### Phase 4 in detail

Findings from reading `Pointwise`, `MapFuse`, `Laws.Lawful` and
`Semantics.Lawful` (not yet tried in Agda).

**The obstacle is two different things.** The earlier note ("the
pointwise laws need the semiring's `≈`") conflated them.

- `mfuse` is pointwise only because `--safe` has no function
  extensionality: tensors are functions, and composing index maps agrees
  with composing their meanings only entry by entry. It holds in a
  *raw* semiring model, with `≡` on scalars. No laws needed.
- `reduce-id` and `reduce-∘` hold only up to the semiring's `≈`
  (`∑-δˡ`, `!-∘`). They need a lawful scalar model. They are unused by
  any other module today.

**4a. Pointwise model (raw semirings, no new assumptions).**
- Interpret `Linalg` in agda-categories' `Setoids` (it has
  `Setoids-Cartesian`) with `≡` setoids on scalars and pointwise
  setoids on tensors. The setoid on `⟦ A ⟧ₒ` is exactly `Pointwise.Eq`,
  so `≋`, `≋-refl`, `≋-trans` and `⟦⟧-resp` come for free: a morphism of
  `Setoids` respects equality by construction. `gen-resp` becomes the
  proof that each generator is a setoid morphism.
- Add `mfuse` as a conditional axiom of `LinalgTh` (the side conditions
  `proj?` and validity are indices of the axiom). Its soundness is the
  existing content of `MapFuse.Sound` (`gather-precomp`, `gather-L`,
  `gather-R`, `fuseView-sound`), restated as `th-sound` for one case.
  `mfuse-≈ : mfuse f ≈ f` in the quotient, and `mfuse-sound` follows.
- `fusion` stays valid here (it is `refl`).
- Deletes: `Pointwise`'s relation and `⟦⟧-resp` induction, the
  per-constructor induction in `mfuse-sound`.

**4b. Lawful model (`≈`): deferred.**
- The sum laws (`reduce-id`, `reduce-∘`) need a model whose scalar
  equality is the semiring's `≈`. A `Setoids` model with `≈` needs every
  generator to respect `≈` on *every* input, because a morphism of
  `Setoids` is total. That would force congruence of the total
  operations at their junk values (`÷` at `y ≈ 0`, `ln` at `x ≤ 0`,
  `⊔` and `≥ᶜ` at ties) and so a record of extra hypotheses
  (`CongruentOps`). Those hypotheses are an artifact of the model's
  totality: a defined program never evaluates them. Avoid them.
- Nothing uses the sum laws today (`Laws.Lawful` is not imported by any
  other module), and the phase 5 engine needs only `fusion` and
  `mfuse`, which 4a covers. So do not build 4b now.
- When a pass needs a sum law (for example scatter/gather duality in
  AD), prove it relative to definedness, in the style of
  `AD.Reverse.Correct`: `Def f x → rewritten f x ≈ f x`. Inside the
  domain congruence is derivable from the field laws, with no extra
  assumption (not yet checked in Agda): `y # 0` is stable under `≈`;
  `÷-def` gives `x ÷ y ≈ x' ÷ y'` for `y # 0`; `log-cong` takes its
  positivity proofs; exp, sine and cosine are congruences by agda-reals'
  `IsExp` and `IsTrig`; `√-cong` is in agda-reals' `IsSqrt` (here in
  `LawfulDeriv`). Ties are excluded by `NoTie`, as in the derivative
  theorems.
- Not worth doing for one lemma: put definedness in the model (a
  category of partial maps, a restriction category). `Interpret` and
  `Universal` need a total cartesian category.
- If theories later need two models, a theory inclusion lemma in
  `Quotient` (`f ≈ g` in a smaller theory gives it in a larger one)
  will be needed; add it then.

**4a: done, with a change of method.** The `Setoids` model did not
work out, and I used a direct induction instead.
- *Why.* Interpreting into `Setoids` through `Universal` needs the
  carrier of `⟦ A ⟧ₒ` in `Setoids` to be the carrier of `⟦ A ⟧ₒ` in
  `Sets`, for a *variable* object `A` (generators have indices like
  `Ins Ss s`). Both are computed by recursion on `A`, so they agree for
  constructors but not definitionally for variables. The fix is a cast
  per object, as in `Codegen.Functor` (`⟦⟧ₒ-id`, about 100 lines of
  cast lemmas), repeated for `Func`.
- *What.* `Pointwise.Respects Th sound` proves, by induction on the
  quotient's `_≈_` (the twelve constructors), that equal morphisms send
  `≋`-related inputs to `≋`-related outputs, given that each axiom does.
  It is the relational form of `Interpret.Over`, and uses the existing
  `⟦⟧-resp` for congruence, in the same direct style.
- *Result.* `LinalgTh` has two axioms, `fusion` and `mfusion`;
  `Theory.Sound` proves both sound for `≋` (`fusion` is `gen-resp`;
  `mfusion` is the old `fuseView-sound`, with its gather lemmas moved
  there). `MapFuse` now proves `mfuse-≈ : mfuse f ≈ f` in the quotient
  (11 lines) and `mfuse-sound` is one line. `Fuse.fuse-sound` is
  likewise one line, now stated for `≋` (it was `≡`, and nothing else
  uses it). `Laws.Raw` is gone; `Pointwise`'s `≋` machinery stays (the
  generators respect it, and `Respects` uses it). New module
  `MapFuse.Base` (the index maps and argument shuffles) lets the theory
  state `mfusion` without importing the pass.
- *Cost.* `make profile` total 49.1 s (baseline 47.2 s); slowest
  module `AD.Full.Correct` 5.4 s; `Pointwise` 0.5 s, `Theory.Sound`
  0.25 s.
- *Open.* `Interpret.Over` (Sets, `≡`) and `Pointwise.Respects` (`≋`) are
  two forms of one induction; see 4a′.

**4a′: a relational layer over the one Sets interpretation (done).**
- *Idea.* The coherence problem is between two interpretations that
  each compute their own objects. Avoid the second one: keep the single
  `Sets` interpretation and put the setoid structure on it as a
  *relation indexed by the syntactic object*, `Eq A : ⟦A⟧ₒ → ⟦A⟧ₒ → Set`,
  by recursion on `A`. There is nothing to cast, because it is a
  relation on the same carrier. This is a logical relation (sconing),
  as in CHAD.
- *Module* `Syntax.Free.Universal.Rel` (name provisional), for the
  `Sets` target. Parameters: the `Sets` interpretation (`⟦_⟧ᵀ`, the
  generators), one equivalence relation `Rᵗ` per base type, and a proof
  that each generator respects `Eq`. Outputs: `Eq A` (𝟙 trivial, base
  types `Rᵗ`, products componentwise) with refl, sym and trans;
  `⟦⟧-resp : Eq A x y → Eq B (⟦ f ⟧ x) (⟦ f ⟧ y)` by induction on
  syntax; and, for a theory whose axioms are sound for `Eq`,
  `resp-≈ : f ≈ g → Eq A x y → Eq B (⟦ f ⟧ x) (⟦ g ⟧ y)`.
- *Instances.* Linalg: `Rᵗ` is `≡` on scalars and pointwise `≡` on
  tensors (today's `Pointwise.Eq`), generator respect is today's
  `gen-resp`. `Pointwise` shrinks to `gen-resp` and its helpers;
  `Eq`, `≋-refl/sym/trans`, `⟦⟧-resp` and `Respects` move to the
  generic module. A lawful model (4b) would be the same layer with the
  semiring's `≈` as base relation, with the congruence caveat above.
- *What stays.* `Interpret.Over` is still needed: it builds the
  functor and its cartesian structure into any target category
  (`Codegen.Functor` uses it). Its `Sets` instance of `resp-≈` is the
  case `Rᵗ = ≡` of the relational layer, but it cannot be dropped from
  `Over`, which is generic in the target.
- *Outcome.* `Syntax.Free.Relation` (0.5 s) has `Equality` (`Eq`, `≋-refl/sym/trans`) and `Resp` (`resp`, `Over.resp-≈`), parameterised by the base relation, its equivalence proof, the generators and their respect proof. `Pointwise` now keeps only the linalg base relation (`Rᵗ`) and `gen-resp`, and re-exports `⟦⟧-resp` and `Respects` from the generic module; no user changed. Profile total 49.4 s (baseline 47.2 s), full checklist passes. `Interpret.Over` was not touched.
- *Steps (as planned).* (1) write the generic module and check it on a trivial
  instance; (2) port `Pointwise` and its users (`Theory.Sound`,
  `MapFuse`, `Fuse`, and the `import` in `AD.Full.Deriv`); (3)
  `make check`, `make profile`, the full checklist; commit.
- *Risks.* Levels (`Sets c`, relations in `Set ℓ`); `Eq` must reduce on
  pairs by η (it does today); name clashes with the names `Interpret`
  already exports (`⟦⟧-resp-≈`), so use distinct names.

**Order inside the phase.** Only 4a: no design decision, removes
code, gives `mfuse` as an axiom. 4b is deferred (above); the engine of
phase 5 does not need it.

**Checks.** After each step: `make check`, `make profile` (the
`Setoids` model is new in the heaviest area; compare `Signature.Linalg.*`
times against today's 0.2 to 0.3 s), then the full checklist before a
commit.

**Risks.**
- agda-categories' `Setoids` object levels (`c ⊔ ℓ`): `Universal` takes
  a `CartesianCategory o ℓ e`; the model's levels must line up with the
  uses of `Reference`.
- Agda may be slow on records of setoid morphisms over `Linalg`; if so,
  keep generator respect proofs in a separate module.
- `Interpret.Over` requires the theory at `Set`; the `mfuse` axiom's
  side conditions are `True (…)` or a view, both in `Set`.

### Why this order

- Phases 1 and 2 are mechanical and confined to a few modules.
- Phase 3 is the first payoff, at low cost.
- Phase 4 is the one large design cost, and phases 5 and 6 depend on it.
  If it proves too expensive, the theory-indexed core after phase 3
  still stands.
- Mostly sequential. After phase 2, the pieces of phase 3 can go in
  parallel.

### Risks

- **Checking time.** An extra parameter on `Free` may slow every module
  slightly: measure `make profile` after phase 1 before continuing.
- **Hidden uses.** A module might case-split on `_≈_` outside
  `Universal` and the instances. Only `≈-trans` and `assoc` were
  grepped so far; grep for exhaustive matches before phase 1.
- **Codegen.** `Codegen.Category` equality is "same dataflow", so `emit`
  does not send axioms to equalities (fused and unfused code differ).
  The theory is a semantic statement about the reference semantics,
  and rewriting happens before emission. So not every interpretation
  must respect the axioms: only the ones used to justify a rewrite (the
  reference semantics, setoid-valued in phase 4) have to.

## Literature: categorical underpinnings of generic differentiation

What the sources say, read in December 2026 for this roadmap. Reading
was done through ar5iv HTML, and in each source only the first third to
half came back verbatim; the rest is model-extracted summary. Marked
**[V]** = read verbatim, **[S]** = summary only (check against the
paper before relying on it). No proofs were read.

Sources: Cockett, Cruttwell, Gallagher, Lemay, MacAdam, Plotkin, Pronk,
*Reverse derivative categories* (arXiv 1910.07065, CRDC);
Cockett, Cruttwell, Gallagher, *Differential restriction categories*
(arXiv 1208.4068, TAC 25(21)); Cruttwell, Gallagher, Pronk,
*Categorical semantics of a simple differential programming language*
(arXiv 2101.10491, CGP); Cruttwell, Lemay, *Reverse tangent
categories* (arXiv 2308.01131); Lemay, *Jacobians and gradients for
Cartesian differential categories* (arXiv 2211.01835); Vákár, Smeding,
*CHAD* (arXiv 2103.15776) and Lucatelli Nunes, Vákár, *CHAD for
expressive total languages* (arXiv 2110.00446); nLab: *tangent bundle
category*, *cartesian differential category* (both mostly summary).
Not re-read this round: Fong, Spivak, Tuyéras, *Backprop as functor*.
(Elliott, *The simple essence of automatic differentiation*, was read in
part afterwards: see "Automatic differentiation: literature, current
state, options".)

### What the sources establish

**Cartesian (reverse) differential categories** [V, CRDC].
- A category with finite products whose homsets are commutative
  monoids, composition left-additive (`x(f+g) = xf + xg`, `x0 = 0`),
  projections additive. In a CDC, `D[f] : A × A → B`; in a CRDC,
  `R[f] : A × B → A`. **The tangent space is the object itself.**
- CDC axioms (diagrammatic composition, `fg` = f then g):
  CDC.1 `D[f+g] = D[f] + D[g]`, `D[0] = 0`; CDC.2 linear in the vector
  slot; CDC.3 `D` of identity and projections; CDC.4 `D[⟨f,g⟩] =
  ⟨D[f],D[g]⟩` (redundant); CDC.5 chain rule `D[fg] = ⟨π₀f, D[f]⟩ D[g]`;
  CDC.6 and CDC.7 on `D[D[f]]` (linearity of the derivative in the
  vector, and symmetry of mixed partials).
- CRDC axioms: RD.1 `R[f+g] = R[f] + R[g]`, `R[0] = 0`; RD.2 linear in
  the cotangent slot; RD.3 `R[1] = π₁` and the projection rules; RD.4
  `R[⟨f,g⟩] = (1×π₀)R[f] + (1×π₁)R[g]`, `R[!] = 0`; RD.5 chain rule
  `R[fg] = ⟨π₀, ⟨π₀f, π₁⟩R[g]⟩ R[f]`; RD.6 and RD.7 are second-order
  axioms on `R[R[R[f]]]` and `R[R[...]]`.
- A CRDC is a CDC, with `D[f] := (⟨1,0⟩×1) R[R[f]] π₁` [V].
  A CDC gives a CRDC when its linear maps carry a (contextual) dagger
  [S for the precise statement].
- Models: smooth maps on all of `Rⁿ`, polynomials, matrices [V]. No
  open subsets, no partiality (the paper lists partial functions as
  future work [V]).

**Differential restriction categories** [V for definitions, S for
Sections 4.2 on].
- A restriction category gives each `f` an idempotent `f̄` (its domain
  of definition; four axioms). A differential restriction category is
  cartesian left additive with restriction, plus `D[f]` satisfying
  seven (modified) derivative axioms and two interaction axioms:
  `D[f̄] = (1×f̄)π₀` and `\overline{D[f]} = 1×f̄`. So the domain of
  differentiability is the domain of definition.
- Canonical model: **objects are the spaces `Rⁿ`; maps are smooth maps
  defined on open subsets.** Open subsets are *not* objects. The
  restriction idempotent is the identity on the open domain.
- The paper does not treat non-differentiable points inside a smooth
  domain (nothing on `max` or `abs`).

**Programming-language semantics** [V for Sections 1 to 4.3, S after].
- CGP interpret a while-language with `real`, products, conditionals,
  loops, recursion and reverse-mode `rd`, in a *reverse differential
  join restriction category*. Partiality comes from restriction, not
  from junk values; the paper has no division or `log` at all.
- A real comparison cannot split a connected space into two disjoint
  open true and false regions that cover it, so predicates are
  *partial* (a pair of maps with disjoint domains). `if b then m else n`
  is the join of the two restricted branches, defined only where the
  guard is decided. Reverse derivative of a conditional is branchwise,
  guard evaluated at the primal point [V, Prop 4.1].
- Loops: `R[f^{n+1}] = (T(f)^n D[f])†` with `T(f) = ⟨π₀f, D[f]⟩`,
  proved *with RD.6* [V]. Recursion uses DCPPO-enriched homsets and
  least fixed points.
- Tangent space is the object [V].
- Correctness theorem (Props 4.9, 4.10): unread.

**Tangent categories** [V for the first definition and the examples
that were read, S for the rest].
- An endofunctor `T` with projection `p : T ⇒ id`, zero, addition,
  vertical lift and canonical flip, subject to pullback axioms.
  Rosický used abelian-group fibres; Cockett and Cruttwell use
  commutative monoids. The chain rule is functoriality of `T`. The
  motivating coordinate-patch picture is `T(U) = U × Rⁿ`.
- Every CDC is a tangent category [V, Example 3 of 2308.01131].
  nLab: the full subcategory of objects with a *trivial tangent
  bundle* is a CDC [V]. For `U ⊊ Rⁿ` open, `T(U) = U × Rⁿ` is not
  `U × U`, so I do not think open subsets are in that subcategory
  (inference).

**Reverse tangent categories** [V for the introduction, S for the
rest].
- Needed because CRDCs "assume that the tangent vectors of a point in
  the space are in 1-1 correspondence with points of the space itself"
  [V]. A reverse tangent category is a tangent category with a system
  of differential bundles and a linear involution, giving cotangent
  bundles. Every CRDC is one [S]; the self-dual objects of a reverse
  tangent category form a CRDC [S]. The paper's examples use whole
  `Rⁿ` and smooth manifolds; open subsets and domains are not
  discussed [V].

**Jacobians and gradients** [V for definitions up to §3, S after].
- In a *linearly closed* CDC (weaker than cartesian closed), `J(f) =
  λ_l(D[f])`. A gradient `grad(f) = λ_l(R[f])` needs a linear transpose
  `τ`; a forward derivative alone does not give a gradient [S].
  Examples are vectors and matrices; general tensors are not treated
  [S]. In a category with finite biproducts the only bilinear maps are
  zero, so such categories are not linearly closed [V].

**CHAD** [V for §2 to the start of §4, S after].
- Source is a typed lambda calculus; the target distinguishes *primal*
  types (cartesian) from *tangent/cotangent* types (linear, commutative
  monoids). **The tangent type is a distinct syntactic type, defined by
  recursion on the primal type** (componentwise on products) [V]. The
  derivative of `t : σ` has type `D(σ)₁ ⊗ (D(Γ)₂ ⊸ D(σ)₂)` forward
  and the transposed arrow in reverse [V].
- Correctness: `⟦D(t)⟧ = 𝒯⟦t⟧` where `𝒯f(x) = (f(x), v ↦ Df(x)(v))`,
  provided all primitives are differentiable [V]. The proof is a
  logical relation per type, with a clause for `realⁿ` [S].
- The categorical reading is a Grothendieck construction (Σ-types of
  suitable (locally) indexed categories) [abstract of 2110.00446 V,
  the rest S]. "Unique structure-preserving extension" of the
  primitives' derivatives [S].
- The sum-types follow-up covers sums, inductive and coinductive types
  with a categorical logical-relations technique [abstract V]; the
  coproduct rule itself was not read.
- Nothing on partial primitives or open-subset domains. A footnote on
  almost-everywhere differentiable primitives such as ReLU [S].

### What this changes in our plan

1. **Correction to my earlier suggestion.** I said a "generalised
   CDC" with a separate tangent space `L₀(X)` would cover refined
   types, and that a CRDC suffices without reverse tangent
   categories. The CRDC and CDC papers have tangent space *equal* to
   the object; the `L₀` version rests only on an unverified nLab
   summary. Refined objects (open subsets `U ≠ Rⁿ`) need tangent ≠
   object, which is exactly what the reverse tangent paper says CRDCs
   cannot do. So the sources do **not** support "refined objects in a
   CRDC".
2. **There are two literature-backed ways to handle domains**, and
   they are different designs.
   - *Differential restriction (partial maps).* Objects are `Rⁿ`-like
     types with tangent = object; a refined domain is a restriction
     idempotent; `Def` becomes the domain of the map. This is the
     standard categorical answer and is what CGP use for programs.
     Its cost: the source semantics is partial, which is what we
     wanted to avoid, and `Interpret` needs a (join) restriction
     target, not a plain cartesian one.
   - *Distinct tangent types (CHAD, tangent categories).* Refined
     objects (open subsets) with a separate tangent type per object,
     tangent and cotangent types defined by recursion on the primal
     type, and a linear target for the derivatives. The semantic
     backing is tangent categories (forward) and reverse tangent
     categories (reverse, recent: CSL 2024). The cost: our source
     language keeps total functions on refined domains (what we
     wanted), and the generic AD layer needs `Tan` and `Cot`.
   I recommend the second, **CHAD-style**, as the engineering
   template: it is syntactic, matches our free-category setting,
   its correctness is a logical relation per base type (which is what
   `AD.Reverse.Deriv` already is), and it needs only differentiable
   primitives, which refined domains provide. Use the CRDC/CDC axioms
   as the specification of the *fibre* (the tangent spaces `Rⁿ`).
3. **Spec checklist from CRDC.** Our `R` is defined by the clauses
   RD.3 to RD.5; RD.1 and RD.2 are what the symbolic-zero and
   "linear in the cotangent" lemmas already say. State the first-order
   AD as "a CRDC structure on the syntactic category up to RD.5".
   RD.6 and RD.7 (`R[R[R[f]]]`) concern repeated differentiation and
   are not needed for first-order AD. Keep CDC.1 to CDC.5 as the
   forward-mode spec; CDC.6 and CDC.7 are second-order.
4. **Derive forward from reverse.** The CRDC paper shows
   `D[f] = (⟨1,0⟩×1) R[R[f]] π₁`. Whether we can use this to get our
   forward derivative `T` from `R` (or the other way) cheaply needs a
   check against our untyped-tangent setup.
5. **Conditionals and kinks.** CGP's treatment matches our `NoTie`:
   the guard's true and false regions are disjoint and open, the
   conditional is undefined on the boundary, derivative branchwise.
   So `NoTie` is, in this literature, a *domain of definition*
   condition. They have no subgradient convention; `relu` at 0 is
   outside their semantics. A convention (ours: `[x ≥ y]` is 1 at a
   tie) is an addition, to be recorded in §1.8, not a theorem.
6. **Loops.** Differentiating `Prog` loops: CGP use RD.6 for the
   tail-recursive `while` rule. Our `for n` is bounded and total, so
   no join is needed, but I would still expect the reverse rule to
   need the pre-iterate stack; check against CGP Cor 4.4 before
   designing it.
7. **Tensors.** The Jacobian/gradient paper treats vectors and
   matrices only, and needs a linear transpose on the internal hom.
   Our tensor shapes (`Linear.*`) are our own extension of that
   structure; `Lin R` already has the transpose.
8. **Discrete types.** Categories with finite biproducts are not
   linearly closed [V]. Tangent 0 for discrete types (as now) is
   consistent with CHAD's separate tangent types; do not model
   integers as a biproduct summand of the reals.

### Gaps (not found in what was read)
- Total primitives with refined domains, in any of these sources.
- Subgradients or any convention at kinks.
- Open subsets as *objects* of a CDC or CRDC.
- The CRDC correctness theorem of CGP (Props 4.9 and 4.10) and the
  full CHAD correctness proof, including coproducts.

### Next reading
Primary text of: CGP §4.5 and §5; CHAD §3 to §6 and the coproduct
rule of the sum-types follow-up; Cruttwell–Lemay's Example 11 (bundles
over Euclidean spaces) and the definition of differential bundle; and
the other half of the Jacobian/gradient paper (linear transpose).

## Spike: AD as a CHAD-style functor on the free category

Status: superseded as a plan by [ADPlan.md](ADPlan.md); kept as the
record of the reading and the prototypes. Reading done; forward-mode prototype done for scalar bodies on branch `dev/AD-restructure` (see "Prototype result"); tensor prototype (map, sum reductions, scatter) done; reverse mode not started.  (Note 2026-12-19: ADPlan.md carried all of this through, reverse mode included, and the branch is merged into `main`.)

**Why a spike, and why now.** Phase 4b (a lawful model for the sum laws)
is deferred: its junk-value congruences exist only because the reference
semantics is total at `÷ 0`, `ln` at ≤ 0 and ties, and the clean-source
design would remove that need. The full redesign (clean total source
with refined domains, embedded into float semantics at emission) is large
and touches the AD modules (`src/AD`, about 3000 lines, the slowest being
`AD.Full.Correct`), needs coproducts for guards, and is not settled. A
spike measures that cost and fixes the shape of the generic layer before
phase 5 (a rewrite engine over theories) and phase 6 (AD and theories)
depend on it. Phase 5 does not depend on the spike, so it can proceed in
parallel.

**Question.** Can the existing first-order AD be re-expressed as a
functor `Syntax.Free Σ → Syntax.Free Σ′` that sends each object `A` to a
pair of types `Tan A` and `Cot A` (by recursion on `A`, as in CHAD), with
correctness stated as a logical relation built on `Syntax.Free.Relation`?
If so, refined domains and guards are an extension (a different `Tan`
for a refined object, coproducts for guards), not a rewrite.

**Scope (deliberately small).**
- Scalars and tensors as they are; total primitives as they are; no
  refined domains, no coproducts, no loops, no tensors beyond one
  non-trivial shape (check the tensor case separately if the scalar one
  works).
- Forward mode first (`Tan`), then reverse (`Cot`), reusing the first
  as the model for the second.
- New modules in `build/scratch/` while it is exploratory; move to
  `src/AD/Generic/` only if it succeeds. Nothing in `src/AD` changes.

**Deliverables.**
1. `Tan` and `Cot` on `Ty`/`Obj`, the derivative `D[f] : A × Tan A → B × Tan B`
   (and reverse `R[f]`) on the generators of a small signature, and the
   functor on the free category via `Universal` (a `Universal` instance
   into the free category of the target signature).
2. A correctness statement as a logical relation on `Eq`
   (`Syntax.Free.Relation`): the base-type relation relates a primal and
   tangent pair to a function and its derivative, for scalars over an
   abstract field.
3. A comparison with the existing `AD.Reverse.Deriv` and `AD.Body`
   (what is reused, what is duplicated, lines, and `make profile` time).
4. A recommendation: proceed (and how to stage refined domains and
   guards), proceed with changes, or drop.

**Decision criteria.**
- Proceed if the generic functor reproduces the current AD results on the
  scalar case with at most the current proof size and keeps each module
  under 60 s and 4 GB.
- Stop and write up if correctness needs more than the relation layer
  (for example, a target category we do not have), or if the existing AD
  cannot be re-expressed without rewriting its tests.

### Reading results, checked against this plan (2026-12-14)

Sources, read by subagents from the PDF text (arXiv 2103.15776v6 CHAD
§§2.3-2.6, 4, 5.2, 6.2, 7.2-7.5, 8, 10, 11.2; 2110.00446v2 in full;
2101.10491 (Cruttwell-Gallagher-Pronk, the id I first gave was wrong);
1910.07065). Caveats: restriction bars were lost in extraction, the
RD.6/RD.7 text is garbled (check against the PDF before formalising),
I have not myself re-read the passages, and the body of 2210.08530
(partiality and logical relations) was not read.

**What was found.**
- *CHAD target (§5, §6, Thm B).* Not a free cartesian category over a new
  signature: a strictly (locally) indexed category `L : C^op → Cat` with
  biproducts in each fibre and linear-function objects `A ⊸ B`
  representable in `C`. The functors land in `Σ_C L` (forward) and
  `Σ_C L^op` (reverse), with homs `C(A₁, B₁ × (A₂ ⊸ B₂))`, resp. the
  op version `C(A₁, B₁) × L(A₁)(B₂, A₂)`.
- *Per primitive.* The user supplies `Dop` and `Dop^t`, linear in the
  tangent, with the obligation `⟦Dop⟧ = D⟦op⟧`, `⟦Dop^t⟧ = D⟦op⟧^t`.
  Fan-out in reverse mode needs `+` on cotangents.
- *Correctness (§8).* Subsconing over `Set × Σ CMon`; the base-type
  relation is "f is differentiable, primal agrees, derivative is Df"; the
  only obligation is that primitives respect it. Needs no category of
  smooth maps. Claimed at first-order types only.
- *Sums (2110.00446).* Full treatment: tangent `case p of {ℓᵢ → Tan τᵢ}`,
  a dependent linear type over the primal; the target needs an extensive
  strictly indexed category (Thm C, Def 31, Lemma 32). The erased,
  simply typed version (Appendix C) is `Tan(A+B) = Tan A × Tan B`, with
  `inl ↦ λv.⟨v,0⟩` and `inr ↦ λv.⟨0,v⟩`, correct by a manual logical
  relation with weak coproducts.
- *Conditionals (CGP Def 3.1, Prop 4.1).* Target: a basic reverse
  differential restriction category with countable joins of disjoint maps.
  `if b then m else n = ⟦b⟧_T ⟦m⟧ ∨ ⟦b⟧_F ⟦n⟧`, defined only on the union
  of two open guards, so undefined (with its derivative) on the boundary.
  A total `if` on a closed predicate (`x ≤ y`) is not covered. With all
  restriction idempotents equal to 1 the structure is a plain CRDC (so
  total smooth maps on `Rⁿ` need no restriction structure). RD.1-RD.5
  are as recorded; RD.8 (the restriction of `R[f]` is `f̄ × 1`) and RD.9
  are the additions for partiality. Correctness (Props 4.9, 4.10) needs
  `⟦opᴿ⟧ = R[⟦op⟧]` for each primitive and is argued by induction on the
  operational semantics, not by a universal property.
- *Gaps confirmed.* Nothing treats kinks, subgradients, comparison
  primitives (correctness only for programs whose semantics is
  differentiable), open-subset or refined base types, or any array
  operation but `map` (CHAD §10; statically sized arrays).

**What this changes in the spike.**
1. *The target need not be indexed, for products.* Forward mode is a
   cartesian functor `Syn Σ → Syn Σ′` sending `A` to the bundle
   `T A = A × Tan A` (with `Tan` by recursion on `A`, so `Tan (A × B) =
   Tan A × Tan B`) and `f` to `D[f] : T A → T B`; this is CDC-style, with
   linearity a property proved in the correctness step, not typed. The
   existing `Universal` already takes any cartesian target and a
   per-base-type object, so the risk "Universal cannot change signature"
   largely goes away for forward mode. (My inference; CHAD's indexed
   target is what makes linearity typed.)
2. *Reverse mode.* Fan-out becomes `+`, so `R` lands in CHAD's
   `Σ_C L^op` (CRDC's `R[f] : A × B → A`). *Corrected 2026-12-14:* this
   note first said that category is not cartesian. It is, when the fibres
   `L(A)` have biproducts (CHAD): products are `(A × B, X ⊕ Y)`, and
   pairing sums cotangents through the codiagonal. So reverse mode also
   comes from `Universal`, with transposition as the per-generator input;
   see [ADPlan.md](ADPlan.md) §2, stage 3.
3. *The correctness statement changes.* At first order no logical
   relation is needed if the semantic side is a category with a tangent
   functor: two cartesian functors out of `Syn Σ` that agree on
   generators are equal (`⟦⟧-unique`), so `⟦ D f ⟧ = T_sem ⟦ f ⟧` once
   `⟦ Dop ⟧ = T_sem ⟦ op ⟧` for each primitive. This is the same shape as
   CGP's `⟦opᴿ⟧ = R[⟦op⟧]`. The cost is a semantic cartesian category with
   tangent functor over abstract scalars (`Sets` is not one: arbitrary
   functions have no derivative). It would be a parameter, a record of
   the CDC axioms (CDC.1-5), as the current AD already treats "is the
   derivative of" abstractly; a spec with no model is vacuous, so state
   which model is intended (polynomial maps over a semiring, say) or
   record that none is built. `Syntax.Free.Relation` would not be needed
   for the spike and is kept for higher-order or relational statements
   (a base relation that is not an equivalence would need it
   generalised).
4. *Sums and guards.* The simply typed treatment (`Tan(A+B) = Tan A ×
   Tan B`, zero in the off-branch) is enough for a first-order
   conditional and needs no dependent types or extensive indexed
   categories. It still does not cover `x ≤ y` or kinks: the
   tie-breaking convention stays an addition outside any theorem, to be
   recorded in PLAN.md §1.8 as before.
5. *Refined domains have no template.* No source covers a base type that
   is an open subset with a distinct tangent. CHAD's separate-tangent
   recursion permits it but its proof is for total `Rⁿ`; CGP's partial
   setting keeps tangent = object. A clean total source with refined
   domains would be our own extension; keep the spike on total scalars
   and treat refined domains as separate research with higher risk than
   I earlier suggested.
6. *Arrays.* Only `map` is worked out in the literature, so `reduce`,
   einsum and window scatter are our own extension; the spike's one
   non-trivial shape tests our code, not a published result.

### Prototype result: forward mode (branch `dev/AD-restructure`)

Files: `src/AD/Forward.agda` (43 lines), `src/AD/Forward/Correct.agda`
(82), `src/AD/Forward/Body.agda` (about 150, including the 17 generators).
`make check` passes; `make profile` total 47.9 s (baseline 47.2 s), the
new modules 0.07, 0.16 and 0.54 s. Not committed; the full checklist is
not yet run, since no existing module changed except `Everything`.

**What was built.**
- `AD.Forward Σ`: the object map `Bun` (`V t = t × t`, products to
  products) and, for any derivative of each generator
  `Dᴳ σ : Bun A ⇒ Bun B`, the functor `D : A ⇒ B → Bun A ⇒ Bun B`, which
  is `Universal` with the free category on the same signature as target.
  No clause of `D` is written by hand except the generators'.
- `AD.Forward.Correct`: `D-correct`, `⟦ D f ⟧ (zip x v) ≡ zip (⟦ f ⟧ x)
  (T f x v)`, given the same statement for the generators. Seven clauses,
  each `refl` or a `cong`; only the generators have content. This is the
  CGP shape (`⟦opᴿ⟧ = R[⟦op⟧]`), as predicted, and needs no logical
  relation and no new semantic category.
- `AD.Forward.Body`: `Dᴳ` for all 17 `Body` generators, with each
  agreement with `AD.Body.Correct.Tᴳ` by `refl` (the formulas are the
  same, and `const s 0` reduces to `0#`); `T≡`, that `T` is the `T` of
  `AD.Reverse.Correct` that the existing reverse theorems use;
  `D²` and `D²-correct`; and `fwd-over-rev f = D (R f)` (forward over
  reverse), which type-checks because `D` and `R` are both syntax over
  `Body`.

**Against the plan.**
- *Predicted and confirmed.* Forward mode needs only `Universal` with a
  cartesian target; no indexed category. Correctness is by induction
  with only generator obligations. Higher derivatives compose.
- *Not confirmed or surprising.* The existing AD is already close to
  this: `R` is syntactic and `T` is the same recursion done
  semantically, and the existing path theorem (`AD.Reverse.Deriv`)
  handles domains (`DI`: no tie, bounded away from 0, positive) by
  hypothesis. So the new content is small: it makes forward mode syntax
  (emittable) and gives `D∘D` and forward-over-reverse for free; it does
  not shorten or replace the existing proofs. The existing `deriv`
  (that `T` is the derivative along paths) still carries the analysis and
  is still needed; `D-correct` only moves the chain rule from `T`'s
  definition into the universal property.
- *Not yet tested.* The derivative-along-paths statement for `D` itself
  (it follows from `T≡` and the existing `deriv`, but is not assembled);
  linalg generators (`map`, `reduce`, scatter), whose forward rule needs
  a `map` over tensors with both primals and tangents, body `D` of the
  scalar body (this should reuse `Dᴳ` of `Body` through `D`);
  reverse mode as a functor (possible: see the correction in "What this
  changes" item 2, and [ADPlan.md](ADPlan.md) stage 3); and the cost
  of `D` on large programs (it doubles every scalar and may defeat CSE).

**Interim recommendation.** The forward functor is cheap and correct, so
keep it. Its value is higher derivatives and forward-over-reverse, not
shorter proofs. Whether to restructure the reverse mode around a shared
differential-structure spec (RD.1 to RD.5) is the remaining open
question; refined domains and guards remain separate research.

### Prototype result: tensors (map, sum reduction, scatter)

Files: `src/AD/Forward/Linalg.agda` (about 160 lines),
`src/AD/Forward/CorrectRel.agda` (about 90). `make check` passes;
`make profile` total 50.2 s (47.2 to 49.4 s on earlier runs, so within
run-to-run variation); `AD.Forward.Linalg` 0.84 s, `CorrectRel` 0.36 s.
Not committed; no existing module changed except `Everything`, and
`AD.Forward` and `Body` gained a target signature and public exports.

**What was built.**
- `AD.Forward` now has a source signature `Σ` and a target `Σ′`. The
  fragment `SumLinalg` (Linalg without max reductions and `mapReduce`; since
  extended to all of Linalg, see "all of Linalg" below) is
  the source; the target is all of `Linalg`. `Universal` already allowed
  this, so the risk named in the plan (a target that is a different
  signature) did not materialise.
- Forward rules: `reduce` (sum) and `scatterᵃ` are linear, so
  `⟨ op x , op x′ ⟩`. `map fs b` is `⟨ map fs b xs , map (fs ++ fs) b′
  (xs ++ xs′) ⟩`, where `b′` is the tangent of the scalar body read off
  `D b` (the body functor of `AD.Forward.Body`) through two small
  shuffles, `zipArgs` and `unzipIns`, and the existing `L`, `R`,
  `append`, `_++ᵐ_` of `MapFuse.Base`.
- `AD.Forward.CorrectRel`: `D-correct` up to the logical relation of
  `Syntax.Free.Relation`, with the generator obligation and the
  congruence of target morphisms. The cases are those of
  `AD.Forward.Correct` (by definition) except composition, which uses
  `resp`.
- Generator cases of `Linalg`: `reduce` and `scatterᵃ` by `refl`; `map`
  from the gather lemmas of `Signature.Linalg.Theory.Sound` and the
  scalar `D-correct`, plus two small inductions (`unzip-ok`, `zipArgs-ok`).

**Against the plan.**
- *Corrects an earlier statement.* I wrote that `Syntax.Free.Relation`
  would not be needed for the spike. It is: tensors are functions, so
  `≡` needs function extensionality, and the entry-by-entry relation
  (`Pointwise.Rᵗ`) is what the tensor proof is stated in. The relational
  layer built for the theories is reused as is.
- *Confirmed.* The forward rule for `map` reuses the scalar functor, and
  the correctness proof reuses the lemmas of the theory soundness.
- *Not covered, with the reason.* `mapReduce`: its validity proof
  (`validMapReduce`: the axes covered by the maps and the reduction)
  must be shown again for the doubled list `fs ++ fs`, a list lemma
  about `covers` not yet written. Max reductions: the tangent is a masked
  sum, `reduce sum g (map [x ≥ y∘g] · vt)`, which needs `y` read through
  `g` (an affine embedding `fromⁱ g`), the `ge` flag extracted from the
  validity proof, and the tie convention (at ties every maximiser gets
  the tangent, as in `Tᴳ`); its correctness would be up to `≋` only.
  Both are additions of rules, not changes of design.
- *Not measured.* Size of the emitted code and its interaction with CSE,
  which the plan listed. `D` doubles scalar inputs, so the tangent `map`
  recomputes the primal body; whether CSE and fusion recover this is
  open.
- *Not done.* The derivative-along-paths statement for `D`, and
  connecting `D-correct` to `AD.Full.Correct.Tᴳ` (this prototype uses the
  body `T` from `AD.Forward.Body` and `LR.combine`, which agree with
  `Tᴳ` for these constructors by definition, but the comparison with the
  full signature `Σ` of `AD.Full` is not made).

**Revised scope and deliverables.**
1. Forward mode: `Tan` on `Obj`, the bundle `T`, `D[op]` for a small
   signature, and the functor via `Universal`; check it reproduces the
   existing forward AD on that signature.
2. A semantic target with tangent functor as a parameter (CDC.1-5), and
   the correctness theorem by `⟦⟧-unique`.
3. Reverse mode: superseded by [ADPlan.md](ADPlan.md) stage 3 (`D⃖` into
   `Σ_C L^op` by `Universal`, rules by transposition), checked against
   `AD.Reverse.Deriv`.
4. The comparison and recommendation as before, plus: does the forward
   functor make `AD.Body` and `AD.Full` shorter or only different?

**New stop condition.** If no model of the semantic differential
structure can be stated over abstract scalars without analysis, record
that and stop: the correctness theorem would then only be relative to a
postulated structure, which the style rules forbid as a postulate but
allow as a module parameter.

**Read since (2026-12-14, by me, from the arXiv PDF text; math partly
garbled by extraction): CHAD §10 and §11.**
- *Arrays are per primitive.* §10 adds `map(x.t, s)` to the source and two
  hand-written target primitives, `Dmap` (forward) and `Dmap^t` (reverse);
  correctness is an extension of the induction proof (Appendix A, not read).
  `fold`, `filter`, `zipWith`, scatter, gather, `generate` and indexing are
  claimed to work the same way and left to future work.  There is no generic
  principle for array operations.  The generic part is §11.2: free category
  on the operations, a target with the right structure, the universal
  property for the functor, subsconing for correctness; the per-primitive
  input is `D op` and `D op^t` with a correctness obligation.  That is our
  `Dᴳ` / `Dᴳ-ok` split, so hand-writing `Dᴳ` per generator is what the
  literature does too.
- *Reverse `map`.* Its cotangent is `sum (map fst zs) + r (map snd zs)`:
  reduction is the dual of broadcast.  Our `scatterᵃ` and reading through an
  affine map are the same pair, which is the likeliest route to deriving a
  generator's reverse rule from its forward rule (transpose the access
  pattern) instead of writing both.  A generic loop-nest generator (pointwise
  body, affine access pattern, combiner) is not in CHAD; it would be new.
- *Interleaving (§11.1).* CHAD's forward mode is two passes over separate
  primal and tangent arrays ("struct of arrays"), our variant A.  They note
  that interleaving the primal and tangent computations saves memory, and
  that an SoA-to-AoS step is needed to make it efficient.  `MapPair` and
  `mapReducePair` are that interleaving; the timings above (B 10x on
  matmul) show what the materialised pair costs.
- *Sums, (co)inductive types, unsized arrays* need a genuinely indexed
  target (tangent type depending on the base point), per CHAD §11.2 citing
  2110.00446 (the unsized-array remark is from an older version's footnote
  and unverified).  Our statically known shapes avoid it.
- *§11.3:* CHAD is a framework for any analysis that accumulates in a
  commutative monoid, not only AD; the functor is the general part.

**Still to read.** The body of 2210.08530; CHAD §9 and Appendix A (the
correctness proof for `map`); the exact
RD.6/RD.7 and the CRDC derivation of forward from reverse
(`D[f] = ⟨π₀,0,π₁⟩ R[R[f]] π₁`, Cockett et al. Thm 16) from the PDF; and
CGP's remarks on the `1+1` completion and Heyting negation as
alternatives at the boundary.

**Reading first** (done; see above; original list): CHAD §3 to §6, the
coproduct rule of the sum-types follow-up, CGP §4.5 and §5 for
conditionals, and the CRDC clauses RD.1 to RD.5 as the fibre
specification.

**Risks.**
- (Resolved.) A target signature different from the source: `Universal`
  already allows it (see "Prototype result: tensors").
- Without function extensionality the linearity lemmas may only hold up
  to `≋`; the relational layer covers this but the statements get longer.
- Float deviations (underflow, tie convention) are invisible to a clean
  semantics and stay recorded in PLAN.md §1.8; the spike does not change
  them.

### Prototype result: code size and CSE

`make size-forward` (test/forward-size.sh, Testing.Forward) emits, for five
programs on 8×8 tensors (cases 0 to 4; 5 to 7 are 3×4 and 4×2), the primal `p`, the forward derivative `d`
(one direction, `D f`) and the reverse gradient `g` (`grad f`, AD.Full), each
through the emitter's CSE, then counts `linalg.generic` ops and scalar
arith/math ops per function, as emitted and after mlir-opt's
`--canonicalize --cse --linalg-fuse-elementwise-ops`.  Cases: 0 is
`total ∘ sq`; 1 is `total ∘ sq⁴`; 2 and 3 are `total ∘ map mixB` and
`total ∘ map trigB` on two inputs (exp, sub, div; sqrt, sin, cos); 4 is a
mixed chain.

| case | primal: generics, scalar | D: generics, scalar | D after fusion | grad after fusion |
|---|---|---|---|---|
| 0 | 2, 2 | 4, 7 | 2, 5 | 1, 1 |
| 1 | 5, 5 | 10, 22 | 5, 14 | 1, 10 |
| 2 | 2, 5 | 4, 21 | 2, 17 | 3, 14 |
| 3 | 2, 9 | 4, 38 | 2, 32 | 3, 27 |
| 4 | 4, 11 | 8, 48 | 4, 38 | 4, 39 |
| 5 (`total ∘ sq ∘ rowMax`) | 2, 3 | 4, 10 | 4, 10 | 2, 5 |
| 6 (`… ∘ mapReduce max`) | 2, 4 | 4, 15 | 4, 15 | 4, 13 |
| 7 (`… ∘ matmul`) | 2, 4 | 4, 11 | 4, 11 | 4, 7 |

What it shows:

- `D f` has twice the generics of `f` (a primal map and a tangent map per
  stage) and, after fusion, twice the generics of the fused primal at best:
  fusion cannot merge the primal and tangent maps, both of which are needed,
  and the sum reduction stays separate.
- The tangent body recomputes the primal body's intermediate values: the
  transcendental calls of case 3 go from 3 (primal) to 7 after fusion (the
  primal map's 3 plus the tangent map's own sqrt, cos, sin, cos), where the
  reverse gradient has 6.  CSE does not help, since the duplicates are in
  different `linalg.generic` bodies.  Scalar ops are 3 to 4 times the primal
  for transcendental bodies, 2 to 3 times for polynomial ones; the gradient
  of a scalar loss is of the same order (and computes every input's
  derivative, where D computes one direction).
- So the redundancy is real but bounded (a constant factor, not growth with
  depth), and removable by a single change: emit the tangent as a map that
  returns both the primal and the tangent (a two-result generic) instead of
  a separate primal map.  That is a change of the target (a bundle-valued
  `map`), not of D's correctness argument, and has not been tried.

Not measured: run time (the sizes are for the emitted IR only).  Cases 5 to 7
(max reduction, mapReduce max, a matmul as mapReduce sum) were added with the
rules below; their D is a constant factor of the primal as well, and for the
max reductions about the size of the gradient (the sums are reductions, so
fusion has less to merge).

#### Making D efficient (done: `MapPair`; result below)

The recomputation above is not intrinsic to forward mode.  Elliott's
differentiable-function category ("The simple essence of automatic
differentiation", read from memory only, not in this session) has morphisms
`a → b × (a ⊸ b)`: a primitive returns its value and its derivative together,
so the primal is shared.  AD.Forward.Body already does this for scalars
(`Dᴳ` returns `⟨ primal , tangent ⟩`, e.g. `r = √x` once for sqrt).  The loss
occurs only at the tensor level: Linalg has no `map` whose body returns a
pair, so `D (map fs b)` projects the bundle body twice into two maps, each
re-evaluating it.

The fix is a two-result map in the target: one `linalg.generic` over the
doubled inputs `xs ++ xs′` with the body `D b` (a pair of scalars), two
`outs`, giving primal and tangent tensors from a single body evaluation,
which scalar CSE inside the one body then shares.  Needed: a generator
(or a `map` with a product-typed body) in Linalg with semantics, printer,
generator equality for CSE and a reverse-mode rule or an explicit "none";
`D-correct` for `map` gets simpler (no `bodyT`/`zipArgs`), and its statement
is unchanged.  Expected effect: the transcendental overhead on the `trigB`
case falls from 7 calls to about 5, roughly 1.5× the primal.  The same
treatment applies to the new rules for `mapReduce` and max reductions.
Measure with `make size-forward`.

The measurement needed the syntactic parts of AD.Forward.Body and
AD.Forward.Linalg without their semantic parameters, so each was split into
a `Syntax` module (AD.Forward.Body.Syntax, AD.Forward.Linalg.Syntax) that
the proof modules re-export.

#### Result: the two-result map (`MapPair`)

Done as designed, with one difference: the new generator is a separate
signature `MapPair` (Signature.Linalg), not a constructor of Linalg, so the
reverse mode, the theory and every other pass are untouched and D's target
is `Linalg ⊕ MapPair` (AD.Forward already had a separate target signature).

- `mapPair s fs b : Ins Ss s → Tsr Z s × Tsr Z s`, with `b : Args Ss s ⇒
  S s × S s` in Body; semantics, printer (one `linalg.generic` with two
  `outs` and a region yielding both values), generator equality for CSE and
  respect for the entry-wise relation are in Signature.Linalg(.DecEq,
  .Pointwise).
- `D (map fs b)` is one `mapPair` over the doubled inputs whose body is the
  bundle form of the scalar body (`bodyD b`, both components from one
  evaluation).  The reductions are applied to its two results
  (`sumTangent`, `maxTangent`); a `mapReduce` is `map` then the reduction's
  derivative, with the same `D-correct` (the new cases are `resp` of the
  reduction's derivative applied to the map's).  The unfused `bodyT`,
  `maskᴮ′` and the `fs ++ fs` mapReduce rules are gone.
- Correctness is unchanged in statement and cheaper in proof (the max
  rules reduce to the reduce-max rule by `resp`).  `make test-forward`
  passes (oracle against finite differences; emitted MLIR against the
  oracle), so the two-output generic is also checked end to end.

Measured with `make size-forward` (generics, scalar ops, after fusion):

| case | before | with `MapPair` |
|---|---|---|
| 0 `total ∘ sq` | 2, 5 | 3, 5 |
| 1 `total ∘ sq⁴` | 5, 14 | 6, 14 |
| 2 `total ∘ map mixB` | 2, 17 | 3, 15 |
| 3 `total ∘ map trigB` | 2, 32 | 3, 27 |
| 4 mixed chain | 4, 38 | 5, 33 |
| 5 `… ∘ rowMax` | 4, 10 | 5, 10 |
| 6 `… ∘ mapReduce max` | 4, 15 | 6, 14 |
| 7 `… ∘ matmul` | 4, 11 | 6, 11 |

The transcendental calls of case 3 fall from 7 to 5 (the primal's 3 plus the
two the tangent really needs), and scalar ops fall by 10 to 15% where the
body has shared work, but there is one more `linalg.generic` everywhere: a
multi-result producer is not fused into its two consumer reductions by
`--linalg-fuse-elementwise-ops`, so the pair of tensors is materialised
where before each map fused into its own reduction.  Whether that wins
depends on the body (transcendentals: yes; polynomial bodies: a wash or a
loss in memory traffic).  The timing below shows it is a large loss on
matmul and MLP-shaped programs; the fix, a reduction with two accumulators
(`mapReducePair`), is done and also measured below.

### Prototype result: all of Linalg

`D` now covers every Linalg generator (as first written, source and target
both Linalg; the tangent maps below were later replaced by one `MapPair`, see
"Result: the two-result map" above;
`AD.Forward.Linalg.Syntax`, proofs in `AD.Forward.Linalg`), and `D-correct`
holds for all of them, up to the tie convention below.

- `mapReduce sum fs g b`: primal the same op, tangent
  `reduce sum g (map (fs ++ fs) b′ (xs ++ xs′))`.  The tangent is the
  unfused `reduce ∘ map` on purpose: the validity of a `mapReduce` is an
  irrelevant argument, so a fused tangent over the doubled list `fs ++ fs`
  would have to be certified from it, a relevant use of an irrelevant
  proof, and would need the `covers` lemma for the doubled list.  The
  unfused form needs only `distinct (results g)`, which is read from the
  original's side condition inside the (irrelevant) argument of the new
  `reduce`.  mlir-opt's fusion recovers the fused loop; the two forms
  agree by `refl` in the semantics.
- `reduce max g x`: primal `y = reduce max g x`; tangent
  `reduce sum g (map [x, y∘g, x′] ([x ≥ y]·x′))`, the same masked sum as
  `Tᴳ` of AD.Full.Correct, with the `ge` of Real (its float flag read from
  the max reduction's own side condition).  The tie convention (`[x ≥ y]`
  is 1 at a tie, so every maximiser gets the tangent) stays outside the
  derivative theorem, as in the reverse mode; the correctness statement is
  `D = Tᴳ`, entry by entry.
- `mapReduce max`: the same with the body: primal `y = mapReduce max …`,
  tangent `reduce sum g (map ((fs ++ fs) ++ [fromⁱ g]) mask (xs ++ xs′ ++ y))`,
  `mask = [b(args) ≥ y]·b′(args)`.
- The earlier fragment `SumLinalg` (and its `SumOnly` predicate) is gone.

Both max rules and the mapReduce sum rule recompute the primal body in the
tangent map, as described above (and have the same fix).  No run-time test
of D yet: the emitted code is only compared in size; its correctness is the
theorem.

### Result: the two-accumulator reduction (`mapReducePair`) and run time

`MapPair` has a second constructor, `mapReducePair s fs g b`: both results
of the pair body summed over the fibres of `g` (one `linalg.generic` with two
accumulators; zero-filled outputs unless `g` covers the iteration space).
D's rules are now:

- `mapReduce sum`: one `mapReducePair` over the doubled maps (their side
  condition from the original by `covers-dup`, in `Signature.Linalg`).
  No intermediate tensor.
- `mapReduce max`: the max `y` by the original fused `mapReduce max`, then
  one fused masked-sum pass `Σ [b ≥ y]·b′` whose map body evaluates the pair
  body once (the map fuses into the reduce).  No intermediate tensor; the
  primal body is evaluated in two passes.

Proofs: `pairStep` (the pair body at one point) and `maxStep`, then
`combine-resp` / `resp`; `make test-forward` compares nine emitted programs
with the oracle (case 8 is a `mapReduce` sum, 3×4 pairs).

Run time (`make bench-forward`, f64, one core, seconds per call after the
fused pipeline and `clang -O3`; ratio to the primal in brackets).  Variant A
is the first version (separate primal and tangent maps, the body recomputed),
B the two-result map with the reductions after it (an intermediate pair), C
the current rules.  The first entry of each result was checked to agree across variants.

| workload | primal | A | B | C |
|---|---|---|---|---|
| Σ trig body, 512² | 1.38 ms | 3.09 (2.24) | 2.79 (2.02) | 2.88 (2.09) |
| matmul 256³ | 4.18 ms | 10.5 (2.51) | 43.6 (10.4) | 11.3 (2.71) |
| row max of x⊙y, 512² | 0.27 ms | 0.71 (2.66) | 1.01 (3.80) | 0.66 (2.50) |
| softmax rows, 512² | 1.60 ms | 3.11 (1.95) | 2.40 (1.50) | 2.34 (1.47) |
| MLP 128×784→256→10 | 6.30 ms | 16.3 (2.58) | 65.9 (10.5) | 16.8 (2.67) |

- The intermediate pair (B) is a 10× loss on matmul and on the MLP, where a
  `mapReduce` reduces a large iteration space: the pair of tensors over
  `n³` or `b·n·h` points is written and read.  `mapReducePair` removes it.
- C is within 8% of A on the reductions, and 2.5–2.7× the primal, which is
  about the floor for forward mode there (one tangent per primal; matmul's
  tangent is two matmuls).  C wins where the body has shared transcendental
  work (softmax: 1.47× against A's 1.95×).  The matmul, whose scalar body is
  two multiplies, gains nothing from sharing; the tangent costs what it
  costs.
- So the answer to "is the two-result map worth it on a general workload"
  is: only with the two-accumulator reduction.  Without it, it is much
  worse on exactly the large reductions that dominate real programs.
- One input direction only: the cost of forward mode scales with the number
  of inputs differentiated, which these timings do not show (reverse mode
  is the other regime); `D` here is one directional derivative.
- A and B are kept only in `Testing.ForwardBench`, as emitted code.

## Automatic differentiation: literature, current state, options

Written 2026-12-14 to be reviewed before we choose a direction.  **The
direction is now chosen: [ADPlan.md](ADPlan.md)** (the CHAD formulation:
`Σ_C L` and `Σ_C L^op` over a typed linear fibre language).  This section
is kept as the record of the options considered; where it differs from
ADPlan.md, ADPlan.md is right.  It
gathers what the sections above and below say about AD in one place and
adds one new line of thought (a factorisation of the Linalg generators,
from the Elliott cross-reference).  Details and measurements stay in
"Spike: AD as a CHAD-style functor" and "Literature: categorical
underpinnings"; this section points into them.

### A. Literature

**Where the sources are.**  The repository holds no literature files.  The
text of two papers was extracted for this section into
`build/scratch/chad.txt` (CHAD, arXiv 2103.15776) and
`build/scratch/elliott.txt` (Elliott, arXiv 1804.00746); `build/` is
git-ignored, so these are scratch copies, made with `pdftotext` from PDFs
that the session's fetch tool saved outside the repository.  To redo it:
fetch the arXiv PDF (needs the user's permission under CLAUDE.md) and run
`pdftotext -layout`.  Everything else was read through ar5iv HTML by
subagents.  Nothing below rests on a proof I read.

| source | what it gives us | read |
|---|---|---|
| Elliott, *The simple essence of AD* (1804.00746) | the derivative at a point is a linear map; `D̂ f = (f a, D f a)` is a functor into `D_k a b = a → b × (a ⊸_k b)`, parametrised by the category `k` of linear maps (§7); for linear `f`, `D f = f` (Thm 3, `linearD`); reverse mode is `k := Cont` or `Dual` (§12, §13), forward mode is the other association; vector spaces as *representable functors*, with indexed products `exI`, `replI`, `inI`, `jamI`, `crossI = zipWith id` (§10, §15) | §10 and §15 by me from the PDF; the rest by a subagent from ar5iv, appendices B and C and some of A unread |
| Elliott, *Compiling to categories* (2017) | the matrix/representable-functor details (§7.4, App. A) | not read |
| Vákár, Smeding, *CHAD* (2103.15776) | the same idea for a higher-order language: the target is a strictly indexed category, `D` is the unique structure-preserving functor out of the free category (Cor. 7.1), per-primitive `D op` and `D op^t`, correctness by subsconing (§8); §10: arrays and `map` need *two hand-written target primitives* `Dmap`, `Dmap^t`, with `fold`, `filter`, `zipWith`, scatter, gather, `generate`, indexing "left to future work"; §11.1: interleaving the primal and tangent passes saves memory (struct of arrays against array of structs); §11.2: the four-step recipe | §10, §11 by me from the PDF; §§2–8 by subagents earlier; §9 and Appendix A (the `map` proof) unread |
| Lucatelli Nunes, Vákár (2110.00446) | sums and (co)inductive types need a genuinely indexed target (tangent type depends on the base point) | by subagent, in full |
| Cockett et al. (1910.07065); Cruttwell, Gallagher, Pronk (2101.10491); Lemay (2211.01835, 2308.01131); Cockett, Cruttwell, Gallagher (1208.4068) | reverse derivative categories, `R f : A × B → A`, the semantic base of `AD.Reverse`; CGP gives a differential programming language with a partial setting | by subagent, partly summary; see the Literature section |
| Fong, Spivak, Tuyéras (backprop as a functor) | not read | not read |

**What the literature establishes, in one paragraph.**  Differentiation is
a functor out of the free category; the generic parts (chain rule,
products, correctness by a logical relation) are proved once; each
generator supplies its own derivative and a proof obligation.  Nobody in
the sources has a *generic principle for array operations*: CHAD adds
`map` by hand and defers the rest.  Elliott's representable-functor
treatment covers sum, broadcast and pointwise lifting over an index
type, but not non-linear folds (`max`) and only projections and
injections of a product index, not strides or windows.

### B. What we have

All in `src/AD` (forward mode was then on branch `dev/AD-restructure`; merged into `main` 2026-12-19).

- **Reverse mode** (`AD.Reverse`, `AD.Body`, `AD.Full`; deleted
  2026-12-19 and replaced by the transposed forward mode `Rᵉ`, ADPlan.md
  3b.5; described here as it was).
  A syntax transformation `R f : A × B ⇒ A` over the same signature, as
  in reverse derivative categories; not a functor.  Per generator,
  hand-written (`AD.Full`): an input's cotangent is a sum-`mapReduce`
  over the iteration space written back through that input's read map
  (`scatterᵃ` for windows); max routes the gradient through `[x ≥ y]`.
  Correctness: `AD.Reverse.Correct` (generic, against `T`), the scalar
  and tensor path-derivative theorems `AD.Body.Deriv`, `AD.Full.Deriv`,
  checked at run time by `make test-grad`.  MNIST trains to 97.5%.
- **Forward mode** (`AD.Forward`, `.Body`, `.Linalg`, `.CorrectRel`).
  `D` is a cartesian functor `𝓕 Linalg ⇒ 𝓕 (Linalg ⊕ MapPair)` with
  `Bun A` = value and tangent of the same type, so linearity is proved,
  not typed (not Elliott's `D_k`).  `D-correct` holds entry by entry, up
  to the tie convention; per-generator obligation `Dᴳ-ok`.
  Generators (`AD.Forward.Linalg.Syntax`): `map` ↦ `mapPair` (one pass,
  two results); `reduce` sum and `scatterᵃ` ↦ themselves on value and
  tangent (linear); `mapReduce` sum ↦ `mapReducePair` (one pass, two
  accumulators); `reduce` max and `mapReduce` max ↦ a fused max and a
  second fused masked-sum pass.  Tested: `make test-forward` (oracle
  against finite differences, emitted code against oracle).
- **Measured** (`make size-forward`, `make bench-forward`; tables in
  "Result: the two-accumulator reduction"): `D f` costs about 2–2.7× the
  primal on matmul, a two-layer MLP and reductions, 1.5× on softmax; the
  intermediate pair (variant B) costs 10× on large reductions, which
  `mapReducePair` removes.  Primal-only timings are for one directional
  derivative; the many-inputs regime (where reverse mode wins) is not
  measured.
- **Not done**: reverse mode as a functor; a connection between `D` and
  `AD.Full.Correct`'s `Tᴳ` as a theorem (they agree by the entry-wise
  statement for max); Phases 4b, 5, 6 of the spike; the path-derivative
  theorem for `D`.

**Where the generators stand.**  Linalg has four constructors and six
rule cases.  The sum-family rules are already uniform, and the cases
differ only in side conditions:

| generator | reads | body | write | combiner |
|---|---|---|---|---|
| `map fs b` | `fs` | `b` | identity | none |
| `reduce c g` | `[id]` | identity | `g` (index map) | `c` |
| `mapReduce c fs g b` | `fs` | `b` | `g` (index map) | `c` |
| `scatterᵃ g` | `[id]` | identity | `g` (affine) | sum |

`AD.Full`'s own comment says windows are separate only because "output
maps are projections" for the printer.

### C. The idea to evaluate: a factorised, derived `D`

Read in Elliott's terms (reads are `exI`/`replI` generalised to index
maps, the sum over a fibre is `jamI` generalised, `scatterᵃ` is the
`Dual` of gather, the pointwise body is `crossI`), a kernel is

```
Kernel c fs g b  =  Σ_c,g ∘ lift b ∘ ⟨ f₁*, …, fₙ* ⟩
```

(gather along each read map, apply the scalar body pointwise, combine
over the fibres of `g`).  The first and last steps are linear when `c`
is sum.  If that holds, `D` need not be written per generator:

1. linear steps: `D = linearD` (one lemma, Elliott Thm 3);
2. pointwise lift: `D (lift b) = lift (D b)` (one naturality lemma: a
   cartesian functor commutes with taking the product over an index set);
3. composition: the chain rule, already proved;
4. non-linear combiner (`max`): the only genuinely separate case.  A
   *bundled combiner* would handle it in the same single pass:
   `(a,a′) ⊕ (b,b′) = (a,a′)` if `a > b`, `(b,b′)` if `b > a`,
   `(a, a′+b′)` on a tie, with unit `(−∞, 0)`.  The tie rule is our
   convention of the time (every maximiser gets the tangent; since
   2026-12-22 the maximisers share it, `AD.Share`).

`Kernel` itself is then the fused normal form of the factorisation, which
is what the code generator wants (no gathered or pointwise intermediates;
the 10× of variant B is the cost of materialising them).  Reverse mode in
the same terms: gather ↔ scatter are transposes; the cotangent of input
`i` is a kernel writing through `fᵢ` with body `∂ᵢb`, which is what
`AD.Full` already does, so the write map must be allowed to be affine.

### D. Options

| # | option | what it buys | cost and risk |
|---|---|---|---|
| 0 | **Status quo**: one `Dᴳ` and one `Dᴳ-ok` per generator, forward and reverse | nothing to build | two rule sets that must stay in step; each new generator costs both; the shared shape is implicit |
| 1 | **`linearD` for declared-linear generators** (reduce sum, scatterᵃ, later gathers) | removes two hand-written rules and their proofs; matches Elliott Thm 3 | small; needs a "linear" notion that is a property, not a type |
| 2 | **Single-pass max by a bundled combiner**: a `mapReducePair` variant with a max-on-bundles combiner | removes the second pass and the mask, evaluates the body once, deletes `maxStep`, `maskDD` and the max cases; testable with the current harness | the printer needs a select in the region; must prove the bundle monoid is associative and commutative (including ties and `−∞`) or restate correctness for the fold order the generic uses |
| 3 | **`Kernel` beside the current constructors**, with `map`, `reduce`, `mapReduce`, `scatterᵃ` as smart constructors; `D` defined once on `Kernel`; affine writes allowed | one rule and one proof for the sum family; a reverse rule that is the transpose of the forward one; closes the `scatterᵃ` split | medium: validity predicate covering the printer's conditions (distinct results, covers, projected permutation), `DecEq`, `Pointwise`, the printer, and `MapFuse` all gain a case; replacing the old constructors would also touch `AD.Full` and the nets, so add-beside is the safe form |
| 4 | **Primitive signature `{gather, lift, scatter-sum, max-fold}`** with `Kernel` as the fused target, reusing `MapFuse` as the normaliser | the full factorisation: `D` derived from lemmas 1–3; fusion becomes a proof that a composite equals its kernel | largest; depends on `MapFuse` being able to serve as that normaliser, which I have not checked |
| 5 | **Reverse mode as `Dual` of the same family** (a functor or generic transformation derived from forward) | one source of truth for the per-generator rules | as first written: "`R` is not a cartesian functor". Wrong: `Σ_C L^op` is cartesian when fibres have biproducts; chosen in ADPlan.md (stage 3) |
| 6 | **Parametrise by the linear category** (Elliott's `D_k`, typed linearity) | forward, reverse, matrices from one definition | typed linearity is chosen (ADPlan.md), in CHAD's more general form (fibres may depend on the point); needs no change to `Universal`, only new target categories |
| 7 | **CHAD's indexed target** | sums, (co)inductive types, dynamic sizes | only if we add those types; our shapes are static |

**Decision (2026-12-14): [ADPlan.md](ADPlan.md).**  The first
recommendation here (options 2, then 1, then perhaps 3) optimised for
cost.  The chosen plan optimises for faithfulness and the long term:
typed linearity (6, in CHAD's form), reverse by transposition (5),
generators with bodies (3, its stage 4, with option 2's bundled combiner
inside it), and the indexed target (7) deferred to its stage 6.  Option 1
is subsumed (a linear generator's derivative is itself, in the fibre).

### E. What I have not verified (please check)

- That the bundled max combiner is associative and commutative, and that
  folding it in any order gives exactly `Tᴳ`'s tie convention (reasoned,
  not proved or tested).
- That pullback and pushforward along an arbitrary affine map (strides,
  windows) are transposes in the sense `Dual` needs, and that Elliott's
  indexed-product machinery extends to them (extrapolated; his text has
  only projections and injections of a product index).
- That `MapFuse` can serve as the normaliser in option 4; I have not read
  it this session.
- Claims about Elliott §§2–4, 7, 12–14 and the CHAD sections other than
  §10 and §11 rest on a subagent's reading of truncated HTML.
- That `D (lift b) = lift (D b)` needs nothing beyond what
  `CorrectRel` already has (I believe it is the pointwise case of the
  existing `Dᴳ-ok` for `map`, but have not tried to state it as a lemma).
- Whether the timings, taken on one machine at one size per workload,
  say anything about other sizes; the many-input regime is unmeasured.


## Suggested order

1. Equational theories on signatures (1). Items 5 and 6 build on it.
2. Coproducts and iteration in the pure category (2), then AD through
   them (3).
3. AD as functors into `Σ_C L` and `Σ_C L^op` (3): see
   [ADPlan.md](ADPlan.md), alongside the AD library extraction.
4. Monoidal treatment of shapes and `map` (4).

## Open questions

- Is a first-order pure language a goal or an accident? (2)
- How much of `Linear.*` can be stated once as a monoidal category
  without exceeding the 60 s module limit? (4)
- Which of the existing per-pass proofs are already instances of the
  equational theory in (1), and so could be deleted? (Check
  `Signature.Linalg.Laws` first.)
