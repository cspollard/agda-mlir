# Design roadmap: using categorical semantics and logic more fully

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
  by construction. Together with items 2's iteration, differentiate
  loops. This overlaps with the AD library extraction
  ([Factorization.md](Factorization.md) §3).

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
  views and tied to `Linalg`.
- Direction: after (1), a rewrite engine over a theory, with soundness
  checked once, so a new signature gets optimisation by supplying
  axioms.

### 6. Pointwise equality in tensor proofs

- `Signature.Linalg.Pointwise` and `≋` stop at extensionality of a
  hand-built tensor type, not at equality in a category of shapes.
  Compositional laws are harder to state than they need to be.
- Direction: follows from (4).

## Plan for item 1: equational theories, incrementally

Status: phases 1 to 3 are done (commits `dca8f6a`, `fc08a24`, and the
phase 3 one). The design held up; the notes are under each phase.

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
6. **AD and codegen.** Show that AD preserves the theory (easier once
   AD is a functor, item 3). Codegen needs no change if it only sees
   the already-rewritten term.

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

## Suggested order

1. Equational theories on signatures (1). Items 5 and 6 build on it.
2. Coproducts and iteration in the pure category (2), then AD through
   them (3).
3. AD as functors into a derivative category (3), alongside the AD
   library extraction.
4. Monoidal treatment of shapes and `map` (4).

## Open questions

- Is a first-order pure language a goal or an accident? (2)
- How much of `Linear.*` can be stated once as a monoidal category
  without exceeding the 60 s module limit? (4)
- Which of the existing per-pass proofs are already instances of the
  equational theory in (1), and so could be deleted? (Check
  `Signature.Linalg.Laws` first.)
