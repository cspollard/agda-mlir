# What is proven, and what is trusted

In one sentence: the programs, their rewrites and their derivatives are
proven correct over abstract scalars, up to and including the SSA blocks
of pure programs; turning those blocks into text and then into a binary,
running effects, and floating-point arithmetic are trusted and tested.

## What is proven

Everything here is machine-checked by `make check`. All modules are
`--without-K --safe` except `Driver.Main`, so there are no postulates.

"Reference semantics" means the interpretation of a program as an
ordinary function (`Semantics.Reference`, with
`Signature.Linalg.Reference` for tensor operations). It is the
definition of what a program means.

| Claim | Where |
|---|---|
| A named term compiles to a morphism that means what the term means | `Syntax.Term.Sound` (`compile-sound`) |
| The same for effectful programs written with `do` | `Syntax.Prog.Term.Sound` |
| The SSA block generated for a pure program, after common-subexpression elimination, computes the reference semantics | `Codegen.Correct` (`correct`), `Codegen.CSE` (`cse-correct`) |
| The fusion passes return an equal program | `Signature.Linalg.Fuse` and `MapFuse` (`fuse-≈`, `mfuse-≈`), `Signature.Full.Theory` (also `fuseˢ-≈`) |
| Equal programs have equal values, forward derivatives and gradient pairings | `AD.Full.Theory` |
| The reverse derivative is the transpose of the forward one: ⟨r (x, b), v⟩ ≈ ⟨b, T f x v⟩ | `AD.Full.Lin.Domain` (`rev-adjoint-Def`) |
| Fusing the derivative does not change what it pairs to | `AD.Full.Theory` (`dot-fuseˢ`) |
| The forward derivative is the true derivative, so the reverse derivative computes the true gradient | `AD.Full.Deriv` (`deriv`, `reverse-deriv`, `gradient¹`) |
| The same for the MNIST training loss, assuming only that in each row of logits every entry stays below the maximum or equal to it | `NN.Loss.Deriv` (`loss-gradient`) |
| All of the above for a loss at once: the SSA block generated for `grad` of the loss computes its true gradient | `AD.Full.EndToEnd` (`compiled-gradient`) |
| The same for a loss over `Σˢ = Full ⊕ Scan` (including composed `loss ∘ scan` pipelines with multi-leaf carry and per-step inputs): the CSE'd SSA block generated for `AD.Scan.Lin.Emit.gradᵉ` computes its true gradient | `AD.Scan.EndToEnd` (`compiled-gradient`) |
| For the two-layer MLP with that loss, which is what training differentiates: the block generated for `grad` computes the true gradient in inputs, targets and parameters, assuming no ReLU input is 0, and in each row of logits every entry stays below the maximum or equal to it | `NN.MLP.Deriv` (`mlp-gradient`; `mlp-grad`: `grad` succeeds) |
| The same for the CNN with that loss, on images divided by 255, assuming no ReLU input is 0, and in each pooling window and row of logits every entry stays below the maximum or equal to it | `NN.CNN.Deriv` (`cnn-gradient`; `cnn-grad`: `grad` succeeds) |
| The scalar assumptions below can be met (classically) | `Semantics.Model.Reals`, `Semantics.Model.Bishop` |
| An Adam step follows the published formulas, entry by entry | `NN.Adam` (`adam-entry`) |
| The networks the compiler builds are universal approximators | `UAT.Link`, from the theorems of agda-nn ([UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md)) |

`grad`, the function training calls (`AD.Select`), is the reverse
derivative `Rᵉ` followed by the fusion pass `fuseˢ`. `compiled-gradient`
is `reverse-deriv`, `dot-fuseˢ` and `cse-correct` in one statement: for a
loss `f` and a seed whose value is 1, along every path in `f`'s domain,
the derivative of `f` is the pairing of the direction with what the
generated block computes. It is about the block, not the MLIR text.

### What the theorems assume

- **A lawful model of the scalars.** The theorems hold for any scalars
  satisfying `LawfulReal` (an ordered Heyting field with `exp`, `log`,
  `√`, `max`; `Semantics.Lawful`). The derivative theorems also need
  `LawfulDeriv` (Archimedean, trigonometric laws), and `LawfulTies`
  (the behaviour of `max` and `≥` at ties). `Semantics.Model.Reals`
  satisfies all three on any reals with those functions, and
  `Semantics.Model.Bishop` puts in agda-reals' Bishop reals. **Both
  assume that `<` on the reals is decidable.** The laws for `≥` and
  `select` ask for functions that jump at a tie, which no constructive
  function on the reals does. So the assumptions hold classically, and
  cannot be met constructively as they stand. Every scalar type is the
  reals in this model: it says nothing about integers.
- **A domain.** `÷`, `log` and `√` need their arguments away from the
  bad points, and `max` needs no tie, throughout the interval
  considered. `rev-adjoint-Def` needs the program to be defined at the
  point (`Def`).
- **One float type.** The pairing ⟨ , ⟩ is zero at every type except the
  chosen float type `s₀`, so the gradient theorems say nothing about
  integers, indices or the other float type. The models in
  `Semantics.Model.Reals` take either float type as `s₀`, and
  interpret it by the reals: `mlp-gradient` and `cnn-gradient` at `f32`,
  which training runs in, is still a statement about real arithmetic.
- **What the loss theorems cover.** `loss-gradient` is the gradient of
  the cross-entropy with respect to logits and targets, `mlp-gradient`
  that of the two-layer MLP with the loss, and `cnn-gradient` that of
  the CNN of `NN.CNN` with the loss. Nothing is stated for the
  transformer.
- **The hypotheses of `mlp-gradient`** must hold throughout the interval
  `[l, u]` of the path. They can be met in every model: with zero
  weights and suitable biases they hold along every path of inputs and
  targets (`witness-gradient`), so the theorem is not vacuous. Nothing
  says they hold for the parameters training starts from or reaches.
  "Stays below the maximum or equal to it" means throughout the path:
  entries may be tied if they remain equal, not if they cross. The
  maximum must also be at or above the model's −∞, which
  `Semantics.Model.Reals` takes to be 0: there, the largest logit of
  each row must not be negative.
- **Ties in the CNN.** After the ReLU, a 2×2 window of negative inputs
  is four zeros, and a patch of constant brightness gives four equal
  values. `cnn-gradient` covers both along paths that keep the tied
  entries equal, as every change of the parameters does (equal patches
  stay equal). It does not cover a change of the image that separates
  them: the function has no derivative there, and the gradient computed
  with respect to those pixels is one choice among several.
  `NN.CNN.Witness` shows the hypotheses can be met (`witness-gradient`,
  on an image of isolated bright pixels).
- **Do they hold in training?** Measured, not proven (2026-12-24;
  `test/cnn_hypotheses.py`, on the NumPy replay of `make
  mnist-train-cnn`, one seed): at the parameters of each of the 3000
  steps, on that step's minibatch and in exact arithmetic, the hypotheses
  of `cnn-gradient` hold with strict inequalities at every step but the
  first. No largest logit was negative or tied. By continuity they then
  hold on a short enough path through those parameters with the images
  fixed, which is what a derivative needs (an argument on paper, not in
  Agda).
  - *The first step fails.* All biases start at 0, so every blank patch
    gives a ReLU input of exactly 0. The loss has no derivative in the
    biases there, and the emitted bias gradient is neither one-sided
    derivative (off by up to 0.09, where the largest entry is 0.09).
  - *Whole steps fail.* From one step's parameters to the next, some
    ReLU inputs always change sign (at least 79, 1.8% on average). So
    the claim is about the gradient at each step, not about a path along
    training.
- **The rule at ties is a choice.** A max reduction shares the cotangent
  equally among its maximisers (`AD.Share`, PLAN.md §1.8). Where the
  maximum is differentiable this is its derivative; where it is not, any
  convex choice would be as good.
- `grad` returns `nothing` for a program it cannot differentiate; the
  theorems apply when it returns a result.

## What is trusted

### To believe the theorems

- Agda's type checker, with `--safe --without-K`.
- That the statements say what you want: the reference semantics, the
  definition of derivative (agda-reals' `IsDerivative`), the domain
  predicates and the law records. The definitions come from this
  repository, agda-reals, agda-nn, the standard library and
  agda-categories.

### To believe that a binary does what was proven

None of the following is verified.

| Step | What could go wrong | How it is checked |
|---|---|---|
| GHC and Agda's GHC backend build the generator; `Driver.Main` uses IO primitives | The generator does not run the Agda definitions faithfully | The tests below |
| Each primitive prints its own MLIR (`Codegen.Emit`, `printLinalg` and the other printers in `Signature.*`) | The text does not mean what the primitive means. Nothing relates MLIR text to a semantics | The tests below |
| The handler for effectful programs (`Codegen.Prog`): loops, branches, file I/O, printing | Effects happen in the wrong order or not at all. The handler has no correctness proof | `make test-io` compares output, files and exit code with the reference handler |
| Raw MLIR generators (`Signature.Raw`) | Anything: unchecked by design | `make raw` |
| MLIR passes, the transform schedule (`runtime/linalg.transform.mlir`), `opt`, `llc`, `clang`, the platform's libm | Miscompilation | The tests below |
| The C runtime (`runtime/rt.c`), including its number parser | Data read or written wrongly | `make test-io`, the MNIST runs |
| Floating point | The proofs are over abstract reals. Rounding, overflow, NaN and signed zeros are outside every theorem; `llc` also contracts `a·b + c` into a fused multiply-add | [PLAN.md §1.8](../PLAN.md) lists every known deviation |

### Not proven at all

- That the training loop (`NN.Loop.program`) is stochastic gradient
  descent on the loss.
- Anything about the random number generators: they have no laws, so
  initialisation and shuffling are tested statistically and against a
  NumPy replay.
- Anything about forward-mode or reverse-mode differentiation through
  the loops of an effectful program.
- Performance.

## What the tests cover

The oracle (`Semantics.Float`) is the reference semantics run on Agda's
floats. Agreement is within a tolerance, on the programs tested.

| Target | Compares |
|---|---|
| `make test-random` | Random well-typed scalar programs, compiled, against the oracle |
| `make test-linalg` | Tensor programs, compiled, against the oracle |
| `make test-grad` | Gradients against finite differences (in the oracle), and compiled gradients against the oracle |
| `make test-scan` | Composed `loss ∘ scan` with multi-leaf carry and per-step inputs, compiled via `scf.for`, against the oracle and central finite differences |
| `make test-io` | Compiled effectful programs against the reference handler |
| `make test-rng` | Generators and permutations against the oracle and NumPy |
| `make mnist`, `make mnist-train*` | Inference and training against NumPy |

CI type-checks the tree and publishes the HTML
(`.github/workflows/check.yml`, on pushes to `main`), and builds the
pinned container and runs `test-harness`, `test-linalg`,
`test-grad`, `test-forward`, `test-io`, `test-rng` and `test-random`
(`test.yml`). The MNIST targets and `make raw` run only where someone runs
them, and pull requests do not type-check the proofs.
