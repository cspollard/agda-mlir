# The simplifying dagger: rewrite and fusion rules

Code: [`src/Syntax/Lin/Simplify.agda`](../src/Syntax/Lin/Simplify.agda)
(the rules and `≈ˡ` proofs), [`src/Syntax/Lin/Model.agda`](../src/Syntax/Lin/Model.agda)
(`Sem.AdjointS`: the semantic proofs). Background: ADPlan.md, Stage 3b.3–3b.4.

## 1. What it is for

Reverse mode here is the transpose (dagger `_ᵀ`) of the forward-mode tangent,
a term of the linear fibre language `Lin`. The plain dagger is correct but
leaves a lot of zeros, because the transpose of a projection is an injection,
and `ι₁ˡ = ⟨ idˡ , 0ˡ ⟩ˡ`. The emitted code then contains `x + 0.0` and adds
of whole zero tensors that the fuser cannot remove.

`_ᵀˢ` is the same dagger built from *smart constructors* that

1. drop a literal `0ˡ` (the zero rules), and
2. fuse what the dagger leaves next to each other (the fusion rules).

It is not a pass over finished terms. The zeros come from transposing, so the
simplification happens while transposing. (A separate pass cannot be proved
sound in the model: see §5.)

Worked example. The scalar product `mulD = (h₁ ∘ π₁) +ˡ (h₂ ∘ π₂)` on `X ⊕ X`
(`h₁ = mulR y`, `h₂ = mulL x`). Its plain transpose is

    ⟨ idˡ , 0ˡ ⟩ ∘ h₁ᵀ  +  ⟨ 0ˡ , idˡ ⟩ ∘ h₂ᵀ

which evaluates to `(c + 0) + (0 + c′)`. With `_ᵀˢ`:

    ⟨ idˡ , 0ˡ ⟩ ∘ˢ h₁ᵀ  =  ⟨ h₁ᵀ , 0ˡ ⟩       (rule I, then idˡ ∘ g = g)
    ⟨ 0ˡ , idˡ ⟩ ∘ˢ h₂ᵀ  =  ⟨ 0ˡ , h₂ᵀ ⟩       (rule I, mirror)
    ⟨ h₁ᵀ , 0ˡ ⟩ +ˢ ⟨ 0ˡ , h₂ᵀ ⟩  =  ⟨ h₁ᵀ , h₂ᵀ ⟩   (rule S)

No zero is left, and no add.

## 2. Notation

`f ∘ g` composition, `⟨ a , b ⟩` pairing (a map into `Y ⊕ Z`), `[ a , b ]`
copairing (a map out of `X ⊕ Y`), `π₁ π₂` projections, `ι₁ ι₂` injections,
`+` sum of parallel maps, `0` the literal `0ˡ`. A superscript `ˢ` (`∘ˢ`, `+ˢ`,
`⟨⟩ˢ`, `[]ˢ`) is the smart constructor; the plain name is the syntax.

Only the *literal* `0ˡ` is recognised. There is no normalisation modulo `≈ˡ`,
so the result is an ordinary syntactic function.

## 3. The rules

Every case below is a law of the biproduct, so each is an equation of `≈ˡ`.
"Zero rule" cases are checked first (the view `Zero?`); the other rules apply
only when both arguments are non-zero.

### Zero rules (`compZ`, `plusZ`, `pairZ`, `copairZ`)

| # | Rule |
|---|---|
| Z1 | `0 ∘ˢ f = f ∘ˢ 0 = 0` |
| Z2 | `0 +ˢ f = f`, `f +ˢ 0 = f` |
| Z3 | `⟨ 0 , 0 ⟩ˢ = 0`, `[ 0 , 0 ]ˢ = 0` |
| Z4 | `[ 0 , g ]ˢ = g ∘ π₂`, `[ f , 0 ]ˢ = f ∘ π₁` (the copairing with a zero branch) |

### Fusion rules (`compN`, `plusN` and their helpers)

| # | Rule | Function |
|---|---|---|
| C1 | `idˡ ∘ g = g` | `compN` |
| P | `π₁ ∘ ⟨ a , b ⟩ = a`, `π₂ ∘ ⟨ a , b ⟩ = b` | `projN₁`, `projN₂` |
| I | `⟨ a , 0 ⟩ ∘ g = ⟨ a ∘ g , 0 ⟩` and `⟨ 0 , b ⟩ ∘ g = ⟨ 0 , b ∘ g ⟩` | `injN` |
| K | `[ a , b ] ∘ ⟨ c , d ⟩ = a ∘ c + b ∘ d` | `copN` |
| F | `(f ∘ π₁) ∘ ⟨ a , b ⟩ = f ∘ a`, `(f ∘ π₂) ∘ ⟨ a , b ⟩ = f ∘ b` | `compC`, `projC₁/₂` |
| S | `⟨ a , b ⟩ + ⟨ c , d ⟩ = ⟨ a + c , b + d ⟩` | `plusN`, `plusP` |

Rule I fires when one component is zero. With two non-zero components the pairing is
pushed into `g` only if `g` is cheap (rule I′: at most `cheapSize` nodes are
copied); otherwise it is left alone (see §4). I′ matters: in the transposed chain
the right operand is one small transposed piece and the accumulated part is on the
left, so the accumulated pair stays a literal pair, and rule S can then add the
parameter-tuple contributions without a zero (this is what removed the `x + 0`
chains from the weight update). Rule Z4 plus rule F is what removes the
`[ f , 0 ]` that `ι`-heavy terms produce.

### Reassociation (`compR`)

| # | Rule | Function |
|---|---|---|
| I′ | `⟨ a , b ⟩ ∘ g = ⟨ a ∘ g , b ∘ g ⟩` when `g` is cheap and both components are non-zero | `injP` |
| U | `f ∘ idˡ = f` (in `compR`; the identity costs nothing once emitted, so this only tidies terms) |
| R | `f ∘ (h ∘ r) = (f ∘ h) ∘ r`, with `f ∘ h` simplified first, itself by R (not when the operand is an atom) | `compR`, `compRC` |

`_∘ˢ_` calls `compR` where it used to call `compN`. It matters because the
transpose of a `mapReduce` is `ltrans ∘ lgather`, a composition of two
generators: the input pair's transpose `D = [ ⟨ id , 0 ⟩ , ⟨ 0 , id ⟩ ∘ π₁ ]`
meets it as `D ∘ (ltrans ∘ lgather)`, which is neither a pair nor an atom. With
R, `D ∘ ltrans` is simplified first (an atom: rule A1 gives a pair with no zero),
then composed with `lgather`. Without R a zero tensor and an add survive.

R is the sound direction of reassociation (see §5): the simplified `f ∘ h`
is applied *last*, to the genuine value `⟦ r ⟧ b`. `compR` is outside the
mutual block and recurses on the right operand only, so it terminates
structurally. Calls to `compN` inside the other rules do not go through it.

### Atom rules (`*A`, `atom*`)

A term is *cheap* if it has at most `cheapSize` (32) nodes (`size`, `isCheap`): it is
small enough to name twice, so a pairing that meets one is eta-expanded with
`g = ⟨ π₁ ∘ g , π₂ ∘ g ⟩`. The copy is bounded by `cheapSize`, and the result
is larger, so copies do not compound along a chain. (An *atom*, `isAtom`, is a
generator under projections; `compR` uses that stricter test, to stay out of
the atom rules' own recursion.)

| # | Rule | Function |
|---|---|---|
| A1 | `[ a , b ] ∘ g = a ∘ (π₁ ∘ g) + b ∘ (π₂ ∘ g)` (g cheap) | `copA` |
| A2 | `(f ∘ π₁) ∘ g = f ∘ (π₁ ∘ g)`, mirror for `π₂` (g cheap) | `atomC₁`, `atomC₂` |
| A3 | `⟨ a , b ⟩ + g = ⟨ a + π₁ ∘ g , b + π₂ ∘ g ⟩` (g cheap) | `plusA` |

Where it matters: the chain rule meets terms of the form `lgen ltrans … `, and
without these rules a zero add stays next to every reduction.

## 4. What is deliberately not a rule

| Not done | Why |
|---|---|
| `⟨ a , b ⟩ ∘ g = ⟨ a ∘ g , b ∘ g ⟩` for a big `g` | Copies `g`; exponential along a chain. Only a cheap `g` (rule I′) or a pairing with a zero component (rule I) is pushed in. |
| `(f ∘ h) ∘ g = f ∘ (h ∘ g)`, simplifying `h ∘ g` first | Not sound: `f` would be applied to a vector that is only pairing-equal. The opposite direction is rule R. |
| A pairing against a composite operand that is not a composition of simplifiable pieces | Left alone. What is left is one `x + 0` per weight update and a materialised broadcast, which is a matter for the emitter, not for these rules (ADPlan.md, 3b.4). |
| Normalising `x + x`, `0 ∘ f` hidden under `≈ˡ` | Only the literal `0ˡ` is recognised. |

## 5. Soundness: how to read the proofs

Two statements, at two levels.

**Syntactic (`≈ˡ`)** in `Simplify.agda`. Each smart constructor is equal to the
plain constructor:

    compN f g  ≈ˡ  f ∘ˡ g          (compN-sound, with projN-sound, injN-sound,
    plusN f g  ≈ˡ  f +ˡ g          copN-sound, compC-sound, atomC-sound,
                                   plusP-sound, plusA-sound, copA-sound)
    f ᵀˢ       ≈ˡ  f ᵀ             (ᵀˢ≈ᵀ)

Each rule's soundness is the `*-sound` lemma with the matching name, and they
use the `≈ˡ` lemmas `pair≈sum`, `copair-pair`, `pair-plus`, `copair-zero₁/₂`,
`pair-nat`, `pair-eta`.

**Semantic (adjointness)** in `Model.agda`. The model in `Set` has no unit laws
and does not respect `≈ˡ`, so an equation of functions is not available. The
theorem is the transpose theorem for `_ᵀˢ`:

    adjointˢ :  DefL f x  →  ⟨ ⟦ f ᵀˢ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩

Each rule is proved as an equality of *pairings*, `_≃_`
(`dot Y (⟦ s ⟧ x b) v ≈ dot Y (⟦ t ⟧ x b) v`), by the lemmas `compN-dot`,
`plusN-dot`, `copN-dot`, ... and the `comp-adj`, `plus-adj`, `copair-adj` cases
of `AdjointS`. The proof of `adjointˢ` only ever looks at pairings.

Consequences:

* A rule can rewrite a term only where it is the *outermost* operation of the
  statement being proved, because `_≃_` is not a congruence for the inner
  position: `f` applied to a vector that is only pairing-equal to the right one
  is not equal. So `f ∘ (h ∘ r) → (f ∘ h) ∘ r` is sound (rule R: `f ∘ h` is the
  outer part, applied to the exact `⟦ r ⟧ b`), and the converse is not.
* Dropping `g ∘ 0ˡ` needs `⟦ g ⟧ 0 = 0`, which the model proves only up to `≈`.
  So it is a statement about pairings, not an equation of functions.

## 6. Scalar bodies

The Body-level evaluator `AD.Body.Lin.Eval.ev` is proved only on the scalar
fragment `okT`. [`AD.Body.Lin.ScalarS`](../src/AD/Body/Lin/ScalarS.agda) shows
that the smart constructors and `_ᵀˢ` preserve `okT` (`okT-ᵀˢ`). Then
`cotBody`, `contrib` (Linalg) and the Linalg adjoint use `ᵀˢ`
(`ev-tanᵀˢ`, `adjointˢ`).

## 7. Float deviation

Skipping `0 · y` and dropping `x + 0` differ from IEEE for `y = ±∞` or NaN,
and for `x = −0` (IEEE gives `+0`). Recorded in PLAN.md §1.8 (symbolic zeros).

## 8. Checking a new rule

1. Add the case to the smart constructor, after the zero views.
2. Add the matching `-sound` case and, if it uses a new law, the `≈ˡ` lemma.
3. Add the matching `-dot` case and the `adj` case in `Model.agda`.
4. If it can fire on a scalar body, extend `AD.Body.Lin.ScalarS` (`ok-*`).
5. A wrong version of the rule must fail to type-check. Mutation-test it:
   break the right-hand side, check `Simplify.agda`, restore.
6. Measure: `make size-forward` (its gradient column is `grad`, so `Rᵉ`, the
   default; set `AD.Select.useLin = false` and rebuild to get `Rᵒ`'s
   counts for comparison), then `make test-grad`, `make mnist-train` (97.51%) and
   `make mnist-train-cnn` (97.43%).
