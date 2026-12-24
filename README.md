<!-- Generated from iog-project-files: project-files/lean, by project-files/tools/sync-lean-repo.mjs. Edit the source, not this copy. -->
# Inversion of Greatness Lean

[![Build](https://github.com/thinkmischief/inversion-of-greatness-lean/actions/workflows/build.yml/badge.svg)](https://github.com/thinkmischief/inversion-of-greatness-lean/actions/workflows/build.yml)

One Lean project for selected deductive arguments from the book. Lean is a proof checker: it confirms that each conclusion follows from the premises stated for it, with no step skipped. It does not show that the premises are true. That question stays with the manuscript, and [PREMISES.md](PREMISES.md) records each premise, its source and its status.

## Shape

The book closes Nature off from the inside (Chapters 1–4) and closes it against anything outside (Chapters 7–12). The capstone combines Pipeline line 16 (Appendix B) with selected conclusions about what lies within Nature.

| Module | Book | State |
| --- | --- | --- |
| `Basic` | Shared vocabulary: necessity and the three conditions | Done |
| `Inside/Necessity` | Appendix B: the S5 Bottleneck and Pipeline lines 8–12, and §2.4.6 *From Movement* | Done |
| `Inside/Identity` | Appendix B: Pipeline line 15, §2.8.3. Line 13’s naming equality is a stated input. | Done |
| `Inside/WholeLine` | Appendix B: Pipeline line 16 | Done |
| `Inside/NullState` | §2.7.2, *Nothing never was and never could be*, and §3.2.6, No-World Reductio | Done |
| `Inside/Realization` | §3.5: *Whatever realizes a structure carries its theorems*, *Physics cannot vary apart from its invariants*, *Modal availability cannot be tuned*, for a profile of any kind and, for first-order profiles, with M ⊨ Q as Mathlib's semantic consequence | Done |
| `Inside/Corollaries` | §§2.1, 2.5, 2.9.4, 3.6: possibility and impossibility never empty, each condition necessary, sufficiency binds, *A ground has each condition, stands in for it, or lacks it* over all twenty-seven profiles | Done |
| `Inside/Cycle/PhaseClosure` | §4.6.5, *Finitely many phases, each with one successor, make a loop*, and the headline *The universe cycles* (`theUniverseCycles`) | Done |
| `Inside/Cycle/CycleModal` | §4.6.5, the cycle’s modal standing: actual and necessarily possible (`theCycleIsNecessarilyPossible`), not thereby necessary (`necessaryPossibilityIsNotNecessity`) | Done |
| `Inside/Cycle/DominanceCrossing` | §4.6.5, *An expansion that slows past zero becomes a contraction* | Done |
| `Inside/Cycle/Bridge` | §4.6.5: the crossing gives the expansion → contraction edge of the phase order | Done |
| `Outside/Modal` | Chapters 7, 8 and 10: S5 transfer and parity, no rescue without symmetry, Non-Propagation, invariance, restriction | Done |
| `Outside/NoBeyond` | Chapters 2, 7, 10 and 11: the three-way fork, then *No Way Possible*, *No divine addition*, *No supernature*, concrete-work versions of the contentless-God and modal ontological arguments, *A god who acts within Nature depends on it*, and scoped cases of *No Creator of Nature* | Done |
| `Outside/Attributes` | Chapter 11: seven attribute closures (Infinity, Simplicity, predicate content, Creation, the Creator relation, Omniscience, Presence) | Done |
| `Outside/ClassicalGrounds` | Chapter 10: eminent content, subsistence, the Creation Fork, grounds of logic, the catuṣkoṭi | Done |
| `Outside/Rivals` | Chapters 7–9: the powers base, Platonic Forms, a grounding mind, a cosmic substrate | Done |
| `Formal/CrossingAmbiguity` | Appendix F, *Two bearers’ pairwise record misses exponentially many histories*: the family count (2^m − 2 registrations, shared shadows, 2^(m−1) − 1 classes) for every m; the maximality clause is not formalized | Done |
| `Capstone` | Appendix B: Pipeline line 16 and selected outside results, with shared Reality–Nature premises | Done |

Which book results are proved, taken as inputs, or still to add: [INSIDE-MAP.md](INSIDE-MAP.md) for Chapters 2–4, [OUTSIDE-MAP.md](OUTSIDE-MAP.md) for Chapters 7–12.

The capstone uses one Reality–Nature identity and coverage package across both halves. The predicates for time, space, and substance at an evaluation and at a concrete operation are separate inputs. `theInversionOfGreatnessJoined` relates them through `Realization` (§§2.4.7, 2.6.8, 2.6.10): the actual witness and every concrete work realize the evaluation-level conditions where they occur. Its conclusion about the contentless-God description uses a separately supplied `isWay` predicate. The premise ledger records these modeling limits.

Only results with a deductive skeleton belong here. The ethics and politics chapters, and argument that rests on judgment, stay in the manuscript.

## Working rules

- Philosophical premises enter as named hypotheses or structure fields, never as `axiom` and never as `sorry`.
- Each new hypothesis gets a ledger row in the same change: Defined, Argued for or Open, with its manuscript link.
- A countermodel showing that a premise is needed is as valuable as a proof. Keep them as `example`s beside the theorem.
- Each file ends with `#print axioms` for its main theorems. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` should appear.

## Check the proofs

Install Elan, Lean's toolchain manager ([official instructions](https://lean-lang.org/install/)). Clone the repository ([github.com/thinkmischief/inversion-of-greatness-lean](https://github.com/thinkmischief/inversion-of-greatness-lean)) or unpack the deposit ZIP. On Windows, put it at a short path such as `C:\lean`: Mathlib’s file paths are long, and inside a deeply nested folder the first download can fail with a git error. Then, from this folder:

```text
lake exe cache get
lake build
```

`lean-toolchain` pins Lean 4.8.0, and `lakefile.lean` pins Mathlib v4.8.0 to match. The first command downloads Mathlib's prebuilt files, so the build doesn't compile Mathlib from source. A clean build ends without errors and prints the axiom lists.

## Toy scalar-field cycle

[Run the interval calculation and its generated Lean check](experiments/toy-cycle/README.md). This experiment uses its own physical model inputs.

## License

MIT ([LICENSE](LICENSE)), as the book's Copyright page states for source files. The book itself is licensed CC BY-NC 4.0.
