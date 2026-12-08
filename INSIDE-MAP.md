# Inside-half map: Chapters 2–4

Which Theorem, Lemma and Corollary boxes in Chapters 2–4 are checked in Lean, which enter as inputs, and which are worth adding. The partner of [OUTSIDE-MAP.md](OUTSIDE-MAP.md). Chapter 1 holds definitions and no result boxes. Audit of 2026-11-30, against the manuscript as of commit `7a583c830` and the Lean at `113dcdc2e`.

**Proved** means a Lean theorem derives the result from stated inputs. **Input** means Lean takes the result as a hypothesis, with its row in [PREMISES.md](PREMISES.md); the book argues for it. **Add** means it has a deductive shape and isn't in Lean yet. **Stays** means it rests on judgment, physics or a performance, and stays in the manuscript.

## Chapter 2

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Every claim is possible or not* | 2.1 | `modalStatusExhaustive`; `modalStatusInvariant` needs no bivalence hypothesis | Proved |
| *Necessity entails Possibility* | 2.1 | `necessaryIsPossible` | Proved |
| *Possibility and impossibility never vary* | 2.1 | `modalStatusInvariant`, `possibilityInvariantOverOneRange` | Proved |
| *Possibility and impossibility are never empty* | 2.1 | `possibilityNeverEmpty` (`Inside/Corollaries`) | Proved |
| *Modal Constitution* | 2.1 | encoded in the one-range inputs `oneRange` and `evaluationInvariance` | Input |
| *Change is necessarily possible* | 2.3 | `changeNecessarilyPossible` (lines 8–9) | Proved |
| *A witnessed operation is necessarily possible* | 5.18 | `witnessedOperationNecessarilyPossible` | Proved |
| *Change requires time, space, and substance* | 2.4 | `changeRequiresThreeConditionsFromReflection`, `movementRequiresThreeConditions` (line 10) | Proved from the limb criteria |
| *What the bilateral line establishes* | 2.4 | `ReflectiveRoute.capacityProvidesCriteria` | Input |
| *Concrete work incurs the conditions* | 2.4 | `Outside/NoBeyond` instance | Proved (see OUTSIDE-MAP) |
| *What tells things apart is structure* | 2.4 | `distinctWholesHavePositiveDifference` | Input |
| *Moments differ only by what fills them* | 2.4 | `timeIsSuccessionOfDifferingStates` (off the main line) | Input |
| *No condition can begin from its own absence* | 2.4 | ledger source for `hasPredecessor` | Input |
| *Time, space, and substance make change possible* | 2.4 | `structureSufficesForChange`, used by `modalIdentity` | Input |
| *Any plurality has real difference* | 2.4 | in Lean it would be bare `x ≠ y` | Stays (a point about brute nonidentity) |
| *Permutation-Invariant Bearing* | 2.4 | the bearer stays an abstract predicate (`crossIntervalPersistence`), so the proof is neutral among realizers as the box says | Reflected; nothing further to prove |
| *Asking for a Ground Already Uses Order, Difference, and Bearing* | 2.4 | not in Lean | Stays (performative) |
| *Time, space, and substance are necessary* | 2.5 | `threeConditionsNecessary` (line 11), by either route | Proved |
| *Necessity of Each Condition* | 2.5 | `necessityOfEachCondition` | Proved |
| *Formal descriptions depend on operative work* | 2.6 | `operativeWorkPrinciple` | Input |
| *Succession’s*, *Extension’s*, *Persistence’s Realizers* | 2.6 | `successionPivot`, `extensionPivot`, `persistencePivot` | Input |
| *Each condition brings the other two* | 2.6 | `conditionsMutuallyImplicateInRealizers` | Proved from the three pivots |
| *Nature is time, space, and substance* | 2.6 | `natureNamesJointComplex` (line 12) | Input (naming) |
| *Possible change and the three conditions are one fact* | 2.6 | `modalIdentity`, from line 10 and sufficiency; a countermodel shows line 10 alone falls short | Proved (2026-11-30) |
| *The three conditions cannot come apart* | 2.6 | `conditionsMutuallyImplicateInRealizers`, at the realizer level the box states | Proved from the three pivots |
| *To be in Nature is to be time, space, and substance at work* | 2.6 | `concreteNonAddition`, `Realization` in the capstone | Input |
| *Constitutive Instantiation* | 2.6 | `conditionsMutuallyImplicateInRealizers`, applied to an experiencing as the realizer | Proved in substance |
| *State–Realizer Instantiation* | 2.6 | Lean indexes features by their bearer, so a feature of g’s state is g’s by definition | Stays (definitional) |
| *The nature of anything within Nature is a feature of Nature* | 2.6 | not in Lean | Stays unless the box reduces to the fork |
| *Nothing never was and never could be* | 2.7 | `absoluteAbsenceImpossible` (the §3.2.6 reductio form) | Proved |
| *Reality is Nature* | 2.8 | `realityIsNature` (line 13) | Proved from coverage |
| *No Independent Abstract Realm* | 2.8 | `abstractaFork` | Input |
| *A quiddity is not a residue* | 2.8 | its two inputs are `positiveDifferenceNeedsStructuralContent` and `distinctWholesHavePositiveDifference` | Stays (a fork whose weight is in those inputs) |
| *Nature is necessary* | 2.9 | `natureIsNecessaryFromOneRange` (line 14) | Proved |
| *Some change is necessary* | 2.9 | `someChangeNecessaryFromCapacity`, `someChangeNecessaryFromFrozenWorld` | Proved |
| *No unconditioned ground* | 2.9 | `Outside/NoBeyond` instance | Proved |
| *To exist is to occupy time, space, and substance* | 2.9 | `univocalExistence` | Input |
| *Metaphysically sufficient conditions bind necessarily*; *A realized metaphysically sufficient condition guarantees its result* | 2.9 | `sufficientConditionsBindNecessarily`, `realizedSufficientConditionGuaranteesResult`, with a countermodel for the limit | Proved |
| *Modal Closure* | 2.9 | `nothingRealBeyondNature` (`Outside/NoBeyond`) | Proved in substance |
| *Only time, space, and substance can ground change* | 2.9 | the three-way fork of `Outside/NoBeyond` (`realIsWithinNature`, `concreteWorkIncursConditions`) | Proved in substance |
| *Possibility precedes probability* | 2.9 | not in Lean | Stays (about probability) |

## Chapter 3

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Grounding requires differentiated terms*, *Transition Closure* | 3.1 | inputs to `Outside` instances | Input |
| *Possible means there is a way* | 3.2 | `possibleMeansThereIsAWay` | Input |
| *Denial is a change* | 3.3 | not in Lean | Stays (performative witness) |
| *Articulation Closure* | 3.3 | its weight is in the instantiation premises; the closure is a case split | Stays |
| *Real Transformation Closure* | 3.5 | input to `Outside/NoBeyond` | Input |
| *Whatever realizes a structure carries its theorems*; *Physics cannot vary apart from its invariants*; *Modal availability cannot be tuned* | 3.5 | `realizationCarriesTheorems`, `actualRealizationCarriesTheorems`, `physicsCannotVaryApartFromInvariants`, `modalAvailabilityCannotBeTuned` (`Inside/Realization`), with M ⊨ Q as Mathlib's semantic consequence | Proved (2026-11-30) |
| *Ground-Candidate Partition* | 3.6 | `groundCandidatePartition`, all twenty-seven profiles checked | Proved |

## Chapter 4

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Metaphysics–Physics Continuity* | 4.5 | not in Lean | Stays unless the box has a deductive form |
| *Finite Reversible Phase Closure* | 4.6 | `finiteReversiblePhaseClosure` | Proved |
| *Integrated Dominance Crossing* | 4.6 | `crossing_of_integrated_reduction`, `unique_crossing_of_integrated_reduction` | Proved |
| *Bi-Infinite Autonomous Phase Recurrence* | 4.6 | `finitePhaseReturnFromInfinitePast` | Proved |
| *No First Cycle* | 4.6 | `pastChainFromPredecessors`, `finitePhaseReturnFromPredecessors` | Proved, from `hasPredecessor` |
| *The present expansion ends as earlier ones did* | 4.6 | `contractionDominanceFromEarlierTurnaround`, `periodicDominanceOrderFromEarlierTurnaround` | Proved |
| *One Bound, One Type* | 4.6 | `cover`, `sameTurnaroundConditions` | Input |
| *The universe cycles*; *The Cycle* | 4.6 | `theUniverseCycles`, on the earlier-turnaround route; `theCycleIsNecessarilyPossible` | Proved (2026-11-30): never began, never ends, the order repeats; (2026-12-01) actual and necessarily possible, with `necessaryPossibilityIsNotNecessity` showing □◇ doesn’t give □ |
| *Bounce Recurrence*; *Relational Phase Closure* | 4.6 | `theUniverseCycles`, `periodicDominanceOrder`, `occupiedPastChain` | Proved in substance |
| *Conditional Phase Recurrence*; *Phase-Configuration Propagation* | 4.6 | instances of `sufficientConditionsBindNecessarily` and `realizedSufficientConditionGuaranteesResult` | Proved in substance |
| *Repeated-Phase Propagation* | 4.6 | `repeatedPhasePropagation` | Proved (2026-11-30) |
| *Finite-Past-Depth Recurrence* | 4.6 | `finitePastDepthRecurrence`, by Mathlib’s pigeonhole | Proved (2026-11-30) |
| *Past-Convergence Phase Closure*; *Phase Recurrence Without Token Recurrence* | 4.6 | ledger rows (gradients, Endless Productive Continuation) | Stays (physics premises) |
| *No Stable Zero-Extension*, *No Changeless Duration*, *Convergence-Realizer Profile*, *Bidirectional Modal Capacity*, *Dominance-Scale Bidirectional Capacity* | 4.6 | ledger rows | Stays (physics and modal capacity) |
| *The Identity of the Totality* | 4.9 | not in Lean | Read the box first |

## Recommended additions, in order

1. **The universe cycles**: done 2026-11-30 (`theUniverseCycles`). One statement joins the proved chain into the book’s §4.6 conclusion, with each input a named hypothesis.
2. **Modal identity**: done 2026-11-30 (`modalIdentity`), □(◇C ↔ T ∧ S ∧ Φ) from line 10 and the sufficiency of structure (§2.4.9). *The three conditions cannot come apart* is stated at the realizer level in the book and was already proved.
3. **Realization carries theorems**: done 2026-11-30 (`Inside/Realization`). The three §3.5 theorems, with the formal consequence stated in Mathlib's model theory and the input that realizing a profile is modeling it.
4. **Small corollaries**: done 2026-11-30 (`Inside/Corollaries`): never empty, each condition necessary, sufficiency binds, a realized sufficient condition guarantees its result, and the twenty-seven-profile partition. *Modal Closure* and *Only time, space, and substance can ground change* are the outside fork in substance; *Any plurality has real difference*, *A quiddity is not a residue* and *Articulation Closure* stay in the manuscript.

Chapters 5–6 and 12, and §10.1.9, rest on judgment and stay in the manuscript, as OUTSIDE-MAP records for the outside half.
