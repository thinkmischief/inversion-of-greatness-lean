# Inside-half map: Chapters 2–4

Which Theorem, Lemma and Corollary boxes in Chapters 2–4 are checked in Lean, which enter as inputs, and which are worth adding. The partner of [OUTSIDE-MAP.md](OUTSIDE-MAP.md). Chapter 1 holds definitions and no result boxes. Audit of 2026-11-30, against the manuscript as of commit `7a583c830` and the Lean at `113dcdc2e`. Every row was compared with its live box again on 2026-12-24.

**Proved** means a Lean theorem derives the result from stated inputs. **Input** means Lean takes the result as a hypothesis, with its row in [PREMISES.md](PREMISES.md); the book argues for it. **Add** means it has a deductive shape and isn't in Lean yet. **Stays** means it rests on judgment, physics or a performance, and stays in the manuscript.

## Chapter 2

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Reality either has the capacity for something, or it doesn’t* | 2.1 | `modalStatusExhaustive`; `modalStatusInvariant` needs no bivalence hypothesis | Proved |
| *Whatever is necessary is also possible* | 2.1 | `necessaryIsPossible` | Proved |
| *Possibility and impossibility never vary* | 2.1 | `modalStatusInvariant`, `possibilityInvariantOverOneRange` | Proved |
| *Possibility and impossibility are never empty* | 2.1 | `possibilityNeverEmpty`, `impossibilityNeverEmpty` (`Inside/Corollaries`) | Proved |
| *To be possible is to be within Reality’s capacity* | 2.1 | encoded in the one-range inputs `oneRange` and `evaluationInvariance` | Input |
| *Change is necessarily possible* | 2.3 | `changeNecessarilyPossible` (Pipeline lines 8–10) | Proved |
| *A witnessed operation is necessarily possible* | 5.18 | `witnessedOperationNecessarilyPossible` | Proved |
| *Change requires time, space, and substance* | 2.4 | `changeRequiresThreeConditionsFromReflection`, `movementRequiresThreeConditions` (Pipeline line 11) | Proved from the limb criteria |
| *Reality’s limits have the shape of time, space, and substance* | 2.4 | `ReflectiveRoute.capacityProvidesCriteria` | Input |
| *Concrete work incurs the conditions* | 2.4 | `ConditionsAtItems.workIsChange`, `changeIncursConditions`; `concreteWorkIncursConditions` joins them | Input at the change token; Lean carries it to concrete work |
| *What tells things apart is structure* | 2.4 | `distinctWholesHavePositiveDifference` | Input |
| *Moments differ only by what fills them* | 2.4 | `timeIsSuccessionOfDifferingStates` (off the main line) | Input |
| *No condition can begin from its own absence* | 2.4 | ledger source for `hasPredecessor` | Input |
| *Time, space, and substance make change possible* | 2.4 | `structureSufficesForChange`, used by `modalIdentity` | Input |
| *Any plurality has real difference* | 2.4 | in Lean it would be bare `x ≠ y` | Stays (a point about brute nonidentity) |
| *What carries a change need not be one object* | 2.4 | the bearer stays an abstract predicate (`crossIntervalPersistence`), so the proof is neutral among realizers as the box says | Reflected; nothing further to prove |
| *Asking for a ground already uses order, difference, and bearing* | 2.4 | not in Lean | Stays (performative) |
| *Time, space, and substance are necessary* | 2.5 | `threeConditionsNecessary` (Pipeline line 12), by either route | Proved |
| *Each condition is necessary* | 2.5 | `necessityOfEachCondition` | Proved |
| *Formal descriptions depend on operative work* | 2.6 | `operativeWorkPrinciple` | Input |
| *Succession’s*, *Extension’s*, *Bearing at work brings succession and extension* | 2.6 | `successionPivot`, `extensionPivot`, `persistencePivot` | Input |
| *Each condition brings the other two* | 2.6 | `conditionsMutuallyImplicateInRealizers` | Proved from the three pivots |
| *Nature is time, space, and substance* | 2.6 | `natureNamesJointComplex` (Pipeline line 13) | Input (naming) |
| *Possible change and the three conditions are one fact* | 2.6 | `modalIdentity`, from Pipeline line 11 and sufficiency; a countermodel shows line 11 alone falls short | Proved (2026-11-30) |
| *The three conditions cannot come apart* | 2.6 | `conditionsMutuallyImplicateInRealizers`, at the realizer level the box states | Proved from the three pivots |
| *To be in Nature is to be time, space, and substance at work* | 2.6 | `concreteNonAddition`, `Realization` in the capstone | Input |
| *Where one condition works in an experience, all three do* | 2.6 | `conditionsMutuallyImplicateInRealizers`, applied to an experiencing as the realizer | Proved in substance |
| *A state’s structure belongs to what it is a state of* | 2.6 | Lean indexes features by their bearer, so a feature of g’s state is g’s by definition | Stays (definitional) |
| *The nature of anything within Nature is a feature of Nature* | 2.6 | not in Lean | Stays unless the box reduces to the fork |
| *Nothing never was and never could be* | 2.7 | `jointAbsenceImpossibleFromNecessity`, `absenceNeverPast`; for the reading with no fact at all, `absoluteAbsenceImpossible` (§3.2.6) | Proved |
| *Reality is Nature* | 2.8 | `realityIsNature` (Pipeline line 15) | Proved from coverage |
| *No independent abstract realm* | 2.8 | `abstractaFork` | Input |
| *A quiddity is not a residue* | 2.8 | its two inputs are `positiveDifferenceNeedsStructuralContent` and `distinctWholesHavePositiveDifference` | Stays (a fork whose weight is in those inputs) |
| *Nature is necessary* | 2.9 | `natureIsNecessaryByEitherRoute` (Pipeline line 16) | Proved |
| *Necessarily, something changes* | 2.9 | `someChangeNecessaryFromCapacity`, `someChangeNecessaryFromFrozenWorld` | Proved from the capacity step, which the box argues by cases |
| *No unconditioned ground* | 2.9 | `realIsWithinNature` (`Outside/NoBeyond`) | Proved in part: a real ground lies within Nature. Sorting it stays in the manuscript |
| *To exist is to occupy time, space, and substance* | 2.9 | `univocalExistence` | Input |
| *Metaphysically sufficient conditions bind necessarily*; *A realized metaphysically sufficient condition guarantees its result* | 2.9 | `sufficientConditionsBindNecessarily`, `realizedSufficientConditionGuaranteesResult`, with a countermodel for the limit | Proved |
| *Nothing stands beside the necessary conditions* | 2.9 | `nothingRealBeyondNature` (`Outside/NoBeyond`) | Proved in substance |
| *Only time, space, and substance can ground change* | 2.9 | the three-way fork of `Outside/NoBeyond` (`realIsWithinNature`, `concreteWorkIncursConditions`) | Proved in part: a real ground lies within Nature, and concrete work incurs the conditions. Sorting it stays in the manuscript |
| *Possibility precedes probability* | 2.9 | not in Lean | Stays (about probability) |

## Chapter 3

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Grounding requires differentiated terms*, *A state that can’t change can’t start changing* | 3.1 | inputs to `Outside` instances | Input |
| *Possible means there is a way* | 3.2 | `possibleMeansThereIsAWay` | Input |
| *Denial is a change* | 3.3 | not in Lean | Stays (performative witness) |
| *No counterexample to structure is free of structure* | 3.3 | its weight is in the instantiation premises; the closure is a case split | Stays |
| *Every real transformation has order, difference, and bearing* | 3.5 | input to `Outside/NoBeyond` | Input |
| *Whatever realizes a structure carries its theorems*; *Physics cannot vary apart from its invariants*; *Modal availability cannot be tuned* | 3.5 | `realizationCarriesTheoremsAnyProfile`, for a profile of any kind; `realizationCarriesTheorems`, `actualRealizationCarriesTheorems`, `physicsCannotVaryApartFromInvariants`, `modalAvailabilityCannotBeTuned` (`Inside/Realization`), for first-order profiles, with M ⊨ Q as Mathlib's semantic consequence; `possibilityInvariantOverOneRange` (`Outside/Modal`), from a possible realization | Proved |
| *A ground has each condition, stands in for it, or lacks it* | 3.6 | `groundCandidatePartition`, all twenty-seven profiles checked | Proved |

## Chapter 4

| Result | § | Lean | Status |
| --- | --- | --- | --- |
| *Metaphysics and physics describe one Nature* | 4.5 | not in Lean | Stays unless the box has a deductive form |
| *Finitely many phases, each with one successor, make a loop* | 4.6 | `finiteReversiblePhaseClosure` | Proved |
| *An expansion that slows past zero becomes a contraction* | 4.6 | `crossing_of_integrated_reduction`, `unique_crossing_of_integrated_reduction` | Proved |
| *A history endless both ways simply repeats* | 4.6 | `historyRepeatsBothWays`; `finitePhaseReturnFromInfinitePast` for the present phase alone | Proved |
| *No first cycle* | 4.6 | `pastChainFromPredecessors`, `finitePhaseReturnFromPredecessors` | Proved, from `hasPredecessor` |
| *The present expansion ends as earlier ones did* | 4.6 | `expansionTurnedBeforeContraction`, `contractionDominanceFromEarlierTurnaround`, `periodicDominanceOrderFromEarlierTurnaround` | Proved |
| *Every squeeze ends in the same packed state* | 4.6 | `cover`, `threeTypes`, `sameTurnaroundConditions` | Input |
| *Each cycle restores the gradients the last one spent* | 4.6 | `theUniverseCycles`, for the order | Proved for the order; the gradients and the low entropy stay in the manuscript |
| *The universe cycles* | 4.6 | `theUniverseCycles`, on the earlier-turnaround route; `periodicDominanceOrderFromCrossing` for the turn of Route 1; `theCycleIsNecessarilyPossible` | Proved (2026-11-30): never began, never ends, the order repeats; (2026-12-21) the earlier turnaround is derived; (2026-12-01) actual and necessarily possible, with `necessaryPossibilityIsNotNecessity` showing □◇ doesn’t give □ |
| *The bounce comes again, with no first and no last*; *The three phases close into a loop* | 4.6 | `theUniverseCycles`, `periodicDominanceOrder`, `occupiedPastChain` | Proved in substance |
| *Every bounce of the same kind brings an expansion*; *Each kind of phase has one next phase* | 4.6 | instances of `sufficientConditionsBindNecessarily` and `realizedSufficientConditionGuaranteesResult` | Proved in substance |
| *Once a phase repeats, the history repeats from there* | 4.6 | `repeatedPhasePropagation` | Proved (2026-11-30) |
| *A long enough past puts the present on the loop* | 4.6 | `finitePastDepthRecurrence`, by Mathlib’s pigeonhole | Proved (2026-11-30) |
| *The past runs through the same three phases*; *The same kind of phase recurs, not the same contents* | 4.6 | ledger rows (gradients, *Productive change always comes again*) | Stays (physics premises) |
| *No stable zero-extension*, *No changeless duration*, *If the whole contracts, something physical does the contracting*, *Reality can always draw together and spread apart*, *The whole can always contract, bounce, and expand* | 4.6 | ledger rows | Stays (physics and modal capacity) |
| *Reality, Nature, and the universe are one* | 4.9 | the first sentence is `realityIsNature`; the second defines *universe* | Proved in substance |

## Recommended additions, in order

1. **The universe cycles**: done 2026-11-30 (`theUniverseCycles`). One statement joins the proved chain into the book’s §4.6 conclusion, with each input a named hypothesis.
2. **Modal identity**: done 2026-11-30 (`modalIdentity`), □(◇C ↔ T ∧ S ∧ Φ) from Pipeline line 11 and the sufficiency of structure (§2.4.9). *The three conditions cannot come apart* is stated at the realizer level in the book and was already proved.
3. **Realization carries theorems**: done 2026-11-30 (`Inside/Realization`). The three §3.5 theorems, with the formal consequence stated in Mathlib's model theory and the input that realizing a profile is modeling it.
4. **Small corollaries**: done 2026-11-30 (`Inside/Corollaries`): never empty, each condition necessary, sufficiency binds, a realized sufficient condition guarantees its result, and the twenty-seven-profile partition. *Nothing stands beside the necessary conditions* and *Only time, space, and substance can ground change* are the outside fork in substance; *Any plurality has real difference*, *A quiddity is not a residue* and *No counterexample to structure is free of structure* stay in the manuscript.

Chapters 5–6 and 12, and §10.1.9, rest on judgment and stay in the manuscript, as OUTSIDE-MAP records for the outside half.
