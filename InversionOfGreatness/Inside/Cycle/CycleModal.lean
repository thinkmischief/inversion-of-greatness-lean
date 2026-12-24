import InversionOfGreatness.Basic
import InversionOfGreatness.Inside.Cycle.PhaseClosure

/-!
# The cycle is actual and necessarily possible

Line 26 of Line by Line (§4.6.5): the universe cycles, and because the cycle is
actual, its possibility is necessary. `theUniverseCycles` proves the cycle's
structure from its named inputs; possibility is read over the one range
(`PossiblyHolds`, §2.1.4), so whatever holds at the actual evaluation is possible
from every evaluation. The theorem below joins the two. Necessity of the cycle
itself isn't claimed: the example after it shows that necessary possibility
doesn't give necessity.
-/

namespace InversionOfGreatness.FiniteReversiblePhaseClosure

open InversionOfGreatness

universe u v
variable {Phase : Type u}

/-- The conclusion of `theUniverseCycles` for one phase history: it never began,
it never ends, and the order bounce, expansion, contraction repeats. -/
def CycleConclusion (next : Phase → Phase) (occupied : Phase → Prop)
    (contractionDominant bounceBoundary expansionDominant present : Phase) : Prop :=
  (∃ past : Nat → Phase, past 0 = present ∧ (∀ n, occupied (past n)) ∧
      ∀ n, next (past (n + 1)) = past n) ∧
    (∀ steps, ∃ later, steps ≤ later ∧ phaseAfter next present later = bounceBoundary) ∧
    (∀ rounds, phaseAfter next bounceBoundary (3 * rounds) = bounceBoundary ∧
      phaseAfter next bounceBoundary (3 * rounds + 1) = expansionDominant ∧
      phaseAfter next bounceBoundary (3 * rounds + 2) = contractionDominant)

/-- *The universe cycles*, with its modal standing (§4.6.5; Line by Line, line 26): the cycle
is actual, and its possibility is necessary. Inputs are those of
`theUniverseCycles`, plus `actualIsTheCycle`: the actual evaluation's history is
the phase history those inputs describe, so its proved conclusion is the cycle
holding there. -/
theorem theCycleIsNecessarilyPossible {Evaluation : Type v}
    (Cycles : Evaluation → Prop) (actualEvaluation : Evaluation)
    (next : Phase → Phase) (occupied : Phase → Prop)
    (contractionDominant bounceBoundary expansionDominant : Phase)
    (threeTypes : ∀ phase, phase = contractionDominant ∨ phase = bounceBoundary ∨
      phase = expansionDominant)
    (contractionDominanceNeBounce : contractionDominant ≠ bounceBoundary)
    (contractionDominanceNeExpansion : contractionDominant ≠ expansionDominant)
    (contractionDominanceToBounce : next contractionDominant = bounceBoundary)
    (bounceToExpansionDominance : next bounceBoundary = expansionDominant)
    (hasPredecessor : ∀ phase, occupied phase →
      ∃ earlier, occupied earlier ∧ next earlier = phase)
    (contractionOccupied : occupied contractionDominant)
    (present : Phase) (presentOccupied : occupied present)
    (actualIsTheCycle : CycleConclusion next occupied contractionDominant bounceBoundary
      expansionDominant present → Cycles actualEvaluation) :
    Cycles actualEvaluation ∧ Necessary (fun _ : Evaluation => PossiblyHolds Cycles) := by
  have cycles : Cycles actualEvaluation :=
    actualIsTheCycle (theUniverseCycles next occupied contractionDominant bounceBoundary
      expansionDominant threeTypes contractionDominanceNeBounce contractionDominanceNeExpansion
      contractionDominanceToBounce bounceToExpansionDominance hasPredecessor
      contractionOccupied present presentOccupied)
  exact ⟨cycles, fun _ => ⟨actualEvaluation, cycles⟩⟩

/-- The limit the spine states as “□Cycle isn't claimed”: necessary possibility
doesn't give necessity. Here a claim is possible from every evaluation, yet fails
at one of them. -/
theorem necessaryPossibilityIsNotNecessity :
    Necessary (fun _ : Bool => PossiblyHolds (fun evaluation : Bool => evaluation = true)) ∧
      ¬ Necessary (fun evaluation : Bool => evaluation = true) :=
  ⟨fun _ => ⟨true, rfl⟩, fun holdsEverywhere => absurd (holdsEverywhere false) (by decide)⟩

#print axioms theCycleIsNecessarilyPossible
#print axioms necessaryPossibilityIsNotNecessity

end InversionOfGreatness.FiniteReversiblePhaseClosure
