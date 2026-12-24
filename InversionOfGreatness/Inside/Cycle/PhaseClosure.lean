import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# *Finitely many phases, each with one successor, make a loop*

Lean 4.8.0 formalization of the finite reversible branch in §4.6.5
of The Inversion of Greatness. `Phase` denotes successor-complete
totality-level phase types. A finite list covers the types, and a
single time-independent function gives their successors. Injectivity
is a hypothesis on that phase map.

The local convergence described in §4.6.5 can occur throughout
expansion dominance. The named regimes track dominance at the
scale of the whole universe. Expansion dominance can give way to
contraction dominance through a continuous crossover. The bounce
is a maximal-compression boundary type.

Here `next` is the next type in the chosen phase classification,
counting regimes and the bounce boundary. Its successor edges
specify phase order. They leave open the duration and continuous
evolution within and between those types, including local collapse.
The general recurrence theorem allows any finite number of types.
The order result for the two regimes and the bounce boundary uses
additional successor premises.
-/

namespace InversionOfGreatness.FiniteReversiblePhaseClosure

universe u
variable {Phase : Type u}

/-- Iterate the classified phase successor for a given number of steps. -/
def phaseAfter (next : Phase → Phase) (initial : Phase) : Nat → Phase
  | 0 => initial
  | n + 1 => next (phaseAfter next initial n)

private theorem phaseAfterAdd (next : Phase → Phase) (initial : Phase)
    (earlier later : Nat) :
    phaseAfter next initial (earlier + later) =
      phaseAfter next (phaseAfter next initial earlier) later := by
  induction later with
  | zero => rfl
  | succ later ih =>
    change next (phaseAfter next initial (earlier + later)) =
      next (phaseAfter next (phaseAfter next initial earlier) later)
    exact congrArg next ih

private theorem phaseAfterInjective (next : Phase → Phase)
    (oneToOne : ∀ {left right}, next left = next right → left = right) (steps : Nat) :
    ∀ {left right}, phaseAfter next left steps = phaseAfter next right steps → left = right := by
  induction steps with
  | zero =>
    intro left right same
    exact same
  | succ steps ih =>
    intro left right same
    exact ih (oneToOne same)

/-- Pigeonhole for an infinite sequence covered by a finite list.
A hit at the head either repeats later or lets us discard the head
from the cover of the sequence's tail. -/
private theorem repeatInFiniteCover (cover : List Phase) (sequence : Nat → Phase)
    (covers : ∀ n, sequence n ∈ cover) :
    ∃ start gap, sequence (start + (gap + 1)) = sequence start := by
  induction cover generalizing sequence with
  | nil => exact False.elim (by simpa using covers 0)
  | cons head rest ih =>
    rcases Classical.em (∃ index, sequence index = head) with hit | noHit
    · obtain ⟨index, atHead⟩ := hit
      let offset := index + 1
      let shifted := fun n => sequence (offset + n)
      rcases Classical.em (∃ n, shifted n = head) with later | noLater
      · obtain ⟨n, laterAtHead⟩ := later
        refine ⟨index, n, ?_⟩
        have reindex : index + (n + 1) = offset + n := by
          dsimp [offset]
          rw [Nat.add_comm n 1, ← Nat.add_assoc]
        rw [reindex]
        exact laterAtHead.trans atHead.symm
      · have coversShifted : ∀ n, shifted n ∈ rest := by
          intro n
          have member : shifted n ∈ head :: rest := covers (offset + n)
          rcases List.mem_cons.mp member with atHeadAgain | inRest
          · exact False.elim (noLater ⟨n, atHeadAgain⟩)
          · exact inRest
        obtain ⟨start, gap, repeated⟩ := ih shifted coversShifted
        refine ⟨offset + start, gap, ?_⟩
        rw [Nat.add_assoc]
        exact repeated
    · apply ih sequence
      intro n
      rcases List.mem_cons.mp (covers n) with atHead | inRest
      · exact False.elim (noHit ⟨n, atHead⟩)
      · exact inRest

/-- Every starting phase has a positive period. Repetition starts
at that phase, because injectivity cancels the prefix to the first
repeat. The offset is arbitrary, so the whole future orbit repeats. -/
theorem finiteReversiblePhaseClosure (cover : List Phase)
    (covers : ∀ phase, phase ∈ cover) (next : Phase → Phase)
    (oneToOne : ∀ {left right}, next left = next right → left = right)
    (initial : Phase) :
    ∃ period, 0 < period ∧ ∀ offset,
      phaseAfter next initial (period + offset) = phaseAfter next initial offset := by
  obtain ⟨start, gap, repeated⟩ :=
    repeatInFiniteCover cover (phaseAfter next initial) (fun n => covers _)
  have returns : phaseAfter next initial (gap + 1) = initial := by
    apply phaseAfterInjective next oneToOne start
    rw [← phaseAfterAdd next initial (gap + 1) start, Nat.add_comm (gap + 1) start]
    exact repeated
  refine ⟨gap + 1, Nat.succ_pos gap, ?_⟩
  intro offset
  rw [phaseAfterAdd, returns]

/-- Together with injectivity, surjectivity makes the phase map a permutation. -/
theorem finiteInjectivePhaseMapSurjective (cover : List Phase)
    (covers : ∀ phase, phase ∈ cover) (next : Phase → Phase)
    (oneToOne : ∀ {left right}, next left = next right → left = right) :
    ∀ target, ∃ previous, next previous = target := by
  intro target
  obtain ⟨period, positive, repeats⟩ :=
    finiteReversiblePhaseClosure cover covers next oneToOne target
  cases period with
  | zero => exact False.elim ((Nat.lt_irrefl 0) positive)
  | succ previousSteps => exact ⟨phaseAfter next target previousSteps, repeats 0⟩

/-- A supplied contraction-dominant regime, bounce boundary, and
outgoing expansion-dominant regime lie on an orbit that returns
after at least three successor steps. The classification can
include further types before contraction dominance returns. -/
theorem dominanceHalfCycleReturns (cover : List Phase)
    (covers : ∀ phase, phase ∈ cover) (next : Phase → Phase)
    (oneToOne : ∀ {left right}, next left = next right → left = right)
    (contractionDominant bounceBoundary expansionDominant : Phase)
    (contractionDominanceToBounce : next contractionDominant = bounceBoundary)
    (bounceToExpansionDominance : next bounceBoundary = expansionDominant)
    (contractionDominanceNeBounce : contractionDominant ≠ bounceBoundary)
    (contractionDominanceNeExpansion : contractionDominant ≠ expansionDominant) :
    ∃ extra : Nat, phaseAfter next contractionDominant (extra + 3) = contractionDominant ∧
      phaseAfter next expansionDominant (extra + 1) = contractionDominant := by
  obtain ⟨period, positive, repeats⟩ :=
    finiteReversiblePhaseClosure cover covers next oneToOne contractionDominant
  have returns : phaseAfter next contractionDominant period = contractionDominant := repeats 0
  have afterTwo : phaseAfter next contractionDominant 2 = expansionDominant := by
    change next (next contractionDominant) = expansionDominant
    rw [contractionDominanceToBounce, bounceToExpansionDominance]
  cases period with
  | zero => exact False.elim ((Nat.lt_irrefl 0) positive)
  | succ rest =>
    cases rest with
    | zero => exact False.elim (contractionDominanceNeBounce (returns.symm.trans contractionDominanceToBounce))
    | succ rest =>
      cases rest with
      | zero => exact False.elim (contractionDominanceNeExpansion (returns.symm.trans afterTwo))
      | succ extra =>
        have count : 2 + (extra + 1) = extra + 3 := by
          calc
            2 + (extra + 1) = (2 + extra) + 1 := (Nat.add_assoc 2 extra 1).symm
            _ = (extra + 2) + 1 := congrArg (fun n => n + 1) (Nat.add_comm 2 extra)
            _ = extra + 3 := rfl
        have later := phaseAfterAdd next contractionDominant 2 (extra + 1)
        rw [count, afterTwo] at later
        exact ⟨extra, returns, later.symm.trans returns⟩

/-- If expansion dominance's next classified type is among these
three types, injectivity forces it to be contraction dominance.
This is conditional on that classification and says nothing about
the continuity of the crossover or the onset of local collapse. -/
theorem contractionDominanceIsNextUnderThreeTypeClassification
    (next : Phase → Phase)
    (oneToOne : ∀ {left right}, next left = next right → left = right)
    (contractionDominant bounceBoundary expansionDominant : Phase)
    (contractionDominanceToBounce : next contractionDominant = bounceBoundary)
    (bounceToExpansionDominance : next bounceBoundary = expansionDominant)
    (expansionDominanceNeContraction : expansionDominant ≠ contractionDominant)
    (expansionDominanceNeBounce : expansionDominant ≠ bounceBoundary)
    (classifiedSuccessor : next expansionDominant = contractionDominant ∨
      next expansionDominant = bounceBoundary ∨ next expansionDominant = expansionDominant) :
    next expansionDominant = contractionDominant := by
  rcases classifiedSuccessor with turns | returnsToBounce | staysExpansion
  · exact turns
  · exact False.elim (expansionDominanceNeContraction
      (oneToOne (returnsToBounce.trans contractionDominanceToBounce.symm)))
  · exact False.elim (expansionDominanceNeBounce
      (oneToOne (staysExpansion.trans bounceToExpansionDominance.symm)))

/-- Given the three successor edges, the order of the two dominance
regimes and the bounce boundary repeats. The phase-map result
uses the edges and autonomy alone. -/
theorem periodicDominanceOrder (next : Phase → Phase)
    (contractionDominant bounceBoundary expansionDominant : Phase)
    (contractionDominanceToBounce : next contractionDominant = bounceBoundary)
    (bounceToExpansionDominance : next bounceBoundary = expansionDominant)
    (expansionDominanceToContractionDominance : next expansionDominant = contractionDominant) :
    ∀ rounds, phaseAfter next bounceBoundary (3 * rounds) = bounceBoundary ∧
      phaseAfter next bounceBoundary (3 * rounds + 1) = expansionDominant ∧
      phaseAfter next bounceBoundary (3 * rounds + 2) = contractionDominant := by
  have bounceReturns : ∀ rounds, phaseAfter next bounceBoundary (3 * rounds) = bounceBoundary := by
    intro rounds
    induction rounds with
    | zero => rfl
    | succ rounds ih =>
      rw [Nat.mul_succ, phaseAfterAdd, ih]
      change next (next (next bounceBoundary)) = bounceBoundary
      rw [bounceToExpansionDominance, expansionDominanceToContractionDominance, contractionDominanceToBounce]
  intro rounds
  have atBounce := bounceReturns rounds
  refine ⟨atBounce, ?_, ?_⟩
  · change next (phaseAfter next bounceBoundary (3 * rounds)) = expansionDominant
    rw [atBounce, bounceToExpansionDominance]
  · change next (next (phaseAfter next bounceBoundary (3 * rounds))) = contractionDominant
    rw [atBounce, bounceToExpansionDominance, expansionDominanceToContractionDominance]

private inductive FourPhase where
  | contractionDominant | bounceBoundary | expansionDominant | intermediateType

private def fourPhaseNext : FourPhase → FourPhase
  | .contractionDominant => .bounceBoundary
  | .bounceBoundary => .expansionDominant
  | .expansionDominant => .intermediateType
  | .intermediateType => .contractionDominant

-- A finite injective map can include a further classified type
-- before contraction dominance returns. This is a counterexample
-- about what the phase-map premises imply, using abstract labels.
example :
    (∀ phase : FourPhase, phase ∈
      [FourPhase.contractionDominant, .bounceBoundary, .expansionDominant, .intermediateType]) ∧
    (∀ left right, fourPhaseNext left = fourPhaseNext right → left = right) ∧
    fourPhaseNext .contractionDominant = .bounceBoundary ∧
    fourPhaseNext .bounceBoundary = .expansionDominant ∧
    phaseAfter fourPhaseNext .expansionDominant 2 = .contractionDominant ∧
    fourPhaseNext .expansionDominant ≠ .contractionDominant := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro phase
    cases phase <;> simp
  · intro left right equal
    cases left <;> cases right <;> first | rfl | cases equal
  · intro equal
    cases equal

/-- An indefinitely deep predecessor history over a finite set of phase types
puts its present type on a periodic orbit. The successor map can be noninjective. -/
theorem finitePhaseReturnFromInfinitePast
    (cover : List Phase) (covers : ∀ phase, phase ∈ cover) (next : Phase → Phase)
    (past : Nat → Phase) (pastSteps : ∀ n, next (past (n + 1)) = past n) :
    ∃ period, 0 < period ∧ ∀ offset,
      phaseAfter next (past 0) (period + offset) = phaseAfter next (past 0) offset := by
  have advance (earlier steps : Nat) :
      phaseAfter next (past (earlier + steps)) steps = past earlier := by
    induction steps generalizing earlier with
    | zero => rfl
    | succ steps ih =>
      change next (phaseAfter next (past (earlier + (steps + 1))) steps) = past earlier
      rw [show earlier + (steps + 1) = (earlier + 1) + steps by
        rw [Nat.add_assoc earlier 1 steps, Nat.add_comm 1 steps]]
      rw [ih, pastSteps]
  obtain ⟨index, gap, seenAgain⟩ := repeatInFiniteCover cover past (fun n => covers (past n))
  have atRepeat : phaseAfter next (past index) (gap + 1) = past index := by
    calc
      phaseAfter next (past index) (gap + 1) =
          phaseAfter next (past (index + (gap + 1))) (gap + 1) :=
        congrArg (fun phase => phaseAfter next phase (gap + 1)) seenAgain.symm
      _ = past index := advance index (gap + 1)
  have atPresent : phaseAfter next (past index) index = past 0 := by
    simpa only [Nat.zero_add] using advance 0 index
  have returns : phaseAfter next (past 0) (gap + 1) = past 0 := by
    calc
      phaseAfter next (past 0) (gap + 1) =
          phaseAfter next (phaseAfter next (past index) index) (gap + 1) := by rw [atPresent]
      _ = phaseAfter next (past index) (index + (gap + 1)) := (phaseAfterAdd ..).symm
      _ = phaseAfter next (past index) ((gap + 1) + index) := by rw [Nat.add_comm index]
      _ = past 0 := by rw [phaseAfterAdd, atRepeat, atPresent]
  exact ⟨gap + 1, Nat.succ_pos gap, fun offset => by rw [phaseAfterAdd, returns]⟩

/-- No Past-Eternal Phase gives every occupied phase an occupied phase just before
it, whether the past is finite or unlimited (§4.6.5). Choosing one at each step
builds the indefinitely deep history that `finitePhaseReturnFromInfinitePast`
takes as input, so that history is derived here rather than assumed. -/
theorem pastChainFromPredecessors (next : Phase → Phase) (occupied : Phase → Prop)
    (hasPredecessor : ∀ phase, occupied phase →
      ∃ earlier, occupied earlier ∧ next earlier = phase)
    (present : Phase) (presentOccupied : occupied present) :
    ∃ past : Nat → Phase, past 0 = present ∧ ∀ n, next (past (n + 1)) = past n := by
  let step : {p // occupied p} → {p // occupied p} := fun p =>
    ⟨Classical.choose (hasPredecessor p.1 p.2),
      (Classical.choose_spec (hasPredecessor p.1 p.2)).1⟩
  let chain : Nat → {p // occupied p} := fun n =>
    Nat.rec (motive := fun _ => {p // occupied p}) ⟨present, presentOccupied⟩
      (fun _ p => step p) n
  refine ⟨fun n => (chain n).1, rfl, fun n => ?_⟩
  exact (Classical.choose_spec (hasPredecessor (chain n).1 (chain n).2)).2

/-- With every occupied phase preceded by an occupied phase, a finite set of
phase types puts the present type on a periodic orbit. -/
theorem finitePhaseReturnFromPredecessors
    (cover : List Phase) (covers : ∀ phase, phase ∈ cover) (next : Phase → Phase)
    (occupied : Phase → Prop)
    (hasPredecessor : ∀ phase, occupied phase →
      ∃ earlier, occupied earlier ∧ next earlier = phase)
    (present : Phase) (presentOccupied : occupied present) :
    ∃ period, 0 < period ∧ ∀ offset,
      phaseAfter next present (period + offset) = phaseAfter next present offset := by
  obtain ⟨past, atZero, pastSteps⟩ :=
    pastChainFromPredecessors next occupied hasPredecessor present presentOccupied
  have h := finitePhaseReturnFromInfinitePast cover covers next past pastSteps
  rw [atZero] at h
  exact h

/-- The earlier expansion's gradual shift to overall contraction dominance
recurs if the earlier and present expansion have the same successor-sufficient
type. Local convergence already occurs during expansion dominance. The successor
edge records which regime comes next in the continuous evolution. -/
theorem contractionDominanceFromEarlierTurnaround
    (next : Phase → Phase) (earlierExpansion presentExpansion contractionDominant : Phase)
    (sameTurnaroundConditions : earlierExpansion = presentExpansion)
    (earlierTurnaround : next earlierExpansion = contractionDominant) :
    next presentExpansion = contractionDominant :=
  (congrArg next sameTurnaroundConditions).symm.trans earlierTurnaround

/-- The continuous crossover and the two restoration edges reproduce the order
of expansion dominance, contraction dominance, and the bounce. The bounce is the
boundary at maximal compression. -/
theorem periodicDominanceOrderFromEarlierTurnaround
    (next : Phase → Phase)
    (earlierExpansion expansionDominant contractionDominant bounceBoundary : Phase)
    (sameTurnaroundConditions : earlierExpansion = expansionDominant)
    (earlierTurnaround : next earlierExpansion = contractionDominant)
    (contractionDominanceToBounce : next contractionDominant = bounceBoundary)
    (bounceToExpansionDominance : next bounceBoundary = expansionDominant) :
    ∀ rounds, phaseAfter next bounceBoundary (3 * rounds) = bounceBoundary ∧
      phaseAfter next bounceBoundary (3 * rounds + 1) = expansionDominant ∧
      phaseAfter next bounceBoundary (3 * rounds + 2) = contractionDominant :=
  periodicDominanceOrder next contractionDominant bounceBoundary expansionDominant
    contractionDominanceToBounce bounceToExpansionDominance
    (contractionDominanceFromEarlierTurnaround next earlierExpansion expansionDominant
      contractionDominant sameTurnaroundConditions earlierTurnaround)

/-- No Past-Eternal Phase, as in `pastChainFromPredecessors`, with occupancy kept
at every step: an unlimited chain of occupied phases, each one the predecessor of
the one after it, ends at the present. -/
theorem occupiedPastChain (next : Phase → Phase) (occupied : Phase → Prop)
    (hasPredecessor : ∀ phase, occupied phase →
      ∃ earlier, occupied earlier ∧ next earlier = phase)
    (present : Phase) (presentOccupied : occupied present) :
    ∃ past : Nat → Phase, past 0 = present ∧ (∀ n, occupied (past n)) ∧
      ∀ n, next (past (n + 1)) = past n := by
  let step : {p // occupied p} → {p // occupied p} := fun p =>
    ⟨Classical.choose (hasPredecessor p.1 p.2),
      (Classical.choose_spec (hasPredecessor p.1 p.2)).1⟩
  let chain : Nat → {p // occupied p} := fun n =>
    Nat.rec (motive := fun _ => {p // occupied p}) ⟨present, presentOccupied⟩
      (fun _ p => step p) n
  refine ⟨fun n => (chain n).1, rfl, fun n => (chain n).2, fun n => ?_⟩
  exact (Classical.choose_spec (hasPredecessor (chain n).1 (chain n).2)).2

/-- What came just before a contraction (§4.6.5, proof of *The present expansion ends
as earlier ones did*). Contraction leads into the bounce, and the bounce leads into
expansion, so only an expansion can lead into contraction. With an occupied phase just
before each occupied phase, an actual contraction gives an actual expansion that turned.
The turnaround is derived here, where `contractionDominanceFromEarlierTurnaround` takes
it as an input. -/
theorem expansionTurnedBeforeContraction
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
    (contractionOccupied : occupied contractionDominant) :
    occupied expansionDominant ∧ next expansionDominant = contractionDominant := by
  obtain ⟨earlier, earlierOccupied, leadsIntoContraction⟩ :=
    hasPredecessor contractionDominant contractionOccupied
  rcases threeTypes earlier with isContraction | isBounce | isExpansion
  · rw [isContraction, contractionDominanceToBounce] at leadsIntoContraction
    exact absurd leadsIntoContraction.symm contractionDominanceNeBounce
  · rw [isBounce, bounceToExpansionDominance] at leadsIntoContraction
    exact absurd leadsIntoContraction.symm contractionDominanceNeExpansion
  · rw [isExpansion] at earlierOccupied leadsIntoContraction
    exact ⟨earlierOccupied, leadsIntoContraction⟩

private inductive ThreePhase where
  | contractionDominant | bounceBoundary | expansionDominant

private def expansionStays : ThreePhase → ThreePhase
  | .contractionDominant => .bounceBoundary
  | .bounceBoundary => .expansionDominant
  | .expansionDominant => .expansionDominant

-- Why an actual contraction is an input: if only expansion were ever occupied, each
-- expansion could follow another. Both restoration edges and the predecessor condition
-- would hold, and expansion would never turn.
example :
    expansionStays .contractionDominant = .bounceBoundary ∧
    expansionStays .bounceBoundary = .expansionDominant ∧
    (∀ phase, phase = ThreePhase.expansionDominant →
      ∃ earlier, earlier = ThreePhase.expansionDominant ∧ expansionStays earlier = phase) ∧
    expansionStays .expansionDominant ≠ .contractionDominant := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro phase isExpansion
    exact ⟨.expansionDominant, rfl, isExpansion.symm⟩
  · intro equal
    cases equal

/-- *The universe cycles* (§4.6.5), on the earlier-turnaround route, joined into one
statement. Inputs, each argued for in the book (see PREMISES.md): `threeTypes`,
every phase type is contraction dominance, the bounce, or expansion dominance
(*Every state of the whole is expanding, contracting, or bouncing*), and contraction is distinct
from the other two; the two restoration edges (§4.6, where compression ends); `hasPredecessor`
(*No past-eternal phase*); `contractionOccupied`, a contraction came before the bounce (*A
contraction came before the bounce*); and `presentOccupied`, the present phase is actual.

That an earlier expansion turned is derived (`expansionTurnedBeforeContraction`). That every
expansion has the same successor isn't: it is built into `threeTypes` and `next`, which give
expansion one type with one successor (*Every squeeze ends in the same packed state*).

Conclusions: the cycle never began (an unlimited chain of occupied phases leads to
the present); it never ends (from the present, the bounce returns after any number
of steps); and the order bounce, expansion, contraction repeats without end. -/
theorem theUniverseCycles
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
    (present : Phase) (presentOccupied : occupied present) :
    (∃ past : Nat → Phase, past 0 = present ∧ (∀ n, occupied (past n)) ∧
      ∀ n, next (past (n + 1)) = past n) ∧
    (∀ steps, ∃ later, steps ≤ later ∧ phaseAfter next present later = bounceBoundary) ∧
    (∀ rounds, phaseAfter next bounceBoundary (3 * rounds) = bounceBoundary ∧
      phaseAfter next bounceBoundary (3 * rounds + 1) = expansionDominant ∧
      phaseAfter next bounceBoundary (3 * rounds + 2) = contractionDominant) := by
  have expansionTurns : next expansionDominant = contractionDominant :=
    (expansionTurnedBeforeContraction next occupied contractionDominant bounceBoundary
      expansionDominant threeTypes contractionDominanceNeBounce contractionDominanceNeExpansion
      contractionDominanceToBounce bounceToExpansionDominance hasPredecessor
      contractionOccupied).2
  have order := periodicDominanceOrder next contractionDominant bounceBoundary
    expansionDominant contractionDominanceToBounce bounceToExpansionDominance expansionTurns
  have reachesBounce : ∃ lead, phaseAfter next present lead = bounceBoundary := by
    rcases threeTypes present with isContraction | isBounce | isExpansion
    · refine ⟨1, ?_⟩
      rw [isContraction]
      exact contractionDominanceToBounce
    · exact ⟨0, isBounce⟩
    · refine ⟨2, ?_⟩
      rw [isExpansion]
      show next (next expansionDominant) = bounceBoundary
      rw [expansionTurns, contractionDominanceToBounce]
  refine ⟨occupiedPastChain next occupied hasPredecessor present presentOccupied, ?_, order⟩
  intro steps
  obtain ⟨lead, atBounce⟩ := reachesBounce
  refine ⟨lead + 3 * steps, by omega, ?_⟩
  rw [phaseAfterAdd, atBounce]
  exact (order steps).1

/-- *Once a phase repeats, the history repeats from there* (§4.6.5): under one successor function, once a
phase-type repeats, everything after it repeats with the same period. -/
theorem repeatedPhasePropagation (next : Phase → Phase) (start : Phase) (first second : Nat)
    (same : phaseAfter next start first = phaseAfter next start second) :
    ∀ steps, phaseAfter next start (first + steps) = phaseAfter next start (second + steps) := by
  intro steps
  rw [phaseAfterAdd, phaseAfterAdd, same]

/-- *A long enough past puts the present on the loop* (§4.6.5): with finitely many phase-types, a history
that has run at least as many transitions as there are types puts its present phase
on a periodic orbit. A first phase is compatible with this, so long as the history
has already run deep enough. -/
theorem finitePastDepthRecurrence [Fintype Phase] (next : Phase → Phase) (start : Phase)
    (depth : Nat) (deepEnough : Fintype.card Phase ≤ depth) :
    ∃ period, 0 < period ∧
      phaseAfter next start (depth + period) = phaseAfter next start depth := by
  have moreStepsThanTypes : Fintype.card Phase < Fintype.card (Fin (depth + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨one, other, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun step : Fin (depth + 1) => phaseAfter next start step.val) moreStepsThanTypes
  have oneBound := one.isLt
  have otherBound := other.isLt
  have fromRepeat : ∀ first second : Nat, first < second → second ≤ depth →
      phaseAfter next start first = phaseAfter next start second →
      ∃ period, 0 < period ∧
        phaseAfter next start (depth + period) = phaseAfter next start depth := by
    intro first second earlier withinDepth repeats
    refine ⟨second - first, by omega, ?_⟩
    have propagated := repeatedPhasePropagation next start first second repeats (depth - first)
    rw [show first + (depth - first) = depth by omega,
      show second + (depth - first) = depth + (second - first) by omega] at propagated
    exact propagated.symm
  rcases Nat.lt_or_gt_of_ne (fun equal => distinct (Fin.ext equal)) with earlier | later
  · exact fromRepeat one.val other.val earlier (by omega) same
  · exact fromRepeat other.val one.val later (by omega) same.symm

#print axioms repeatedPhasePropagation
#print axioms finitePastDepthRecurrence

#print axioms occupiedPastChain
#print axioms expansionTurnedBeforeContraction
#print axioms theUniverseCycles

/-- *A history endless both ways simply repeats* (§4.6.5): a history indexed by all the
integers, on finitely many phases with one successor each, has one positive period that
holds at every index, before and after. -/
theorem historyRepeatsBothWays [Fintype Phase] (next : Phase → Phase)
    (p : ℤ → Phase) (steps : ∀ n, p (n + 1) = next (p n)) :
    ∃ m : ℤ, 0 < m ∧ ∀ n, p (n + m) = p n := by
  -- a repeat propagates forward
  have fwd : ∀ (a b : ℤ), p a = p b → ∀ k : ℕ, p (a + k) = p (b + k) := by
    intro a b h k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have e1 : a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 := by push_cast; ring
      have e2 : b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 := by push_cast; ring
      rw [e1, e2, steps, steps, ih]
  -- below every n there is a repeat with gap at most card; use the factorial of card
  refine ⟨((Fintype.card Phase).factorial : ℤ), by exact_mod_cast Nat.factorial_pos _, ?_⟩
  intro n
  let c := Fintype.card Phase
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (c + 1) => p (n - c + i.val)) (by simp [c])
  have key : ∀ i j : ℕ, i < j → j ≤ c → p (n - c + i) = p (n - c + j) →
      p (n + (c.factorial : ℤ)) = p n := by
    intro i j lt le h
    have per : ∀ m : ℕ, p (n + ((m * (j - i) : ℕ) : ℤ)) = p n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := fwd _ _ h (c - i + m * (j - i))
        have e1 : n - (c:ℤ) + i + ((c - i + m * (j - i) : ℕ) : ℤ) = n + ((m * (j - i) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (show i ≤ c by omega)]; ring
        have e2 : n - (c:ℤ) + j + ((c - i + m * (j - i) : ℕ) : ℤ)
            = n + (((m + 1) * (j - i) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (show i ≤ c by omega), Nat.cast_sub lt.le]; ring
        rw [e1, e2] at h1
        rw [← h1, ih]
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < j - i by omega) (show j - i ≤ c by omega)
    have := per m
    rwa [show m * (j - i) = c.factorial by rw [hm, Nat.mul_comm]] at this
  rcases Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with lt | gt
  · exact key i.val j.val lt (by have := j.isLt; omega) same
  · exact key j.val i.val gt (by have := i.isLt; omega) same.symm

#print axioms historyRepeatsBothWays
#print axioms finitePhaseReturnFromInfinitePast
#print axioms pastChainFromPredecessors
#print axioms finitePhaseReturnFromPredecessors
#print axioms contractionDominanceFromEarlierTurnaround
#print axioms periodicDominanceOrderFromEarlierTurnaround
#print axioms finiteReversiblePhaseClosure
#print axioms finiteInjectivePhaseMapSurjective
#print axioms dominanceHalfCycleReturns
#print axioms contractionDominanceIsNextUnderThreeTypeClassification
#print axioms periodicDominanceOrder

end InversionOfGreatness.FiniteReversiblePhaseClosure
