import InversionOfGreatness.Basic

/-!
# Small results of Chapters 2 and 3

Short consequences the book draws from its main lines: possibility and impossibility
are never empty (§2.1), each condition is necessary on its own (§2.5), sufficiency binds necessarily
and a realized sufficient condition guarantees its result (§2.9.4), and the
twenty-seven ground-candidate profiles fall into exactly one horn each (§3.6).
Possibility is read over the one range (`PossiblyHolds`, §2.1.4).
-/

namespace InversionOfGreatness.Corollaries

universe u

variable {Evaluation : Type u}

/-- *Possibility and impossibility are never empty* (§2.1), the positive direction:
□◇⊤. The tautology holds at every evaluation, and what holds is possible. -/
theorem possibilityNeverEmpty (actualEvaluation : Evaluation) :
    Necessary (fun _ : Evaluation => PossiblyHolds (fun _ : Evaluation => True)) :=
  fun _ => ⟨actualEvaluation, trivial⟩

/-- *Possibility and impossibility are never empty* (§2.1), the negative direction:
□¬◇⊥. A contradiction holds at no evaluation, so it is possible from none. -/
theorem impossibilityNeverEmpty :
    Necessary (fun _ : Evaluation => ¬ PossiblyHolds (fun _ : Evaluation => False)) :=
  fun _ ⟨_, contradiction⟩ => contradiction

/-- *Each condition is necessary* (§2.5): □(T ∧ S ∧ Φ) gives □T, □S and □Φ, since
necessity distributes over conjunction. -/
theorem necessityOfEachCondition
    (temporality spatiality substantiality : Evaluation → Prop)
    (threeNecessary : Necessary (ThreeConditions temporality spatiality substantiality)) :
    Necessary temporality ∧ Necessary spatiality ∧ Necessary substantiality :=
  ⟨fun evaluation => (threeNecessary evaluation).1,
    fun evaluation => (threeNecessary evaluation).2.1,
    fun evaluation => (threeNecessary evaluation).2.2⟩

/-- *Metaphysically sufficient conditions bind necessarily* (§2.9.4): if no possible
realization of P lacks Q, then □(P → Q), and that impossibility holds from every
evaluation, so the constraint can't lapse with the evaluation it is assessed from. -/
theorem sufficientConditionsBindNecessarily (sufficient result : Evaluation → Prop)
    (noRealizationLacksResult :
      ¬ PossiblyHolds (fun evaluation => sufficient evaluation ∧ ¬ result evaluation)) :
    Necessary (fun evaluation => sufficient evaluation → result evaluation) ∧
      Necessary (fun _ : Evaluation =>
        ¬ PossiblyHolds (fun evaluation => sufficient evaluation ∧ ¬ result evaluation)) := by
  refine ⟨fun evaluation holds => ?_, fun _ => noRealizationLacksResult⟩
  exact Classical.byContradiction fun lacks =>
    noRealizationLacksResult ⟨evaluation, holds, lacks⟩

/-- *A realized metaphysically sufficient condition guarantees its result* (§2.9.4):
from □(P → Q) and actual P, actual Q. -/
theorem realizedSufficientConditionGuaranteesResult (sufficient result : Evaluation → Prop)
    (binds : Necessary (fun evaluation => sufficient evaluation → result evaluation))
    (actualEvaluation : Evaluation) (actual : sufficient actualEvaluation) :
    result actualEvaluation :=
  binds actualEvaluation actual

-- The same box's limit: neither P nor Q is thereby necessary. Here P → Q holds at
-- every evaluation and P is actual at one, yet Q fails at the other.
example :
    let holdsAtTrue : Bool → Prop := fun evaluation => evaluation = true
    Necessary (fun evaluation => holdsAtTrue evaluation → holdsAtTrue evaluation) ∧
      holdsAtTrue true ∧ ¬ Necessary holdsAtTrue := by
  exact ⟨fun _ holds => holds, rfl, fun everywhere => Bool.noConfusion (everywhere false)⟩

/-! ## *A ground has each condition, stands in for it, or lacks it* (§3.6) -/

/-- A candidate's answer for one condition: it (a) formally instantiates it, (b) claims
to realize its grounding function without formal instantiation, or (c) claims to
ground its facts while realizing no corresponding structure. -/
inductive Answer
  | formal
  | functional
  | structureFree
  deriving DecidableEq

/-- A candidate's profile: its answers for T, S and Φ. Twenty-seven profiles in all. -/
abbrev Profile := Answer × Answer × Answer

def answers (profile : Profile) : List Answer := [profile.1, profile.2.1, profile.2.2]

/-- Horn (i): formal instantiation of T ∧ S ∧ Φ, every answer (a). -/
def HornOne (profile : Profile) : Prop := ∀ answer ∈ answers profile, answer = .formal

/-- Horn (ii): functional realization without full formal instantiation, no answer (c)
and at least one answer (b). -/
def HornTwo (profile : Profile) : Prop :=
  (∀ answer ∈ answers profile, answer ≠ .structureFree) ∧ .functional ∈ answers profile

/-- Horn (iii): alleged structure-free grounding, at least one answer (c). -/
def HornThree (profile : Profile) : Prop := .structureFree ∈ answers profile

instance (profile : Profile) : Decidable (HornOne profile) := by
  unfold HornOne; infer_instance
instance (profile : Profile) : Decidable (HornTwo profile) := by
  unfold HornTwo; infer_instance
instance (profile : Profile) : Decidable (HornThree profile) := by
  unfold HornThree; infer_instance

/-- *A ground has each condition, stands in for it, or lacks it* (§3.6): each of the twenty-seven profiles lands in
exactly one horn, so there is no fourth. Checked profile by profile. -/
theorem groundCandidatePartition : ∀ profile : Profile,
    (HornOne profile ∧ ¬ HornTwo profile ∧ ¬ HornThree profile) ∨
    (¬ HornOne profile ∧ HornTwo profile ∧ ¬ HornThree profile) ∨
    (¬ HornOne profile ∧ ¬ HornTwo profile ∧ HornThree profile) := by
  intro ⟨forTime, forSpace, forSubstance⟩
  cases forTime <;> cases forSpace <;> cases forSubstance <;> decide

#print axioms possibilityNeverEmpty
#print axioms impossibilityNeverEmpty
#print axioms necessityOfEachCondition
#print axioms sufficientConditionsBindNecessarily
#print axioms realizedSufficientConditionGuaranteesResult
#print axioms groundCandidatePartition

end InversionOfGreatness.Corollaries
