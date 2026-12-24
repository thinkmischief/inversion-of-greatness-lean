import Mathlib.ModelTheory.Satisfiability
import InversionOfGreatness.Basic

/-!
# Formal and physical realization (§3.5)

A mathematical profile `M` is a first-order theory `T` in a language `L`, and a
formally valid consequence `Q` is a sentence `φ` with `T ⊨ᵇ φ`: Mathlib's
semantic consequence, true in every nonempty model of `T`.

A real configuration `x` carries an `L`-structure on its elements or positions
(`Carrier x`). The input `realizingIsModeling` says what realizing the profile
means (§3.5): a configuration realizes `M` at an evaluation only if its structure
is a model of `T`, which is to instantiate the elements and preserve the conditions
that define `M`. That input is where the book's argument does its work; the
transfer itself is then Mathlib's soundness of semantic consequence.

The book lets `M` be a mathematical profile of any kind.
`realizationCarriesTheoremsAnyProfile` proves the transfer at that scope, with `M` and
`Q` as any conditions on structures. The first-order version is the case where Mathlib
states the consequence.

Real possibility is read over the one range (§2.1.4): a claim is possible when
it holds at some real evaluation, from whichever evaluation it is assessed.

The section's limits hold here too. Nothing below shows that `M` has a real
realization, or that `φ` follows from `T`; construction and proof carry those.
-/

namespace InversionOfGreatness.Realization

open FirstOrder FirstOrder.Language

universe u v w x y

variable {L : Language.{u, v}} {T : L.Theory} {φ : L.Sentence}
variable {Evaluation : Type x} {Config : Type y}

/-- *Whatever realizes a structure carries its theorems* (§3.5), for a profile of any
kind: `M` and `Q` are any conditions on structures, first-order or not, and every
structure meeting `M` meets `Q`. -/
theorem realizationCarriesTheoremsAnyProfile {Shape : Type w}
    (M Q : Shape → Prop) (entails : ∀ shape, M shape → Q shape)
    (structureOf : Config → Shape) (realizes : Evaluation → Config → Prop)
    (realizingIsModeling : ∀ evaluation config,
      realizes evaluation config → M (structureOf config)) :
    Necessary (fun evaluation => ∀ config, realizes evaluation config → Q (structureOf config)) :=
  fun evaluation config realized => entails _ (realizingIsModeling evaluation config realized)

/-- *Whatever realizes a structure carries its theorems* (§3.5), first-order profiles:
`M ⊨ Q ⟹ □∀x (Realizes(x, M) → Q(x))`. -/
theorem realizationCarriesTheorems
    (entails : T ⊨ᵇ φ)
    (Carrier : Config → Type w) [∀ config, L.Structure (Carrier config)]
    [∀ config, Nonempty (Carrier config)]
    (realizes : Evaluation → Config → Prop)
    (realizingIsModeling : ∀ evaluation config, realizes evaluation config → Carrier config ⊨ T) :
    Necessary (fun evaluation => ∀ config, realizes evaluation config → Carrier config ⊨ φ) := by
  intro evaluation config realized
  haveI : Carrier config ⊨ T := realizingIsModeling evaluation config realized
  exact entails.realize_sentence (Carrier config)

/-- The actual-instance consequence (§3.5): if an actual configuration realizes `M`,
`Q` holds of it actually. -/
theorem actualRealizationCarriesTheorems
    (entails : T ⊨ᵇ φ)
    (Carrier : Config → Type w) [∀ config, L.Structure (Carrier config)]
    [∀ config, Nonempty (Carrier config)]
    (realizes : Evaluation → Config → Prop)
    (realizingIsModeling : ∀ evaluation config, realizes evaluation config → Carrier config ⊨ T)
    (actualEvaluation : Evaluation) (config : Config) (actual : realizes actualEvaluation config) :
    Carrier config ⊨ φ :=
  realizationCarriesTheorems entails Carrier realizes realizingIsModeling actualEvaluation config actual

/-- *Physics cannot vary apart from its invariants* (§3.5): if an `M`-realization is
really possible, an `M`-with-`Q` realization is necessarily possible. -/
theorem physicsCannotVaryApartFromInvariants
    (entails : T ⊨ᵇ φ)
    (Carrier : Config → Type w) [∀ config, L.Structure (Carrier config)]
    [∀ config, Nonempty (Carrier config)]
    (realizes : Evaluation → Config → Prop)
    (realizingIsModeling : ∀ evaluation config, realizes evaluation config → Carrier config ⊨ T)
    (possible : PossiblyHolds (fun evaluation => ∃ config, realizes evaluation config)) :
    Necessary (fun _ : Evaluation => PossiblyHolds (fun evaluation =>
      ∃ config, realizes evaluation config ∧ Carrier config ⊨ φ)) := by
  intro _
  obtain ⟨evaluation, config, realized⟩ := possible
  exact ⟨evaluation, config, realized,
    realizationCarriesTheorems entails Carrier realizes realizingIsModeling evaluation config realized⟩

/-- *Modal availability cannot be tuned* (§3.5): an actually realized profile is
necessarily available, `∃x Realizes(x, M) → □◇∃x Realizes(x, M)`. Actuality gives
possibility, and over the one range possibility holds from every evaluation. -/
theorem modalAvailabilityCannotBeTuned
    (realizes : Evaluation → Config → Prop)
    (actualEvaluation : Evaluation) (actual : ∃ config, realizes actualEvaluation config) :
    Necessary (fun _ : Evaluation => PossiblyHolds (fun evaluation => ∃ config, realizes evaluation config)) :=
  fun _ => ⟨actualEvaluation, actual⟩

-- Necessary availability is not actuality everywhere (§3.5, the last sentences of both
-- theorems): a profile realized at one evaluation only is necessarily available, yet
-- it isn't realized at every evaluation. `Q` is necessarily instantiated only if `M`
-- is independently proved necessary.
example :
    let realizes : Bool → Unit → Prop := fun evaluation _ => evaluation = true
    Necessary (fun _ : Bool => PossiblyHolds (fun evaluation => ∃ config, realizes evaluation config)) ∧
      ¬ Necessary (fun evaluation => ∃ config, realizes evaluation config) := by
  refine ⟨fun _ => ⟨true, (), rfl⟩, fun everywhere => ?_⟩
  obtain ⟨_, atFalse⟩ := everywhere false
  exact Bool.noConfusion atFalse

#print axioms realizationCarriesTheoremsAnyProfile
#print axioms realizationCarriesTheorems
#print axioms actualRealizationCarriesTheorems
#print axioms physicsCannotVaryApartFromInvariants
#print axioms modalAvailabilityCannotBeTuned

end InversionOfGreatness.Realization
