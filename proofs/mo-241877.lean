import OMAStatements.S_mo_241877
import Mathlib

/-!
Unfold the cone differential and homotopy and compare components: additivity of d and d(d x) = 0
make every component identity a direct simplification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · ext <;> simp [OMA.S_mo_241877.coneD, hd]
  · ext <;> simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
  · ext <;> simp [OMA.S_mo_241877.coneD]
