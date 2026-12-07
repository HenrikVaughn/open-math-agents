import OMAStatements.S_mo_294006
import Mathlib

/-! Mathlib's Eckmann-Hilton instance makes the homotopy groups indexed by a nontrivial type
commutative; `Fin 2` is nontrivial. -/

theorem OMA.solution : type_of% @OMA.S_mo_294006.main := by
  intro X _ x a b
  exact mul_comm a b
