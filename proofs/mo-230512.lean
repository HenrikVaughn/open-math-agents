import OMAStatements.S_mo_230512
import Mathlib

/-! The conclusion is the instance `i = 1`, `j = N` of the hypothesis (`1 + 1 < N` since `3 ≤ N`). -/

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := by
  intro R _ N U hN h
  exact h 1 N le_rfl le_rfl (by omega)
