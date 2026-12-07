import OMAStatements.S_mo_188049
import Mathlib

/-!
Entry by entry, the product of the transpose of the rotation with the rotation has
diagonal entries cos^2 + sin^2 = 1 and off-diagonal entries that cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  unfold OMA.S_mo_188049.R
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq a
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq a
