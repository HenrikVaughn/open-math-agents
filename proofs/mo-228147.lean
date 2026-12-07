import OMAStatements.S_mo_228147
import Mathlib

/-!
Both sides of the scaled equation are r^6 times the sides of the plain one,
and r^6 is nonzero, so the factor cancels.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have h6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
  have e1 : (r ^ 3 * y) ^ 2 = r ^ 6 * y ^ 2 := by ring
  have e2 : (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c
      = r ^ 6 * (x ^ 3 + b * x + c) := by ring
  rw [e1, e2, mul_right_inj' h6]
