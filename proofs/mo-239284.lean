import OMAStatements.S_mo_239284
import Mathlib

/-!
The polynomial identity is a ring computation, and the two divisibility facts are
numerical checks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239284.main := by
  refine ⟨by ring, by norm_num, by norm_num⟩
