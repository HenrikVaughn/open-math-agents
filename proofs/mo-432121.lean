import OMAStatements.S_mo_432121

/-
A matrix in GL₂(ℤ) with a positive determinant must have determinant 1: an invertible
integer matrix has determinant a unit of ℤ, and the positive unit is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hunit hpos
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  rcases Int.isUnit_iff.mp hdet with h | h
  · exact h
  · rw [h] at hpos
    norm_num at hpos
