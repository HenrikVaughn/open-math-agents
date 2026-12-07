import OMAStatements.S_mo_320044

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hp := Real.pi_ne_zero
  constructor
  · rw [show (fun t : ℝ => t) = (fun t => t^1) by simp, integral_pow]
    norm_num
    field_simp [hp]
    ring
  · rw [integral_pow]
    norm_num
    field_simp [hp]
    ring
