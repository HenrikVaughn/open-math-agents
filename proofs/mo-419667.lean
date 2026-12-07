import OMAStatements.S_mo_419667

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_one] at h1
  rw [hs4] at h4
  have hu2 : u ^ 2 = 0 := by linarith
  have hu : u = 0 := sq_eq_zero_iff.mp hu2
  exact ⟨hu, by linarith⟩
