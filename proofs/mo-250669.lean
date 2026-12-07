import OMAStatements.S_mo_250669

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨1, 1, Real.pi / 3, -(Real.pi / 3), 1 / Real.sqrt 2, 1 / Real.sqrt 2, Real.pi / 4,
    -(Real.pi / 4), one_ne_zero, one_ne_zero, by positivity, by positivity, ?_, fun t => ?_,
    fun t => ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    have := h.1
    have hs : Real.sqrt 2 = 1 := by field_simp at this; linarith
    have := Real.sqrt_eq_one.mp hs
    norm_num at this
  · rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
    ring
  · rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four]
    field_simp
    ring_nf
