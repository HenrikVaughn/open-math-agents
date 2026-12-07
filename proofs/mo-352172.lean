import OMAStatements.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · have h := (hasDerivAt_const t (x^3)).fun_sub ((hasDerivAt_id t).const_mul 3 |>.mul_const x)
    simpa [sub_eq_add_neg, neg_mul, mul_assoc] using h
  · have h := ((hasDerivAt_id x).pow 3).fun_sub ((hasDerivAt_id x).const_mul (3*t))
    simpa using h
  · have h := (((hasDerivAt_id x).pow 2).const_mul 3).sub_const (3*t)
    convert h using 1 <;> first | rfl | (simp only [id_eq]; ring)
