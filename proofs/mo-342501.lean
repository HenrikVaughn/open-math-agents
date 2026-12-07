import OMAStatements.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨x, hx⟩ := hf 1
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  refine ⟨g, ?_, g.uniformContinuous⟩
  intro t
  change f (t • x) = t
  rw [f.map_smul, hx, smul_eq_mul, mul_one]
