import OMAStatements.S_mo_187801

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold OMA.S_mo_187801.onCurve
  decide +kernel
