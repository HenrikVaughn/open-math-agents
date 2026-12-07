import OMAStatements.S_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  let v' := v + line target - line (det v)
  have he : det v' = target := by
    dsimp only [v']
    rw [map_sub, map_add, hd, hd]
    abel
  refine ⟨v', ?_, he, by rw [he]; exact hdeg⟩
  dsimp only [v']
  rw [map_sub, map_add, hr, hr, add_sub_cancel_right]
