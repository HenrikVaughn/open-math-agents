import OMAStatements.S_mo_181767

-- Problem: MO 181767 (the Cayley graph of (Z/2)^4 with connection set
-- {1000,0100,0010,0001,1111} is a (16,5,0,2) strongly regular graph)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [SimpleGraph.IsRegularOfDegree]
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  · rw [Pairwise]
    decide
