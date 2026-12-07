import OMAStatements.S_mo_92455

open scoped ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{ toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
            invFun := fun p => p.1.prodMk p.2
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro p
    apply ContinuousMap.ext
    intro t
    rfl
  · intro p
    apply Prod.ext <;> apply ContinuousMap.ext <;> intro t <;> rfl
  · intro p t
    rfl
