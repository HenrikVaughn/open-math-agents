import OMAStatements.S_mo_438833

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_438833.main := by
  intro N k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring
