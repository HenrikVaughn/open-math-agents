import OMAReductions.R_oeis_a124867_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124867_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ q ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 53, 241], _).elim fun q h => ⟨2 + n % 2, q, n - (2 + n % 2) - q, h.2⟩
  interval_cases n <;> norm_num
