import OMAStatements.S_mo_129138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · have h1 : (1 - z) ≠ 0 := by
      intro h; have : z = 1 := by linear_combination -h
      simp [this] at hz
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hz]
    field_simp
  · have h1 : (1 - z) ≠ 0 := by
      intro h; have : z = 1 := by linear_combination -h
      simp [this] at hz
    have h2 : (1 - w) ≠ 0 := by
      intro h; have : w = 1 := by linear_combination -h
      simp [this] at hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
