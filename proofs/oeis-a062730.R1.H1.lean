import OMAReductions.R_oeis_a062730_R1

theorem OMA.solution : OMA.R_oeis_a062730_R1.H1 := fun r i _ hir hAB _ hap => by
  have e1 := Nat.choose_succ_right_eq r i
  have e2 := Nat.choose_succ_right_eq r (i + 1)
  have hB : (0 : ℤ) < r.choose (i + 1) := by exact_mod_cast (by omega : 0 < r.choose (i + 1))
  zify [(by omega : i ≤ r), (by omega : i + 1 ≤ r)] at e1 e2 hap
  have : (r.choose (i + 1) : ℤ) * ((r + 2) - (r - 2 * i - 2) ^ 2) = 0 := by
    linear_combination (-(i + 2 : ℤ)) * e1 + (r - i : ℤ) * e2 + (r - i : ℤ) * (i + 2) * hap
  refine ⟨(r - 2 * i - 2 : ℤ).natAbs, ?_⟩
  zify
  rw [abs_mul_abs_self]
  linarith [(mul_eq_zero.1 this).resolve_left hB.ne']
