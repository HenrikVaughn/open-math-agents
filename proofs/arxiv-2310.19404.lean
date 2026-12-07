import OMAStatements.S_arxiv_2310_19404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ x : ℝ, ∑ j : Fin (k + 1), c j * x ^ (j : ℕ) = 0 := by
    intro x
    have h := congrFun hc (Real.arctan x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hcpos : 0 < Real.cos (Real.arctan x) := Real.cos_arctan_pos x
    have hs : Real.sin (Real.arctan x) = x * Real.cos (Real.arctan x) := by
      rw [Real.sin_arctan, Real.cos_arctan]; ring
    have hterm : ∀ j : Fin (k + 1), c j * (Real.sin (Real.arctan x) ^ (j : ℕ) *
        Real.cos (Real.arctan x) ^ (k - (j : ℕ))) =
        (c j * x ^ (j : ℕ)) * Real.cos (Real.arctan x) ^ k := by
      intro j
      have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
      rw [hs, mul_pow]
      calc c j * (x ^ (j : ℕ) * Real.cos (Real.arctan x) ^ (j : ℕ) *
            Real.cos (Real.arctan x) ^ (k - (j : ℕ)))
          = c j * x ^ (j : ℕ) * (Real.cos (Real.arctan x) ^ (j : ℕ) *
            Real.cos (Real.arctan x) ^ (k - (j : ℕ))) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hj]
    simp only [hterm] at h
    rw [← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hcpos.ne')
  set P : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) with hP
  have hP0 : P = 0 := by
    apply Polynomial.funext
    intro x
    simp only [hP, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    exact key x
  intro i
  have hci : P.coeff (i : ℕ) = c i := by
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hci, hP0, Polynomial.coeff_zero]
