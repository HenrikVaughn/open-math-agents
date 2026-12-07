import OMAStatements.S_mo_369117
import Mathlib

noncomputable def OMA.u (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem OMA.u_mul (s t : ℝ) : OMA.u s * OMA.u t = OMA.u (s + t) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  unfold OMA.u
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def OMA.uh : Multiplicative ℝ →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun t := OMA.u (Multiplicative.toAdd t)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.u]
  map_mul' a b := by
    rw [OMA.u_mul]; rfl

theorem OMA.u_zpow (t : ℝ) (m : ℤ) : OMA.u t ^ m = OMA.u (m * t) := by
  have h := map_zpow OMA.uh (Multiplicative.ofAdd t) m
  simpa [OMA.uh, ← ofAdd_zsmul, zsmul_eq_mul] using h.symm

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have npos : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (√2) npos
  have hsmall : |(k:ℝ) * √2 - j| < ε := by
    refine lt_of_le_of_lt hjk ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  have hne : (k:ℝ) * √2 - j ≠ 0 := by
    rw [sub_ne_zero]
    exact (irrational_sqrt_two.intCast_mul hk.ne').ne_int j
  have h1 : OMA.u 1 ∈ ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
            ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) := Or.inl rfl
  have h2 : OMA.u √2 ∈ ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
            ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) := Or.inr rfl
  refine ⟨OMA.u √2 ^ k * OMA.u 1 ^ (-j), ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure h2) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure h1) _)
  · rw [OMA.u_zpow, OMA.u_zpow, OMA.u_mul]
    intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp [OMA.u] at this
    apply hne
    linarith
  · rw [OMA.u_zpow, OMA.u_zpow, OMA.u_mul]
    intro a b
    fin_cases a <;> fin_cases b <;> simp [OMA.u, hε]
    · have : (k:ℝ) * √2 + -(j:ℝ) = k * √2 - j := by ring
      rw [this]; exact hsmall
