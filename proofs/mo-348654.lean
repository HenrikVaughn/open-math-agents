import OMAStatements.S_mo_348654

open OMA.S_mo_348654 (axisRotation)
open scoped Matrix

private theorem continuousRotation (a : ℝ) : Continuous (fun t : ℝ => axisRotation (t*a)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one] <;> fun_prop

private theorem ortho (θ : ℝ) : (axisRotation θ)ᵀ * axisRotation θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axisRotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith only [Real.sin_sq_add_cos_sq θ]

private theorem detRotation (θ : ℝ) : (axisRotation θ).det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num [axisRotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  refine ⟨continuousRotation α, continuousRotation β, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [axisRotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.one_apply]
  · intro t
    refine ⟨ortho _, detRotation _, ortho _, detRotation _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [axisRotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
