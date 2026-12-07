import OMAStatements.S_mo_406510
import Mathlib

/-! A unitary `1 × 1` matrix `U` satisfies `star (U 0 0) * U 0 0 = 1`, so its trace `U 0 0` has norm
one. The integrand is the constant `1`, and a probability measure has total mass `1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ _
  have h1 : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have hU := Matrix.mem_unitaryGroup_iff'.1 U.2
    have h00 : (star (U : Matrix (Fin 1) (Fin 1) ℂ) * (U : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by rw [hU]
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h00
    have h2 := congrArg norm h00
    rw [norm_mul, norm_star, norm_one] at h2
    rw [Matrix.trace_fin_one]
    have h3 : (‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ - 1) * (‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ + 1) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · have h5 := norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
      linarith
  have he : (fun U : Matrix.unitaryGroup (Fin 1) ℂ =>
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖) = fun _ => (1 : ℝ) := funext h1
  rw [he, MeasureTheory.integral_const]
  simp
