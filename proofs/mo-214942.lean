import OMAStatements.S_mo_214942
import Mathlib

/-!
The function depends only on y = |x|, and |x| tends to infinity along the cocompact filter.
For y ≥ 0 we have -y^2/(4t) ≤ t - y (as (y - 2t)^2 ≥ 0), so the function is squeezed between 0 and
e^t y^m e^(-y) / sqrt(4πt), which tends to 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have hS : 0 ≤ Real.sqrt (4 * Real.pi * t) := Real.sqrt_nonneg _
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (Real.exp t)).div_const
    (Real.sqrt (4 * Real.pi * t))
  rw [mul_zero, zero_div] at h1
  have hg : Tendsto (fun y : ℝ => y ^ m *
      (Real.exp (-y ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · exact (eventually_ge_atTop 0).mono fun y hy =>
        mul_nonneg (pow_nonneg hy m) (div_nonneg (Real.exp_pos _).le hS)
    · refine (eventually_ge_atTop 0).mono fun y hy => ?_
      have hq : -y ^ 2 / (4 * t) ≤ t + -y := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y - 2 * t)]
      have hE : Real.exp (-y ^ 2 / (4 * t)) ≤ Real.exp t * Real.exp (-y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hq
      calc y ^ m * (Real.exp (-y ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t))
          = y ^ m * Real.exp (-y ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) := by ring
        _ ≤ y ^ m * (Real.exp t * Real.exp (-y)) / Real.sqrt (4 * Real.pi * t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (pow_nonneg hy m)) hS
        _ = Real.exp t * (y ^ m * Real.exp (-y)) / Real.sqrt (4 * Real.pi * t) := by ring
  refine (hg.comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun x => ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
