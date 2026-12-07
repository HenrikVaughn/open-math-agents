import OMAStatements.S_mo_81842
import Mathlib

/-!
Pointwise a.e. we have exp(-t) w ≤ exp(-a) w ≤ w since 0 ≤ a ≤ t and w ≥ 0;
integrate with integral_mono_ae.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w _ h hw hew
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae (hw.const_mul _) hew
    filter_upwards [h] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hx.2.1])) hx.2.2
  · apply MeasureTheory.integral_mono_ae hew hw
    filter_upwards [h] with x hx
    have h1 : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.1])
    nlinarith [hx.2.2]
