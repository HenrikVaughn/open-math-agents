import OMAStatements.S_mo_233902
import Mathlib

/-!
With `m = min w v`, `w*|t-x| + v*|t-y| ≥ m*(|t-x| + |t-y|) ≥ m*(y-x)` by the triangle inequality.
At `t = x` (when `v ≤ w`) or `t = y` (when `w ≤ v`) the value is exactly `m*(y-x)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hm0 : 0 ≤ min w v := le_min hw hv
  have h1 : min w v * |t - x| ≤ w * |t - x| :=
    mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _)
  have h2 : min w v * |t - y| ≤ v * |t - y| :=
    mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _)
  have h3 : y - x ≤ |t - x| + |t - y| := by
    have := le_abs_self (t - x)
    have := neg_abs_le (t - y)
    linarith
  have h4 : min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) :=
    mul_le_mul_of_nonneg_left h3 hm0
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · rw [min_eq_right h, sub_self, abs_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    ring
  · rw [min_eq_left h, sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 hxy)]
    ring
