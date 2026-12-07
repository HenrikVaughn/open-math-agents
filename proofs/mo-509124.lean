import OMAStatements.S_mo_509124
import Mathlib

/-!
Disproof: `1/(k+1)^{3/2} ≤ 2/√k - 2/√(k+1)` for `k ≥ 1` gives `ζ(3/2) ≤ 3`, and `π > 3` gives
`√(2/π^4) < 1/6`, so the value is below `1/2`, far from `2.028`.
-/

open Real

private lemma step (n : ℕ) :
    1 / √((n : ℝ) + 2) ^ 3 ≤ 2 / √((n : ℝ) + 1) - 2 / √((n : ℝ) + 2) := by
  set a := √((n : ℝ) + 1) with ha
  set b := √((n : ℝ) + 2) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hba : (b - a) * (a + b) = 1 := by nlinarith
  have key : a ≤ 2 * b ^ 2 * (b - a) := by
    by_contra h
    push_neg at h
    have h2 : 2 * b ^ 2 * (b - a) * (a + b) < a * (a + b) :=
      mul_lt_mul_of_pos_right h (by linarith)
    nlinarith
  rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha0 hb0, pow_pos hb0 3]

private lemma partial_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 3 - 2 / √((n : ℝ) + 1) := by
  have hr : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = √x ^ 3 := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, hr _ (by positivity)]
    have := step n
    push_cast
    have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [e]
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509124.main) := by
  intro h
  have hT : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 3 := by
    refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun n => ?_
    rcases n with _ | n
    · simp
    · have := partial_le n
      have : 0 ≤ 2 / √((n : ℝ) + 1) := by positivity
      linarith
  have hT0 : 0 ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
    tsum_nonneg fun k => by positivity
  have hs : √(2 / π ^ 4) < 1 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi := Real.pi_gt_three
    have h4 : (81 : ℝ) < π ^ 4 := by nlinarith [pow_lt_pow_left₀ hpi (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √(2 / π ^ 4) := Real.sqrt_nonneg _
  have hv : √(2 / π ^ 4) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
    nlinarith
  have := (abs_lt.1 h).1
  have e : (2.028 : ℝ) = 507 / 250 := by norm_num
  have e2 : (0.001 : ℝ) = 1 / 1000 := by norm_num
  rw [e, e2] at this
  linarith
