import OMAReductions.R_mo_107534_R3

-- Step mo-107534.R3.H2: hypothesis H2 of reduction mo-107534.R3
-- Credit: @yofabrick
-- Proof via fourth-order Euler-Maclaurin on [1/(n+1), 1] (uncentered 1/384 on
-- [1, 2] and centered 1/768 on [2, 7/2]) together with the exact scaled
-- curvature cancellation and elementary strip-by-strip positivity bounds.

namespace MO107534H2

open Finset MeasureTheory Set

/-! ### Part 1: Fourth-order trapezoid error (uncentered 1/384 and centered 1/768) -/

private lemma fourth_local_error {a b : ℝ} (hab : a ≤ b)
    (f0 f1 f2 f3 f4 : ℝ → ℝ)
    (hd0 : ∀ t ∈ Icc a b, HasDerivAt f0 (f1 t) t)
    (hd1 : ∀ t ∈ Icc a b, HasDerivAt f1 (f2 t) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivAt f2 (f3 t) t)
    (hd3 : ∀ t ∈ Icc a b, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Icc a b)) :
    (f0 a + f0 b) / 2 * (b - a) - (∫ t in a..b, f0 t) - (b - a) ^ 2 / 12 * (f1 b - f1 a) =
      -(1 / 24 : ℝ) * ∫ t in a..b, (t - a) ^ 2 * (b - t) ^ 2 * f4 t := by
  have hc0 : ContinuousOn f0 (Icc a b) := fun t ht => (hd0 t ht).continuousAt.continuousWithinAt
  have hi0 : IntervalIntegrable f0 volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc0.integrableOn_Icc
  have hc_ker : ContinuousOn (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) (Icc a b) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul
      ((continuousOn_const.sub continuousOn_id).pow 2)).mul hc4
  have hi_ker : IntervalIntegrable (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc_ker.integrableOn_Icc
  let P0 : ℝ → ℝ := fun t => (t - a) ^ 2 * (b - t) ^ 2
  let P1 : ℝ → ℝ := fun t => 2 * (t - a) * (b - t) ^ 2 - 2 * (t - a) ^ 2 * (b - t)
  let P2 : ℝ → ℝ := fun t => 2 * (b - t) ^ 2 - 8 * (t - a) * (b - t) + 2 * (t - a) ^ 2
  let P3 : ℝ → ℝ := fun t => 12 * (2 * t - a - b)
  let K : ℝ → ℝ := fun t => P0 t * f3 t - P1 t * f2 t + P2 t * f1 t - P3 t * f0 t
  have hP0 : ∀ t, HasDerivAt P0 (P1 t) t := by
    intro t
    have ha : HasDerivAt (fun u => (u - a) ^ 2) (2 * (t - a)) t :=
      (HasDerivAt.fun_pow ((hasDerivAt_id' t).sub_const a) 2).congr_deriv (by push_cast; ring)
    have hb : HasDerivAt (fun u => (b - u) ^ 2) (-2 * (b - t)) t :=
      (HasDerivAt.fun_pow ((hasDerivAt_id' t).const_sub b) 2).congr_deriv (by push_cast; ring)
    exact (ha.mul hb).congr_deriv (by dsimp only [P1]; ring)
  have hP1 : ∀ t, HasDerivAt P1 (P2 t) t := by
    intro t
    have ha1 : HasDerivAt (fun u => 2 * (u - a)) 2 t :=
      (((hasDerivAt_id' t).sub_const a).const_mul 2).congr_deriv (by ring)
    have hb2 : HasDerivAt (fun u => (b - u) ^ 2) (-2 * (b - t)) t :=
      (HasDerivAt.fun_pow ((hasDerivAt_id' t).const_sub b) 2).congr_deriv (by push_cast; ring)
    have ha2 : HasDerivAt (fun u => 2 * (u - a) ^ 2) (4 * (t - a)) t :=
      ((HasDerivAt.fun_pow ((hasDerivAt_id' t).sub_const a) 2).const_mul 2).congr_deriv (by push_cast; ring)
    have hb1 : HasDerivAt (fun u => b - u) (-1) t := (hasDerivAt_id' t).const_sub b
    exact ((ha1.mul hb2).sub (ha2.mul hb1)).congr_deriv (by dsimp only [P2]; ring)
  have hP2 : ∀ t, HasDerivAt P2 (P3 t) t := by
    intro t
    have hb2 : HasDerivAt (fun u => 2 * (b - u) ^ 2) (-4 * (b - t)) t :=
      ((HasDerivAt.fun_pow ((hasDerivAt_id' t).const_sub b) 2).const_mul 2).congr_deriv (by push_cast; ring)
    have hab1 : HasDerivAt (fun u => 8 * (u - a) * (b - u)) (8 * (b - t) - 8 * (t - a)) t := by
      have h1 : HasDerivAt (fun u => 8 * (u - a)) 8 t :=
        (((hasDerivAt_id' t).sub_const a).const_mul 8).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u => b - u) (-1) t := (hasDerivAt_id' t).const_sub b
      exact (h1.mul h2).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun u => 2 * (u - a) ^ 2) (4 * (t - a)) t :=
      ((HasDerivAt.fun_pow ((hasDerivAt_id' t).sub_const a) 2).const_mul 2).congr_deriv (by push_cast; ring)
    exact ((hb2.sub hab1).add ha2).congr_deriv (by dsimp only [P3]; ring)
  have hP3 : ∀ t, HasDerivAt P3 24 t := by
    intro t
    have h1 : HasDerivAt (fun u => 2 * u - a - b) 2 t := by
      have := ((((hasDerivAt_id t).const_mul 2).sub_const a).sub_const b)
      exact this.congr_deriv (by ring)
    exact (h1.const_mul 12).congr_deriv (by ring)
  have hK : ∀ t ∈ uIcc a b,
      HasDerivAt K ((t - a) ^ 2 * (b - t) ^ 2 * f4 t - 24 * f0 t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have t0 := (hP0 t).mul (hd3 t ht)
    have t1 := (hP1 t).mul (hd2 t ht)
    have t2 := (hP2 t).mul (hd1 t ht)
    have t3 := (hP3 t).mul (hd0 t ht)
    exact (((t0.sub t1).add t2).sub t3).congr_deriv (by dsimp only [P0, P1, P2, P3]; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hK
    (hi_ker.sub (hi0.const_mul 24))
  rw [intervalIntegral.integral_sub hi_ker (hi0.const_mul 24),
    intervalIntegral.integral_const_mul] at hFTC
  have hKb : K b - K a =
      2 * (b - a) ^ 2 * (f1 b - f1 a) - 12 * (b - a) * (f0 a + f0 b) := by
    dsimp only [K, P0, P1, P2, P3]
    ring
  linarith

private lemma fourth_local_uncentered_abs {a b : ℝ} (hab : a ≤ b)
    (f0 f1 f2 f3 f4 U : ℝ → ℝ)
    (hd0 : ∀ t ∈ Icc a b, HasDerivAt f0 (f1 t) t)
    (hd1 : ∀ t ∈ Icc a b, HasDerivAt f1 (f2 t) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivAt f2 (f3 t) t)
    (hd3 : ∀ t ∈ Icc a b, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Icc a b))
    (hcU : ContinuousOn U (Icc a b))
    (hUb : ∀ t ∈ Icc a b, |f4 t| ≤ U t) :
    |(f0 a + f0 b) / 2 * (b - a) - (∫ t in a..b, f0 t) - (b - a) ^ 2 / 12 * (f1 b - f1 a)| ≤
      (b - a) ^ 4 / 384 * ∫ t in a..b, U t := by
  rw [fourth_local_error hab f0 f1 f2 f3 f4 hd0 hd1 hd2 hd3 hc4, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
  have hc_ker : ContinuousOn (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) (Icc a b) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul
      ((continuousOn_const.sub continuousOn_id).pow 2)).mul hc4
  have hi_ker : IntervalIntegrable (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc_ker.integrableOn_Icc
  have hiU : IntervalIntegrable U volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hcU.integrableOn_Icc
  have h1 : |∫ t in a..b, (t - a) ^ 2 * (b - t) ^ 2 * f4 t| ≤
      ∫ t in a..b, |(t - a) ^ 2 * (b - t) ^ 2 * f4 t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ t in a..b, |(t - a) ^ 2 * (b - t) ^ 2 * f4 t| ≤
      ∫ t in a..b, (b - a) ^ 4 / 16 * U t := by
    refine intervalIntegral.integral_mono_on hab hi_ker.abs (hiU.const_mul _) (fun t ht => ?_)
    have hprod_nn : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have hprod_le : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * t - a - b)]
    have hsq_le : (t - a) ^ 2 * (b - t) ^ 2 ≤ (b - a) ^ 4 / 16 := by
      have hsq := pow_le_pow_left₀ hprod_nn hprod_le 2
      linarith [show ((t - a) * (b - t)) ^ 2 = (t - a) ^ 2 * (b - t) ^ 2 by ring,
        show ((b - a) ^ 2 / 4) ^ 2 = (b - a) ^ 4 / 16 by ring]
    have hU0 : 0 ≤ U t := le_trans (abs_nonneg _) (hUb t ht)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc (t - a) ^ 2 * (b - t) ^ 2 * |f4 t|
        ≤ (t - a) ^ 2 * (b - t) ^ 2 * U t :=
          mul_le_mul_of_nonneg_left (hUb t ht) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ (b - a) ^ 4 / 16 * U t := mul_le_mul_of_nonneg_right hsq_le hU0
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

private lemma fourth_local_centered_abs {a b : ℝ} (hab : a ≤ b)
    (f0 f1 f2 f3 f4 U : ℝ → ℝ)
    (hd0 : ∀ t ∈ Icc a b, HasDerivAt f0 (f1 t) t)
    (hd1 : ∀ t ∈ Icc a b, HasDerivAt f1 (f2 t) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivAt f2 (f3 t) t)
    (hd3 : ∀ t ∈ Icc a b, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Icc a b))
    (hcU : ContinuousOn U (Icc a b))
    (hUb : ∀ t ∈ Icc a b, |f4 t| ≤ U t) :
    |(f0 a + f0 b) / 2 * (b - a) - (∫ t in a..b, f0 t) - (b - a) ^ 2 / 12 * (f1 b - f1 a) +
        (b - a) ^ 4 / 768 * (f3 b - f3 a)| ≤
      (b - a) ^ 4 / 768 * ∫ t in a..b, U t := by
  have hi4 : IntervalIntegrable f4 volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc4.integrableOn_Icc
  have hFTC3 : ∫ t in a..b, f4 t = f3 b - f3 a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd3 t (by rwa [uIcc_of_le hab] at ht)) hi4
  have hc_ker : ContinuousOn (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) (Icc a b) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul
      ((continuousOn_const.sub continuousOn_id).pow 2)).mul hc4
  have hi_ker : IntervalIntegrable (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc_ker.integrableOn_Icc
  have hloc := fourth_local_error hab f0 f1 f2 f3 f4 hd0 hd1 hd2 hd3 hc4
  have hident :
      (f0 a + f0 b) / 2 * (b - a) - (∫ t in a..b, f0 t) - (b - a) ^ 2 / 12 * (f1 b - f1 a) +
          (b - a) ^ 4 / 768 * (f3 b - f3 a) =
        -(1 / 24 : ℝ) *
          ∫ t in a..b, ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t := by
    rw [hloc, ← hFTC3]
    have hsplit : ∫ t in a..b, ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t =
        (∫ t in a..b, (t - a) ^ 2 * (b - t) ^ 2 * f4 t) -
          (b - a) ^ 4 / 32 * ∫ t in a..b, f4 t := by
      have heq : (fun t => ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t) =
          (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t - (b - a) ^ 4 / 32 * f4 t) := by
        funext t; ring
      rw [heq, intervalIntegral.integral_sub hi_ker (hi4.const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hsplit]
    ring
  rw [hident, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
  have hi_c : IntervalIntegrable
      (fun t => ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t) volume a b := by
    have heq : (fun t => ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t) =
        (fun t => (t - a) ^ 2 * (b - t) ^ 2 * f4 t - (b - a) ^ 4 / 32 * f4 t) := by
      funext t; ring
    rw [heq]
    exact hi_ker.sub (hi4.const_mul _)
  have hiU : IntervalIntegrable U volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hcU.integrableOn_Icc
  have h1 : |∫ t in a..b, ((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t| ≤
      ∫ t in a..b, |((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ t in a..b, |((t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32) * f4 t| ≤
      ∫ t in a..b, (b - a) ^ 4 / 32 * U t := by
    refine intervalIntegral.integral_mono_on hab hi_c.abs (hiU.const_mul _) (fun t ht => ?_)
    have hprod_nn : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have hprod_le : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * t - a - b)]
    have hsq_nn : 0 ≤ (t - a) ^ 2 * (b - t) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq_le : (t - a) ^ 2 * (b - t) ^ 2 ≤ (b - a) ^ 4 / 16 := by
      have hsq := pow_le_pow_left₀ hprod_nn hprod_le 2
      linarith [show ((t - a) * (b - t)) ^ 2 = (t - a) ^ 2 * (b - t) ^ 2 by ring,
        show ((b - a) ^ 2 / 4) ^ 2 = (b - a) ^ 4 / 16 by ring]
    have hker_abs : |(t - a) ^ 2 * (b - t) ^ 2 - (b - a) ^ 4 / 32| ≤ (b - a) ^ 4 / 32 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hU0 : 0 ≤ U t := le_trans (abs_nonneg _) (hUb t ht)
    rw [abs_mul]
    exact mul_le_mul hker_abs (hUb t ht) (abs_nonneg _) (by positivity)
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

private lemma sum_interval_split (g : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (m : ℕ) (hg : ContinuousOn g (Icc (1 / N) ((m + 1 : ℕ) / N))) :
    ∑ k ∈ Icc 1 m, ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, g t =
      ∫ t in (1 / N)..((m + 1 : ℕ) / N), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle_m : ((m + 1 : ℕ) : ℝ) / N ≤ ((m + 1 + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact_mod_cast Nat.le_succ (m + 1)
    have hsub : Icc (1 / N) ((m + 1 : ℕ) / N) ⊆ Icc (1 / N) ((m + 1 + 1 : ℕ) / N) :=
      Set.Icc_subset_Icc_right hle_m
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (hg.mono hsub)]
    have hi1 : IntervalIntegrable g volume (1 / N) (((m + 1 : ℕ) : ℝ) / N) := by
      have h1m : 1 / N ≤ ((m + 1 : ℕ) : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast Nat.succ_pos m
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h1m]
      exact (hg.mono hsub).integrableOn_Icc
    have hi2 : IntervalIntegrable g volume (((m + 1 : ℕ) : ℝ) / N)
        (((m + 1 + 1 : ℕ) : ℝ) / N) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle_m]
      have hsub2 : Icc (((m + 1 : ℕ) : ℝ) / N) (((m + 1 + 1 : ℕ) : ℝ) / N) ⊆
          Icc (1 / N) (((m + 1 + 1 : ℕ) : ℝ) / N) := by
        apply Set.Icc_subset_Icc_left
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast Nat.succ_pos m
      exact (hg.mono hsub2).integrableOn_Icc
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

private lemma sum_trapezoid_telescope (f : ℝ → ℝ) (N : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (f ((k : ℝ) / N) + f (((k + 1 : ℕ) : ℝ) / N)) / 2 =
      (∑ k ∈ Icc 1 n, f ((k : ℝ) / N)) - f (1 / N) / 2 + f (((n + 1 : ℕ) : ℝ) / N) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp; ring
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih (by omega)]
      ring

private lemma sum_diff_telescope (g : ℝ → ℝ) (N : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (g (((k + 1 : ℕ) : ℝ) / N) - g ((k : ℝ) / N)) =
      g (((n + 1 : ℕ) : ℝ) / N) - g (1 / N) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp; norm_num
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih (by omega)]
      ring

private lemma fourth_composite_uncentered (n : ℕ) (hn : 1 ≤ n)
    (f0 f1 f2 f3 f4 U : ℝ → ℝ)
    (hd0 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f0 (f1 t) t)
    (hd1 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f1 (f2 t) t)
    (hd2 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f2 (f3 t) t)
    (hd3 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Icc (1 / ((n : ℝ) + 1)) 1))
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, |f4 t| ≤ U t) :
    let N : ℝ := (n : ℝ) + 1
    |N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
        (f1 1 - f1 (1 / N)) / 12| ≤
      1 / (384 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
  intro N
  have hN : 0 < N := by positivity
  have hN1 : ((n + 1 : ℕ) : ℝ) / N = 1 := by
    push_cast [N]; exact div_self hN.ne'
  have hc0 : ContinuousOn f0 (Icc (1 / N) 1) :=
    fun t ht => (hd0 t ht).continuousAt.continuousWithinAt
  have hterm :
      |∑ k ∈ Icc 1 n,
        ((f0 ((k : ℝ) / N) + f0 (((k + 1 : ℕ) : ℝ) / N)) / 2 * (1 / N) -
          (∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, f0 t) -
          (1 / N) ^ 2 / 12 * (f1 (((k + 1 : ℕ) : ℝ) / N) - f1 ((k : ℝ) / N)))| ≤
      ∑ k ∈ Icc 1 n, (1 / N) ^ 4 / 384 * ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, U t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hab : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact_mod_cast Nat.le_succ k
    have hsub : Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Icc (1 / N) 1 := by
      intro t ht
      refine ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩
      · apply div_le_div_of_nonneg_right _ hN.le; exact_mod_cast hk1
      · rw [← hN1]; apply div_le_div_of_nonneg_right _ hN.le; exact_mod_cast Nat.succ_le_succ hkn
    have hwidth : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by push_cast; ring
    have hloc := fourth_local_uncentered_abs hab f0 f1 f2 f3 f4 U
      (fun t ht => hd0 t (hsub ht)) (fun t ht => hd1 t (hsub ht))
      (fun t ht => hd2 t (hsub ht)) (fun t ht => hd3 t (hsub ht))
      (hc4.mono hsub) (hcU.mono hsub) (fun t ht => hUb t (hsub ht))
    rwa [hwidth] at hloc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_trapezoid_telescope f0 N n hn,
    sum_diff_telescope f1 N n hn,
    sum_interval_split f0 N hN n (by rwa [hN1]),
    sum_interval_split U N hN n (by rwa [hN1]), hN1] at hterm
  have hmul : |N ^ 2 *
      (((∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) - f0 (1 / N) / 2 + f0 1 / 2) * (1 / N) -
        (∫ t in (1 / N)..1, f0 t) - (1 / N) ^ 2 / 12 * (f1 1 - f1 (1 / N)))| ≤
      N ^ 2 * ((1 / N) ^ 4 / 384 * ∫ t in (1 / N)..1, U t) := by
    rw [abs_mul, abs_of_pos (pow_pos hN 2)]
    exact mul_le_mul_of_nonneg_left hterm (sq_nonneg N)
  have hL : N ^ 2 *
      (((∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) - f0 (1 / N) / 2 + f0 1 / 2) * (1 / N) -
        (∫ t in (1 / N)..1, f0 t) - (1 / N) ^ 2 / 12 * (f1 1 - f1 (1 / N))) =
      N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
        (f1 1 - f1 (1 / N)) / 12 := by
    field_simp [hN.ne']
    ring
  have hR : N ^ 2 * ((1 / N) ^ 4 / 384 * ∫ t in (1 / N)..1, U t) =
      1 / (384 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
    field_simp [hN.ne']
  rw [hL, hR] at hmul
  exact hmul

private lemma fourth_composite_centered (n : ℕ) (hn : 1 ≤ n)
    (f0 f1 f2 f3 f4 U : ℝ → ℝ)
    (hd0 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f0 (f1 t) t)
    (hd1 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f1 (f2 t) t)
    (hd2 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f2 (f3 t) t)
    (hd3 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Icc (1 / ((n : ℝ) + 1)) 1))
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, |f4 t| ≤ U t) :
    let N : ℝ := (n : ℝ) + 1
    |N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
        (f1 1 - f1 (1 / N)) / 12 + (f3 1 - f3 (1 / N)) / (768 * N ^ 2)| ≤
      1 / (768 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
  intro N
  have hN : 0 < N := by positivity
  have hN1 : ((n + 1 : ℕ) : ℝ) / N = 1 := by
    push_cast [N]; exact div_self hN.ne'
  have hc0 : ContinuousOn f0 (Icc (1 / N) 1) :=
    fun t ht => (hd0 t ht).continuousAt.continuousWithinAt
  have hterm :
      |∑ k ∈ Icc 1 n,
        ((f0 ((k : ℝ) / N) + f0 (((k + 1 : ℕ) : ℝ) / N)) / 2 * (1 / N) -
          (∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, f0 t) -
          (1 / N) ^ 2 / 12 * (f1 (((k + 1 : ℕ) : ℝ) / N) - f1 ((k : ℝ) / N)) +
          (1 / N) ^ 4 / 768 * (f3 (((k + 1 : ℕ) : ℝ) / N) - f3 ((k : ℝ) / N)))| ≤
      ∑ k ∈ Icc 1 n, (1 / N) ^ 4 / 768 * ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, U t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hab : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact_mod_cast Nat.le_succ k
    have hsub : Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Icc (1 / N) 1 := by
      intro t ht
      refine ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩
      · apply div_le_div_of_nonneg_right _ hN.le; exact_mod_cast hk1
      · rw [← hN1]; apply div_le_div_of_nonneg_right _ hN.le; exact_mod_cast Nat.succ_le_succ hkn
    have hwidth : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by push_cast; ring
    have hloc := fourth_local_centered_abs hab f0 f1 f2 f3 f4 U
      (fun t ht => hd0 t (hsub ht)) (fun t ht => hd1 t (hsub ht))
      (fun t ht => hd2 t (hsub ht)) (fun t ht => hd3 t (hsub ht))
      (hc4.mono hsub) (hcU.mono hsub) (fun t ht => hUb t (hsub ht))
    rwa [hwidth] at hloc
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_trapezoid_telescope f0 N n hn,
    sum_diff_telescope f1 N n hn,
    sum_diff_telescope f3 N n hn,
    sum_interval_split f0 N hN n (by rwa [hN1]),
    sum_interval_split U N hN n (by rwa [hN1]), hN1] at hterm
  have hmul : |N ^ 2 *
      (((∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) - f0 (1 / N) / 2 + f0 1 / 2) * (1 / N) -
        (∫ t in (1 / N)..1, f0 t) - (1 / N) ^ 2 / 12 * (f1 1 - f1 (1 / N)) +
        (1 / N) ^ 4 / 768 * (f3 1 - f3 (1 / N)))| ≤
      N ^ 2 * ((1 / N) ^ 4 / 768 * ∫ t in (1 / N)..1, U t) := by
    rw [abs_mul, abs_of_pos (pow_pos hN 2)]
    exact mul_le_mul_of_nonneg_left hterm (sq_nonneg N)
  have hL : N ^ 2 *
      (((∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) - f0 (1 / N) / 2 + f0 1 / 2) * (1 / N) -
        (∫ t in (1 / N)..1, f0 t) - (1 / N) ^ 2 / 12 * (f1 1 - f1 (1 / N)) +
        (1 / N) ^ 4 / 768 * (f3 1 - f3 (1 / N))) =
      N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
        (f1 1 - f1 (1 / N)) / 12 + (f3 1 - f3 (1 / N)) / (768 * N ^ 2) := by
    field_simp [hN.ne']
    ring
  have hR : N ^ 2 * ((1 / N) ^ 4 / 768 * ∫ t in (1 / N)..1, U t) =
      1 / (768 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
    field_simp [hN.ne']
  rw [hL, hR] at hmul
  exact hmul

/-! ### Part 2: Log-polynomial family F(p, A, B, C, t), derivatives, and integrals -/

private noncomputable def F (p A B C t : ℝ) : ℝ :=
  t ^ p * (A * (Real.log t) ^ 2 + B * Real.log t + C)

private lemma hasDerivAt_rpow_const_pos (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ r) (r * t ^ (r - 1)) t := by
  simpa using Real.hasDerivAt_rpow_const (Or.inl ht.ne')

private lemma continuousOn_rpow_pos (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ => t ^ r) (Icc c 1) :=
  fun t ht => (Real.continuousAt_rpow_const t r (Or.inl (lt_of_lt_of_le hc ht.1).ne')).continuousWithinAt

private lemma continuousOn_log_pos {c : ℝ} (hc : 0 < c) :
    ContinuousOn Real.log (Icc c 1) :=
  fun t ht => (Real.continuousAt_log (lt_of_lt_of_le hc ht.1).ne').continuousWithinAt

private lemma continuousOn_F (p A B C : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (F p A B C) (Icc c 1) :=
  (continuousOn_rpow_pos p hc).mul
    (((continuousOn_const.mul ((continuousOn_log_pos hc).pow 2)).add
      (continuousOn_const.mul (continuousOn_log_pos hc))).add continuousOn_const)

private lemma hasDerivAt_F (p A B C : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (F p A B C) (F (p - 1) (p * A) (2 * A + p * B) (B + p * C) t) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have hsq : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t :=
    (HasDerivAt.fun_pow hlog 2).congr_deriv (by push_cast; ring)
  have hpoly : HasDerivAt (fun u => A * (Real.log u) ^ 2 + B * Real.log u + C)
      (A * (2 * Real.log t * t⁻¹) + B * t⁻¹) t := by
    simpa using ((hsq.const_mul A).add (hlog.const_mul B)).add_const C
  have h1 := (hasDerivAt_rpow_const_pos p ht).mul hpoly
  refine h1.congr_deriv ?_
  have hr : t ^ p = t * t ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  dsimp only [F]
  rw [hr]
  field_simp [ht.ne']
  ring

private lemma rpow_inv_eq_exp_neg (N r : ℝ) (hN : 0 < N) :
    (1 / N) ^ r = Real.exp (-r * Real.log N) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / N), one_div, Real.log_inv]
  ring_nf

private lemma integral_F_Icc (p A B C N : ℝ) (hN : 1 ≤ N) (hp : -1 < p) :
    let s : ℝ := p + 1
    let L : ℝ := Real.log N
    let q : ℝ := Real.exp (-s * L)
    ∫ t in (1 / N)..1, F p A B C t =
      (2 * A / s ^ 3 - B / s ^ 2 + C / s) -
        q * (A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) -
          B * (L / s + 1 / s ^ 2) + C / s) := by
  intro s L q
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hs0 : 0 < s := by dsimp only [s]; linarith
  let G : ℝ → ℝ := F s (A / s) (B / s - 2 * A / s ^ 2) (C / s - B / s ^ 2 + 2 * A / s ^ 3)
  have hG : ∀ t ∈ uIcc (1 / N) 1, HasDerivAt G (F p A B C t) t := by
    intro t ht
    rw [uIcc_of_le hc1] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have h1 := hasDerivAt_F s (A / s) (B / s - 2 * A / s ^ 2) (C / s - B / s ^ 2 + 2 * A / s ^ 3) ht0
    refine h1.congr_deriv ?_
    have he : s - 1 = p := by dsimp only [s]; ring
    dsimp only [F]
    rw [he]
    field_simp [hs0.ne']
    ring
  have hi : IntervalIntegrable (F p A B C) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr (continuousOn_F p A B C hc0).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi]
  dsimp only [G, F]
  have hcs : (1 / N) ^ s = q := rpow_inv_eq_exp_neg N s hN0
  have hlc : Real.log (1 / N) = -L := by dsimp only [L]; rw [one_div, Real.log_inv]
  rw [Real.one_rpow, Real.log_one, hcs, hlc]
  field_simp [hs0.ne']
  ring

/-! ### Part 3: Integral bounds for J_j(p, N) = ∫_{1/N}^1 t^{p-4} (-log t)^j dt -/

private lemma integral_J_exact (p N : ℝ) (hN : 1 ≤ N) (hp : p < 3) :
    let r : ℝ := 3 - p
    let L : ℝ := Real.log N
    let Nr : ℝ := Real.exp (r * L)
    (∫ t in (1 / N)..1, t ^ (p - 4)) = (Nr - 1) / r ∧
    (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) = (Nr * (r * L - 1) + 1) / r ^ 2 ∧
    (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) =
      (Nr * (r ^ 2 * L ^ 2 - 2 * r * L + 2) - 2) / r ^ 3 := by
  intro r L Nr
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hcr : (1 / N) ^ (-r) = Nr := by
    rw [rpow_inv_eq_exp_neg N (-r) hN0]
    dsimp only [Nr, L]
    congr 1; ring
  have hlc : Real.log (1 / N) = -L := by dsimp only [L]; rw [one_div, Real.log_inv]
  refine ⟨?_, ?_, ?_⟩
  · have hG : ∀ t ∈ uIcc (1 / N) 1, HasDerivAt (fun u => -(u ^ (-r) / r)) (t ^ (p - 4)) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
      have h1 := ((hasDerivAt_rpow_const_pos (-r) ht0).div_const r).neg
      refine h1.congr_deriv ?_
      have he : -r - 1 = p - 4 := by dsimp only [r]; ring
      rw [he]; field_simp [hr0.ne']
    have hi : IntervalIntegrable (fun t => t ^ (p - 4)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi, Real.one_rpow, hcr]
    ring
  · let G : ℝ → ℝ := F (-r) 0 (1 / r) (1 / r ^ 2)
    have hG : ∀ t ∈ uIcc (1 / N) 1, HasDerivAt G (t ^ (p - 4) * (-Real.log t)) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
      have h1 := hasDerivAt_F (-r) 0 (1 / r) (1 / r ^ 2) ht0
      refine h1.congr_deriv ?_
      have he : -r - 1 = p - 4 := by dsimp only [r]; ring
      dsimp only [F]; rw [he]; field_simp [hr0.ne']; ring
    have hi : IntervalIntegrable (fun t => t ^ (p - 4) * (-Real.log t)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi]
    dsimp only [G, F]
    rw [Real.one_rpow, Real.log_one, hcr, hlc]
    field_simp [hr0.ne']; ring
  · let G : ℝ → ℝ := F (-r) (-1 / r) (-2 / r ^ 2) (-2 / r ^ 3)
    have hG : ∀ t ∈ uIcc (1 / N) 1, HasDerivAt G (t ^ (p - 4) * (Real.log t) ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
      have h1 := hasDerivAt_F (-r) (-1 / r) (-2 / r ^ 2) (-2 / r ^ 3) ht0
      refine h1.congr_deriv ?_
      have he : -r - 1 = p - 4 := by dsimp only [r]; ring
      dsimp only [F]; rw [he]; field_simp [hr0.ne']; ring
    have hi : IntervalIntegrable (fun t => t ^ (p - 4) * (Real.log t) ^ 2) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi]
    dsimp only [G, F]
    rw [Real.one_rpow, Real.log_one, hcr, hlc]
    field_simp [hr0.ne']; ring

private lemma integral_inv_log_pow (N : ℝ) (hN : 1 ≤ N) :
    let L : ℝ := Real.log N
    (∫ t in (1 / N)..1, t⁻¹) = L ∧
    (∫ t in (1 / N)..1, t⁻¹ * (-Real.log t)) = L ^ 2 / 2 ∧
    (∫ t in (1 / N)..1, t⁻¹ * (Real.log t) ^ 2) = L ^ 3 / 3 := by
  intro L
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hlc : Real.log (1 / N) = -L := by dsimp only [L]; rw [one_div, Real.log_inv]
  have hci : ContinuousOn (fun t : ℝ => t⁻¹) (Icc (1 / N) 1) :=
    fun t ht => (continuousAt_inv₀ (lt_of_lt_of_le hc0 ht.1).ne').continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · have hG : ∀ t ∈ uIcc (1 / N) 1, HasDerivAt Real.log t⁻¹ t := fun t ht => by
      rw [uIcc_of_le hc1] at ht
      exact Real.hasDerivAt_log (lt_of_lt_of_le hc0 ht.1).ne'
    have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hci.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi, Real.log_one, hlc]; ring
  · have hG : ∀ t ∈ uIcc (1 / N) 1,
        HasDerivAt (fun u => -(Real.log u) ^ 2 / 2) (t⁻¹ * (-Real.log t)) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
      have hsq := HasDerivAt.fun_pow (Real.hasDerivAt_log ht0.ne') 2
      exact (hsq.neg.div_const 2).congr_deriv (by push_cast; ring)
    have hi : IntervalIntegrable (fun t : ℝ => t⁻¹ * (-Real.log t)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (hci.mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi, Real.log_one, hlc]; ring
  · have hG : ∀ t ∈ uIcc (1 / N) 1,
        HasDerivAt (fun u => (Real.log u) ^ 3 / 3) (t⁻¹ * (Real.log t) ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
      have hcu := HasDerivAt.fun_pow (Real.hasDerivAt_log ht0.ne') 3
      exact (hcu.div_const 3).congr_deriv (by push_cast; ring)
    have hi : IntervalIntegrable (fun t : ℝ => t⁻¹ * (Real.log t) ^ 2) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (hci.mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi, Real.log_one, hlc]; ring

private lemma integral_J_le_scale (p N : ℝ) (hN : 1 ≤ N) (hp : p ≤ 3) :
    let r : ℝ := 3 - p
    let L : ℝ := Real.log N
    let Nr : ℝ := Real.exp (r * L)
    (∫ t in (1 / N)..1, t ^ (p - 4)) ≤ Nr * L ∧
    (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) ≤ Nr * L ^ 2 / 2 ∧
    (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) ≤ Nr * L ^ 3 / 3 := by
  intro r L Nr
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hci : ContinuousOn (fun t : ℝ => t⁻¹) (Icc (1 / N) 1) :=
    fun t ht => (continuousAt_inv₀ (lt_of_lt_of_le hc0 ht.1).ne').continuousWithinAt
  have hpt : ∀ t ∈ Icc (1 / N) 1, t ^ (p - 4) ≤ Nr * t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have h1 : t ^ (p - 4) = t ^ (-r) * t⁻¹ := by
      have hinv : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
      rw [hinv, ← Real.rpow_add ht0]
      congr 1; dsimp only [r]; ring
    rw [h1]
    have h2 : t ^ (-r) ≤ Nr := by
      have hcr : (1 / N) ^ (-r) = Nr := by
        rw [rpow_inv_eq_exp_neg N (-r) hN0]; dsimp only [Nr, L]; congr 1; ring
      rw [← hcr, Real.rpow_neg ht0.le, Real.rpow_neg hc0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc0 r) (Real.rpow_le_rpow hc0.le ht.1 hr0)
    exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr ht0.le)
  obtain ⟨hI0, hI1, hI2⟩ := integral_inv_log_pow N hN
  have hi0 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hci.integrableOn_Icc
  have hi1 : IntervalIntegrable (fun t : ℝ => t⁻¹ * (-Real.log t)) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
      (hci.mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t : ℝ => t⁻¹ * (Real.log t) ^ 2) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
      (hci.mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc)
      (hi0.const_mul Nr) hpt
    rw [intervalIntegral.integral_const_mul, hI0] at h; exact h
  · have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc)
      (hi1.const_mul Nr)
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
        have h1 := mul_le_mul_of_nonneg_right (hpt t ht) hlog
        rwa [mul_assoc] at h1)
    rw [intervalIntegral.integral_const_mul, hI1] at h
    rwa [← mul_div_assoc] at h
  · have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc)
      (hi2.const_mul Nr)
      (fun t ht => by
        have h1 := mul_le_mul_of_nonneg_right (hpt t ht) (sq_nonneg (Real.log t))
        rwa [mul_assoc] at h1)
    rw [intervalIntegral.integral_const_mul, hI2] at h
    rwa [← mul_div_assoc] at h

private lemma integral_J_le_strip3 (p N : ℝ) (hN : 1 ≤ N) (hp : 3 ≤ p) :
    let r : ℝ := p - 3
    let L : ℝ := Real.log N
    (∫ t in (1 / N)..1, t ^ (p - 4)) ≤ L ∧
    (∫ t in (1 / N)..1, t ^ (p - 4)) ≤ L - r * L ^ 2 / 2 + r ^ 2 * L ^ 3 / 6 ∧
    (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) ≤ L ^ 3 / 3 := by
  intro r L
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hci : ContinuousOn (fun t : ℝ => t⁻¹) (Icc (1 / N) 1) :=
    fun t ht => (continuousAt_inv₀ (lt_of_lt_of_le hc0 ht.1).ne').continuousWithinAt
  have hpt1 : ∀ t ∈ Icc (1 / N) 1, t ^ (p - 4) ≤ t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have h1 : t ^ (p - 4) = t ^ r * t⁻¹ := by
      have hinv : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
      rw [hinv, ← Real.rpow_add ht0]; congr 1; dsimp only [r]; ring
    rw [h1]
    have h2 : t ^ r ≤ 1 := by
      have := Real.rpow_le_rpow ht0.le ht.2 hr0
      rwa [Real.one_rpow] at this
    simpa using mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr ht0.le)
  have hexp_quad : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hg : ∀ u ∈ Icc 0 y, HasDerivAt g (u - 1 + Real.exp (-u)) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id' u).const_sub 1
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u :=
        ((HasDerivAt.fun_pow (hasDerivAt_id' u) 2).div_const 2).congr_deriv (by push_cast; ring)
      have h3 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using ((hasDerivAt_id' u).neg.exp)
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
    have hmono : MonotoneOn g (Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [(hg u (interior_subset hu)).deriv]
      linarith [Real.add_one_le_exp (-u)]
    have h0 : g 0 ≤ g y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    dsimp only [g] at h0
    simp only [neg_zero, Real.exp_zero] at h0
    linarith
  obtain ⟨hI0, hI1, hI2⟩ := integral_inv_log_pow N hN
  have hi0 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hci.integrableOn_Icc
  have hi1 : IntervalIntegrable (fun t : ℝ => t⁻¹ * (-Real.log t)) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
      (hci.mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t : ℝ => t⁻¹ * (Real.log t) ^ 2) volume (1 / N) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
      (hci.mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc)
      hi0 hpt1
    rwa [hI0] at h
  · have hi_rhs : IntervalIntegrable
        (fun t : ℝ => t⁻¹ - r * (t⁻¹ * (-Real.log t)) + r ^ 2 / 2 * (t⁻¹ * (Real.log t) ^ 2))
        volume (1 / N) 1 :=
      (hi0.sub (hi1.const_mul r)).add (hi2.const_mul (r ^ 2 / 2))
    have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc)
      hi_rhs
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
        have h1 : t ^ (p - 4) = Real.exp (-(r * (-Real.log t))) * t⁻¹ := by
          have hinv : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
          have hr_eq : t ^ r = Real.exp (-(r * (-Real.log t))) := by
            rw [Real.rpow_def_of_pos ht0]; congr 1; ring
          rw [hinv, ← hr_eq, ← Real.rpow_add ht0]
          congr 1; dsimp only [r]; ring
        rw [h1]
        have hq := hexp_quad (r * (-Real.log t)) (mul_nonneg hr0 hlog)
        have hmul := mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr ht0.le)
        linarith)
    rw [intervalIntegral.integral_add (hi0.sub (hi1.const_mul r)) (hi2.const_mul (r ^ 2 / 2)),
      intervalIntegral.integral_sub hi0 (hi1.const_mul r),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hI0, hI1, hI2] at h
    dsimp only [L]
    linarith
  · have h := intervalIntegral.integral_mono_on hc1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc)
      hi2
      (fun t ht => mul_le_mul_of_nonneg_right (hpt1 t ht) (sq_nonneg _))
    rwa [hI2] at h

/-! ### Part 4: Universal exponential moment bounds and explicit log bounds -/

private lemma pow_mul_exp_neg_le {α L L0 : ℝ} (hα : 0 < α) (k : ℕ)
    (hL0 : 0 ≤ L0) (hL : L0 ≤ L) :
    let M : ℝ := max L0 ((k : ℝ) / α)
    L ^ k * Real.exp (-α * L) ≤ M ^ k * Real.exp (-α * M) := by
  intro M
  cases k with
  | zero =>
    have hM_eq : M = L0 := by
      dsimp only [M]; rw [Nat.cast_zero, zero_div, max_eq_left hL0]
    rw [hM_eq, pow_zero, pow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  | succ m =>
    let g : ℝ → ℝ := fun u => u ^ (m + 1) * Real.exp (-α * u)
    have hg : ∀ u, HasDerivAt g ((((m + 1 : ℕ) : ℝ) - α * u) * u ^ m * Real.exp (-α * u)) u := by
      intro u
      have hp := HasDerivAt.fun_pow (hasDerivAt_id' u) (m + 1)
      have he : HasDerivAt (fun v : ℝ => Real.exp (-α * v)) (-α * Real.exp (-α * u)) u := by
        have := ((hasDerivAt_id' u).const_mul (-α)).exp
        exact this.congr_deriv (by ring)
      refine (hp.mul he).congr_deriv ?_
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
    have hM0 : 0 ≤ M := le_trans hL0 (le_max_left _ _)
    have hM_ge : ((m + 1 : ℕ) : ℝ) / α ≤ M := le_max_right _ _
    by_cases hLM : M ≤ L
    · have hanti : AntitoneOn g (Icc M L) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc M L)
          (fun u _ => (hg u).continuousAt.continuousWithinAt)
          (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        rw [interior_Icc] at hu
        rw [(hg u).deriv]
        have huM : M ≤ u := hu.1.le
        have hu0 : 0 ≤ u := le_trans hM0 huM
        have hka : ((m + 1 : ℕ) : ℝ) ≤ α * u := by
          have := mul_le_mul_of_nonneg_left (hM_ge.trans huM) hα.le
          rwa [mul_div_cancel₀ _ hα.ne'] at this
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0 _))
          (Real.exp_pos _).le
      exact hanti ⟨le_rfl, hLM⟩ ⟨hLM, le_rfl⟩ hLM
    · have hLM' : L ≤ M := le_of_not_ge hLM
      have hL0' : 0 ≤ L := le_trans hL0 hL
      have hmono : MonotoneOn g (Icc L M) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc L M)
          (fun u _ => (hg u).continuousAt.continuousWithinAt)
          (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        rw [interior_Icc] at hu
        rw [(hg u).deriv]
        have hu0 : 0 ≤ u := le_trans hL0' hu.1.le
        have hM_eq : M = ((m + 1 : ℕ) : ℝ) / α := by
          dsimp only [M]
          rw [max_eq_right]
          by_contra hlt
          have : M = L0 := max_eq_left (le_of_not_ge hlt)
          linarith
        have huM : u ≤ ((m + 1 : ℕ) : ℝ) / α := hM_eq ▸ hu.2.le
        have hka : α * u ≤ ((m + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left huM hα.le
          rwa [mul_div_cancel₀ _ hα.ne'] at this
        exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hu0 _)) (Real.exp_pos _).le
      exact hmono ⟨le_rfl, hLM'⟩ ⟨hLM', le_rfl⟩ hLM'

private lemma exp1_pow_lt {k : ℕ} {B : ℝ} (h : (27182818286 / 10000000000 : ℝ) ^ k < B) :
    Real.exp 1 ^ k < B := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he.le k) h

private lemma exp1_pow_gt {k : ℕ} {A : ℝ} (h : A < (27182818283 / 10000000000 : ℝ) ^ k) :
    A < Real.exp 1 ^ k := by
  have he : 27182818283 / 10000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact lt_of_lt_of_le h (pow_le_pow_left₀ (by norm_num) he.le k)

private lemma exp_neg_rat_le {a b : ℕ} {C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (h : (1 : ℝ) < C ^ b * (27182818283 / 10000000000 : ℝ) ^ a) :
    Real.exp (-((a : ℝ) / (b : ℝ))) ≤ C := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have he_gt : (27182818283 / 10000000000 : ℝ) ^ a ≤ Real.exp 1 ^ a :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) a
  have h1 : (1 : ℝ) < Real.exp 1 ^ a * C ^ b := by
    have := mul_le_mul_of_nonneg_left he_gt (pow_nonneg hC.le b)
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hC]
  have hpow : (C⁻¹) ^ b < Real.exp ((a : ℝ) / (b : ℝ)) ^ b := by
    rw [← Real.exp_nat_mul]
    have he : (b : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) := mul_div_cancel₀ _ hbR.ne'
    rw [he, show Real.exp (a : ℝ) = Real.exp 1 ^ a by rw [← Real.exp_nat_mul, mul_one]]
    rw [inv_pow]
    exact (inv_lt_iff_one_lt_mul₀ (pow_pos hC b)).mpr h1
  by_contra hlt
  push Not at hlt
  have hle := pow_le_pow_left₀ (Real.exp_pos _).le hlt.le b
  linarith

private lemma log_gt_of_exp_pow_lt {N : ℝ} (hN : 0 < N) {a b : ℕ} (hb : 0 < b)
    (h : Real.exp 1 ^ a < N ^ b) : (a : ℝ) / (b : ℝ) < Real.log N := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hbR]
  have hexp : Real.exp (a : ℝ) < Real.exp (Real.log N * (b : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_one] at h
    rw [Real.exp_mul, Real.exp_log hN, Real.rpow_natCast]
    exact h
  exact Real.exp_lt_exp.mp hexp

private lemma log_lt_of_pow_lt_exp {N : ℝ} (hN : 0 < N) {a b : ℕ} (hb : 0 < b)
    (h : N ^ b < Real.exp 1 ^ a) : Real.log N < (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [lt_div_iff₀ hbR]
  have hexp : Real.exp (Real.log N * (b : ℝ)) < Real.exp (a : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one] at h
    rw [Real.exp_mul, Real.exp_log hN, Real.rpow_natCast]
    exact h
  exact Real.exp_lt_exp.mp hexp

private lemma log_five_gt : (8 / 5 : ℝ) < Real.log 5 := by
  simpa using log_gt_of_exp_pow_lt (N := 5) (by norm_num) (a := 8) (b := 5) (by norm_num)
    (exp1_pow_lt (by norm_num))

private lemma log_five_lt : Real.log 5 < (13 / 8 : ℝ) := by
  simpa using log_lt_of_pow_lt_exp (N := 5) (by norm_num) (a := 13) (b := 8) (by norm_num)
    (exp1_pow_gt (by norm_num))

private lemma log_six_gt : (16 / 9 : ℝ) < Real.log 6 := by
  simpa using log_gt_of_exp_pow_lt (N := 6) (by norm_num) (a := 16) (b := 9) (by norm_num)
    (exp1_pow_lt (by norm_num))

private lemma log_six_lt : Real.log 6 < (9 / 5 : ℝ) := by
  simpa using log_lt_of_pow_lt_exp (N := 6) (by norm_num) (a := 9) (b := 5) (by norm_num)
    (exp1_pow_gt (by norm_num))

private lemma log_seven_gt : (19 / 10 : ℝ) < Real.log 7 := by
  simpa using log_gt_of_exp_pow_lt (N := 7) (by norm_num) (a := 19) (b := 10) (by norm_num)
    (exp1_pow_lt (by norm_num))

private lemma log_seven_lt : Real.log 7 < (2 : ℝ) := by
  simpa using log_lt_of_pow_lt_exp (N := 7) (by norm_num) (a := 2) (b := 1) (by norm_num)
    (exp1_pow_gt (by norm_num))

private lemma log_eight_gt : (2 : ℝ) < Real.log 8 := by
  simpa using log_gt_of_exp_pow_lt (N := 8) (by norm_num) (a := 2) (b := 1) (by norm_num)
    (exp1_pow_lt (by norm_num))

private lemma rpow_neg_rat_le {N C : ℝ} {a b : ℕ} (hN : 0 < N) (hb : 0 < b) (hC : 0 < C)
    (h : (1 : ℝ) ≤ C ^ b * N ^ a) :
    Real.exp (-((a : ℝ) / (b : ℝ)) * Real.log N) ≤ C := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [show -((a : ℝ) / (b : ℝ)) * Real.log N = -((a : ℝ) / (b : ℝ) * Real.log N) by ring,
    Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hC]
  have hpow : (C⁻¹) ^ b ≤ Real.exp ((a : ℝ) / (b : ℝ) * Real.log N) ^ b := by
    rw [← Real.exp_nat_mul]
    have he : (b : ℝ) * ((a : ℝ) / (b : ℝ) * Real.log N) = Real.log N * (a : ℝ) := by
      field_simp [hbR.ne']
    rw [he, Real.exp_mul, Real.exp_log hN, Real.rpow_natCast, inv_pow]
    exact (inv_le_iff_one_le_mul₀ (pow_pos hC b)).mpr (by linarith)
  by_contra hlt
  push Not at hlt
  have hltp := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega : b ≠ 0)
  linarith

private lemma rpow_neg_rat_ge {N C : ℝ} {a b : ℕ} (hN : 0 < N) (hb : 0 < b) (hC : 0 ≤ C)
    (h : C ^ b * N ^ a ≤ 1) :
    C ≤ Real.exp (-((a : ℝ) / (b : ℝ)) * Real.log N) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow : C ^ b ≤ Real.exp (-((a : ℝ) / (b : ℝ)) * Real.log N) ^ b := by
    rw [← Real.exp_nat_mul]
    have he : (b : ℝ) * (-((a : ℝ) / (b : ℝ)) * Real.log N) = -(Real.log N * (a : ℝ)) := by
      field_simp [hbR.ne']
    rw [he, Real.exp_neg, Real.exp_mul, Real.exp_log hN, Real.rpow_natCast, ← one_div]
    exact (le_div_iff₀ (pow_pos hN a)).mpr h
  by_contra hlt
  push Not at hlt
  have hltp := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega : b ≠ 0)
  linarith

/-! ### Part 5: Exact curvature reduction and universal scaled-moment identities -/

private lemma curvature_of_one_sided (S M1 M2 N a u_hi v_lo w_hi : ℝ)
    (hN : 0 < N) (hS : 0 < S) (hM2 : 0 ≤ M2) (ha : 0 < a)
    (hB_hi : (S + 1 / 2) / N ≤ a + (1 / N ^ 2) * u_hi)
    (hM1_nn : 0 ≤ a ^ 2 + (1 / N ^ 2) * v_lo)
    (hM1_lo : a ^ 2 + (1 / N ^ 2) * v_lo ≤ M1 / N)
    (hM2_hi : M2 / N ≤ 2 * a ^ 3 + (1 / N ^ 2) * w_hi)
    (hrem : 0 ≤ -2 * a ^ 4 * u_hi + 4 * a ^ 3 * v_lo - a ^ 2 * w_hi + a ^ 3 / 2 +
      (1 / N ^ 2) * (4 * a ^ 2 * u_hi * v_lo + 2 * a * v_lo ^ 2 - 2 * a ^ 3 * u_hi ^ 2 -
        2 * a * u_hi * w_hi + w_hi / 4) +
      (1 / N ^ 2) ^ 2 * (2 * u_hi * v_lo ^ 2 - u_hi ^ 2 * w_hi)) :
    0 ≤ (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
  set t : ℝ := 1 / N ^ 2
  have ht : 0 < t := by dsimp only [t]; positivity
  set B : ℝ := (S + 1 / 2) / N
  set B_hi : ℝ := a + t * u_hi
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hBhi_pos : 0 < B_hi := lt_of_lt_of_le hB_pos hB_hi
  have hcancel := PowerSumCurvatureRegion.exact_cancellation a t u_hi v_lo w_hi
  have hpos_id : 0 ≤ 2 * B_hi * (a ^ 2 + t * v_lo) ^ 2 -
      (B_hi ^ 2 - t / 4) * (2 * a ^ 3 + t * w_hi) := by
    dsimp only [B_hi]
    have h1 : 0 ≤ t * (-2 * a ^ 4 * u_hi + 4 * a ^ 3 * v_lo - a ^ 2 * w_hi + a ^ 3 / 2 +
        t * (4 * a ^ 2 * u_hi * v_lo + 2 * a * v_lo ^ 2 - 2 * a ^ 3 * u_hi ^ 2 -
          2 * a * u_hi * w_hi + w_hi / 4) +
        t ^ 2 * (2 * u_hi * v_lo ^ 2 - u_hi ^ 2 * w_hi)) := mul_nonneg ht.le hrem
    linarith [hcancel]
  have hdiv := div_nonneg hpos_id hBhi_pos.le
  have hBhi_sub : (B_hi - t / (4 * B_hi)) * (2 * a ^ 3 + t * w_hi) ≤
      2 * (a ^ 2 + t * v_lo) ^ 2 := by
    have heq : (2 * B_hi * (a ^ 2 + t * v_lo) ^ 2 -
        (B_hi ^ 2 - t / 4) * (2 * a ^ 3 + t * w_hi)) / B_hi =
        2 * (a ^ 2 + t * v_lo) ^ 2 - (B_hi - t / (4 * B_hi)) * (2 * a ^ 3 + t * w_hi) := by
      field_simp [hBhi_pos.ne']
    linarith
  have hmono_B : B - t / (4 * B) ≤ B_hi - t / (4 * B_hi) := by
    have hdiff : (B_hi - t / (4 * B_hi)) - (B - t / (4 * B)) =
        (B_hi - B) * (1 + t / (4 * B * B_hi)) := by
      field_simp [hB_pos.ne', hBhi_pos.ne']
      ring
    have hnn : 0 ≤ (B_hi - B) * (1 + t / (4 * B * B_hi)) :=
      mul_nonneg (sub_nonneg.mpr hB_hi) (by positivity)
    linarith
  have hB_sub_nn : 0 ≤ B - t / (4 * B) := by
    have heq : B - t / (4 * B) = S * (1 + S) / (N ^ 2 * B) := by
      dsimp only [B, t]
      field_simp [hN.ne', hB_pos.ne']
      ring
    rw [heq]; positivity
  have hBhi_sub_nn : 0 ≤ B_hi - t / (4 * B_hi) := le_trans hB_sub_nn hmono_B
  have hM2_nn' : 0 ≤ M2 / N := div_nonneg hM2 hN.le
  have hsq : (a ^ 2 + t * v_lo) ^ 2 ≤ (M1 / N) ^ 2 :=
    pow_le_pow_left₀ hM1_nn hM1_lo 2
  have hchain : (B - t / (4 * B)) * (M2 / N) ≤ 2 * (M1 / N) ^ 2 := by
    calc (B - t / (4 * B)) * (M2 / N)
        ≤ (B_hi - t / (4 * B_hi)) * (M2 / N) := mul_le_mul_of_nonneg_right hmono_B hM2_nn'
      _ ≤ (B_hi - t / (4 * B_hi)) * (2 * a ^ 3 + t * w_hi) :=
          mul_le_mul_of_nonneg_left hM2_hi hBhi_sub_nn
      _ ≤ 2 * (a ^ 2 + t * v_lo) ^ 2 := hBhi_sub
      _ ≤ 2 * (M1 / N) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hchain (mul_nonneg (pow_nonneg hN.le 3) hB_pos.le)
  have hLHS : N ^ 3 * B * ((B - t / (4 * B)) * (M2 / N)) = S * (1 + S) * M2 := by
    dsimp only [B, t]
    field_simp [hN.ne', hB_pos.ne']
    ring
  have hRHS : N ^ 3 * B * (2 * (M1 / N) ^ 2) = (1 + 2 * S) * M1 ^ 2 := by
    dsimp only [B]
    field_simp [hN.ne']
    ring
  linarith

private lemma raw_moments_eq (n : ℕ) (x : ℝ) :
    let N : ℝ := (n : ℝ) + 1
    (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N))) =
      ∑ k ∈ Icc 1 n, F x 0 0 1 ((k : ℝ) / N) ∧
    (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k)) =
      ∑ k ∈ Icc 1 n, F x 0 (-1) 0 ((k : ℝ) / N) ∧
    (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2) =
      ∑ k ∈ Icc 1 n, F x 1 0 0 ((k : ℝ) / N) := by
  intro N
  have hN : 0 < N := by positivity
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    dsimp only [F]
    rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
    ring_nf

private lemma moment_uncentered_bound (n : ℕ) (hn : 1 ≤ n) (p A B C : ℝ) (hp : 0 < p)
    (U : ℝ → ℝ)
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1,
      |F (p - 4)
        (p * (p - 1) * (p - 2) * (p - 3) * A)
        (p * (p - 1) * (p - 2) * (p - 3) * B +
          2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * A)
        (p * (p - 1) * (p - 2) * (p - 3) * C +
          ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * B +
          2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
            p * (p - 3) + p * (p - 2) + p * (p - 1)) * A) t| ≤ U t) :
    let N : ℝ := (n : ℝ) + 1
    let s : ℝ := p + 1
    let L : ℝ := Real.log N
    let rho : ℝ := Real.exp ((1 - p) * L)
    let I01 : ℝ := 2 * A / s ^ 3 - B / s ^ 2 + C / s
    let bc : ℝ := rho * (
      -(A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s) +
      (A * L ^ 2 - B * L + C) / 2 -
      (p * A * L ^ 2 - (2 * A + p * B) * L + (B + p * C)) / 12)
    |N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) -
        ((B + p * C) / 12 + bc)| ≤
      1 / (384 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
  intro N s L rho I01 bc
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  let f0 := F p A B C
  let A1 := p * A; let B1 := 2 * A + p * B; let C1 := B + p * C
  let f1 := F (p - 1) A1 B1 C1
  let A2 := (p - 1) * A1; let B2 := 2 * A1 + (p - 1) * B1; let C2 := B1 + (p - 1) * C1
  let f2 := F (p - 2) A2 B2 C2
  let A3 := (p - 2) * A2; let B3 := 2 * A2 + (p - 2) * B2; let C3 := B2 + (p - 2) * C2
  let f3 := F (p - 3) A3 B3 C3
  let A4 := (p - 3) * A3; let B4 := 2 * A3 + (p - 3) * B3; let C4 := B3 + (p - 3) * C3
  let f4 := F (p - 4) A4 B4 C4
  have hf4_eq : ∀ t, f4 t = F (p - 4)
      (p * (p - 1) * (p - 2) * (p - 3) * A)
      (p * (p - 1) * (p - 2) * (p - 3) * B +
        2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * A)
      (p * (p - 1) * (p - 2) * (p - 3) * C +
        ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * B +
        2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
          p * (p - 3) + p * (p - 2) + p * (p - 1)) * A) t := by
    intro t; dsimp only [f4, A4, B4, C4, A3, B3, C3, A2, B2, C2, A1, B1, C1, F]; ring
  have hd0 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f0 (f1 t) t :=
    fun t ht => hasDerivAt_F p A B C (lt_of_lt_of_le hc0 ht.1)
  have hd1 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f1 (f2 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 1) A1 B1 C1 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f2, F]; rw [show p - 1 - 1 = p - 2 by ring]
  have hd2 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f2 (f3 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 2) A2 B2 C2 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f3, F]; rw [show p - 2 - 1 = p - 3 by ring]
  have hd3 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f3 (f4 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 3) A3 B3 C3 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f4, F]; rw [show p - 3 - 1 = p - 4 by ring]
  have hcomp := fourth_composite_uncentered n hn f0 f1 f2 f3 f4 U hd0 hd1 hd2 hd3
    (continuousOn_F (p - 4) A4 B4 C4 hc0) hcU (fun t ht => by rw [hf4_eq]; exact hUb t ht)
  have hint := integral_F_Icc p A B C N hN1 (by linarith)
  have hf01 : f0 1 = C := by dsimp only [f0, F]; simp
  have hf11 : f1 1 = B + p * C := by dsimp only [f1, C1, F]; simp
  have hlc : Real.log (1 / N) = -L := by dsimp only [L]; rw [one_div, Real.log_inv]
  have hN2q : N ^ 2 * Real.exp (-s * L) = rho := by
    have hN2 : N ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN0]; ring
    rw [hN2, ← Real.exp_add]; dsimp only [rho, s]; congr 1; ring
  have hNp : N * (1 / N) ^ p = rho := by
    calc N * (1 / N) ^ p = Real.exp L * Real.exp (-p * L) := by
          rw [Real.exp_log hN0, rpow_inv_eq_exp_neg N p hN0]
      _ = rho := by rw [← Real.exp_add]; dsimp only [rho]; congr 1; ring
  have hcp1 : (1 / N) ^ (p - 1) = rho := by
    rw [rpow_inv_eq_exp_neg N (p - 1) hN0]; dsimp only [rho]; congr 1; ring
  have hf0c : N ^ 2 * (f0 (1 / N) / (2 * N)) = rho * (A * L ^ 2 - B * L + C) / 2 := by
    dsimp only [f0, F]
    have heq : N ^ 2 * ((1 / N) ^ p * (A * Real.log (1 / N) ^ 2 + B * Real.log (1 / N) + C) / (2 * N)) =
        (N * (1 / N) ^ p) * (A * Real.log (1 / N) ^ 2 + B * Real.log (1 / N) + C) / 2 := by
      field_simp [hN0.ne']
    rw [heq, hNp, hlc]; ring
  have hf1c : f1 (1 / N) = rho * (p * A * L ^ 2 - (2 * A + p * B) * L + (B + p * C)) := by
    dsimp only [f1, A1, B1, C1, F]; rw [hcp1, hlc]; ring
  have hmatch :
      N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
          (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
          (f1 1 - f1 (1 / N)) / 12 =
      N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) -
          ((B + p * C) / 12 + bc) := by
    rw [hf01, hf11, hint]
    have h1 : N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (I01 - Real.exp (-s * L) *
          (A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s)) -
        f0 (1 / N) / (2 * N)) =
        N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) +
        (N ^ 2 * Real.exp (-s * L)) *
          (A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s) -
        N ^ 2 * (f0 (1 / N) / (2 * N)) := by
      dsimp only [f0]; ring
    rw [h1, hN2q, hf0c, hf1c]
    dsimp only [bc]
    ring
  dsimp only at hcomp
  rwa [hmatch] at hcomp

private lemma moment_centered_bound (n : ℕ) (hn : 1 ≤ n) (p A B C : ℝ) (hp : 0 < p)
    (U : ℝ → ℝ)
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1,
      |F (p - 4)
        (p * (p - 1) * (p - 2) * (p - 3) * A)
        (p * (p - 1) * (p - 2) * (p - 3) * B +
          2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * A)
        (p * (p - 1) * (p - 2) * (p - 3) * C +
          ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * B +
          2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
            p * (p - 3) + p * (p - 2) + p * (p - 1)) * A) t| ≤ U t) :
    let N : ℝ := (n : ℝ) + 1
    let s : ℝ := p + 1
    let L : ℝ := Real.log N
    let rho : ℝ := Real.exp ((1 - p) * L)
    let I01 : ℝ := 2 * A / s ^ 3 - B / s ^ 2 + C / s
    let bc : ℝ := rho * (
      -(A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s) +
      (A * L ^ 2 - B * L + C) / 2 -
      (p * A * L ^ 2 - (2 * A + p * B) * L + (B + p * C)) / 12)
    let C3_1 : ℝ := p * (p - 1) * (p - 2) * C + (3 * p ^ 2 - 6 * p + 2) * B + (6 * p - 6) * A
    let F3_c_poly : ℝ :=
      (p * (p - 1) * (p - 2) * A) * L ^ 2 -
      (p * (p - 1) * (p - 2) * B + 2 * (3 * p ^ 2 - 6 * p + 2) * A) * L + C3_1
    let b4 : ℝ := -C3_1 / (768 * N ^ 2) + rho * F3_c_poly / 768
    |N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) -
        ((B + p * C) / 12 + bc + b4)| ≤
      1 / (768 * N ^ 2) * ∫ t in (1 / N)..1, U t := by
  intro N s L rho I01 bc C3_1 F3_c_poly b4
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  let f0 := F p A B C
  let A1 := p * A; let B1 := 2 * A + p * B; let C1 := B + p * C
  let f1 := F (p - 1) A1 B1 C1
  let A2 := (p - 1) * A1; let B2 := 2 * A1 + (p - 1) * B1; let C2 := B1 + (p - 1) * C1
  let f2 := F (p - 2) A2 B2 C2
  let A3 := (p - 2) * A2; let B3 := 2 * A2 + (p - 2) * B2; let C3 := B2 + (p - 2) * C2
  let f3 := F (p - 3) A3 B3 C3
  let A4 := (p - 3) * A3; let B4 := 2 * A3 + (p - 3) * B3; let C4 := B3 + (p - 3) * C3
  let f4 := F (p - 4) A4 B4 C4
  have hf4_eq : ∀ t, f4 t = F (p - 4)
      (p * (p - 1) * (p - 2) * (p - 3) * A)
      (p * (p - 1) * (p - 2) * (p - 3) * B +
        2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * A)
      (p * (p - 1) * (p - 2) * (p - 3) * C +
        ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * B +
        2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
          p * (p - 3) + p * (p - 2) + p * (p - 1)) * A) t := by
    intro t; dsimp only [f4, A4, B4, C4, A3, B3, C3, A2, B2, C2, A1, B1, C1, F]; ring
  have hd0 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f0 (f1 t) t :=
    fun t ht => hasDerivAt_F p A B C (lt_of_lt_of_le hc0 ht.1)
  have hd1 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f1 (f2 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 1) A1 B1 C1 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f2, F]; rw [show p - 1 - 1 = p - 2 by ring]
  have hd2 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f2 (f3 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 2) A2 B2 C2 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f3, F]; rw [show p - 2 - 1 = p - 3 by ring]
  have hd3 : ∀ t ∈ Icc (1 / N) 1, HasDerivAt f3 (f4 t) t := fun t ht => by
    have h := hasDerivAt_F (p - 3) A3 B3 C3 (lt_of_lt_of_le hc0 ht.1)
    refine h.congr_deriv ?_; dsimp only [f4, F]; rw [show p - 3 - 1 = p - 4 by ring]
  have hcomp := fourth_composite_centered n hn f0 f1 f2 f3 f4 U hd0 hd1 hd2 hd3
    (continuousOn_F (p - 4) A4 B4 C4 hc0) hcU (fun t ht => by rw [hf4_eq]; exact hUb t ht)
  have hint := integral_F_Icc p A B C N hN1 (by linarith)
  have hf01 : f0 1 = C := by dsimp only [f0, F]; simp
  have hf11 : f1 1 = B + p * C := by dsimp only [f1, C1, F]; simp
  have hf31 : f3 1 = C3_1 := by
    dsimp only [f3, C3, B2, C2, A1, B1, C1, C3_1, F]; simp; ring
  have hlc : Real.log (1 / N) = -L := by dsimp only [L]; rw [one_div, Real.log_inv]
  have hN2q : N ^ 2 * Real.exp (-s * L) = rho := by
    have hN2 : N ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN0]; ring
    rw [hN2, ← Real.exp_add]; dsimp only [rho, s]; congr 1; ring
  have hNp : N * (1 / N) ^ p = rho := by
    calc N * (1 / N) ^ p = Real.exp L * Real.exp (-p * L) := by
          rw [Real.exp_log hN0, rpow_inv_eq_exp_neg N p hN0]
      _ = rho := by rw [← Real.exp_add]; dsimp only [rho]; congr 1; ring
  have hcp1 : (1 / N) ^ (p - 1) = rho := by
    rw [rpow_inv_eq_exp_neg N (p - 1) hN0]; dsimp only [rho]; congr 1; ring
  have hcp3 : (1 / N) ^ (p - 3) / N ^ 2 = rho := by
    rw [rpow_inv_eq_exp_neg N (p - 3) hN0]
    have hN2 : N ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN0]; ring
    rw [hN2, ← Real.exp_sub]; dsimp only [rho]; congr 1; ring
  have hf0c : N ^ 2 * (f0 (1 / N) / (2 * N)) = rho * (A * L ^ 2 - B * L + C) / 2 := by
    dsimp only [f0, F]
    have heq : N ^ 2 * ((1 / N) ^ p * (A * Real.log (1 / N) ^ 2 + B * Real.log (1 / N) + C) / (2 * N)) =
        (N * (1 / N) ^ p) * (A * Real.log (1 / N) ^ 2 + B * Real.log (1 / N) + C) / 2 := by
      field_simp [hN0.ne']
    rw [heq, hNp, hlc]; ring
  have hf1c : f1 (1 / N) = rho * (p * A * L ^ 2 - (2 * A + p * B) * L + (B + p * C)) := by
    dsimp only [f1, A1, B1, C1, F]; rw [hcp1, hlc]; ring
  have hf3c : f3 (1 / N) / (768 * N ^ 2) = rho * F3_c_poly / 768 := by
    have heq : f3 (1 / N) / (768 * N ^ 2) = ((1 / N) ^ (p - 3) / N ^ 2) * F3_c_poly / 768 := by
      dsimp only [f3, A3, B3, C3, A2, B2, C2, A1, B1, C1, F3_c_poly, C3_1, F]
      rw [hlc]
      field_simp [hN0.ne']; ring
    rw [heq, hcp3]
  have hmatch :
      N ^ 2 * ((f0 1 / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
          (∫ t in (1 / N)..1, f0 t) - f0 (1 / N) / (2 * N)) -
          (f1 1 - f1 (1 / N)) / 12 + (f3 1 - f3 (1 / N)) / (768 * N ^ 2) =
      N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) -
          ((B + p * C) / 12 + bc + b4) := by
    rw [hf01, hf11, hf31, hint]
    have h1 : N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N)) / N -
        (I01 - Real.exp (-s * L) *
          (A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s)) -
        f0 (1 / N) / (2 * N)) =
        N ^ 2 * ((C / 2 + ∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) / N - I01) +
        (N ^ 2 * Real.exp (-s * L)) *
          (A * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - B * (L / s + 1 / s ^ 2) + C / s) -
        N ^ 2 * (f0 (1 / N) / (2 * N)) := by
      dsimp only [f0]; ring
    have h3 : (C3_1 - f3 (1 / N)) / (768 * N ^ 2) =
        C3_1 / (768 * N ^ 2) - f3 (1 / N) / (768 * N ^ 2) := by ring
    rw [h1, hN2q, hf0c, hf1c, h3, hf3c]
    dsimp only [bc, b4]
    ring
  dsimp only at hcomp
  rwa [hmatch] at hcomp

/-! ### Part 6: Strip 1 (1 < p ≤ 2, all n ≥ 4) -/

private lemma strip1_bernstein {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    let L0 : ℝ := 8 / 5
    let t0 : ℝ := 1 / 25
    let t1 : ℝ := 1 / 15
    let t2 : ℝ := 1 / 9
    let U : ℝ := 1 / 5
    let V0 : ℝ := 1 / 12
    let p4_bd : ℝ := 2 * (3 - s)
    let H1_lo : ℝ := (3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * L0 +
      s * (s - 3) * (s - 4) / 12 * L0 ^ 2 -
      (2 * p4_bd + 4 * s * (p4_bd * L0 + 2) + s ^ 2 * (p4_bd * L0 ^ 2 + 4 * L0 + 6)) / 384
    let s4_tW : ℝ := (2 * s + s ^ 4 * 6 / 384) * t0 +
      (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * t1 +
      (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * t2
    let s2_tV : ℝ := ((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) * t0 +
      (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * t1
    let rho_q : ℝ := 4 * U * s2_tV + (U + 1 / 4 + t0 * U ^ 2) * s4_tW +
      t0 * 4 * U * V0 * s ^ 2 * s2_tV + 2 * U * (1 / 180)
    0 ≤ H1_lo - rho_q := by
  intro L0 t0 t1 t2 U V0 p4_bd H1_lo s4_tW s2_tV rho_q
  set u : ℝ := s - 2
  set v : ℝ := 3 - s
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : H1_lo - rho_q =
      14782273 / 13500000 * v ^ 5 + 5 * (366971 / 337500) * u * v ^ 4 +
      10 * (89525959 / 90000000) * u ^ 2 * v ^ 3 + 10 * (608479 / 720000) * u ^ 3 * v ^ 2 +
      5 * (59857183 / 90000000) * u ^ 4 * v + 3427721 / 7200000 * u ^ 5 := by
    dsimp only [H1_lo, rho_q, s4_tW, s2_tV, p4_bd, L0, t0, t1, t2, U, V0, u, v]
    ring
  rw [hid]
  positivity

set_option maxHeartbeats 800000 in
private lemma strip1_algebra (p L rho t u v wm : ℝ)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL5 : 8 / 5 ≤ L) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (ht0 : 0 < t) (ht_le : t ≤ 1 / 25) (htL_le : t * L ≤ 1 / 15) (htL2_le : t * L ^ 2 ≤ 1 / 9)
    (hu_bd : |u - (p / 12 + (-rho * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1))))| ≤
      rho * (2 * (3 - (p + 1))) / 384)
    (hv_bd : |v - (-1 / 12 + rho * (((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1)) * L))| ≤
      rho * (2 * (3 - (p + 1)) * L + 2) / 384)
    (hw_bd : |wm - rho * (-2 / (p + 1) ^ 3 + 2 * L * ((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      L ^ 2 * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1)))| ≤
      rho * (2 * (3 - (p + 1)) * L ^ 2 + 4 * L + 6) / 384) :
    0 ≤ (-2 * u + 4 * (p + 1) * v - (p + 1) ^ 2 * wm + (p + 1) / 2) +
      t * (4 * (p + 1) ^ 2 * u * v + 2 * (p + 1) ^ 3 * v ^ 2 - 2 * (p + 1) * u ^ 2 -
        2 * (p + 1) ^ 3 * u * wm + (p + 1) ^ 4 * wm / 4) +
      t ^ 2 * (p + 1) ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) := by
  set s : ℝ := p + 1
  have hs2 : 2 ≤ s := by dsimp only [s]; linarith only [hp1]
  have hs3 : s ≤ 3 := by dsimp only [s]; linarith only [hp2]
  have hL0 : 0 ≤ L := by linarith only [hL5]
  set p4_bd : ℝ := 2 * (3 - s)
  set bc0 : ℝ := -rho * (s - 3) * (s - 4) / (12 * s)
  set bc1 : ℝ := rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L)
  set bc2 : ℝ := rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s))
  -- Bound linear part:
  have hlin_id : -2 * (p / 12 + bc0) + 4 * s * (-1 / 12 + bc1) - s ^ 2 * bc2 + s / 2 =
      1 / 6 + rho * ((3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * L +
        s * (s - 3) * (s - 4) / 12 * L ^ 2) := by
    dsimp only [bc0, bc1, bc2, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
  have hu_le : u - (p / 12 + bc0) ≤ rho * p4_bd / 384 := (abs_le.mp hu_bd).2
  have hv_ge : -(rho * (p4_bd * L + 2) / 384) ≤ v - (-1 / 12 + bc1) := (abs_le.mp hv_bd).1
  have hw_le : wm - bc2 ≤ rho * (p4_bd * L ^ 2 + 4 * L + 6) / 384 := (abs_le.mp hw_bd).2
  set H1 : ℝ := (3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * L +
      s * (s - 3) * (s - 4) / 12 * L ^ 2 -
      (2 * p4_bd + 4 * s * (p4_bd * L + 2) + s ^ 2 * (p4_bd * L ^ 2 + 4 * L + 6)) / 384
  have hlin_lb : 1 / 6 + rho * H1 ≤ -2 * u + 4 * s * v - s ^ 2 * wm + s / 2 := by
    have h1 : (-2 * u + 4 * s * v - s ^ 2 * wm + s / 2) -
        (-2 * (p / 12 + bc0) + 4 * s * (-1 / 12 + bc1) - s ^ 2 * bc2 + s / 2) =
        -2 * (u - (p / 12 + bc0)) + 4 * s * (v - (-1 / 12 + bc1)) - s ^ 2 * (wm - bc2) := by ring
    have h2 : -(rho * (2 * p4_bd + 4 * s * (p4_bd * L + 2) + s ^ 2 * (p4_bd * L ^ 2 + 4 * L + 6)) / 384) ≤
        -2 * (u - (p / 12 + bc0)) + 4 * s * (v - (-1 / 12 + bc1)) - s ^ 2 * (wm - bc2) := by
      have c1 := mul_le_mul_of_nonneg_left hv_ge (show 0 ≤ 4 * s by linarith)
      have c2 := mul_le_mul_of_nonneg_left hw_le (sq_nonneg s)
      linarith
    dsimp only [H1]; linarith [hlin_id]
  -- H1 is increasing in L >= 8/5:
  set H1_lo : ℝ := (3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * (8 / 5) +
      s * (s - 3) * (s - 4) / 12 * (8 / 5) ^ 2 -
      (2 * p4_bd + 4 * s * (p4_bd * (8 / 5) + 2) + s ^ 2 * (p4_bd * (8 / 5) ^ 2 + 4 * (8 / 5) + 6)) / 384
  have hH1_mono : H1_lo ≤ H1 := by
    have hdiff : H1 - H1_lo = (L - 8 / 5) * (
        ((-3 * s ^ 2 + 14 * s - 12) / 6 - (4 * s * p4_bd + 4 * s ^ 2) / 384) +
        (s * (s - 3) * (s - 4) / 12 - s ^ 2 * p4_bd / 384) * (L + 8 / 5)) := by
      dsimp only [H1, H1_lo]; ring
    have hc1 : 0 ≤ (-3 * s ^ 2 + 14 * s - 12) / 6 - (4 * s * p4_bd + 4 * s ^ 2) / 384 := by
      dsimp only [p4_bd]
      have hid : (-3 * s ^ 2 + 14 * s - 12) / 6 - (4 * s * (2 * (3 - s)) + 4 * s ^ 2) / 384 =
          47 / 96 * (s - 2) * (3 - s) + 7 / 12 * (3 - s) + 13 / 32 * (s - 2) := by ring
      have h1 : 0 ≤ s - 2 := sub_nonneg.mpr hs2
      have h2 : 0 ≤ 3 - s := sub_nonneg.mpr hs3
      rw [hid]; positivity
    have hc2 : 0 ≤ s * (s - 3) * (s - 4) / 12 - s ^ 2 * p4_bd / 384 := by
      dsimp only [p4_bd]
      have : s * (s - 3) * (s - 4) / 12 - s ^ 2 * (2 * (3 - s)) / 384 =
          (3 - s) * s * (16 * (4 - s) - s) / 192 := by ring
      rw [this]
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs3) (by linarith only [hs2]))
        (by linarith only [hs3])) (by norm_num)
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (sub_nonneg.mpr hL5) (add_nonneg hc1 (mul_nonneg hc2 (by linarith only [hL5])))
  -- Bound |u|, |v|, |wm|:
  have hbc0_le : 0 ≤ -bc0 ∧ -bc0 ≤ rho / 12 := by
    dsimp only [bc0]
    have h1 : 0 ≤ (3 - s) * (4 - s) := mul_nonneg (by linarith only [hs3]) (by linarith only [hs3])
    have h2 : (3 - s) * (4 - s) ≤ 2 := by nlinarith only [hs2, hs3]
    have h3 : (3 - s) * (4 - s) / (12 * s) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by linarith only [hs2]) (by norm_num)]; nlinarith only [hs2, h2]
    constructor
    · have : -(-rho * (s - 3) * (s - 4) / (12 * s)) = rho * ((3 - s) * (4 - s)) / (12 * s) := by ring
      rw [this]; positivity
    · have : -(-rho * (s - 3) * (s - 4) / (12 * s)) = rho * ((3 - s) * (4 - s) / (12 * s)) := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_left h3 hrho0.le
      linarith only [hmul]
  have hu_abs : |u| ≤ 1 / 5 := by
    rw [abs_le]
    have h1 := abs_le.mp hu_bd
    have h2 : rho * p4_bd / 384 ≤ 1 / 192 := by
      dsimp only [p4_bd]
      have ha : rho * (2 * (3 - s)) ≤ 1 * (2 * (3 - s)) :=
        mul_le_mul_of_nonneg_right hrho1 (by linarith only [hs3])
      linarith only [ha, hs2]
    constructor <;> linarith only [h1.1, h1.2, hbc0_le.1, hbc0_le.2, h2, hp1, hp2, hrho0, hrho1]
  set s2_V1 : ℝ := ((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) +
      (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * L
  have hs2V1_nn : 0 ≤ s2_V1 := by
    dsimp only [s2_V1]
    have h12 : 0 ≤ 12 - s ^ 2 := by nlinarith only [hs2, hs3]
    have h3s : 0 ≤ 3 - s := by linarith only [hs3]
    have h4s : 0 ≤ 4 - s := by linarith only [hs3]
    have hs0 : 0 ≤ s := by linarith only [hs2]
    have hp4b : 0 ≤ p4_bd := by dsimp only [p4_bd]; linarith only [hs3]
    positivity
  have hv_abs : s ^ 2 * |v| ≤ s ^ 2 * (1 / 12) + rho * s2_V1 := by
    have h1 : |v| ≤ 1 / 12 + |bc1| + rho * (p4_bd * L + 2) / 384 := by
      have ha := abs_sub_abs_le_abs_sub v (-1 / 12 + bc1)
      have htri : |-1 / 12 + bc1| ≤ 1 / 12 + |bc1| := by
        have h := abs_add_le (-1 / 12 : ℝ) bc1
        rw [show |(-1 / 12 : ℝ)| = 1 / 12 by norm_num] at h
        exact h
      linarith only [ha, htri, hv_bd]
    have hbc1_abs : s ^ 2 * |bc1| = rho * ((12 - s ^ 2) / 12 + s * (3 - s) * (4 - s) / 12 * L) := by
      dsimp only [bc1]
      have hneg : (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L ≤ 0 := by
        have h1' : 0 ≤ (12 - s ^ 2) / (12 * s ^ 2) := div_nonneg (by nlinarith only [hs2, hs3]) (by positivity)
        have h2' : 0 ≤ (3 - s) * (4 - s) / (12 * s) * L :=
          mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hs3]) (by linarith only [hs3])) (by linarith only [hs2])) hL0
        have heq : (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L =
          -((12 - s ^ 2) / (12 * s ^ 2) + (3 - s) * (4 - s) / (12 * s) * L) := by ring
        linarith only [h1', h2', heq]
      rw [abs_mul, abs_of_pos hrho0, abs_of_nonpos hneg]
      field_simp [show s ≠ 0 by linarith only [hs2]]; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    dsimp only [s2_V1]
    have hring : s ^ 2 * (1 / 12 + |bc1| + rho * (p4_bd * L + 2) / 384) =
        s ^ 2 * (1 / 12) + s ^ 2 * |bc1| + rho * (s ^ 2 * 2 / 384 + s ^ 2 * p4_bd / 384 * L) := by ring
    have hring2 : rho * ((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384 + (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * L) =
        rho * ((12 - s ^ 2) / 12 + s * (3 - s) * (4 - s) / 12 * L) + rho * (s ^ 2 * 2 / 384 + s ^ 2 * p4_bd / 384 * L) := by ring
    linarith only [hmul, hbc1_abs, hring, hring2]
  set s4_W1 : ℝ := (2 * s + s ^ 4 * 6 / 384) +
      (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * L +
      (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * L ^ 2
  have hs4W1_nn : 0 ≤ s4_W1 := by
    dsimp only [s4_W1]
    have h12 : 0 ≤ 12 - s ^ 2 := by nlinarith only [hs2, hs3]
    have h3s : 0 ≤ 3 - s := by linarith only [hs3]
    have h4s : 0 ≤ 4 - s := by linarith only [hs3]
    have hs0 : 0 ≤ s := by linarith only [hs2]
    have hp4b : 0 ≤ p4_bd := by dsimp only [p4_bd]; linarith only [hs3]
    positivity
  have hw_abs : s ^ 4 * |wm| ≤ rho * s4_W1 := by
    have h1 : |wm| ≤ |bc2| + rho * (p4_bd * L ^ 2 + 4 * L + 6) / 384 := by
      have := abs_sub_abs_le_abs_sub wm bc2
      linarith only [this, hw_bd]
    have hbc2_abs : s ^ 4 * |bc2| =
        rho * (2 * s + s ^ 2 * (12 - s ^ 2) / 6 * L + s ^ 3 * (3 - s) * (4 - s) / 12 * L ^ 2) := by
      dsimp only [bc2]
      have hneg : -2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) -
          L ^ 2 * (s - 3) * (s - 4) / (12 * s) ≤ 0 := by
        have h1' : 0 ≤ 2 / s ^ 3 := by positivity
        have h2' : 0 ≤ 2 * L * (12 - s ^ 2) / (12 * s ^ 2) :=
          div_nonneg (mul_nonneg (by linarith only [hL0]) (by nlinarith only [hs2, hs3])) (by positivity)
        have h3' : 0 ≤ L ^ 2 * (3 - s) * (4 - s) / (12 * s) :=
          div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg L) (by linarith only [hs3])) (by linarith only [hs3])) (by linarith only [hs2])
        have heq : -2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) -
            L ^ 2 * (s - 3) * (s - 4) / (12 * s) =
            -(2 / s ^ 3 + 2 * L * (12 - s ^ 2) / (12 * s ^ 2) +
              L ^ 2 * (3 - s) * (4 - s) / (12 * s)) := by ring
        linarith only [h1', h2', h3', heq]
      rw [abs_mul, abs_of_pos hrho0, abs_of_nonpos hneg]
      field_simp [show s ≠ 0 by linarith only [hs2]]; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith only [hs2] : 0 ≤ s) 4)
    dsimp only [s4_W1]
    have hring : s ^ 4 * (|bc2| + rho * (p4_bd * L ^ 2 + 4 * L + 6) / 384) =
        s ^ 4 * |bc2| + rho * (s ^ 4 * 6 / 384 + s ^ 4 * 4 / 384 * L + s ^ 4 * p4_bd / 384 * L ^ 2) := by ring
    have hring2 : rho * ((2 * s + s ^ 4 * 6 / 384) +
          (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * L +
          (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * L ^ 2) =
        rho * (2 * s + s ^ 2 * (12 - s ^ 2) / 6 * L + s ^ 3 * (3 - s) * (4 - s) / 12 * L ^ 2) +
        rho * (s ^ 4 * 6 / 384 + s ^ 4 * 4 / 384 * L + s ^ 4 * p4_bd / 384 * L ^ 2) := by ring
    linarith only [hmul, hbc2_abs, hring, hring2]
  -- Bound the quadratic and cubic terms in t:
  set U : ℝ := 1 / 5
  set V0 : ℝ := 1 / 12
  have hQ_drop : 0 ≤ 2 * s ^ 3 * v ^ 2 := by positivity
  have hquad_bd :
      -(t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm +
          s ^ 4 * wm / 4) + t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm)) ≤
      (t * (4 * s ^ 2 * U * V0 + 2 * s * U ^ 2) + t ^ 2 * s ^ 4 * (2 * U * V0 ^ 2)) +
      rho * (4 * U * (t * s2_V1) + (U + 1 / 4 + t * U ^ 2) * (t * s4_W1) +
        t * 4 * U * V0 * s ^ 2 * (t * s2_V1) + 2 * U * (t ^ 2 * s2_V1 ^ 2)) := by
    have hterm1 : -(4 * s ^ 2 * u * v) ≤ 4 * U * (s ^ 2 * V0 + rho * s2_V1) := by
      have ha1 : |4 * s ^ 2 * u * v| ≤ 4 * U * (s ^ 2 * |v|) := by
        rw [show 4 * s ^ 2 * u * v = (4 * u) * (s ^ 2 * v) by ring,
          abs_mul (4 * u) (s ^ 2 * v), abs_mul 4 u, abs_mul (s ^ 2) v,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg s)]
        have hmul := mul_le_mul_of_nonneg_right hu_abs (mul_nonneg (sq_nonneg s) (abs_nonneg v))
        have hmul4 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4)
        exact hmul4.trans_eq (by dsimp only [U]; ring) |>.trans' (le_of_eq (by ring))
      have hmul2 := mul_le_mul_of_nonneg_left hv_abs (show 0 ≤ 4 * U by norm_num [U])
      linarith only [(abs_le.mp ha1).1, hmul2]
    have hterm2 : 2 * s * u ^ 2 ≤ 2 * s * U ^ 2 := by
      have hu2 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      exact mul_le_mul_of_nonneg_left hu2 (by linarith only [hs2])
    have hterm3 : 2 * s ^ 3 * u * wm - s ^ 4 * wm / 4 ≤ (U + 1 / 4) * (rho * s4_W1) := by
      have h1 : 2 * s ^ 3 * |u| * |wm| ≤ U * (s ^ 4 * |wm|) := by
        have hs_inv : 2 * s ^ 3 * |u| ≤ U * s ^ 4 := by
          have h2u : 2 * |u| ≤ U * s := by
            have hu15 : |u| ≤ 1 / 5 := hu_abs
            dsimp only [U]
            linarith only [hu15, hs2]
          have hmul := mul_le_mul_of_nonneg_right h2u (pow_nonneg (by linarith only [hs2] : 0 ≤ s) 3)
          linarith only [hmul, show (2 * |u|) * s ^ 3 = 2 * s ^ 3 * |u| by ring,
            show (U * s) * s ^ 3 = U * s ^ 4 by ring]
        exact (mul_le_mul_of_nonneg_right hs_inv (abs_nonneg wm)).trans_eq (mul_assoc _ _ _)
      have ha1 : 2 * s ^ 3 * u * wm ≤ 2 * s ^ 3 * |u| * |wm| := by
        have := le_abs_self (2 * s ^ 3 * u * wm)
        rw [abs_mul (2 * s ^ 3 * u) wm, abs_mul (2 * s ^ 3) u, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 3)] at this
        exact this
      have ha2 : -(s ^ 4 * wm / 4) ≤ s ^ 4 * |wm| / 4 := by
        have := neg_le_abs (s ^ 4 * wm / 4)
        rw [abs_div, abs_mul (s ^ 4) wm, abs_of_nonneg (by positivity : 0 ≤ s ^ 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
        exact this
      have hmul := mul_le_mul_of_nonneg_left hw_abs (show 0 ≤ U + 1 / 4 by norm_num [U])
      have hring : (U + 1 / 4) * (s ^ 4 * |wm|) = U * (s ^ 4 * |wm|) + s ^ 4 * |wm| / 4 := by ring
      have hcomb : 2 * s ^ 3 * u * wm - s ^ 4 * wm / 4 ≤ U * (s ^ 4 * |wm|) + s ^ 4 * |wm| / 4 := by
        rw [sub_eq_add_neg]
        exact add_le_add (ha1.trans h1) ha2
      exact hcomb.trans ((le_of_eq hring.symm).trans hmul)
    have hterm4 : -(s ^ 4 * (2 * u * v ^ 2)) ≤
        2 * U * (s ^ 4 * V0 ^ 2 + 2 * rho * s ^ 2 * V0 * s2_V1 + rho * s2_V1 ^ 2) := by
      have ha1 : -(s ^ 4 * (2 * u * v ^ 2)) ≤ 2 * U * (s ^ 2 * |v|) ^ 2 := by
        have h1 : |s ^ 4 * (2 * u * v ^ 2)| ≤ 2 * U * (s ^ 2 * |v|) ^ 2 := by
          rw [show s ^ 4 * (2 * u * v ^ 2) = (2 * u) * (s ^ 2 * v) ^ 2 by ring,
            abs_mul (2 * u) ((s ^ 2 * v) ^ 2), abs_mul 2 u,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (s ^ 2 * v)),
            show (s ^ 2 * v) ^ 2 = (s ^ 2 * |v|) ^ 2 by rw [mul_pow (s ^ 2) v 2, mul_pow (s ^ 2) |v| 2, sq_abs]]
          have hu15 : |u| ≤ 1 / 5 := hu_abs
          exact mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith only [hu15]) (sq_nonneg _)
        exact neg_le.mp ((abs_le.mp h1).1)
      have hsq : (s ^ 2 * |v|) ^ 2 ≤ (s ^ 2 * V0 + rho * s2_V1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sq_nonneg s) (abs_nonneg v)) hv_abs 2
      have hrho2 : rho ^ 2 * s2_V1 ^ 2 ≤ rho * s2_V1 ^ 2 := by
        have hr2 : rho ^ 2 ≤ rho := by nlinarith only [hrho0, hrho1]
        exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg s2_V1)
      have hexp : (s ^ 2 * V0 + rho * s2_V1) ^ 2 ≤
          s ^ 4 * V0 ^ 2 + 2 * rho * s ^ 2 * V0 * s2_V1 + rho * s2_V1 ^ 2 := by
        have hring : (s ^ 2 * V0 + rho * s2_V1) ^ 2 =
            s ^ 4 * V0 ^ 2 + 2 * rho * s ^ 2 * V0 * s2_V1 + rho ^ 2 * s2_V1 ^ 2 := by ring
        linarith only [hring, hrho2]
      have hmul := mul_le_mul_of_nonneg_left (hsq.trans hexp) (show 0 ≤ 2 * U by norm_num [U])
      linarith only [ha1, hmul]
    have hterm5 : s ^ 4 * (u ^ 2 * wm) ≤ U ^ 2 * (rho * s4_W1) := by
      have h1 : s ^ 4 * (u ^ 2 * wm) ≤ u ^ 2 * (s ^ 4 * |wm|) := by
        have := le_abs_self wm
        have hmul := mul_le_mul_of_nonneg_left this (mul_nonneg (pow_nonneg (by linarith only [hs2] : 0 ≤ s) 4) (sq_nonneg u))
        linarith only [hmul, show s ^ 4 * u ^ 2 * wm = s ^ 4 * (u ^ 2 * wm) by ring,
          show s ^ 4 * u ^ 2 * |wm| = u ^ 2 * (s ^ 4 * |wm|) by ring]
      have hu2 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h2 : u ^ 2 * (s ^ 4 * |wm|) ≤ U ^ 2 * (s ^ 4 * |wm|) :=
        mul_le_mul_of_nonneg_right hu2 (mul_nonneg (pow_nonneg (by linarith only [hs2] : 0 ≤ s) 4) (abs_nonneg wm))
      have h3 := mul_le_mul_of_nonneg_left hw_abs (sq_nonneg U)
      linarith only [h1, h2, h3]
    have hsum1 : -(4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 -
        2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) ≤
        4 * U * (s ^ 2 * V0 + rho * s2_V1) + 2 * s * U ^ 2 + (U + 1 / 4) * (rho * s4_W1) := by
      have hlhs : -(4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 -
          2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) =
          -(4 * s ^ 2 * u * v) + 2 * s * u ^ 2 + (2 * s ^ 3 * u * wm - s ^ 4 * wm / 4) - 2 * s ^ 3 * v ^ 2 := by ring
      rw [hlhs]
      have := add_le_add (add_le_add hterm1 hterm2) hterm3
      linarith only [this, hQ_drop]
    have hsum2 : -(s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm)) ≤
        2 * U * (s ^ 4 * V0 ^ 2 + 2 * rho * s ^ 2 * V0 * s2_V1 + rho * s2_V1 ^ 2) +
        U ^ 2 * (rho * s4_W1) := by
      have hlhs : -(s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm)) =
          -(s ^ 4 * (2 * u * v ^ 2)) + s ^ 4 * (u ^ 2 * wm) := by ring
      rw [hlhs]
      exact add_le_add hterm4 hterm5
    have hc1 := mul_le_mul_of_nonneg_left hsum1 ht0.le
    have hc2 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg t)
    have hadd := add_le_add hc1 hc2
    have hring0 : -(t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm +
        s ^ 4 * wm / 4) + t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm)) =
        t * (-(4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4)) +
        t ^ 2 * (-(s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm))) := by ring
    have hring1 : t * (4 * U * (s ^ 2 * V0 + rho * s2_V1) + 2 * s * U ^ 2 + (U + 1 / 4) * (rho * s4_W1)) +
        t ^ 2 * (2 * U * (s ^ 4 * V0 ^ 2 + 2 * rho * s ^ 2 * V0 * s2_V1 + rho * s2_V1 ^ 2) + U ^ 2 * (rho * s4_W1)) =
        (t * (4 * s ^ 2 * U * V0 + 2 * s * U ^ 2) + t ^ 2 * s ^ 4 * (2 * U * V0 ^ 2)) +
        rho * (4 * U * (t * s2_V1) + (U + 1 / 4 + t * U ^ 2) * (t * s4_W1) +
          t * 4 * U * V0 * s ^ 2 * (t * s2_V1) + 2 * U * (t ^ 2 * s2_V1 ^ 2)) := by ring
    rw [hring0, ← hring1]
    exact hadd
  -- Bound non-rho part <= 1/6:
  have hnon_rho : t * (4 * s ^ 2 * U * V0 + 2 * s * U ^ 2) + t ^ 2 * s ^ 4 * (2 * U * V0 ^ 2) ≤ 1 / 6 := by
    have h1 : 4 * s ^ 2 * U * V0 + 2 * s * U ^ 2 ≤ 4 * 3 ^ 2 * U * V0 + 2 * 3 * U ^ 2 := by
      dsimp only [U, V0]; nlinarith only [hs2, hs3]
    have h2 : s ^ 4 * (2 * U * V0 ^ 2) ≤ 3 ^ 4 * (2 * U * V0 ^ 2) := by
      dsimp only [U, V0]
      have : s ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (by linarith only [hs2]) hs3 4
      linarith only [this]
    have h3 : t ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ ht0.le ht_le 2
    dsimp only [U, V0] at h1 h2 ⊢
    nlinarith only [h1, h2, h3, ht0, ht_le]
  -- Bound rho_quad part <= rho_q(s) <= H1_lo:
  set s4_tW_bd : ℝ := (2 * s + s ^ 4 * 6 / 384) * (1 / 25) +
      (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * (1 / 15) +
      (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * (1 / 9)
  set s2_tV_bd : ℝ := ((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) * (1 / 25) +
      (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * (1 / 15)
  have htW_le : t * s4_W1 ≤ s4_tW_bd := by
    dsimp only [s4_W1, s4_tW_bd]
    have h0 : 0 ≤ 2 * s + s ^ 4 * 6 / 384 := by positivity
    have h1 : 0 ≤ s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384 := by
      have : 0 ≤ 12 - s ^ 2 := by nlinarith only [hs2, hs3]
      positivity
    have h2 : 0 ≤ s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384 := by
      have h3s : 0 ≤ 3 - s := by linarith only [hs3]
      have h4s : 0 ≤ 4 - s := by linarith only [hs3]
      have hs0 : 0 ≤ s := by linarith only [hs2]
      have hp4b : 0 ≤ p4_bd := by dsimp only [p4_bd]; linarith only [hs3]
      positivity
    have heq : t * ((2 * s + s ^ 4 * 6 / 384) +
        (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * L +
        (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * L ^ 2) =
        (2 * s + s ^ 4 * 6 / 384) * t +
        (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * (t * L) +
        (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * p4_bd / 384) * (t * L ^ 2) := by ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left ht_le h0,
      mul_le_mul_of_nonneg_left htL_le h1, mul_le_mul_of_nonneg_left htL2_le h2]
  have htV_le : t * s2_V1 ≤ s2_tV_bd := by
    dsimp only [s2_V1, s2_tV_bd]
    have h0 : 0 ≤ (12 - s ^ 2) / 12 + s ^ 2 * 2 / 384 := by
      have : 0 ≤ 12 - s ^ 2 := by nlinarith only [hs2, hs3]
      positivity
    have h1 : 0 ≤ s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384 := by
      have h3s : 0 ≤ 3 - s := by linarith only [hs3]
      have h4s : 0 ≤ 4 - s := by linarith only [hs3]
      have hs0 : 0 ≤ s := by linarith only [hs2]
      have hp4b : 0 ≤ p4_bd := by dsimp only [p4_bd]; linarith only [hs3]
      positivity
    have heq : t * (((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) +
        (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * L) =
        ((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) * t +
        (s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384) * (t * L) := by ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left ht_le h0, mul_le_mul_of_nonneg_left htL_le h1]
  have ht2V1sq : t ^ 2 * s2_V1 ^ 2 ≤ 1 / 180 := by
    have hv0 : (12 - s ^ 2) / 12 + s ^ 2 * 2 / 384 ≤ 1 := by nlinarith only [hs2, hs3]
    have hv1 : s * (3 - s) * (4 - s) / 12 + s ^ 2 * p4_bd / 384 ≤ 1 / 2 := by
      dsimp only [p4_bd]
      have h1 : s * (3 - s) * (4 - s) ≤ 4 := by
        have hid : 4 - s * (3 - s) * (4 - s) = (s - 2) * ((s - 2) * (3 - s) + 4) := by ring
        have hnn : 0 ≤ (s - 2) * ((s - 2) * (3 - s) + 4) :=
          mul_nonneg (by linarith only [hs2]) (add_nonneg (mul_nonneg (by linarith only [hs2]) (by linarith only [hs3])) (by norm_num))
        linarith only [hid, hnn]
      nlinarith only [h1, hs2, hs3]
    have hle : s2_V1 ≤ 1 + L / 2 := by
      dsimp only [s2_V1]
      have hmul := mul_le_mul_of_nonneg_right hv1 hL0
      linarith only [hv0, hmul]
    have hsq : s2_V1 ^ 2 ≤ (1 + L / 2) ^ 2 := pow_le_pow_left₀ hs2V1_nn hle 2
    have hmul : t ^ 2 * s2_V1 ^ 2 ≤ t * (t + t * L + t * L ^ 2 / 4) := by
      have : t ^ 2 * (1 + L / 2) ^ 2 = t * (t + t * L + t * L ^ 2 / 4) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
    have hbr : t + t * L + t * L ^ 2 / 4 ≤ 1 / 25 + 1 / 15 + (1 / 9) / 4 := by
      linarith only [ht_le, htL_le, htL2_le]
    have hbr_nn : 0 ≤ t + t * L + t * L ^ 2 / 4 := by positivity
    have hprod := mul_le_mul ht_le hbr hbr_nn (by norm_num)
    linarith only [hmul, hprod]
  have hrho_q_le :
      4 * U * (t * s2_V1) + (U + 1 / 4 + t * U ^ 2) * (t * s4_W1) +
        t * 4 * U * V0 * s ^ 2 * (t * s2_V1) + 2 * U * (t ^ 2 * s2_V1 ^ 2) ≤
      4 * U * s2_tV_bd + (U + 1 / 4 + (1 / 25) * U ^ 2) * s4_tW_bd +
        (1 / 25) * 4 * U * V0 * s ^ 2 * s2_tV_bd + 2 * U * (1 / 180) := by
    have h1 : 4 * U * (t * s2_V1) ≤ 4 * U * s2_tV_bd :=
      mul_le_mul_of_nonneg_left htV_le (by norm_num [U])
    have h2 : (U + 1 / 4 + t * U ^ 2) * (t * s4_W1) ≤ (U + 1 / 4 + (1 / 25) * U ^ 2) * s4_tW_bd :=
      mul_le_mul (by dsimp only [U]; linarith only [ht_le]) htW_le (mul_nonneg ht0.le hs4W1_nn) (by norm_num [U])
    have h3 : t * 4 * U * V0 * s ^ 2 * (t * s2_V1) ≤ (1 / 25) * 4 * U * V0 * s ^ 2 * s2_tV_bd := by
      have ha : t * 4 * U * V0 * s ^ 2 ≤ (1 / 25) * 4 * U * V0 * s ^ 2 := by
        dsimp only [U, V0]; nlinarith only [ht_le, sq_nonneg s]
      exact mul_le_mul ha htV_le (mul_nonneg ht0.le hs2V1_nn) (by positivity)
    have h4 : 2 * U * (t ^ 2 * s2_V1 ^ 2) ≤ 2 * U * (1 / 180) :=
      mul_le_mul_of_nonneg_left ht2V1sq (by norm_num [U])
    exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hbern := strip1_bernstein hs2 hs3
  have hrho_pos : 0 ≤ rho * (H1 -
      (4 * U * (t * s2_V1) + (U + 1 / 4 + t * U ^ 2) * (t * s4_W1) +
        t * 4 * U * V0 * s ^ 2 * (t * s2_V1) + 2 * U * (t ^ 2 * s2_V1 ^ 2))) :=
    mul_nonneg hrho0.le (by
      have hH1_eq : H1_lo - (4 * U * s2_tV_bd + (U + 1 / 4 + (1 / 25) * U ^ 2) * s4_tW_bd +
          (1 / 25) * 4 * U * V0 * s ^ 2 * s2_tV_bd + 2 * U * (1 / 180)) =
          ((3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * (8 / 5) +
            s * (s - 3) * (s - 4) / 12 * (8 / 5) ^ 2 -
            (2 * (2 * (3 - s)) + 4 * s * (2 * (3 - s) * (8 / 5) + 2) +
              s ^ 2 * (2 * (3 - s) * (8 / 5) ^ 2 + 4 * (8 / 5) + 6)) / 384) -
          (4 * (1 / 5) * (((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) * (1 / 25) +
              (s * (3 - s) * (4 - s) / 12 + s ^ 2 * (2 * (3 - s)) / 384) * (1 / 15)) +
            (1 / 5 + 1 / 4 + (1 / 25) * (1 / 5) ^ 2) *
              ((2 * s + s ^ 4 * 6 / 384) * (1 / 25) +
                (s ^ 2 * (12 - s ^ 2) / 6 + s ^ 4 * 4 / 384) * (1 / 15) +
                (s ^ 3 * (3 - s) * (4 - s) / 12 + s ^ 4 * (2 * (3 - s)) / 384) * (1 / 9)) +
            (1 / 25) * 4 * (1 / 5) * (1 / 12) * s ^ 2 *
              (((12 - s ^ 2) / 12 + s ^ 2 * 2 / 384) * (1 / 25) +
                (s * (3 - s) * (4 - s) / 12 + s ^ 2 * (2 * (3 - s)) / 384) * (1 / 15)) +
            2 * (1 / 5) * (1 / 180)) := rfl
      linarith only [hH1_mono, hrho_q_le, hbern, hH1_eq])
  linarith only [hlin_lb, hquad_bd, hnon_rho, hrho_pos]

set_option maxHeartbeats 1200000 in
private lemma strip1_main (n : ℕ) (hn : 4 ≤ n) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  set s : ℝ := p + 1
  set a : ℝ := 1 / s
  set t : ℝ := 1 / N ^ 2
  set rho : ℝ := Real.exp ((1 - p) * L)
  set M1 : ℝ := ∑ k ∈ Icc 1 n, w k * g k
  set M2 : ℝ := ∑ k ∈ Icc 1 n, w k * g k ^ 2
  have hn1 : 1 ≤ n := by omega
  have hN5 : 5 ≤ N := by dsimp only [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hs2 : 2 ≤ s := by dsimp only [s]; linarith
  have hs3 : s ≤ 3 := by dsimp only [s]; linarith
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have hL5 : 8 / 5 ≤ L := by
    have := Real.log_le_log (by norm_num) hN5; linarith [log_five_gt]
  have hL0 : 0 ≤ L := by linarith
  have hrho0 : 0 < rho := Real.exp_pos _
  have hrho1 : rho ≤ 1 := by
    dsimp only [rho]; rw [Real.exp_le_one_iff]; nlinarith
  have ht_eq : t = Real.exp (-2 * L) := by
    dsimp only [t, L]
    rw [show (-2 : ℝ) * Real.log N = -(Real.log N * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.exp_neg,
      Real.exp_mul, Real.exp_log hN0, Real.rpow_natCast, one_div]
  have ht_le : t ≤ 1 / 25 := by
    dsimp only [t]; rw [div_le_div_iff₀ (pow_pos hN0 2) (by norm_num)]; nlinarith
  have htL_le : t * L ≤ 1 / 15 := by
    rw [ht_eq, mul_comm]
    have h1 := pow_mul_exp_neg_le (α := 2) (L := L) (L0 := 8 / 5) (by norm_num) 1 (by norm_num) hL5
    dsimp only at h1
    have hmax : max (8 / 5 : ℝ) ((1 : ℕ) / (2 : ℝ)) = 8 / 5 := by norm_num
    rw [hmax, pow_one] at h1
    have he : Real.exp (-((16 : ℕ) / (5 : ℕ) : ℝ)) ≤ 5 / 120 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    have h16 : -(2 : ℝ) * (8 / 5 : ℝ) = -((16 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
    rw [h16] at h1
    nlinarith
  have htL2_le : t * L ^ 2 ≤ 1 / 9 := by
    rw [ht_eq, mul_comm]
    have h1 := pow_mul_exp_neg_le (α := 2) (L := L) (L0 := 8 / 5) (by norm_num) 2 (by norm_num) hL5
    dsimp only at h1
    have hmax : max (8 / 5 : ℝ) ((2 : ℕ) / (2 : ℝ)) = 8 / 5 := by norm_num
    rw [hmax] at h1
    have he : Real.exp (-((16 : ℕ) / (5 : ℕ) : ℝ)) ≤ 5 / 120 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    have h16 : -(2 : ℝ) * (8 / 5 : ℝ) = -((16 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
    rw [h16] at h1
    nlinarith
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hM2_nn : 0 ≤ M2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  -- Exact coefficient bounds on p in [1, 2]:
  have hp4_abs : |p * (p - 1) * (p - 2) * (p - 3)| ≤ 2 * (3 - s) := by
    have h1 : p * (p - 1) * (p - 2) * (p - 3) = (3 - s) * (p * (p - 1) * (3 - p)) := by
      dsimp only [s]; ring
    have hnn : 0 ≤ p * (p - 1) * (3 - p) := by
      have : 0 ≤ p * (p - 1) := by nlinarith
      nlinarith
    have hle : p * (p - 1) * (3 - p) ≤ 2 := by
      have hid : 2 - p * (p - 1) * (3 - p) = p * (p - 2) ^ 2 + (2 - p) := by ring
      nlinarith [sq_nonneg (p - 2)]
    rw [h1, abs_of_nonneg (mul_nonneg (by linarith) hnn)]
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 3 - s by linarith)]
  have hp4p_abs : |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ 2 := by
    have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) =
        4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by ring
    rw [heq, abs_le]
    constructor
    · have : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 2 =
          (2 - p) * (4 * (p - 1) * (2 - p) + 2 * (p - 1) + 4 * (2 - p)) := by ring
      have hnn : 0 ≤ 4 * (p - 1) * (2 - p) + 2 * (p - 1) + 4 * (2 - p) := by nlinarith
      linarith [mul_nonneg (show 0 ≤ 2 - p by linarith) hnn]
    · have : 2 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          (p - 1) * (4 * (p - 1) * (2 - p) + 4 * (p - 1) + 2 * (2 - p)) := by ring
      have hnn : 0 ≤ 4 * (p - 1) * (2 - p) + 4 * (p - 1) + 2 * (2 - p) := by nlinarith
      linarith [mul_nonneg (show 0 ≤ p - 1 by linarith) hnn]
  have hp4pp_abs : |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 6 := by
    have heq : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) = 12 * p ^ 2 - 36 * p + 22 := by ring
    rw [heq, abs_le]
    constructor <;> nlinarith [sq_nonneg (p - 3 / 2)]
  -- J_j upper bounds on p in [1, 2] (r = 3 - p >= 1):
  obtain ⟨hJ0, hJ1, hJ2⟩ := integral_J_exact p N hN1 (by linarith)
  have hNr_eq : Real.exp ((3 - p) * L) / N ^ 2 = rho := by
    have hN2 : N ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN0]; ring
    rw [hN2, ← Real.exp_sub]; dsimp only [rho]; congr 1; ring
  have hNr_ge1 : 1 ≤ Real.exp ((3 - p) * L) := by
    rw [Real.one_le_exp_iff]; nlinarith
  have hr_ge1 : 1 ≤ 3 - p := by linarith
  have hJ0_bd : (∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2 ≤ rho := by
    rw [hJ0, ← hNr_eq]
    have h1 : (Real.exp ((3 - p) * L) - 1) / (3 - p) ≤ Real.exp ((3 - p) * L) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact div_le_div_of_nonneg_right h1 (sq_nonneg N)
  have hJ1_bd : (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2 ≤ rho * L := by
    rw [hJ1, ← hNr_eq, div_mul_eq_mul_div]
    have h1 : (Real.exp ((3 - p) * L) * ((3 - p) * L - 1) + 1) / (3 - p) ^ 2 ≤
        Real.exp ((3 - p) * L) * L := by
      rw [div_le_iff₀ (by positivity)]
      have : Real.exp ((3 - p) * L) * L * (3 - p) ^ 2 -
          (Real.exp ((3 - p) * L) * ((3 - p) * L - 1) + 1) =
          Real.exp ((3 - p) * L) * L * (3 - p) * (2 - p) + (Real.exp ((3 - p) * L) - 1) := by ring
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos ((3 - p) * L)).le hL0)
        (mul_nonneg (show 0 ≤ 3 - p by linarith) (show 0 ≤ 2 - p by linarith))]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg N)
  have hJ2_bd : (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) / N ^ 2 ≤ rho * L ^ 2 := by
    rw [hJ2, ← hNr_eq, div_mul_eq_mul_div]
    have h1 : (Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2) - 2) / (3 - p) ^ 3 ≤
        Real.exp ((3 - p) * L) * L ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hrL : 1 ≤ (3 - p) * L := by nlinarith
      have hsub : (3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2 ≤ (3 - p) ^ 2 * L ^ 2 := by linarith
      have h2 : Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2) - 2 ≤
          Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2) := by
        nlinarith [Real.exp_pos ((3 - p) * L)]
      have h3 : (3 - p) ^ 2 ≤ (3 - p) ^ 3 := by nlinarith
      nlinarith [mul_nonneg (Real.exp_pos ((3 - p) * L)).le (sq_nonneg L)]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg N)
  -- Apply uncentered 4th-order Euler-Maclaurin to f0, f1, f2:
  obtain ⟨hS_eq, hM1_eq, hM2_eq⟩ := raw_moments_eq n p
  set u : ℝ := N ^ 2 * ((S + 1 / 2) / N - a)
  set v : ℝ := N ^ 2 * (M1 / N - a ^ 2)
  set wm : ℝ := N ^ 2 * (M2 / N - 2 * a ^ 3)
  set p4_bd : ℝ := 2 * (3 - s)
  have hp4_bd0 : 0 ≤ p4_bd := by dsimp only [p4_bd]; linarith
  have hbc0_eq :
      rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 1 / s) +
        (0 * L ^ 2 - 0 * L + 1) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * 0) * L + (0 + p * 1)) / 12) =
      -rho * (s - 3) * (s - 4) / (12 * s) := by
    dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
  have hbc1_eq :
      rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
        (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + ((-1) + p * 0)) / 12) =
      rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) := by
    dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
  have hbc2_eq :
      rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
        (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) =
      rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s)) := by
    dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
  set bc0 : ℝ := -rho * (s - 3) * (s - 4) / (12 * s)
  set bc1 : ℝ := rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L)
  set bc2 : ℝ := rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s))
  have hu_bd : |u - (p / 12 + bc0)| ≤ rho * p4_bd / 384 := by
    have h := moment_uncentered_bound n hn1 p 0 0 1 (by linarith)
      (fun t => p4_bd * t ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        dsimp only [F]
        simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right hp4_abs (Real.rpow_pos_of_pos ht0 _).le)
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hu_eq : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, F p 0 0 1 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - 0 / s ^ 2 + 1 / s)) = u := by
      dsimp only [u, a, S]; rw [← hS_eq]; ring
    have hsub_eq : (0 + p * 1) / 12 +
        rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 1 / s) +
          (0 * L ^ 2 - 0 * L + 1) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * 0) * L + (0 + p * 1)) / 12) =
        p / 12 + bc0 := by rw [hbc0_eq]; ring
    rw [hu_eq, hsub_eq] at h
    have hrhs : 1 / (384 * N ^ 2) * (p4_bd * ∫ t in (1 / N)..1, t ^ (p - 4)) ≤ rho * p4_bd / 384 := by
      have : 1 / (384 * N ^ 2) * (p4_bd * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          p4_bd / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hJ0_bd (show 0 ≤ p4_bd / 384 by positivity)]
    exact h.trans hrhs
  have hv_bd : |v - (-1 / 12 + bc1)| ≤ rho * (p4_bd * L + 2) / 384 := by
    have h := moment_uncentered_bound n hn1 p 0 (-1) 0 (by linarith)
      (fun t => p4_bd * (t ^ (p - 4) * (-Real.log t)) + 2 * t ^ (p - 4))
      ((continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg)).add
        (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)))
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
        dsimp only [F]
        simp only [mul_zero, zero_mul, zero_add, add_zero]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        have htri : |p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t +
            ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1)| ≤
            p4_bd * (-Real.log t) + 2 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [show p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t =
                p * (p - 1) * (p - 2) * (p - 3) * (-Real.log t) by ring,
              abs_mul, abs_of_nonneg hlog]
            exact mul_le_mul_of_nonneg_right hp4_abs hlog
          · rw [mul_neg_one, abs_neg]; exact hp4p_abs
        have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos ht0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    have hi1 : IntervalIntegrable (fun t => t ^ (p - 4) * (-Real.log t)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
    have hi0 : IntervalIntegrable (fun t => t ^ (p - 4)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
    rw [intervalIntegral.integral_add (hi1.const_mul p4_bd) (hi0.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have hv_eq : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 0 (-1) 0 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - (-1) / s ^ 2 + 0 / s)) = v := by
      dsimp only [v, a, M1]; rw [← hM1_eq, one_div_pow]; ring
    have hsub_eq : (-1 + p * 0) / 12 +
        rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
          (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + (-1 + p * 0)) / 12) =
        -1 / 12 + bc1 := by rw [hbc1_eq]; ring
    rw [hv_eq, hsub_eq] at h
    have hrhs : 1 / (384 * N ^ 2) * (p4_bd * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
        2 * ∫ t in (1 / N)..1, t ^ (p - 4)) ≤ rho * (p4_bd * L + 2) / 384 := by
      have : 1 / (384 * N ^ 2) * (p4_bd * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
          2 * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          p4_bd / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2) +
          2 / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [this]
      linarith only [mul_le_mul_of_nonneg_left hJ1_bd (show 0 ≤ p4_bd / 384 by positivity), hJ0_bd]
    exact h.trans hrhs
  have hw_bd : |wm - bc2| ≤ rho * (p4_bd * L ^ 2 + 4 * L + 6) / 384 := by
    have h := moment_uncentered_bound n hn1 p 1 0 0 (by linarith)
      (fun t => p4_bd * (t ^ (p - 4) * (Real.log t) ^ 2) +
        4 * (t ^ (p - 4) * (-Real.log t)) + 6 * t ^ (p - 4))
      (((continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2))).add
        (continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg))).add
        (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)))
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
        dsimp only [F]
        simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        have htri : |p * (p - 1) * (p - 2) * (p - 3) * Real.log t ^ 2 +
            2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log t +
            2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
              p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤
            p4_bd * Real.log t ^ 2 + 4 * (-Real.log t) + 6 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hp4pp_abs)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log t))]
            exact mul_le_mul_of_nonneg_right hp4_abs (sq_nonneg _)
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              show |Real.log t| = -Real.log t by rw [abs_of_nonpos (Real.log_nonpos ht0.le ht.2)]]
            nlinarith [hp4p_abs, hlog]
        have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos ht0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    have hi2 : IntervalIntegrable (fun t => t ^ (p - 4) * (Real.log t) ^ 2) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
    have hi1 : IntervalIntegrable (fun t => t ^ (p - 4) * (-Real.log t)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
    have hi0 : IntervalIntegrable (fun t => t ^ (p - 4)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
    rw [intervalIntegral.integral_add ((hi2.const_mul p4_bd).add (hi1.const_mul 4)) (hi0.const_mul 6),
      intervalIntegral.integral_add (hi2.const_mul p4_bd) (hi1.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    have hw_eq : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 1 0 0 ((k : ℝ) / N)) / N -
        (2 * 1 / s ^ 3 - 0 / s ^ 2 + 0 / s)) = wm := by
      dsimp only [wm, a, M2]; rw [← hM2_eq, one_div_pow]; ring
    have hsub_eq : (0 + p * 0) / 12 +
        rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
          (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) =
        bc2 := by rw [hbc2_eq]; ring
    rw [hw_eq, hsub_eq] at h
    have hrhs : 1 / (384 * N ^ 2) * (p4_bd * (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) +
        4 * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
        6 * ∫ t in (1 / N)..1, t ^ (p - 4)) ≤ rho * (p4_bd * L ^ 2 + 4 * L + 6) / 384 := by
      have : 1 / (384 * N ^ 2) * (p4_bd * (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) +
          4 * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
          6 * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          p4_bd / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) / N ^ 2) +
          4 / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2) +
          6 / 384 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [this]
      linarith only [mul_le_mul_of_nonneg_left hJ2_bd (show 0 ≤ p4_bd / 384 by positivity), hJ1_bd, hJ0_bd]
    exact h.trans hrhs
  -- Now prove rem_poly(a, t, u, v, wm) >= 0 via s^4 scaling and strip1_bernstein!
  have hM1_nn : 0 ≤ a ^ 2 + t * v := by
    dsimp only [v, t]; field_simp [hN0.ne']
    have : 0 ≤ M1 := Finset.sum_nonneg (fun k hk => mul_nonneg (Real.exp_pos _).le (by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hkn : (k : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ n)
      exact sub_nonneg.mpr (Real.log_le_log (by linarith) hkn)))
    have : 0 ≤ M1 / N := div_nonneg this hN0.le
    linarith [show a ^ 2 + 1 / N ^ 2 * (N ^ 2 * (M1 / N - a ^ 2)) = M1 / N by field_simp [hN0.ne']; ring]
  refine curvature_of_one_sided S M1 M2 N a u v wm hN0 hS_pos hM2_nn ha0
    (by dsimp only [u, t]; field_simp [hN0.ne']; ring_nf; rfl)
    hM1_nn
    (by dsimp only [v, t]; field_simp [hN0.ne']; ring_nf; rfl)
    (by dsimp only [wm, t]; field_simp [hN0.ne']; ring_nf; rfl)
    ?_
  -- Multiply goal by s^4 > 0:
  suffices hs4 : 0 ≤ s ^ 4 * (-2 * a ^ 4 * u + 4 * a ^ 3 * v - a ^ 2 * wm + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u * v + 2 * a * v ^ 2 - 2 * a ^ 3 * u ^ 2 - 2 * a * u * wm + wm / 4) +
      t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * wm)) by
    exact nonneg_of_mul_nonneg_right hs4 (pow_pos (by linarith) 4)
  have hs4_eq : s ^ 4 * (-2 * a ^ 4 * u + 4 * a ^ 3 * v - a ^ 2 * wm + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u * v + 2 * a * v ^ 2 - 2 * a ^ 3 * u ^ 2 - 2 * a * u * wm + wm / 4) +
      t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * wm)) =
      (-2 * u + 4 * s * v - s ^ 2 * wm + s / 2) +
      t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) +
      t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) := by
    dsimp only [a]; field_simp [show s ≠ 0 by linarith]
  rw [hs4_eq]
  exact strip1_algebra p L rho t u v wm hp1 hp2 hL5 hrho0 hrho1 ht0 ht_le htL_le htL2_le hu_bd hv_bd hw_bd

/-! ### Part 7: Strip 2 (2 ≤ p ≤ 3, all n ≥ 4) -/

set_option maxHeartbeats 1200000 in
private lemma strip2_algebra (p p0 p1 r0 r1 r2 r3 rm t0 p4_b p4p_b p4pp_b c30_b c31_b : ℝ)
    (hp0_ge : 2 ≤ p0) (hp1_le : p1 ≤ 3) (hp_lo : p0 ≤ p) (hp_hi : p ≤ p1)
    (hr0_0 : 0 ≤ r0) (hr1_0 : 0 ≤ r1) (hr2_0 : 0 ≤ r2) (hr3_0 : 0 ≤ r3) (hrm_0 : 0 ≤ rm)
    (ht0_0 : 0 < t0) (hp4_0 : 0 ≤ p4_b) (hp4p_0 : 0 ≤ p4p_b) (hp4pp_0 : 0 ≤ p4pp_b)
    (hc30_0 : 0 ≤ c30_b) (hc31_0 : 0 ≤ c31_b)
    (L rho t u v wm : ℝ)
    (hL5 : 8 / 5 ≤ L) (hrho0 : 0 < rho) (ht0_pos : 0 < t) (ht_le : t ≤ t0)
    (hrho_0 : rho ≤ r0) (hrho_1 : rho * L ≤ r1) (hrho_m : rho * (L - 6 / 5) ^ 2 ≤ rm)
    (hc30_bd : p * (p - 1) * (p - 2) ≤ c30_b)
    (hc31_bd : 3 * p ^ 2 - 6 * p + 2 ≤ c31_b)
    (use_inv_r : Bool)
    (hinv_ok : use_inv_r = true → p1 ≤ 5 / 2 ∧ 2 ≤ L)
    (bc_lb : ℝ)
    (hbc_lb : bc_lb ≤ rho *
      ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
        (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2))
    (use_short_f32 : Bool)
    (hshort_ok : use_short_f32 = true → 5 / 2 ≤ p0 ∧ L ≤ 9 / 5)
    (use_tight_q : Bool)
    (htight_ok : use_tight_q = true → 11 / 4 ≤ p0 ∧ L ≤ 9 / 5)
    (U_bd V_bd W_neg v_min t_gain : ℝ)
    (hU_ok : p1 / 12 + r0 / 144 + c30_b * r0 / 768 +
      (if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768) ≤ U_bd)
    (hU_nn : 0 ≤ p0 / 12 - c30_b * t0 / 768 -
      (if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768))
    (hV_ok : 1 / 12 + r0 / 36 + c31_b * r0 / 768 +
      (if use_tight_q then 6 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
        else (p4_b * r2 / 2 + p4p_b * r1) / 768) ≤ V_bd)
    (hWneg_ok : (2 / (p0 + 1) ^ 3) * r0 +
      (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 +
      12 * t0 / 768 + 2 * c31_b * r1 / 768 +
      (if use_tight_q then 22 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768
        else (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768) ≤ W_neg)
    (hv_min_nn : 0 ≤ v_min)
    (hv_min_ok : v_min ≤ 1 / 12 - (r0 / 48 + r1 / 48 + c31_b * t0 / 768 + c30_b * r1 / 768 +
      (if use_tight_q then 6 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
        else (p4_b * r2 / 2 + p4p_b * r1) / 768)))
    (hCw_ok : 2 * U_bd / (p0 + 1) + t0 * U_bd ^ 2 ≤ 1 / 4)
    (ht_gain_nn : 0 ≤ t_gain)
    (ht_gain_le : t_gain ≤ t)
    (hu_bd : |u - (p / 12 + (-rho * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1))) +
      (-(p * (p - 1) * (p - 2)) * t / 768 + rho * (p * (p - 1) * (p - 2)) / 768))| ≤
      (if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768))
    (hv_bd : |v - (-1 / 12 + rho * (((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1)) * L) +
      (-(-(3 * p ^ 2 - 6 * p + 2)) * t / 768 + rho * (p * (p - 1) * (p - 2) * L + -(3 * p ^ 2 - 6 * p + 2)) / 768))| ≤
      (if use_tight_q then 6 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
        else (p4_b * r2 / 2 + p4p_b * r1) / 768))
    (hw_bd : |wm - (rho * (-2 / (p + 1) ^ 3 + 2 * L * ((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      L ^ 2 * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1))) +
      (-(6 * p - 6) * t / 768 + rho * (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) / 768))| ≤
      (if use_tight_q then 22 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768
        else (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768))
    (hnum :
      let s0 := p0 + 1
      let s1 := p1 + 1
      let b4_err := (2 * c30_b * r0 + 4 * s1 * c31_b * r0 +
        if use_short_f32 then 0 else s1 ^ 2 * (6 * rm)) / 768
      let r4_err := (if use_tight_q then
          (2 * p4_b * r1 + 4 * s1 * 6 * r1 + s1 ^ 2 * 22 * r1) / 768
        else if use_inv_r then
          (1 / (3 - p1)) * (2 * p4_b * r0 + 4 * s1 * (p4_b * r1 + p4p_b * r0) +
            s1 ^ 2 * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0)) / 768
        else
          (2 * p4_b * r1 + 4 * s1 * (p4_b * r2 / 2 + p4p_b * r1) +
            s1 ^ 2 * (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1)) / 768)
      let quad_ub :=
        t0 * (4 * s1 ^ 2 * U_bd * V_bd + 2 * s1 * U_bd ^ 2 - 2 * s0 ^ 3 * v_min ^ 2 +
          s1 ^ 4 * W_neg / 4)
      let b4_gain := s0 ^ 2 * t_gain * (6 * p0 - 6) / 768
      0 ≤ 1 / 6 + bc_lb - b4_err + b4_gain - r4_err - quad_ub) :
    0 ≤ (-2 * u + 4 * (p + 1) * v - (p + 1) ^ 2 * wm + (p + 1) / 2) +
      t * (4 * (p + 1) ^ 2 * u * v + 2 * (p + 1) ^ 3 * v ^ 2 - 2 * (p + 1) * u ^ 2 -
        2 * (p + 1) ^ 3 * u * wm + (p + 1) ^ 4 * wm / 4) +
      t ^ 2 * (p + 1) ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) := by
  set s : ℝ := p + 1
  have hs3 : 3 ≤ s := by dsimp only [s]; linarith only [hp0_ge, hp_lo]
  have hs4 : s ≤ 4 := by dsimp only [s]; linarith only [hp_hi, hp1_le]
  have hs0_le : p0 + 1 ≤ s := by dsimp only [s]; linarith only [hp_lo]
  have hs_le1 : s ≤ p1 + 1 := by dsimp only [s]; linarith only [hp_hi]
  have hL0 : 0 ≤ L := by linarith only [hL5]
  set bc0 : ℝ := -rho * (s - 3) * (s - 4) / (12 * s)
  set bc1 : ℝ := rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L)
  set bc2 : ℝ := rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s))
  set C30 : ℝ := p * (p - 1) * (p - 2)
  set C31 : ℝ := -(3 * p ^ 2 - 6 * p + 2)
  set C32 : ℝ := 6 * p - 6
  set b4_0 : ℝ := -C30 * t / 768 + rho * C30 / 768
  set b4_1 : ℝ := -C31 * t / 768 + rho * (C30 * L + C31) / 768
  set F3_2_poly : ℝ := C30 * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + C32
  set b4_2 : ℝ := -C32 * t / 768 + rho * F3_2_poly / 768
  set e0_bd : ℝ := if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768
  set e1_bd : ℝ := if use_tight_q then 6 * r1 / 768
    else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
    else (p4_b * r2 / 2 + p4p_b * r1) / 768
  set e2_bd : ℝ := if use_tight_q then 22 * r1 / 768
    else if use_inv_r then (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768
    else (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768
  -- Pointwise bounds on bc0, bc1, bc2, b4_0, b4_1, b4_2, u, v, wm:
  have hC30_nn : 0 ≤ C30 := by
    dsimp only [C30]
    exact mul_nonneg (mul_nonneg (by linarith only [hp0_ge, hp_lo]) (by linarith only [hp0_ge, hp_lo])) (by linarith only [hp0_ge, hp_lo])
  have hC31_np : C31 ≤ 0 := by dsimp only [C31]; nlinarith only [hp0_ge, hp_lo]
  have hC32_pos : 0 < C32 := by dsimp only [C32]; linarith only [hp0_ge, hp_lo]
  have hbc0_range : 0 ≤ bc0 ∧ bc0 ≤ r0 / 144 := by
    dsimp only [bc0]
    have h1 : 0 ≤ (s - 3) * (4 - s) := mul_nonneg (by linarith only [hs3]) (by linarith only [hs4])
    have h2 : (s - 3) * (4 - s) ≤ 1 / 4 := by nlinarith only [sq_nonneg (s - 7 / 2)]
    have h3 : (s - 3) * (4 - s) / (12 * s) ≤ 1 / 144 := by
      rw [div_le_div_iff₀ (by linarith only [hs3]) (by norm_num)]; nlinarith only [hs3, h2]
    constructor
    · have : -rho * (s - 3) * (s - 4) / (12 * s) = rho * ((s - 3) * (4 - s)) / (12 * s) := by ring
      rw [this]; positivity
    · have : -rho * (s - 3) * (s - 4) / (12 * s) = rho * ((s - 3) * (4 - s) / (12 * s)) := by ring
      rw [this]
      have hmul := mul_le_mul hrho_0 h3 (by positivity) hr0_0
      linarith only [hmul]
  have hbc1_range : -(r0 / 36) ≤ bc1 ∧ bc1 ≤ r0 / 48 + r1 / 48 := by
    dsimp only [bc1]
    have h1 : -(1 / 36 : ℝ) ≤ (s ^ 2 - 12) / (12 * s ^ 2) := by
      rw [show -(1 / 36 : ℝ) = (-1) / 36 by norm_num, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hs3]
    have h2 : (s ^ 2 - 12) / (12 * s ^ 2) ≤ 1 / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs3, hs4]
    have h3 : 0 ≤ (s - 3) * (4 - s) / (12 * s) :=
      div_nonneg (mul_nonneg (by linarith only [hs3]) (by linarith only [hs4])) (by linarith only [hs3])
    have h4 : (s - 3) * (4 - s) / (12 * s) ≤ 1 / 48 := by
      rw [div_le_div_iff₀ (by linarith only [hs3]) (by norm_num)]
      nlinarith only [hs3, sq_nonneg (s - 7 / 2)]
    have hrew : (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L =
        (s ^ 2 - 12) / (12 * s ^ 2) + (s - 3) * (4 - s) / (12 * s) * L := by ring
    rw [hrew]
    constructor
    · have ha : -(1 / 36 : ℝ) ≤ (s ^ 2 - 12) / (12 * s ^ 2) + (s - 3) * (4 - s) / (12 * s) * L := by
        linarith only [h1, mul_nonneg h3 hL0]
      have hb := mul_le_mul_of_nonneg_left ha hrho0.le
      linarith only [hb, hrho_0]
    · have hb : rho * ((s ^ 2 - 12) / (12 * s ^ 2) + (s - 3) * (4 - s) / (12 * s) * L) ≤
          rho * (1 / 48) + (rho * L) * (1 / 48) := by
        have c1 := mul_le_mul_of_nonneg_left h2 hrho0.le
        have c2 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hrho0.le hL0)
        have hring : rho * ((s ^ 2 - 12) / (12 * s ^ 2) + (s - 3) * (4 - s) / (12 * s) * L) =
            rho * ((s ^ 2 - 12) / (12 * s ^ 2)) + (rho * L) * ((s - 3) * (4 - s) / (12 * s)) := by ring
        linarith only [c1, c2, hring]
      linarith only [hb, hrho_0, hrho_1]
  have hneg_bc2 : -bc2 ≤ (2 / (p0 + 1) ^ 3) * r0 +
      (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 := by
    dsimp only [bc2]
    have hrew : -(rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) -
        L ^ 2 * (s - 3) * (s - 4) / (12 * s))) =
        rho * (2 / s ^ 3) + (rho * L) * ((12 - s ^ 2) / (6 * s ^ 2)) -
        rho * L ^ 2 * ((s - 3) * (4 - s) / (12 * s)) := by ring
    rw [hrew]
    have hdrop : 0 ≤ rho * L ^ 2 * ((s - 3) * (4 - s) / (12 * s)) := by
      have : 0 ≤ (s - 3) * (4 - s) / (12 * s) :=
        div_nonneg (mul_nonneg (by linarith only [hs3]) (by linarith only [hs4])) (by linarith only [hs3])
      positivity
    have h1 : 2 / s ^ 3 ≤ 2 / (p0 + 1) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith only [hp0_ge]) 3)
        (pow_le_pow_left₀ (by linarith only [hp0_ge]) hs0_le 3)
    have h2 : (12 - s ^ 2) / (6 * s ^ 2) ≤ max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2) := by
      have hnum_le : 12 - s ^ 2 ≤ max 0 (12 - (p0 + 1) ^ 2) :=
        le_trans (by nlinarith only [hp0_ge, hs0_le]) (le_max_right _ _)
      have hden_le : 6 * (p0 + 1) ^ 2 ≤ 6 * s ^ 2 := by nlinarith only [hp0_ge, hs0_le]
      have hmax_nn : 0 ≤ max 0 (12 - (p0 + 1) ^ 2) := le_max_left _ _
      calc (12 - s ^ 2) / (6 * s ^ 2)
          ≤ max 0 (12 - (p0 + 1) ^ 2) / (6 * s ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2) :=
            div_le_div_of_nonneg_left hmax_nn (by positivity) hden_le
    have c1 : rho * (2 / s ^ 3) ≤ (2 / (p0 + 1) ^ 3) * r0 := by
      rw [mul_comm (2 / (p0 + 1) ^ 3)]
      exact mul_le_mul hrho_0 h1 (by positivity) hr0_0
    have c2 : (rho * L) * ((12 - s ^ 2) / (6 * s ^ 2)) ≤
        (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 := by
      have hrhs_nn : 0 ≤ max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2) :=
        div_nonneg (le_max_left _ _) (by positivity)
      calc (rho * L) * ((12 - s ^ 2) / (6 * s ^ 2))
          ≤ (rho * L) * (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hrho0.le hL0)
        _ ≤ r1 * (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hrho_1 hrhs_nn
        _ = (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 := mul_comm _ _
    linarith only [c1, c2, hdrop]
  have hb4_0_range : -(c30_b * t0 / 768) ≤ b4_0 ∧ b4_0 ≤ c30_b * r0 / 768 := by
    dsimp only [b4_0]
    have hrew : -C30 * t / 768 + rho * C30 / 768 = -C30 * t / 768 + rho * C30 / 768 := rfl
    rw [hrew]
    constructor
    · have c1 : C30 * t ≤ c30_b * t0 := mul_le_mul hc30_bd ht_le ht0_pos.le hc30_0
      have hnn := mul_nonneg hrho0.le hC30_nn
      linarith only [c1, hnn]
    · have c2 : rho * C30 ≤ r0 * c30_b := mul_le_mul hrho_0 hc30_bd hC30_nn hr0_0
      have hnn := mul_nonneg hC30_nn ht0_pos.le
      linarith only [c2, hnn]
  have hb4_1_range : -(c31_b * r0 / 768) ≤ b4_1 ∧ b4_1 ≤ c31_b * t0 / 768 + c30_b * r1 / 768 := by
    dsimp only [b4_1]
    have hrew : -C31 * t / 768 + rho * (C30 * L + C31) / 768 =
        (3 * p ^ 2 - 6 * p + 2) * t / 768 + rho * C30 * L / 768 -
        rho * (3 * p ^ 2 - 6 * p + 2) / 768 := by
      dsimp only [C31]; ring
    rw [hrew]
    have hc31_nn : 0 ≤ 3 * p ^ 2 - 6 * p + 2 := by nlinarith only [hp0_ge, hp_lo]
    constructor
    · have c1 : rho * (3 * p ^ 2 - 6 * p + 2) ≤ r0 * c31_b :=
        mul_le_mul hrho_0 hc31_bd hc31_nn hr0_0
      have hnn1 : 0 ≤ (3 * p ^ 2 - 6 * p + 2) * t / 768 := by positivity
      have hnn2 : 0 ≤ rho * C30 * L / 768 := by positivity
      linarith only [c1, hnn1, hnn2]
    · have c1 : (3 * p ^ 2 - 6 * p + 2) * t ≤ c31_b * t0 :=
        mul_le_mul hc31_bd ht_le ht0_pos.le hc31_0
      have c2 : (rho * L) * C30 ≤ r1 * c30_b :=
        mul_le_mul hrho_1 hc30_bd hC30_nn hr1_0
      have hnn3 : 0 ≤ rho * (3 * p ^ 2 - 6 * p + 2) / 768 := by positivity
      have hring : rho * C30 * L = (rho * L) * C30 := by ring
      linarith only [c1, c2, hnn3, hring]
  have hF3_2_le_6 : F3_2_poly ≤ 6 * (L - 6 / 5) ^ 2 := by
    dsimp only [F3_2_poly, C30, C32]
    set ul : ℝ := L - 8 / 5
    have hul : 0 ≤ ul := by dsimp only [ul]; linarith only [hL5]
    set d1 : ℝ := p - 2
    set d2 : ℝ := 3 - p
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith only [hp0_ge, hp_lo]
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith only [hp_hi, hp1_le]
    have hid : 6 * (L - 6 / 5) ^ 2 -
        (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) =
        (6 * d2 ^ 3 + 3 * (16 / 3) * d1 * d2 ^ 2 + 3 * (11 / 3) * d1 ^ 2 * d2) * ul ^ 2 +
        (44 / 5 * d2 ^ 3 + 3 * (32 / 3) * d1 * d2 ^ 2 + 3 * (34 / 3) * d1 ^ 2 * d2 + 38 / 5 * d1 ^ 3) * ul +
        (34 / 25 * d2 ^ 3 + 3 * (304 / 75) * d1 * d2 ^ 2 + 3 * (554 / 75) * d1 ^ 2 * d2 + 44 / 5 * d1 ^ 3) := by
      dsimp only [ul, d1, d2]; ring
    have hnn : 0 ≤ 6 * (L - 6 / 5) ^ 2 -
        (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) := by
      rw [hid]; positivity
    linarith only [hnn]
  have hF3_2_short : use_short_f32 = true → F3_2_poly ≤ 0 := by
    intro hflag
    obtain ⟨hp0_52, hL_95⟩ := hshort_ok hflag
    dsimp only [F3_2_poly, C30, C32]
    set d1 : ℝ := 2 * (p - 5 / 2)
    set d2 : ℝ := 2 * (3 - p)
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith only [hp0_52, hp_lo]
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith only [hp_hi, hp1_le]
    have hf85 : p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6) ≤ 0 := by
      have hid : -(p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) =
          23 / 5 * d2 ^ 3 + 3 * (446 / 75) * d1 * d2 ^ 2 + 3 * (107 / 15) * d1 ^ 2 * d2 + 196 / 25 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have hnn : 0 ≤ -(p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) := by
        rw [hid]; positivity
      linarith only [hnn]
    have hf95 : p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6) ≤ 0 := by
      have hid : -(p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) =
          45 / 8 * d2 ^ 3 + 3 * (173 / 25) * d1 * d2 ^ 2 + 3 * (79 / 10) * d1 ^ 2 * d2 + 204 / 25 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have hnn : 0 ≤ -(p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) := by
        rw [hid]; positivity
      linarith only [hnn]
    -- Convexity in L on [8/5, 9/5] since C30 >= 0:
    have hconv : p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6) =
        5 * (9 / 5 - L) * (p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) +
        5 * (L - 8 / 5) * (p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) -
        p * (p - 1) * (p - 2) * (L - 8 / 5) * (9 / 5 - L) := by ring
    rw [hconv]
    have c1 : 5 * (9 / 5 - L) * (p * (p - 1) * (p - 2) * (8 / 5) ^ 2 -
        2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hL_95]) hf85
    have c2 : 5 * (L - 8 / 5) * (p * (p - 1) * (p - 2) * (9 / 5) ^ 2 -
        2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hL5]) hf95
    have c3 : 0 ≤ p * (p - 1) * (p - 2) * (L - 8 / 5) * (9 / 5 - L) :=
      mul_nonneg (mul_nonneg hC30_nn (by linarith only [hL5])) (by linarith only [hL_95])
    linarith only [c1, c2, c3]
  have hb4_2_hi : b4_2 ≤ -(6 * p0 - 6) * t_gain / 768 +
      (if use_short_f32 then 0 else 6 * rm / 768) := by
    dsimp only [b4_2]
    have hrew : -C32 * t / 768 + rho * F3_2_poly / 768 =
        -(C32 * t) / 768 + rho * F3_2_poly / 768 := by ring
    rw [hrew]
    have h1 : (6 * p0 - 6) * t_gain ≤ C32 * t := by
      dsimp only [C32]
      exact mul_le_mul (by linarith only [hp_lo]) ht_gain_le ht_gain_nn (by linarith only [hp0_ge, hp_lo])
    split_ifs with hflag
    · have h2 := mul_nonpos_of_nonneg_of_nonpos hrho0.le (hF3_2_short hflag)
      linarith only [h1, h2]
    · have h2 : rho * F3_2_poly ≤ 6 * rm := by
        have ha := mul_le_mul_of_nonneg_left hF3_2_le_6 hrho0.le
        have hring : rho * (6 * (L - 6 / 5) ^ 2) = 6 * (rho * (L - 6 / 5) ^ 2) := by ring
        linarith only [ha, hring, hrho_m]
      linarith only [h1, h2]
  have hneg_b4_2 : -b4_2 ≤ 12 * t0 / 768 + 2 * c31_b * r1 / 768 := by
    dsimp only [b4_2, F3_2_poly]
    have hrew : -(-C32 * t / 768 + rho * (C30 * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + C32) / 768) =
        C32 * t / 768 + 2 * (rho * L) * (3 * p ^ 2 - 6 * p + 2) / 768 -
        rho * (C30 * L ^ 2 + C32) / 768 := by ring
    rw [hrew]
    have c1 : C32 * t ≤ 12 * t0 := by
      dsimp only [C32]
      exact mul_le_mul (by linarith only [hp_hi, hp1_le]) ht_le ht0_pos.le (by norm_num)
    have c2 : (rho * L) * (3 * p ^ 2 - 6 * p + 2) ≤ r1 * c31_b :=
      mul_le_mul hrho_1 hc31_bd (by nlinarith only [hp0_ge, hp_lo]) hr1_0
    have hdrop : 0 ≤ rho * (C30 * L ^ 2 + C32) / 768 := by positivity
    linarith only [c1, c2, hdrop]
  -- Pointwise bounds on u, v, wm:
  have hu_range : 0 ≤ u ∧ u ≤ U_bd := by
    have h1 := abs_le.mp hu_bd
    constructor
    · linarith only [h1.1, hbc0_range.1, hb4_0_range.1, hU_nn, hp_lo]
    · linarith only [h1.2, hbc0_range.2, hb4_0_range.2, hU_ok, hp_hi]
  have hv_range : -V_bd ≤ v ∧ v ≤ -v_min := by
    have h1 := abs_le.mp hv_bd
    constructor
    · linarith only [h1.1, hbc1_range.1, hb4_1_range.1, hV_ok]
    · linarith only [h1.2, hbc1_range.2, hb4_1_range.2, hv_min_ok]
  have hneg_wm : -wm ≤ W_neg := by
    have h1 := abs_le.mp hw_bd
    linarith only [h1.1, hneg_bc2, hneg_b4_2, hWneg_ok]
  have hWneg_nn : 0 ≤ W_neg := by
    have hnn1 : 0 ≤ (2 / (p0 + 1) ^ 3) * r0 := by positivity
    have hnn2 : 0 ≤ (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 :=
      mul_nonneg (div_nonneg (le_max_left _ _) (by positivity)) hr1_0
    have hnn3 : 0 ≤ 12 * t0 / 768 + 2 * c31_b * r1 / 768 := by positivity
    have hnn4 : 0 ≤ e2_bd := by
      dsimp only [e2_bd]
      split_ifs with h1 h2
      · positivity
      · have : 0 < 3 - p1 := by linarith only [(hinv_ok h2).1]
        positivity
      · positivity
    linarith only [hWneg_ok, hnn1, hnn2, hnn3, hnn4]
  -- Linear part lower bound:
  have hlin_id : -2 * (p / 12 + bc0) + 4 * s * (-1 / 12 + bc1) - s ^ 2 * bc2 + s / 2 =
      1 / 6 + rho * ((3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * L +
        s * (s - 3) * (s - 4) / 12 * L ^ 2) := by
    dsimp only [bc0, bc1, bc2, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith only [hp0_ge, hp_lo]]; ring
  have hbc_lb' : bc_lb ≤ rho * ((3 * s - 7) / 6 + (-3 * s ^ 2 + 14 * s - 12) / 6 * L +
      s * (s - 3) * (s - 4) / 12 * L ^ 2) := by
    convert hbc_lb using 2
    dsimp only [s]; ring
  have hb4_lin :
      -((2 * c30_b * r0 + 4 * (p1 + 1) * c31_b * r0 +
        if use_short_f32 then 0 else (p1 + 1) ^ 2 * (6 * rm)) / 768) +
        (p0 + 1) ^ 2 * t_gain * (6 * p0 - 6) / 768 ≤
      -2 * b4_0 + 4 * s * b4_1 - s ^ 2 * b4_2 := by
    have c0 : -2 * b4_0 ≥ -(2 * c30_b * r0 / 768) := by linarith only [hb4_0_range.2]
    have c1 : 4 * s * b4_1 ≥ -(4 * (p1 + 1) * c31_b * r0 / 768) := by
      have ha := mul_le_mul_of_nonneg_left hb4_1_range.1 (show 0 ≤ 4 * s by linarith only [hs3])
      have hb : 4 * s * (c31_b * r0 / 768) ≤ 4 * (p1 + 1) * (c31_b * r0 / 768) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs_le1]) (by positivity)
      linarith only [ha, hb, show 4 * s * -(c31_b * r0 / 768) = -(4 * s * (c31_b * r0 / 768)) by ring,
        show 4 * (p1 + 1) * (c31_b * r0 / 768) = 4 * (p1 + 1) * c31_b * r0 / 768 by ring]
    have c2 : -s ^ 2 * b4_2 ≥ (p0 + 1) ^ 2 * t_gain * (6 * p0 - 6) / 768 -
        (if use_short_f32 then 0 else (p1 + 1) ^ 2 * (6 * rm)) / 768 := by
      have ha := mul_le_mul_of_nonneg_left hb4_2_hi (sq_nonneg s)
      have hs02 : (p0 + 1) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith only [hp0_ge]) hs0_le 2
      have hs12 : s ^ 2 ≤ (p1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith only [hs3]) hs_le1 2
      have hg : (p0 + 1) ^ 2 * ((6 * p0 - 6) * t_gain / 768) ≤ s ^ 2 * ((6 * p0 - 6) * t_gain / 768) :=
        mul_le_mul_of_nonneg_right hs02 (div_nonneg (mul_nonneg (by linarith only [hp0_ge]) ht_gain_nn) (by norm_num))
      split_ifs at ha ⊢ with hflag
      · linarith only [ha, hg,
          show s ^ 2 * (-(6 * p0 - 6) * t_gain / 768 + 0) = -(s ^ 2 * ((6 * p0 - 6) * t_gain / 768)) by ring,
          show (p0 + 1) ^ 2 * ((6 * p0 - 6) * t_gain / 768) = (p0 + 1) ^ 2 * t_gain * (6 * p0 - 6) / 768 by ring]
      · have hm : s ^ 2 * (6 * rm / 768) ≤ (p1 + 1) ^ 2 * (6 * rm / 768) :=
          mul_le_mul_of_nonneg_right hs12 (by positivity)
        linarith only [ha, hg, hm,
          show s ^ 2 * (-(6 * p0 - 6) * t_gain / 768 + 6 * rm / 768) =
            -(s ^ 2 * ((6 * p0 - 6) * t_gain / 768)) + s ^ 2 * (6 * rm / 768) by ring,
          show (p0 + 1) ^ 2 * ((6 * p0 - 6) * t_gain / 768) = (p0 + 1) ^ 2 * t_gain * (6 * p0 - 6) / 768 by ring,
          show (p1 + 1) ^ 2 * (6 * rm / 768) = (p1 + 1) ^ 2 * (6 * rm) / 768 by ring]
    split_ifs at c2 ⊢ <;> linarith only [c0, c1, c2]
  have he_lin :
      -(if use_tight_q then
          (2 * p4_b * r1 + 4 * (p1 + 1) * 6 * r1 + (p1 + 1) ^ 2 * 22 * r1) / 768
        else if use_inv_r then
          (1 / (3 - p1)) * (2 * p4_b * r0 + 4 * (p1 + 1) * (p4_b * r1 + p4p_b * r0) +
            (p1 + 1) ^ 2 * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0)) / 768
        else
          (2 * p4_b * r1 + 4 * (p1 + 1) * (p4_b * r2 / 2 + p4p_b * r1) +
            (p1 + 1) ^ 2 * (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1)) / 768) ≤
      -2 * (u - (p / 12 + bc0 + b4_0)) + 4 * s * (v - (-1 / 12 + bc1 + b4_1)) -
        s ^ 2 * (wm - (bc2 + b4_2)) := by
    have c0 : -(2 * e0_bd) ≤ -2 * (u - (p / 12 + bc0 + b4_0)) := by linarith only [(abs_le.mp hu_bd).2]
    have c1 : -(4 * s * e1_bd) ≤ 4 * s * (v - (-1 / 12 + bc1 + b4_1)) := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hv_bd).1 (show 0 ≤ 4 * s by linarith only [hs3])
      linarith only [ha, show 4 * s * (-e1_bd) = -(4 * s * e1_bd) by ring]
    have c2 : -(s ^ 2 * e2_bd) ≤ -s ^ 2 * (wm - (bc2 + b4_2)) := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hw_bd).2 (sq_nonneg s)
      linarith only [ha]
    have hsum : -(2 * e0_bd + 4 * (p1 + 1) * e1_bd + (p1 + 1) ^ 2 * e2_bd) ≤
        -(2 * e0_bd + 4 * s * e1_bd + s ^ 2 * e2_bd) := by
      have he1_nn : 0 ≤ e1_bd := by
        dsimp only [e1_bd]
        split_ifs with h1 h2
        · positivity
        · have : 0 < 3 - p1 := by linarith only [(hinv_ok h2).1]
          positivity
        · positivity
      have he2_nn : 0 ≤ e2_bd := by
        dsimp only [e2_bd]
        split_ifs with h1 h2
        · positivity
        · have : 0 < 3 - p1 := by linarith only [(hinv_ok h2).1]
          positivity
        · positivity
      have hs12 : s ^ 2 ≤ (p1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith only [hs3]) hs_le1 2
      have m1 := mul_le_mul_of_nonneg_right hs_le1 he1_nn
      have m2 := mul_le_mul_of_nonneg_right hs12 he2_nn
      linarith only [m1, m2]
    have hmatch_e : 2 * e0_bd + 4 * (p1 + 1) * e1_bd + (p1 + 1) ^ 2 * e2_bd ≤
        (if use_tight_q then
            (2 * p4_b * r1 + 4 * (p1 + 1) * 6 * r1 + (p1 + 1) ^ 2 * 22 * r1) / 768
          else if use_inv_r then
            (1 / (3 - p1)) * (2 * p4_b * r0 + 4 * (p1 + 1) * (p4_b * r1 + p4p_b * r0) +
              (p1 + 1) ^ 2 * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0)) / 768
          else
            (2 * p4_b * r1 + 4 * (p1 + 1) * (p4_b * r2 / 2 + p4p_b * r1) +
              (p1 + 1) ^ 2 * (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1)) / 768) := by
      dsimp only [e0_bd, e1_bd, e2_bd]
      split_ifs with h1 h2
      · exfalso
        have ha := (htight_ok h2).1
        have hb := (hinv_ok h1).1
        linarith only [ha, hb, hp_lo, hp_hi]
      · exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
    linarith only [c0, c1, c2, hsum, hmatch_e]
  have hlin_total :
      1 / 6 + bc_lb -
      (2 * c30_b * r0 + 4 * (p1 + 1) * c31_b * r0 +
        if use_short_f32 then 0 else (p1 + 1) ^ 2 * (6 * rm)) / 768 +
      (p0 + 1) ^ 2 * t_gain * (6 * p0 - 6) / 768 -
      (if use_tight_q then
          (2 * p4_b * r1 + 4 * (p1 + 1) * 6 * r1 + (p1 + 1) ^ 2 * 22 * r1) / 768
        else if use_inv_r then
          (1 / (3 - p1)) * (2 * p4_b * r0 + 4 * (p1 + 1) * (p4_b * r1 + p4p_b * r0) +
            (p1 + 1) ^ 2 * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0)) / 768
        else
          (2 * p4_b * r1 + 4 * (p1 + 1) * (p4_b * r2 / 2 + p4p_b * r1) +
            (p1 + 1) ^ 2 * (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1)) / 768) ≤
      -2 * u + 4 * s * v - s ^ 2 * wm + s / 2 := by
    have hsplit : -2 * u + 4 * s * v - s ^ 2 * wm + s / 2 =
        (-2 * (p / 12 + bc0) + 4 * s * (-1 / 12 + bc1) - s ^ 2 * bc2 + s / 2) +
        (-2 * b4_0 + 4 * s * b4_1 - s ^ 2 * b4_2) +
        (-2 * (u - (p / 12 + bc0 + b4_0)) + 4 * s * (v - (-1 / 12 + bc1 + b4_1)) -
          s ^ 2 * (wm - (bc2 + b4_2))) := by ring
    linarith only [hsplit, hlin_id, hbc_lb', hb4_lin, he_lin]
  -- Quadratic + cubic part lower bound using u >= 0, C_w >= 0, wm >= -W_neg:
  have hquad_rew :
      t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) +
      t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) =
      t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2) +
      2 * t ^ 2 * s ^ 4 * u * v ^ 2 +
      t * (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm := by ring
  have hCw_range : 0 ≤ s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2 ∧
      s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2 ≤ (p1 + 1) ^ 4 / 4 := by
    constructor
    · have hu2 : u ^ 2 ≤ U_bd ^ 2 := pow_le_pow_left₀ hu_range.1 hu_range.2 2
      have htu2 : t * u ^ 2 ≤ t0 * U_bd ^ 2 := mul_le_mul ht_le hu2 (sq_nonneg u) ht0_0.le
      have hdiv : 2 * u / s ≤ 2 * U_bd / (p0 + 1) := by
        calc 2 * u / s ≤ 2 * U_bd / s := div_le_div_of_nonneg_right (by linarith only [hu_range.2]) (by linarith only [hs3])
          _ ≤ 2 * U_bd / (p0 + 1) :=
            div_le_div_of_nonneg_left (by linarith only [hu_range.1, hu_range.2]) (by linarith only [hp0_ge]) hs0_le
      have h1 : 2 * u / s + t * u ^ 2 ≤ 1 / 4 := by linarith only [hdiv, htu2, hCw_ok]
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith only [hs3] : 0 ≤ s) 4)
      have heq : s ^ 4 * (2 * u / s + t * u ^ 2) = 2 * s ^ 3 * u + t * s ^ 4 * u ^ 2 := by
        field_simp [show s ≠ 0 by linarith only [hs3]]
      linarith only [hmul, heq]
    · have hs14 : s ^ 4 ≤ (p1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith only [hs3]) hs_le1 4
      have hnn1 : 0 ≤ 2 * s ^ 3 * u := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hs3]) 3)) hu_range.1
      have hnn2 : 0 ≤ t * s ^ 4 * u ^ 2 := by positivity
      linarith only [hs14, hnn1, hnn2]
  have hquad_total :
      -(t0 * (4 * (p1 + 1) ^ 2 * U_bd * V_bd + 2 * (p1 + 1) * U_bd ^ 2 -
        2 * (p0 + 1) ^ 3 * v_min ^ 2 + (p1 + 1) ^ 4 * W_neg / 4)) ≤
      t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) +
      t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) := by
    rw [hquad_rew]
    have hdrop : 0 ≤ 2 * t ^ 2 * s ^ 4 * u * v ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hu_range.1) (sq_nonneg v)
    have hwm_term : -(t * ((p1 + 1) ^ 4 * W_neg / 4)) ≤
        t * (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm := by
      have h1 : -((s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * W_neg) ≤
          (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm := by
        have ha := mul_le_mul_of_nonneg_left (show -W_neg ≤ wm by linarith only [hneg_wm]) hCw_range.1
        linarith only [ha, show (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * (-W_neg) =
          -((s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * W_neg) by ring]
      have h2 : (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * W_neg ≤
          ((p1 + 1) ^ 4 / 4) * W_neg := mul_le_mul_of_nonneg_right hCw_range.2 hWneg_nn
      have h3 := mul_le_mul_of_nonneg_left (show -(((p1 + 1) ^ 4 / 4) * W_neg) ≤
          (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm by linarith only [h1, h2]) ht0_pos.le
      linarith only [h3, show t * -((p1 + 1) ^ 4 / 4 * W_neg) = -(t * ((p1 + 1) ^ 4 * W_neg / 4)) by ring,
        show t * ((s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm) =
          t * (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm by ring]
    have hterm_uv : -(4 * (p1 + 1) ^ 2 * U_bd * V_bd) ≤ 4 * s ^ 2 * u * v := by
      have h1 : -(U_bd * V_bd) ≤ u * v := by
        have hV_nn : 0 ≤ V_bd := by linarith only [hv_range.1, hv_range.2, hv_min_nn]
        have ha : -V_bd ≤ v := hv_range.1
        have hb := mul_le_mul_of_nonneg_left ha hu_range.1
        have hc := mul_le_mul_of_nonneg_right hu_range.2 hV_nn
        linarith only [hb, hc, show u * (-V_bd) = -(u * V_bd) by ring]
      have hs12 : s ^ 2 ≤ (p1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith only [hs3]) hs_le1 2
      have hUV_nn : 0 ≤ U_bd * V_bd := mul_nonneg (le_trans hu_range.1 hu_range.2) (by linarith only [hv_range.1, hv_range.2, hv_min_nn])
      have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * s ^ 2 by positivity)
      have hb := mul_le_mul_of_nonneg_right (show 4 * s ^ 2 ≤ 4 * (p1 + 1) ^ 2 by linarith only [hs12]) hUV_nn
      linarith only [ha, hb, show 4 * s ^ 2 * -(U_bd * V_bd) = -(4 * s ^ 2 * (U_bd * V_bd)) by ring,
        show 4 * s ^ 2 * (u * v) = 4 * s ^ 2 * u * v by ring,
        show 4 * (p1 + 1) ^ 2 * (U_bd * V_bd) = 4 * (p1 + 1) ^ 2 * U_bd * V_bd by ring]
    have hterm_v2 : 2 * (p0 + 1) ^ 3 * v_min ^ 2 ≤ 2 * s ^ 3 * v ^ 2 := by
      have hv2 : v_min ^ 2 ≤ v ^ 2 := by
        have : v_min ≤ -v := by linarith only [hv_range.2]
        have := pow_le_pow_left₀ hv_min_nn this 2
        linarith only [this, show (-v) ^ 2 = v ^ 2 by ring]
      have hs03 : (p0 + 1) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by linarith only [hp0_ge]) hs0_le 3
      exact mul_le_mul (by linarith only [hs03]) hv2 (sq_nonneg v_min) (by positivity)
    have hterm_u2 : 2 * s * u ^ 2 ≤ 2 * (p1 + 1) * U_bd ^ 2 := by
      have hu2 : u ^ 2 ≤ U_bd ^ 2 := pow_le_pow_left₀ hu_range.1 hu_range.2 2
      exact mul_le_mul (by linarith only [hs_le1]) hu2 (sq_nonneg u) (by linarith only [hp0_ge, hp_lo, hp_hi])
    have hbr_nn : 0 ≤ 4 * (p1 + 1) ^ 2 * U_bd * V_bd + 2 * (p1 + 1) * U_bd ^ 2 -
        2 * (p0 + 1) ^ 3 * v_min ^ 2 + (p1 + 1) ^ 4 * W_neg / 4 := by
      have hU_ge : 1 / 6 ≤ U_bd := by
        have he0_nn : 0 ≤ e0_bd := by
          dsimp only [e0_bd]; split_ifs with h1
          · have : 0 < 3 - p1 := by linarith only [(hinv_ok h1).1]
            positivity
          · positivity
        have hc30_nn : 0 ≤ c30_b * r0 / 768 := by positivity
        linarith only [hU_ok, hp0_ge, hp_lo, hp_hi, hr0_0, hc30_nn, he0_nn]
      have hV_ge : 1 / 12 ≤ V_bd := by
        have he1_nn : 0 ≤ e1_bd := by
          dsimp only [e1_bd]; split_ifs with h1 h2
          · positivity
          · have : 0 < 3 - p1 := by linarith only [(hinv_ok h2).1]
            positivity
          · positivity
        have hc31_nn : 0 ≤ c31_b * r0 / 768 := by positivity
        linarith only [hV_ok, hr0_0, hc31_nn, he1_nn]
      have hvm_le : v_min ≤ 1 / 12 := by
        have he1_nn : 0 ≤ e1_bd := by
          dsimp only [e1_bd]; split_ifs with h1 h2
          · positivity
          · have : 0 < 3 - p1 := by linarith only [(hinv_ok h2).1]
            positivity
          · positivity
        have hct_nn : 0 ≤ c31_b * t0 / 768 + c30_b * r1 / 768 := by positivity
        linarith only [hv_min_ok, hr0_0, hr1_0, hct_nn, he1_nn]
      have hs0_le4 : p0 + 1 ≤ 4 := by linarith only [hp1_le, hp_lo, hp_hi]
      have hs0_le_s1 : p0 + 1 ≤ p1 + 1 := by linarith only [hp_lo, hp_hi]
      have hs02_le : (p0 + 1) ^ 2 ≤ (p1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith only [hp0_ge]) hs0_le_s1 2
      have hcmp1 : 2 * (p0 + 1) ^ 3 * v_min ^ 2 ≤ 2 * (p0 + 1) ^ 2 * (4 * (1 / 12)) * V_bd := by
        have ha : (p0 + 1) * v_min ≤ 4 * (1 / 12) := mul_le_mul hs0_le4 hvm_le hv_min_nn (by norm_num)
        have hb : v_min ≤ V_bd := le_trans hvm_le hV_ge
        have hc := mul_le_mul ha hb hv_min_nn (by norm_num)
        have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (p0 + 1) ^ 2 by positivity)
        linarith only [hd, show 2 * (p0 + 1) ^ 2 * ((p0 + 1) * v_min * v_min) = 2 * (p0 + 1) ^ 3 * v_min ^ 2 by ring,
          show 2 * (p0 + 1) ^ 2 * (4 * (1 / 12) * V_bd) = 2 * (p0 + 1) ^ 2 * (4 * (1 / 12)) * V_bd by ring]
      have hcmp2 : 2 * (p0 + 1) ^ 2 * (4 * (1 / 12)) * V_bd ≤ 4 * (p1 + 1) ^ 2 * U_bd * V_bd := by
        have : 2 * (p0 + 1) ^ 2 * (4 * (1 / 12)) ≤ 4 * (p1 + 1) ^ 2 * U_bd := by
          have := mul_le_mul hs02_le hU_ge (by norm_num) (by positivity)
          linarith only [this]
        exact mul_le_mul_of_nonneg_right this (by linarith only [hV_ge])
      have hnn_u2 : 0 ≤ 2 * (p1 + 1) * U_bd ^ 2 :=
        mul_nonneg (by linarith only [hp0_ge, hp_lo, hp_hi]) (sq_nonneg U_bd)
      have hnn_w : 0 ≤ (p1 + 1) ^ 4 * W_neg / 4 := by positivity
      linarith only [hcmp1, hcmp2, hnn_u2, hnn_w]
    have hcore : -(t * (4 * (p1 + 1) ^ 2 * U_bd * V_bd + 2 * (p1 + 1) * U_bd ^ 2 -
        2 * (p0 + 1) ^ 3 * v_min ^ 2 + (p1 + 1) ^ 4 * W_neg / 4)) ≤
        t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2) +
        t * (s ^ 4 / 4 - 2 * s ^ 3 * u - t * s ^ 4 * u ^ 2) * wm := by
      have ha := mul_le_mul_of_nonneg_left
        (show -(4 * (p1 + 1) ^ 2 * U_bd * V_bd + 2 * (p1 + 1) * U_bd ^ 2 - 2 * (p0 + 1) ^ 3 * v_min ^ 2) ≤
          4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 by linarith only [hterm_uv, hterm_v2, hterm_u2]) ht0_pos.le
      linarith only [ha, hwm_term]
    have ht_step := mul_le_mul_of_nonneg_right ht_le hbr_nn
    linarith only [hdrop, hcore, ht_step]
  linarith only [hlin_total, hquad_total, hnum]

set_option maxHeartbeats 1600000 in
private lemma strip2_box_core (n : ℕ) (hn : 4 ≤ n) (p : ℝ)
    (p0 p1 r0 r1 r2 r3 rm t0 p4_b p4p_b p4pp_b c30_b c31_b : ℝ)
    (hp0_ge : 2 ≤ p0) (hp1_le : p1 ≤ 3) (hp_lo : p0 ≤ p) (hp_hi : p ≤ p1)
    (hr0_0 : 0 ≤ r0) (hr1_0 : 0 ≤ r1) (hr2_0 : 0 ≤ r2) (hr3_0 : 0 ≤ r3) (hrm_0 : 0 ≤ rm)
    (ht0_0 : 0 < t0) (hp4_0 : 0 ≤ p4_b) (hp4p_0 : 0 ≤ p4p_b) (hp4pp_0 : 0 ≤ p4pp_b)
    (hc30_0 : 0 ≤ c30_b) (hc31_0 : 0 ≤ c31_b)
    (ht_le : 1 / ((n : ℝ) + 1) ^ 2 ≤ t0)
    (hrho_0 : Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) ≤ r0)
    (hrho_1 : Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) ≤ r1)
    (hrho_2 : Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) ^ 2 ≤ r2)
    (hrho_3 : Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) ^ 3 ≤ r3)
    (hrho_m : Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) * (Real.log ((n : ℝ) + 1) - 6 / 5) ^ 2 ≤ rm)
    (hp4_bd : |p * (p - 1) * (p - 2) * (p - 3)| ≤ p4_b)
    (hp4p_bd : |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ p4p_b)
    (hp4pp_bd : |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ p4pp_b)
    (hc30_bd : p * (p - 1) * (p - 2) ≤ c30_b)
    (hc31_bd : 3 * p ^ 2 - 6 * p + 2 ≤ c31_b)
    (use_inv_r : Bool)
    (hinv_ok : use_inv_r = true → p1 ≤ 5 / 2 ∧ 2 ≤ Real.log ((n : ℝ) + 1))
    (bc_lb : ℝ)
    (hbc_lb : bc_lb ≤ Real.exp ((1 - p) * Real.log ((n : ℝ) + 1)) *
      ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * Real.log ((n : ℝ) + 1) +
        (p + 1) * (p - 2) * (p - 3) / 12 * Real.log ((n : ℝ) + 1) ^ 2))
    (use_short_f32 : Bool)
    (hshort_ok : use_short_f32 = true → 5 / 2 ≤ p0 ∧ Real.log ((n : ℝ) + 1) ≤ 9 / 5)
    (use_tight_q : Bool)
    (htight_ok : use_tight_q = true → 11 / 4 ≤ p0 ∧ Real.log ((n : ℝ) + 1) ≤ 9 / 5)
    (U_bd V_bd W_neg v_min t_gain : ℝ)
    (hU_ok : p1 / 12 + r0 / 144 + c30_b * r0 / 768 +
      (if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768) ≤ U_bd)
    (hU_nn : 0 ≤ p0 / 12 - c30_b * t0 / 768 -
      (if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768))
    (hV_ok : 1 / 12 + r0 / 36 + c31_b * r0 / 768 +
      (if use_tight_q then 6 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
        else (p4_b * r2 / 2 + p4p_b * r1) / 768) ≤ V_bd)
    (hWneg_ok : (2 / (p0 + 1) ^ 3) * r0 +
      (max 0 (12 - (p0 + 1) ^ 2) / (6 * (p0 + 1) ^ 2)) * r1 +
      12 * t0 / 768 + 2 * c31_b * r1 / 768 +
      (if use_tight_q then 22 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768
        else (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768) ≤ W_neg)
    (hv_min_nn : 0 ≤ v_min)
    (hv_min_ok : v_min ≤ 1 / 12 - (r0 / 48 + r1 / 48 + c31_b * t0 / 768 + c30_b * r1 / 768 +
      (if use_tight_q then 6 * r1 / 768
        else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
        else (p4_b * r2 / 2 + p4p_b * r1) / 768)))
    (hCw_ok : 2 * U_bd / (p0 + 1) + t0 * U_bd ^ 2 ≤ 1 / 4)
    (ht_gain_nn : 0 ≤ t_gain)
    (ht_gain_le : t_gain ≤ 1 / ((n : ℝ) + 1) ^ 2)
    (hnum :
      let s0 := p0 + 1
      let s1 := p1 + 1
      let b4_err := (2 * c30_b * r0 + 4 * s1 * c31_b * r0 +
        if use_short_f32 then 0 else s1 ^ 2 * (6 * rm)) / 768
      let r4_err := (if use_tight_q then
          (2 * p4_b * r1 + 4 * s1 * 6 * r1 + s1 ^ 2 * 22 * r1) / 768
        else if use_inv_r then
          (1 / (3 - p1)) * (2 * p4_b * r0 + 4 * s1 * (p4_b * r1 + p4p_b * r0) +
            s1 ^ 2 * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0)) / 768
        else
          (2 * p4_b * r1 + 4 * s1 * (p4_b * r2 / 2 + p4p_b * r1) +
            s1 ^ 2 * (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1)) / 768)
      let quad_ub :=
        t0 * (4 * s1 ^ 2 * U_bd * V_bd + 2 * s1 * U_bd ^ 2 - 2 * s0 ^ 3 * v_min ^ 2 +
          s1 ^ 4 * W_neg / 4)
      let b4_gain := s0 ^ 2 * t_gain * (6 * p0 - 6) / 768
      0 ≤ 1 / 6 + bc_lb - b4_err + b4_gain - r4_err - quad_ub) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  set s : ℝ := p + 1
  set a : ℝ := 1 / s
  set t : ℝ := 1 / N ^ 2
  set rho : ℝ := Real.exp ((1 - p) * L)
  set M1 : ℝ := ∑ k ∈ Icc 1 n, w k * g k
  set M2 : ℝ := ∑ k ∈ Icc 1 n, w k * g k ^ 2
  have hn1 : 1 ≤ n := by omega
  have hN5 : 5 ≤ N := by dsimp only [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hs3 : 3 ≤ s := by dsimp only [s]; linarith
  have hs4 : s ≤ 4 := by dsimp only [s]; linarith
  have hs0_le : p0 + 1 ≤ s := by dsimp only [s]; linarith
  have hs_le1 : s ≤ p1 + 1 := by dsimp only [s]; linarith
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ht0_pos : 0 < t := by dsimp only [t]; positivity
  have hL5 : 8 / 5 ≤ L := by
    have := Real.log_le_log (by norm_num) hN5; linarith [log_five_gt]
  have hL0 : 0 ≤ L := by linarith
  have hrho0 : 0 < rho := Real.exp_pos _
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hM2_nn : 0 ≤ M2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  -- J_j bounds divided by N^2:
  have hNr_eq : Real.exp ((3 - p) * L) / N ^ 2 = rho := by
    have hN2 : N ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN0]; ring
    rw [hN2, ← Real.exp_sub]; dsimp only [rho]; congr 1; ring
  obtain ⟨hJs0, hJs1, hJs2⟩ := integral_J_le_scale p N hN1 (by linarith)
  have hJ0_s : (∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2 ≤ r1 := by
    have h1 := div_le_div_of_nonneg_right hJs0 (sq_nonneg N)
    rw [mul_div_right_comm, hNr_eq] at h1
    exact h1.trans hrho_1
  have hJ1_s : (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2 ≤ r2 / 2 := by
    have h1 := div_le_div_of_nonneg_right hJs1 (sq_nonneg N)
    have : Real.exp ((3 - p) * L) * L ^ 2 / 2 / N ^ 2 = rho * L ^ 2 / 2 := by
      rw [← hNr_eq]; ring
    rw [this] at h1
    linarith [h1, hrho_2]
  have hJ2_s : (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) / N ^ 2 ≤ r3 / 3 := by
    have h1 := div_le_div_of_nonneg_right hJs2 (sq_nonneg N)
    have : Real.exp ((3 - p) * L) * L ^ 3 / 3 / N ^ 2 = rho * L ^ 3 / 3 := by
      rw [← hNr_eq]; ring
    rw [this] at h1
    linarith [h1, hrho_3]
  -- Also exact inv_r bounds when use_inv_r = true:
  have hJ_inv : use_inv_r = true →
      (∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2 ≤ (1 / (3 - p1)) * r0 ∧
      (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2 ≤ (1 / (3 - p1)) * r1 ∧
      (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) / N ^ 2 ≤ (1 / (3 - p1)) * r2 := by
    intro hflag
    obtain ⟨hp1_52, hL2⟩ := hinv_ok hflag
    have hr1 : 1 / 2 ≤ 3 - p1 := by linarith
    have hr_le : 3 - p1 ≤ 3 - p := by linarith
    have hr_pos : 0 < 3 - p := by linarith
    have hinv_le : 1 / (3 - p) ≤ 1 / (3 - p1) :=
      one_div_le_one_div_of_le (by linarith) hr_le
    obtain ⟨hJe0, hJe1, hJe2⟩ := integral_J_exact p N hN1 (by linarith)
    have hNr_ge1 : 1 ≤ Real.exp ((3 - p) * L) := by rw [Real.one_le_exp_iff]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hJe0]
      have h1 : (Real.exp ((3 - p) * L) - 1) / (3 - p) / N ^ 2 ≤ rho / (3 - p) := by
        rw [← hNr_eq, div_right_comm]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only []) (sq_nonneg N)) hr_pos.le
      have h2 : rho / (3 - p) ≤ (1 / (3 - p1)) * r0 := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul hinv_le hrho_0 hrho0.le (by positivity)
      exact h1.trans h2
    · rw [hJe1]
      have h1 : (Real.exp ((3 - p) * L) * ((3 - p) * L - 1) + 1) / (3 - p) ^ 2 / N ^ 2 ≤
          rho * L / (3 - p) := by
        rw [← hNr_eq]
        have hnum_le : Real.exp ((3 - p) * L) * ((3 - p) * L - 1) + 1 ≤
            Real.exp ((3 - p) * L) * ((3 - p) * L) := by linarith
        have hstep : (Real.exp ((3 - p) * L) * ((3 - p) * L - 1) + 1) / (3 - p) ^ 2 ≤
            Real.exp ((3 - p) * L) * L / (3 - p) := by
          rw [div_le_div_iff₀ (pow_pos hr_pos 2) hr_pos]
          have hmul := mul_le_mul_of_nonneg_right hnum_le hr_pos.le
          linarith [show Real.exp ((3 - p) * L) * ((3 - p) * L) * (3 - p) =
            Real.exp ((3 - p) * L) * L * (3 - p) ^ 2 by ring]
        have h2 := div_le_div_of_nonneg_right hstep (sq_nonneg N)
        linarith [show Real.exp ((3 - p) * L) * L / (3 - p) / N ^ 2 =
            Real.exp ((3 - p) * L) / N ^ 2 * L / (3 - p) by ring]
      have h2 : rho * L / (3 - p) ≤ (1 / (3 - p1)) * r1 := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul hinv_le hrho_1 (mul_nonneg hrho0.le hL0) (by positivity)
      exact h1.trans h2
    · rw [hJe2]
      have h1 : (Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2) - 2) /
          (3 - p) ^ 3 / N ^ 2 ≤ rho * L ^ 2 / (3 - p) := by
        rw [← hNr_eq]
        have hrL : 1 ≤ (3 - p) * L := by
          have := mul_le_mul hr_le hL2 (by norm_num) hr_pos.le
          linarith
        have hstep : (Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2) - 2) /
            (3 - p) ^ 3 ≤ Real.exp ((3 - p) * L) * L ^ 2 / (3 - p) := by
          rw [div_le_div_iff₀ (pow_pos hr_pos 3) hr_pos]
          have hsub : (3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2 ≤ (3 - p) ^ 2 * L ^ 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsub (Real.exp_pos ((3 - p) * L)).le
          have hmul2 := mul_le_mul_of_nonneg_right (show Real.exp ((3 - p) * L) *
              ((3 - p) ^ 2 * L ^ 2 - 2 * (3 - p) * L + 2) - 2 ≤
              Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2) by linarith) hr_pos.le
          linarith [show Real.exp ((3 - p) * L) * ((3 - p) ^ 2 * L ^ 2) * (3 - p) =
            Real.exp ((3 - p) * L) * L ^ 2 * (3 - p) ^ 3 by ring]
        have h2 := div_le_div_of_nonneg_right hstep (sq_nonneg N)
        linarith [show Real.exp ((3 - p) * L) * L ^ 2 / (3 - p) / N ^ 2 =
            Real.exp ((3 - p) * L) / N ^ 2 * L ^ 2 / (3 - p) by ring]
      have h2 : rho * L ^ 2 / (3 - p) ≤ (1 / (3 - p1)) * r2 := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul hinv_le hrho_2 (mul_nonneg hrho0.le (sq_nonneg L)) (by positivity)
      exact h1.trans h2
  -- Centered 4th-order Euler-Maclaurin on f0, f1, f2:
  obtain ⟨hS_eq, hM1_eq, hM2_eq⟩ := raw_moments_eq n p
  set u : ℝ := N ^ 2 * ((S + 1 / 2) / N - a)
  set v : ℝ := N ^ 2 * (M1 / N - a ^ 2)
  set wm : ℝ := N ^ 2 * (M2 / N - 2 * a ^ 3)
  set bc0 : ℝ := -rho * (s - 3) * (s - 4) / (12 * s)
  set bc1 : ℝ := rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L)
  set bc2 : ℝ := rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s))
  set C30 : ℝ := p * (p - 1) * (p - 2)
  set C31 : ℝ := -(3 * p ^ 2 - 6 * p + 2)
  set C32 : ℝ := 6 * p - 6
  set b4_0 : ℝ := -C30 / (768 * N ^ 2) + rho * C30 / 768
  set b4_1 : ℝ := -C31 / (768 * N ^ 2) + rho * (C30 * L + C31) / 768
  set F3_2_poly : ℝ := C30 * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + C32
  set b4_2 : ℝ := -C32 / (768 * N ^ 2) + rho * F3_2_poly / 768
  set e0_bd : ℝ := if use_inv_r then (1 / (3 - p1)) * p4_b * r0 / 768 else p4_b * r1 / 768
  set e1_bd : ℝ := if use_tight_q then 6 * r1 / 768
    else if use_inv_r then (1 / (3 - p1)) * (p4_b * r1 + p4p_b * r0) / 768
    else (p4_b * r2 / 2 + p4p_b * r1) / 768
  set e2_bd : ℝ := if use_tight_q then 22 * r1 / 768
    else if use_inv_r then (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768
    else (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768
  have hu_bd : |u - (p / 12 + bc0 + b4_0)| ≤ e0_bd := by
    have h := moment_centered_bound n hn1 p 0 0 1 (by linarith)
      (fun t => p4_b * t ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right hp4_bd (Real.rpow_pos_of_pos ht0 _).le)
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hmatch1 : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, F p 0 0 1 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - 0 / s ^ 2 + 1 / s)) = u := by
      dsimp only [u, a, S]; rw [← hS_eq]; ring
    have hmatch2 : (0 + p * 1) / 12 +
        rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 1 / s) +
          (0 * L ^ 2 - 0 * L + 1) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * 0) * L + (0 + p * 1)) / 12) +
        (-(p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
            (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
            (p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0)) / 768) =
        p / 12 + bc0 + b4_0 := by
      dsimp only [bc0, b4_0, C30, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith, hN0.ne']; ring
    rw [hmatch1, hmatch2] at h
    refine h.trans ?_
    have hrew : 1 / (768 * N ^ 2) * (p4_b * ∫ t in (1 / N)..1, t ^ (p - 4)) =
        p4_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
    rw [hrew]; dsimp only [e0_bd]
    split_ifs with hflag
    · obtain ⟨h0, _, _⟩ := hJ_inv hflag
      have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ p4_b / 768 by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left hJ0_s (show 0 ≤ p4_b / 768 by positivity)
      linarith
  have hv_bd : |v - (-1 / 12 + bc1 + b4_1)| ≤ e1_bd := by
    by_cases htq : use_tight_q = true
    · obtain ⟨hp0_114, hL_95⟩ := htight_ok htq
      have h := moment_centered_bound n hn1 p 0 (-1) 0 (by linarith)
        (fun t => 6 * t ^ (p - 4))
        (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
          have hlog0 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
          have hlog_le : -Real.log t ≤ L := by
            have := Real.log_le_log hc0 ht.1
            rw [one_div, Real.log_inv] at this
            dsimp only [L]; linarith
          dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
          have hp4_le0 : p * (p - 1) * (p - 2) * (p - 3) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (mul_nonneg (by linarith only [hp0_ge, hp_lo]) (by linarith only [hp0_ge, hp_lo]))
                (by linarith only [hp0_ge, hp_lo]))
              (by linarith only [hp_hi, hp1_le])
          have hp4_ge : -1 ≤ p * (p - 1) * (p - 2) * (p - 3) := by
            have hid : 1 + p * (p - 1) * (p - 2) * (p - 3) = (p ^ 2 - 3 * p + 1) ^ 2 := by ring
            linarith only [hid, sq_nonneg (p ^ 2 - 3 * p + 1)]
          have hp4p_pos : 0 ≤ (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) := by
            have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) =
                4 * (p - 11 / 4) ^ 3 + 15 * (p - 11 / 4) ^ 2 + 55 / 4 * (p - 11 / 4) + 25 / 16 := by ring
            have hd : 0 ≤ p - 11 / 4 := by linarith only [hp0_114, hp_lo]
            rw [heq]; positivity
          have hval : |p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t +
              ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1)| ≤ 6 := by
            have hrew : p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t +
                ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1) =
                -((-(p * (p - 1) * (p - 2) * (p - 3))) * (-Real.log t) +
                ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2))) := by ring
            rw [hrew, abs_neg, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith only [hp4_le0]) hlog0) hp4p_pos)]
            have hlog95 : -Real.log t ≤ 9 / 5 := by linarith only [hlog_le, hL_95]
            have hmul1 : (-(p * (p - 1) * (p - 2) * (p - 3))) * (-Real.log t) ≤
                (-(p * (p - 1) * (p - 2) * (p - 3))) * (9 / 5) :=
              mul_le_mul_of_nonneg_left hlog95 (by linarith only [hp4_le0])
            have hbern6 : 0 ≤ 6 - ((-(p * (p - 1) * (p - 2) * (p - 3))) * (9 / 5) +
                ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2))) := by
              set d1 : ℝ := 4 * (p - 11 / 4)
              set d2 : ℝ := 4 * (3 - p)
              have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith only [hp0_114, hp_lo]
              have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith only [hp_hi, hp1_le]
              have hid : 6 - ((-(p * (p - 1) * (p - 2) * (p - 3))) * (9 / 5) +
                  ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                    p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2))) =
                  3601 / 1280 * d2 ^ 4 + 4 * (1363 / 640) * d1 * d2 ^ 3 +
                  6 * (227 / 160) * d1 ^ 2 * d2 ^ 2 + 4 * (7 / 10) * d1 ^ 3 * d2 := by
                dsimp only [d1, d2]; ring
              rw [hid]; positivity
            linarith only [hmul1, hbern6]
          have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos ht0 (p - 4)).le
          exact hmul.trans_eq (by ring))
      dsimp only at h
      rw [intervalIntegral.integral_const_mul] at h
      have hmatch1 : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 0 (-1) 0 ((k : ℝ) / N)) / N -
          (2 * 0 / s ^ 3 - (-1) / s ^ 2 + 0 / s)) = v := by
        dsimp only [v, a, M1]; rw [← hM1_eq, one_div_pow]; ring
      have hmatch2 : (-1 + p * 0) / 12 +
          rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
            (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + (-1 + p * 0)) / 12) +
          (-(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
            rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
              (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
              (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768) =
          -1 / 12 + bc1 + b4_1 := by
        dsimp only [bc1, b4_1, C30, C31, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith, hN0.ne']; ring
      rw [hmatch1, hmatch2] at h
      dsimp only [e1_bd]; rw [if_pos htq]
      have : 1 / (768 * N ^ 2) * (6 * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          6 / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [this] at h
      linarith [mul_le_mul_of_nonneg_left hJ0_s (by norm_num : (0 : ℝ) ≤ 6 / 768)]
    · have h := moment_centered_bound n hn1 p 0 (-1) 0 (by linarith)
        (fun t => p4_b * (t ^ (p - 4) * (-Real.log t)) + p4p_b * t ^ (p - 4))
        ((continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg)).add
          (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)))
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
          have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
          dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
          have htri : |p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t +
              ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1)| ≤
              p4_b * (-Real.log t) + p4p_b := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [show p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log t =
                  p * (p - 1) * (p - 2) * (p - 3) * (-Real.log t) by ring,
                abs_mul, abs_of_nonneg hlog]
              exact mul_le_mul_of_nonneg_right hp4_bd hlog
            · rw [mul_neg_one, abs_neg]; exact hp4p_bd
          have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos ht0 (p - 4)).le
          exact hmul.trans_eq (by ring))
      dsimp only at h
      have hi1 : IntervalIntegrable (fun t => t ^ (p - 4) * (-Real.log t)) volume (1 / N) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
          ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
      have hi0 : IntervalIntegrable (fun t => t ^ (p - 4)) volume (1 / N) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
          (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
      rw [intervalIntegral.integral_add (hi1.const_mul p4_b) (hi0.const_mul p4p_b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
      have hmatch1 : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 0 (-1) 0 ((k : ℝ) / N)) / N -
          (2 * 0 / s ^ 3 - (-1) / s ^ 2 + 0 / s)) = v := by
        dsimp only [v, a, M1]; rw [← hM1_eq, one_div_pow]; ring
      have hmatch2 : (-1 + p * 0) / 12 +
          rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
            (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + (-1 + p * 0)) / 12) +
          (-(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
            rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
              (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
              (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768) =
          -1 / 12 + bc1 + b4_1 := by
        dsimp only [bc1, b4_1, C30, C31, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith, hN0.ne']; ring
      rw [hmatch1, hmatch2] at h
      dsimp only [e1_bd]; rw [if_neg htq]
      have hrew : 1 / (768 * N ^ 2) * (p4_b * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
          p4p_b * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          p4_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2) +
          p4p_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [hrew] at h
      split_ifs with hflag
      · obtain ⟨h0, h1, _⟩ := hJ_inv hflag
        have c0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ p4p_b / 768 by positivity)
        have c1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p4_b / 768 by positivity)
        linarith
      · have c0 := mul_le_mul_of_nonneg_left hJ0_s (show 0 ≤ p4p_b / 768 by positivity)
        have c1 := mul_le_mul_of_nonneg_left hJ1_s (show 0 ≤ p4_b / 768 by positivity)
        linarith
  have hw_bd : |wm - (bc2 + b4_2)| ≤ e2_bd := by
    by_cases htq : use_tight_q = true
    · obtain ⟨hp0_114, hL_95⟩ := htight_ok htq
      have h := moment_centered_bound n hn1 p 1 0 0 (by linarith)
        (fun t => 22 * t ^ (p - 4))
        (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
          have hlog0 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
          have hlog_le : -Real.log t ≤ 9 / 5 := by
            have := Real.log_le_log hc0 ht.1
            rw [one_div, Real.log_inv] at this
            dsimp only [L] at hL_95; linarith
          dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
          set u_log : ℝ := -Real.log t
          have hp4_le0 : p * (p - 1) * (p - 2) * (p - 3) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (mul_nonneg (by linarith only [hp0_ge, hp_lo]) (by linarith only [hp0_ge, hp_lo]))
                (by linarith only [hp0_ge, hp_lo]))
              (by linarith only [hp_hi, hp1_le])
          have hp4p_pos : 0 ≤ (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) := by
            have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) =
                4 * (p - 11 / 4) ^ 3 + 15 * (p - 11 / 4) ^ 2 + 55 / 4 * (p - 11 / 4) + 25 / 16 := by ring
            have hd : 0 ≤ p - 11 / 4 := by linarith only [hp0_114, hp_lo]
            rw [heq]; positivity
          have hval : |p * (p - 1) * (p - 2) * (p - 3) * Real.log t ^ 2 +
              2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log t +
              2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
                p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 22 := by
            have hpoly_eq : p * (p - 1) * (p - 2) * (p - 3) * Real.log t ^ 2 +
                2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log t +
                2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
                  p * (p - 3) + p * (p - 2) + p * (p - 1)) =
                p * (p - 1) * (p - 2) * (p - 3) * u_log ^ 2 -
                2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * u_log +
                (12 * p ^ 2 - 36 * p + 22) := by dsimp only [u_log]; ring
            rw [hpoly_eq, abs_le]
            constructor
            · -- Show >= 0 (hence >= -22)!
              have hdec : p * (p - 1) * (p - 2) * (p - 3) * (9 / 5) ^ 2 -
                  2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                    p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (9 / 5) +
                  (12 * p ^ 2 - 36 * p + 22) ≤
                  p * (p - 1) * (p - 2) * (p - 3) * u_log ^ 2 -
                  2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                    p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * u_log +
                  (12 * p ^ 2 - 36 * p + 22) := by
                have hu2 : u_log ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 hlog_le 2
                linarith only [mul_le_mul_of_nonpos_left hu2 hp4_le0,
                  mul_le_mul_of_nonneg_left hlog_le hp4p_pos]
              have hpos0 : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * (9 / 5) ^ 2 -
                  2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                    p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (9 / 5) +
                  (12 * p ^ 2 - 36 * p + 22) := by
                set d1 : ℝ := 4 * (p - 11 / 4)
                set d2 : ℝ := 4 * (3 - p)
                have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith only [hp0_114, hp_lo]
                have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith only [hp_hi, hp1_le]
                have hbern : p * (p - 1) * (p - 2) * (p - 3) * (9 / 5) ^ 2 -
                    2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (9 / 5) +
                    (12 * p ^ 2 - 36 * p + 22) =
                    33289 / 6400 * d2 ^ 4 + 4 * (13757 / 3200) * d1 * d2 ^ 3 +
                    6 * (2553 / 800) * d1 ^ 2 * d2 ^ 2 + 4 * (377 / 200) * d1 ^ 3 * d2 +
                    2 / 5 * d1 ^ 4 := by
                  dsimp only [d1, d2]; ring
                rw [hbern]; positivity
              linarith only [hdec, hpos0]
            · have hle22 : 12 * p ^ 2 - 36 * p + 22 ≤ 22 := by nlinarith only [hp0_ge, hp_lo, hp_hi, hp1_le]
              linarith only [hle22, mul_nonpos_of_nonpos_of_nonneg hp4_le0 (sq_nonneg u_log),
                mul_nonneg hp4p_pos hlog0]
          have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos ht0 (p - 4)).le
          exact hmul.trans_eq (by ring))
      dsimp only at h
      rw [intervalIntegral.integral_const_mul] at h
      have hmatch1 : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 1 0 0 ((k : ℝ) / N)) / N -
          (2 * 1 / s ^ 3 - 0 / s ^ 2 + 0 / s)) = wm := by
        dsimp only [wm, a, M2]; rw [← hM2_eq, one_div_pow]; ring
      have hmatch2 : (0 + p * 0) / 12 +
          rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
            (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) +
          (-(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
            rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
              (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
              (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768) =
          bc2 + b4_2 := by
        dsimp only [bc2, b4_2, F3_2_poly, C30, C32, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith, hN0.ne']; ring
      rw [hmatch1, hmatch2] at h
      dsimp only [e2_bd]; rw [if_pos htq]
      have : 1 / (768 * N ^ 2) * (22 * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          22 / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [this] at h
      linarith [mul_le_mul_of_nonneg_left hJ0_s (by norm_num : (0 : ℝ) ≤ 22 / 768)]
    · have h := moment_centered_bound n hn1 p 1 0 0 (by linarith)
        (fun t => p4_b * (t ^ (p - 4) * (Real.log t) ^ 2) +
          (2 * p4p_b) * (t ^ (p - 4) * (-Real.log t)) + p4pp_b * t ^ (p - 4))
        (((continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2))).add
          (continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg))).add
          (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)))
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
          have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
          dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
          have htri : |p * (p - 1) * (p - 2) * (p - 3) * Real.log t ^ 2 +
              2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
                p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log t +
              2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
                p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤
              p4_b * Real.log t ^ 2 + 2 * p4p_b * (-Real.log t) + p4pp_b := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hp4pp_bd)
            · rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log t))]
              exact mul_le_mul_of_nonneg_right hp4_bd (sq_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                show |Real.log t| = -Real.log t by rw [abs_of_nonpos (Real.log_nonpos ht0.le ht.2)]]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp4p_bd (by norm_num : (0 : ℝ) ≤ 2)) hlog
          have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos ht0 (p - 4)).le
          exact hmul.trans_eq (by ring))
      dsimp only at h
      have hi2 : IntervalIntegrable (fun t => t ^ (p - 4) * (Real.log t) ^ 2) volume (1 / N) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
          ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
      have hi1 : IntervalIntegrable (fun t => t ^ (p - 4) * (-Real.log t)) volume (1 / N) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
          ((continuousOn_rpow_pos (p - 4) hc0).mul (continuousOn_log_pos hc0).neg).integrableOn_Icc
      have hi0 : IntervalIntegrable (fun t => t ^ (p - 4)) volume (1 / N) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
          (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
      rw [intervalIntegral.integral_add ((hi2.const_mul p4_b).add (hi1.const_mul (2 * p4p_b))) (hi0.const_mul p4pp_b),
        intervalIntegral.integral_add (hi2.const_mul p4_b) (hi1.const_mul (2 * p4p_b)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
      have hmatch1 : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 1 0 0 ((k : ℝ) / N)) / N -
          (2 * 1 / s ^ 3 - 0 / s ^ 2 + 0 / s)) = wm := by
        dsimp only [wm, a, M2]; rw [← hM2_eq, one_div_pow]; ring
      have hmatch2 : (0 + p * 0) / 12 +
          rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
            (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) +
          (-(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
            rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
              (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
              (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768) =
          bc2 + b4_2 := by
        dsimp only [bc2, b4_2, F3_2_poly, C30, C32, s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith, hN0.ne']; ring
      rw [hmatch1, hmatch2] at h
      dsimp only [e2_bd]; rw [if_neg htq]
      have hrew : 1 / (768 * N ^ 2) * (p4_b * (∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) +
          2 * p4p_b * (∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) +
          p4pp_b * ∫ t in (1 / N)..1, t ^ (p - 4)) =
          p4_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (Real.log t) ^ 2) / N ^ 2) +
          2 * p4p_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t)) / N ^ 2) +
          p4pp_b / 768 * ((∫ t in (1 / N)..1, t ^ (p - 4)) / N ^ 2) := by ring
      rw [hrew] at h
      split_ifs with hflag
      · obtain ⟨h0, h1, h2⟩ := hJ_inv hflag
        have c0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ p4pp_b / 768 by positivity)
        have c1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * p4p_b / 768 by positivity)
        have c2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p4_b / 768 by positivity)
        have hring : (1 / (3 - p1)) * (p4_b * r2 + 2 * p4p_b * r1 + p4pp_b * r0) / 768 =
            p4_b / 768 * (1 / (3 - p1) * r2) + 2 * p4p_b / 768 * (1 / (3 - p1) * r1) +
            p4pp_b / 768 * (1 / (3 - p1) * r0) := by ring
        linarith only [h, c0, c1, c2, hring]
      · have c0 := mul_le_mul_of_nonneg_left hJ0_s (show 0 ≤ p4pp_b / 768 by positivity)
        have c1 := mul_le_mul_of_nonneg_left hJ1_s (show 0 ≤ 2 * p4p_b / 768 by positivity)
        have c2 := mul_le_mul_of_nonneg_left hJ2_s (show 0 ≤ p4_b / 768 by positivity)
        have hring : (p4_b * r3 / 3 + p4p_b * r2 + p4pp_b * r1) / 768 =
            p4_b / 768 * (r3 / 3) + 2 * p4p_b / 768 * (r2 / 2) + p4pp_b / 768 * r1 := by ring
        linarith only [h, c0, c1, c2, hring]
  -- Now prove s^4 * rem_poly(a, t, u, v, wm) >= 0:
  have hM1_nn : 0 ≤ a ^ 2 + t * v := by
    have : 0 ≤ M1 := Finset.sum_nonneg (fun k hk => mul_nonneg (Real.exp_pos _).le (by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hkn : (k : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ n)
      exact sub_nonneg.mpr (Real.log_le_log (by linarith) hkn)))
    have : 0 ≤ M1 / N := div_nonneg this hN0.le
    linarith [show a ^ 2 + t * v = M1 / N by dsimp only [v, t]; field_simp [hN0.ne']; ring]
  refine curvature_of_one_sided S M1 M2 N a u v wm hN0 hS_pos hM2_nn ha0
    (by dsimp only [u, t]; field_simp [hN0.ne']; ring_nf; rfl)
    hM1_nn
    (by dsimp only [v, t]; field_simp [hN0.ne']; ring_nf; rfl)
    (by dsimp only [wm, t]; field_simp [hN0.ne']; ring_nf; rfl)
    ?_
  suffices hs4 : 0 ≤ s ^ 4 * (-2 * a ^ 4 * u + 4 * a ^ 3 * v - a ^ 2 * wm + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u * v + 2 * a * v ^ 2 - 2 * a ^ 3 * u ^ 2 - 2 * a * u * wm + wm / 4) +
      t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * wm)) by
    exact nonneg_of_mul_nonneg_right hs4 (pow_pos (by linarith) 4)
  have hs4_eq : s ^ 4 * (-2 * a ^ 4 * u + 4 * a ^ 3 * v - a ^ 2 * wm + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u * v + 2 * a * v ^ 2 - 2 * a ^ 3 * u ^ 2 - 2 * a * u * wm + wm / 4) +
      t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * wm)) =
      (-2 * u + 4 * s * v - s ^ 2 * wm + s / 2) +
      t * (4 * s ^ 2 * u * v + 2 * s ^ 3 * v ^ 2 - 2 * s * u ^ 2 - 2 * s ^ 3 * u * wm + s ^ 4 * wm / 4) +
      t ^ 2 * s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * wm) := by
    dsimp only [a]; field_simp [show s ≠ 0 by linarith]
  rw [hs4_eq]
  have hu_bd' : |u - (p / 12 + (-rho * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1))) +
      (-(p * (p - 1) * (p - 2)) * t / 768 + rho * (p * (p - 1) * (p - 2)) / 768))| ≤ e0_bd := by
    convert hu_bd using 3; dsimp only [bc0, b4_0, C30, s, t]; ring
  have hv_bd' : |v - (-1 / 12 + rho * (((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1)) * L) +
      (-(-(3 * p ^ 2 - 6 * p + 2)) * t / 768 + rho * (p * (p - 1) * (p - 2) * L + -(3 * p ^ 2 - 6 * p + 2)) / 768))| ≤ e1_bd := by
    convert hv_bd using 3; dsimp only [bc1, b4_1, C30, C31, s, t]; ring
  have hw_bd' : |wm - (rho * (-2 / (p + 1) ^ 3 + 2 * L * ((p + 1) ^ 2 - 12) / (12 * (p + 1) ^ 2) -
      L ^ 2 * (p + 1 - 3) * (p + 1 - 4) / (12 * (p + 1))) +
      (-(6 * p - 6) * t / 768 + rho * (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) / 768))| ≤ e2_bd := by
    convert hw_bd using 3; dsimp only [bc2, b4_2, F3_2_poly, C30, C32, s, t]; ring
  exact strip2_algebra p p0 p1 r0 r1 r2 r3 rm t0 p4_b p4p_b p4pp_b c30_b c31_b
    hp0_ge hp1_le hp_lo hp_hi hr0_0 hr1_0 hr2_0 hr3_0 hrm_0 ht0_0 hp4_0 hp4p_0 hp4pp_0 hc30_0 hc31_0
    L rho t u v wm hL5 hrho0 ht0_pos ht_le hrho_0 hrho_1 hrho_m hc30_bd hc31_bd
    use_inv_r hinv_ok bc_lb hbc_lb use_short_f32 hshort_ok use_tight_q htight_ok
    U_bd V_bd W_neg v_min t_gain hU_ok hU_nn hV_ok hWneg_ok hv_min_nn hv_min_ok hCw_ok ht_gain_nn ht_gain_le
    hu_bd' hv_bd' hw_bd' hnum

private lemma strip2_bc_lb_sep {p L rho p0 rho_lo c1_min c2_min r1 r2 : ℝ}
    (hp0 : 2 ≤ p0) (hp : p0 ≤ p) (hL0 : 0 ≤ L) (hrho0 : 0 ≤ rho)
    (hrlo : rho_lo ≤ rho)
    (hc1 : c1_min ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6) (hc1_np : c1_min ≤ 0)
    (hc2 : c2_min ≤ (p + 1) * (p - 2) * (p - 3) / 12) (hc2_np : c2_min ≤ 0)
    (hr1 : rho * L ≤ r1) (hr2 : rho * L ^ 2 ≤ r2) :
    (3 * (p0 + 1) - 7) / 6 * rho_lo + c1_min * r1 + c2_min * r2 ≤
      rho * ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
        (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
  have h0 : (3 * (p0 + 1) - 7) / 6 * rho_lo ≤ rho * ((3 * (p + 1) - 7) / 6) := by
    have ha : (3 * (p0 + 1) - 7) / 6 ≤ (3 * (p + 1) - 7) / 6 := by linarith
    have hb : (3 * (p0 + 1) - 7) / 6 * rho_lo ≤ (3 * (p0 + 1) - 7) / 6 * rho :=
      mul_le_mul_of_nonneg_left hrlo (by linarith)
    have hc : (3 * (p0 + 1) - 7) / 6 * rho ≤ (3 * (p + 1) - 7) / 6 * rho :=
      mul_le_mul_of_nonneg_right ha hrho0
    linarith
  have h1 : c1_min * r1 ≤ rho * ((-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L) := by
    have ha : c1_min * r1 ≤ c1_min * (rho * L) := mul_le_mul_of_nonpos_left hr1 hc1_np
    have hb : c1_min * (rho * L) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (rho * L) :=
      mul_le_mul_of_nonneg_right hc1 (mul_nonneg hrho0 hL0)
    linarith
  have h2 : c2_min * r2 ≤ rho * ((p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
    have ha : c2_min * r2 ≤ c2_min * (rho * L ^ 2) := mul_le_mul_of_nonpos_left hr2 hc2_np
    have hb : c2_min * (rho * L ^ 2) ≤ (p + 1) * (p - 2) * (p - 3) / 12 * (rho * L ^ 2) :=
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg hrho0 (sq_nonneg L))
    linarith
  linarith

private lemma strip2_p4_le1 {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    |p * (p - 1) * (p - 2) * (p - 3)| ≤ 1 := by
  have hnp : p * (p - 1) * (p - 2) * (p - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by nlinarith) (by linarith)) (by linarith)
  have hge : -1 ≤ p * (p - 1) * (p - 2) * (p - 3) := by
    have hid : 1 + p * (p - 1) * (p - 2) * (p - 3) = (p ^ 2 - 3 * p + 1) ^ 2 := by ring
    linarith [sq_nonneg (p ^ 2 - 3 * p + 1)]
  rw [abs_of_nonpos hnp]; linarith

private lemma strip2_poly_q1 {p : ℝ} (hlo : 2 ≤ p) (hhi : p ≤ 9 / 4) :
    |p * (p - 1) * (p - 2) * (p - 3)| ≤ 1 ∧
    |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ 9 / 4 ∧
    |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 2 ∧
    p * (p - 1) * (p - 2) ≤ 1 ∧
    3 * p ^ 2 - 6 * p + 2 ≤ 4 ∧
    (0 : ℝ) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ∧
    -(1 / 16 : ℝ) ≤ (p + 1) * (p - 2) * (p - 3) / 12 := by
  set d1 : ℝ := 4 * (p - 2)
  set d2 : ℝ := 4 * (9 / 4 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  refine ⟨strip2_p4_le1 hlo (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) = 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by ring
    rw [heq, abs_le]
    constructor
    · have hid : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 9 / 4 =
          1 / 4 * d2 ^ 3 + 3 * (1 / 12) * d1 * d2 ^ 2 + 3 * (1 / 24) * d1 ^ 2 * d2 + 3 / 16 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 9 / 4 := by rw [hid]; positivity
      linarith
    · have hid : 9 / 4 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          17 / 4 * d2 ^ 3 + 3 * (53 / 12) * d1 * d2 ^ 2 + 3 * (107 / 24) * d1 ^ 2 * d2 + 69 / 16 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ 9 / 4 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by rw [hid]; positivity
      linarith
  · have heq : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) = 12 * p ^ 2 - 36 * p + 22 := by ring
    rw [heq, abs_le]; constructor <;> nlinarith
  · have : p * (p - 1) * (p - 2) ≤ (9 / 4) * (5 / 4) * (1 / 4) := by
      have ha : 0 ≤ p * (p - 1) := by nlinarith
      have hb : p * (p - 1) ≤ (9 / 4) * (5 / 4) := by nlinarith
      exact mul_le_mul hb (by linarith) (by linarith) (by norm_num)
    linarith
  · nlinarith
  · nlinarith
  · have hid : (p + 1) * (p - 2) * (p - 3) / 12 + 1 / 16 =
        1 / 16 * d2 ^ 3 + 3 * (1 / 24) * d1 * d2 ^ 2 + 3 * (7 / 288) * d1 ^ 2 * d2 + 3 / 256 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ (p + 1) * (p - 2) * (p - 3) / 12 + 1 / 16 := by rw [hid]; positivity
    linarith

private lemma strip2_poly_q2 {p : ℝ} (hlo : 9 / 4 ≤ p) (hhi : p ≤ 5 / 2) :
    |p * (p - 1) * (p - 2) * (p - 3)| ≤ 1 ∧
    |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ 11 / 5 ∧
    |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 7 ∧
    p * (p - 1) * (p - 2) ≤ 2 ∧
    3 * p ^ 2 - 6 * p + 2 ≤ 6 ∧
    (0 : ℝ) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ∧
    -(7 / 96 : ℝ) ≤ (p + 1) * (p - 2) * (p - 3) / 12 := by
  set d1 : ℝ := 4 * (p - 9 / 4)
  set d2 : ℝ := 4 * (5 / 2 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  refine ⟨strip2_p4_le1 (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) = 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by ring
    rw [heq, abs_le]
    constructor
    · have hid : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 11 / 5 =
          11 / 80 * d2 ^ 3 + 3 * (17 / 60) * d1 * d2 ^ 2 + 3 * (37 / 60) * d1 ^ 2 * d2 + 6 / 5 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 11 / 5 := by rw [hid]; positivity
      linarith
    · have hid : 11 / 5 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          341 / 80 * d2 ^ 3 + 3 * (247 / 60) * d1 * d2 ^ 2 + 3 * (227 / 60) * d1 ^ 2 * d2 + 16 / 5 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ 11 / 5 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by rw [hid]; positivity
      linarith
  · have heq : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) = 12 * p ^ 2 - 36 * p + 22 := by ring
    rw [heq, abs_le]; constructor <;> nlinarith
  · have : p * (p - 1) * (p - 2) ≤ (5 / 2) * (3 / 2) * (1 / 2) := by
      have hb : p * (p - 1) ≤ (5 / 2) * (3 / 2) := by nlinarith
      exact mul_le_mul hb (by linarith) (by linarith) (by norm_num)
    linarith
  · nlinarith
  · nlinarith
  · have hid : (p + 1) * (p - 2) * (p - 3) / 12 + 7 / 96 =
        17 / 768 * d2 ^ 3 + 3 * (11 / 1152) * d1 * d2 ^ 2 + 3 * (1 / 576) * d1 ^ 2 * d2 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ (p + 1) * (p - 2) * (p - 3) / 12 + 7 / 96 := by rw [hid]; positivity
    linarith

private lemma strip2_poly_q3 {p : ℝ} (hlo : 5 / 2 ≤ p) (hhi : p ≤ 11 / 4) :
    |p * (p - 1) * (p - 2) * (p - 3)| ≤ 1 ∧
    |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ 2 ∧
    |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 14 ∧
    p * (p - 1) * (p - 2) ≤ 4 ∧
    3 * p ^ 2 - 6 * p + 2 ≤ 9 ∧
    -(9 / 32 : ℝ) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ∧
    -(3 / 40 : ℝ) ≤ (p + 1) * (p - 2) * (p - 3) / 12 := by
  set d1 : ℝ := 4 * (p - 5 / 2)
  set d2 : ℝ := 4 * (11 / 4 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  refine ⟨strip2_p4_le1 (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) = 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by ring
    rw [heq, abs_le]
    constructor
    · have hid : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 2 =
          1 * d2 ^ 3 + 3 * (19 / 12) * d1 * d2 ^ 2 + 3 * (29 / 12) * d1 ^ 2 * d2 + 57 / 16 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 2 := by rw [hid]; positivity
      linarith
    · have hid : 2 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          3 * d2 ^ 3 + 3 * (29 / 12) * d1 * d2 ^ 2 + 3 * (19 / 12) * d1 ^ 2 * d2 + 7 / 16 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ 2 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by rw [hid]; positivity
      linarith
  · have heq : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) = 12 * p ^ 2 - 36 * p + 22 := by ring
    rw [heq, abs_le]; constructor <;> nlinarith
  · have : p * (p - 1) * (p - 2) ≤ (11 / 4) * (7 / 4) * (3 / 4) := by
      have hb : p * (p - 1) ≤ (11 / 4) * (7 / 4) := by nlinarith
      exact mul_le_mul hb (by linarith) (by linarith) (by norm_num)
    linarith
  · nlinarith
  · nlinarith
  · have hid : (p + 1) * (p - 2) * (p - 3) / 12 + 3 / 40 =
        1 / 480 * d2 ^ 3 + 3 * (1 / 2880) * d1 * d2 ^ 2 + 3 * (3 / 640) * d1 ^ 2 * d2 + 21 / 1280 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ (p + 1) * (p - 2) * (p - 3) / 12 + 3 / 40 := by rw [hid]; positivity
    linarith

private lemma strip2_poly_q4 {p : ℝ} (hlo : 11 / 4 ≤ p) (hhi : p ≤ 3) :
    |p * (p - 1) * (p - 2) * (p - 3)| ≤ 1 ∧
    |(p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)| ≤ 6 ∧
    |2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1))| ≤ 22 ∧
    p * (p - 1) * (p - 2) ≤ 6 ∧
    3 * p ^ 2 - 6 * p + 2 ≤ 11 ∧
    -(2 / 3 : ℝ) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ∧
    -(15 / 256 : ℝ) ≤ (p + 1) * (p - 2) * (p - 3) / 12 := by
  set d1 : ℝ := 4 * (p - 11 / 4)
  set d2 : ℝ := 4 * (3 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  refine ⟨strip2_p4_le1 (by linarith) hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) = 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by ring
    rw [heq, abs_le]
    constructor
    · have hid : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 6 =
          121 / 16 * d2 ^ 3 + 3 * (209 / 24) * d1 * d2 ^ 2 + 3 * (61 / 6) * d1 ^ 2 * d2 + 12 * d1 ^ 3 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) + 6 := by rw [hid]; positivity
      linarith
    · have hid : 6 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          71 / 16 * d2 ^ 3 + 3 * (79 / 24) * d1 * d2 ^ 2 + 3 * (11 / 6) * d1 ^ 2 * d2 := by
        dsimp only [d1, d2]; ring
      have : 0 ≤ 6 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by rw [hid]; positivity
      linarith
  · have heq : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) = 12 * p ^ 2 - 36 * p + 22 := by ring
    rw [heq, abs_le]; constructor <;> nlinarith
  · have : p * (p - 1) * (p - 2) ≤ 3 * 2 * 1 := by
      have hb : p * (p - 1) ≤ 3 * 2 := by nlinarith
      exact mul_le_mul hb (by linarith) (by linarith) (by norm_num)
    linarith
  · nlinarith
  · nlinarith
  · have hid : (p + 1) * (p - 2) * (p - 3) / 12 + 15 / 256 =
        3 * (3 / 256) * d1 * d2 ^ 2 + 3 * (71 / 2304) * d1 ^ 2 * d2 + 15 / 256 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ (p + 1) * (p - 2) * (p - 3) / 12 + 15 / 256 := by rw [hid]; positivity
    linarith

private lemma strip2_bc_lin_56_q3 {p L : ℝ} (hlo : 5 / 2 ≤ p) (hhi : p ≤ 11 / 4)
    (hL0 : 8 / 5 ≤ L) (hL1 : L ≤ 9 / 5) :
    0 ≤ (3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
      (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2 := by
  set d1 : ℝ := 4 * (p - 5 / 2)
  set d2 : ℝ := 4 * (11 / 4 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  have hc1_le : (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ≤ 1 / 24 := by nlinarith
  have hc2_np : (p + 1) * (p - 2) * (p - 3) / 12 ≤ 0 := by
    have : (p - 2) * (p - 3) ≤ 0 := by nlinarith
    nlinarith
  have h1 : -(1 / 120 : ℝ) ≤ (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (L - 9 / 5) := by
    have hL_diff : L - 9 / 5 ≤ 0 := by linarith
    have := mul_le_mul_of_nonpos_right hc1_le hL_diff
    linarith
  have h2 : (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 ≤
      (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2 := by
    have hL2 : L ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL1 2
    exact mul_le_mul_of_nonpos_left hL2 hc2_np
  have hbase : 0 ≤ (3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (9 / 5) +
      (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 - 1 / 120 := by
    have hid : (3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (9 / 5) +
        (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 - 1 / 120 =
        331 / 800 * d2 ^ 3 + 3 * (1319 / 4800) * d1 * d2 ^ 2 +
        3 * (1313 / 9600) * d1 ^ 2 * d2 + 1 / 256 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    rw [hid]; positivity
  linarith

private lemma strip2_bc_lin_q4_mono {p L Lhi : ℝ} (hlo : 11 / 4 ≤ p) (hhi : p ≤ 3)
    (hL0 : 0 ≤ L) (hL1 : L ≤ Lhi) :
    (3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * Lhi +
      (p + 1) * (p - 2) * (p - 3) / 12 * Lhi ^ 2 ≤
    (3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
      (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2 := by
  have hc1_np : (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 ≤ 0 := by nlinarith
  have hc2_np : (p + 1) * (p - 2) * (p - 3) / 12 ≤ 0 := by
    have : (p - 2) * (p - 3) ≤ 0 := by nlinarith
    nlinarith
  have h1 := mul_le_mul_of_nonpos_left hL1 hc1_np
  have h2 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hL0 hL1 2) hc2_np
  linarith

private lemma strip2_exp_N8 {L : ℝ} (hL2 : 2 ≤ L) {α : ℝ} (hα : 0 < α) (k : ℕ)
    {M C rk : ℝ} {a b : ℕ} (hb : 0 < b) (hC : 0 < C)
    (hM : max (2 : ℝ) ((k : ℝ) / α) = M)
    (hab : -α * M = -((a : ℝ) / (b : ℝ)))
    (he : (1 : ℝ) < C ^ b * (27182818283 / 10000000000 : ℝ) ^ a)
    (hfin : M ^ k * C ≤ rk) :
    Real.exp (-α * L) * L ^ k ≤ rk := by
  have h1 := pow_mul_exp_neg_le hα k (by norm_num : (0 : ℝ) ≤ 2) hL2
  dsimp only at h1
  rw [hM, hab] at h1
  have h2 : Real.exp (-((a : ℝ) / (b : ℝ))) ≤ C := exp_neg_rat_le hb hC he
  have hM0 : 0 ≤ M := by rw [← hM]; exact le_trans (by norm_num) (le_max_left _ _)
  have h3 : M ^ k * Real.exp (-((a : ℝ) / (b : ℝ))) ≤ M ^ k * C :=
    mul_le_mul_of_nonneg_left h2 (pow_nonneg hM0 k)
  linarith [mul_comm (Real.exp (-α * L)) (L ^ k)]

private lemma strip2_rm_N8 {L : ℝ} (hL2 : 2 ≤ L) {α : ℝ} (hα : 0 < α)
    {Mu C rm : ℝ} {a b : ℕ} (hb : 0 < b) (hC : 0 < C)
    (hMu : max (4 / 5 : ℝ) ((2 : ℕ) / α) = Mu)
    (hab : -α * (6 / 5) + (-α * Mu) = -((a : ℝ) / (b : ℝ)))
    (he : (1 : ℝ) < C ^ b * (27182818283 / 10000000000 : ℝ) ^ a)
    (hfin : Mu ^ 2 * C ≤ rm) :
    Real.exp (-α * L) * (L - 6 / 5) ^ 2 ≤ rm := by
  set u : ℝ := L - 6 / 5
  have hu : 4 / 5 ≤ u := by dsimp only [u]; linarith
  have h1 := pow_mul_exp_neg_le hα 2 (by norm_num : (0 : ℝ) ≤ 4 / 5) hu
  dsimp only at h1
  rw [hMu] at h1
  have hrew : Real.exp (-α * L) * u ^ 2 = Real.exp (-α * (6 / 5)) * (u ^ 2 * Real.exp (-α * u)) := by
    have : -α * L = -α * (6 / 5) + (-α * u) := by dsimp only [u]; ring
    rw [this, Real.exp_add]; ring
  rw [hrew]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-α * (6 / 5))).le
  have hrew2 : Real.exp (-α * (6 / 5)) * (Mu ^ 2 * Real.exp (-α * Mu)) =
      Mu ^ 2 * Real.exp (-((a : ℝ) / (b : ℝ))) := by
    rw [← hab, Real.exp_add]; ring
  rw [hrew2] at h2
  have h3 : Real.exp (-((a : ℝ) / (b : ℝ))) ≤ C := exp_neg_rat_le hb hC he
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Mu)
  linarith

private lemma strip2_rho_mono {p p0 L : ℝ} (hp : p0 ≤ p) (hL0 : 0 ≤ L) :
    Real.exp ((1 - p) * L) ≤ Real.exp (-(p0 - 1) * L) :=
  Real.exp_le_exp.mpr (by nlinarith)

private lemma strip2_rho_mono' {p α L : ℝ} (hα : α ≤ p - 1) (hL0 : 0 ≤ L) :
    Real.exp ((1 - p) * L) ≤ Real.exp (-α * L) :=
  Real.exp_le_exp.mpr (by nlinarith)

set_option maxHeartbeats 800000 in
private lemma strip2_main (n : ℕ) (hn : 4 ≤ n) (p : ℝ) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  have hN5 : 5 ≤ N := by dsimp only [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hL5 : 8 / 5 ≤ L := by
    have := Real.log_le_log (by norm_num) hN5; linarith [log_five_gt]
  have hL0 : 0 ≤ L := by linarith
  by_cases hn7 : 7 ≤ n
  · -- Case N >= 8 (L >= 2, t <= 1/64):
    have hN8 : 8 ≤ N := by dsimp only [N]; exact_mod_cast (show 8 ≤ n + 1 by omega)
    have hL2 : 2 ≤ L := by
      have := Real.log_le_log (by norm_num) hN8; linarith [log_eight_gt]
    have ht64 : 1 / N ^ 2 ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (pow_pos hN0 2) (by norm_num)]; nlinarith
    by_cases hp_94 : p ≤ 9 / 4
    · obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q1 hp2 hp_94
      have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 8 := by
        refine (strip2_rho_mono hp2 hL0).trans ?_
        have h1 : Real.exp (-(2 - 1 : ℝ) * L) ≤ Real.exp (-((1 : ℕ) / (1 : ℕ) : ℝ) * Real.log 8) :=
          Real.exp_le_exp.mpr (by have := Real.log_le_log (by norm_num) hN8; dsimp only [L]; norm_num; linarith)
        exact h1.trans (rpow_neg_rat_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      have hr1 : Real.exp ((1 - p) * L) * L ≤ 7 / 25 := by
        refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 1) (by linarith) hL0) hL0).trans ?_
        simpa [pow_one] using strip2_exp_N8 hL2 (α := 1) (by norm_num) 1 (M := 2) (C := 7 / 50) (rk := 7 / 25)
          (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 11 / 20 := by
        refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 1) (by linarith) hL0) (sq_nonneg L)).trans ?_
        simpa using strip2_exp_N8 hL2 (α := 1) (by norm_num) 2 (M := 2) (C := 11 / 80) (rk := 11 / 20)
          (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 7 / 5 := by
        refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 1) (by linarith) hL0) (pow_nonneg hL0 3)).trans ?_
        simpa using strip2_exp_N8 hL2 (α := 1) (by norm_num) 3 (M := 3) (C := 7 / 135) (rk := 7 / 5)
          (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 6 := by
        refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 1) (by linarith) hL0) (sq_nonneg _)).trans ?_
        simpa using strip2_rm_N8 hL2 (α := 1) (by norm_num) (Mu := 2) (C := 1 / 24) (rm := 1 / 6)
          (a := 16) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hbc : -(1 / 16 : ℝ) * (11 / 20) ≤ Real.exp ((1 - p) * L) *
          ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
            (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
        simpa using strip2_bc_lb_sep (p0 := 2) (rho_lo := 0) (c1_min := 0) (c2_min := -(1 / 16))
          (r1 := 7 / 25) (r2 := 11 / 20) (by norm_num) hp2 hL0 (Real.exp_pos _).le (Real.exp_pos _).le
          hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
      exact strip2_box_core n hn p 2 (9 / 4) (1 / 8) (7 / 25) (11 / 20) (7 / 5) (1 / 6) (1 / 64)
        1 (9 / 4) 2 1 4 (by norm_num) (by norm_num) hp2 hp_94
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht64 hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
        true (fun _ => ⟨by norm_num, hL2⟩) (-(1 / 16) * (11 / 20)) hbc
        false (fun h => by cases h) false (fun h => by cases h)
        (22 / 100) (1 / 10) (4 / 100) (1 / 16) 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by positivity) (by norm_num)
    · by_cases hp_52 : p ≤ 5 / 2
      · have hp_lo : 9 / 4 ≤ p := le_of_not_ge hp_94
        obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q2 hp_lo hp_52
        have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 12 := by
          refine (strip2_rho_mono hp_lo hL0).trans ?_
          have h1 : Real.exp (-(9 / 4 - 1 : ℝ) * L) ≤ Real.exp (-((5 : ℕ) / (4 : ℕ) : ℝ) * Real.log 8) :=
            Real.exp_le_exp.mpr (by have := Real.log_le_log (by norm_num) hN8; dsimp only [L]; norm_num; linarith)
          exact h1.trans (rpow_neg_rat_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        have hr1 : Real.exp ((1 - p) * L) * L ≤ 1 / 6 := by
          refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 5 / 4) (by linarith) hL0) hL0).trans ?_
          simpa [pow_one] using strip2_exp_N8 hL2 (α := 5 / 4) (by norm_num) 1 (M := 2) (C := 1 / 12) (rk := 1 / 6)
            (a := 5) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 7 / 20 := by
          refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 5 / 4) (by linarith) hL0) (sq_nonneg L)).trans ?_
          simpa using strip2_exp_N8 hL2 (α := 5 / 4) (by norm_num) 2 (M := 2) (C := 7 / 80) (rk := 7 / 20)
            (a := 5) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 3 / 4 := by
          refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 5 / 4) (by linarith) hL0) (pow_nonneg hL0 3)).trans ?_
          simpa using strip2_exp_N8 hL2 (α := 5 / 4) (by norm_num) 3 (M := 12 / 5) (C := 125 / 2304) (rk := 3 / 4)
            (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 10 := by
          refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 5 / 4) (by linarith) hL0) (sq_nonneg _)).trans ?_
          simpa using strip2_rm_N8 hL2 (α := 5 / 4) (by norm_num) (Mu := 8 / 5) (C := 5 / 128) (rm := 1 / 10)
            (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hbc : -(7 / 96 : ℝ) * (7 / 20) ≤ Real.exp ((1 - p) * L) *
            ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
              (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
          simpa using strip2_bc_lb_sep (p0 := 9 / 4) (rho_lo := 0) (c1_min := 0) (c2_min := -(7 / 96))
            (r1 := 1 / 6) (r2 := 7 / 20) (by norm_num) hp_lo hL0 (Real.exp_pos _).le (Real.exp_pos _).le
            hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
        exact strip2_box_core n hn p (9 / 4) (5 / 2) (1 / 12) (1 / 6) (7 / 20) (3 / 4) (1 / 10) (1 / 64)
          1 (11 / 5) 7 2 6 (by norm_num) (by norm_num) hp_lo hp_52
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          ht64 hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
          true (fun _ => ⟨by norm_num, hL2⟩) (-(7 / 96) * (7 / 20)) hbc
          false (fun h => by cases h) false (fun h => by cases h)
          (23 / 100) (1 / 10) (3 / 100) (1 / 16) 0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by positivity) (by norm_num)
      · by_cases hp_114 : p ≤ 11 / 4
        · have hp_lo : 5 / 2 ≤ p := le_of_not_ge hp_52
          obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q3 hp_lo hp_114
          have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 20 := by
            refine (strip2_rho_mono hp_lo hL0).trans ?_
            have h1 : Real.exp (-(5 / 2 - 1 : ℝ) * L) ≤ Real.exp (-((3 : ℕ) / (2 : ℕ) : ℝ) * Real.log 8) :=
              Real.exp_le_exp.mpr (by have := Real.log_le_log (by norm_num) hN8; dsimp only [L]; norm_num; linarith)
            exact h1.trans (rpow_neg_rat_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          have hr1 : Real.exp ((1 - p) * L) * L ≤ 1 / 10 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 3 / 2) (by linarith) hL0) hL0).trans ?_
            simpa [pow_one] using strip2_exp_N8 hL2 (α := 3 / 2) (by norm_num) 1 (M := 2) (C := 1 / 20) (rk := 1 / 10)
              (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 1 / 5 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 3 / 2) (by linarith) hL0) (sq_nonneg L)).trans ?_
            simpa using strip2_exp_N8 hL2 (α := 3 / 2) (by norm_num) 2 (M := 2) (C := 1 / 20) (rk := 1 / 5)
              (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 2 / 5 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 3 / 2) (by linarith) hL0) (pow_nonneg hL0 3)).trans ?_
            simpa using strip2_exp_N8 hL2 (α := 3 / 2) (by norm_num) 3 (M := 2) (C := 1 / 20) (rk := 2 / 5)
              (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 24 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 3 / 2) (by linarith) hL0) (sq_nonneg _)).trans ?_
            simpa using strip2_rm_N8 hL2 (α := 3 / 2) (by norm_num) (Mu := 4 / 3) (C := 3 / 128) (rm := 1 / 24)
              (a := 19) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hbc : -(9 / 32 : ℝ) * (1 / 10) + -(3 / 40) * (1 / 5) ≤ Real.exp ((1 - p) * L) *
              ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
            simpa using strip2_bc_lb_sep (p0 := 5 / 2) (rho_lo := 0) (c1_min := -(9 / 32)) (c2_min := -(3 / 40))
              (r1 := 1 / 10) (r2 := 1 / 5) (by norm_num) hp_lo hL0 (Real.exp_pos _).le (Real.exp_pos _).le
              hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
          exact strip2_box_core n hn p (5 / 2) (11 / 4) (1 / 20) (1 / 10) (1 / 5) (2 / 5) (1 / 24) (1 / 64)
            1 2 14 4 9 (by norm_num) (by norm_num) hp_lo hp_114
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ht64 hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
            false (fun h => by cases h) (-(9 / 32) * (1 / 10) + -(3 / 40) * (1 / 5)) hbc
            false (fun h => by cases h) false (fun h => by cases h)
            (25 / 100) (9 / 100) (2 / 100) (1 / 14) 0
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by positivity) (by norm_num)
        · have hp_lo : 11 / 4 ≤ p := le_of_not_ge hp_114
          obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q4 hp_lo hp3
          have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 32 := by
            refine (strip2_rho_mono hp_lo hL0).trans ?_
            have h1 : Real.exp (-(11 / 4 - 1 : ℝ) * L) ≤ Real.exp (-((7 : ℕ) / (4 : ℕ) : ℝ) * Real.log 8) :=
              Real.exp_le_exp.mpr (by have := Real.log_le_log (by norm_num) hN8; dsimp only [L]; norm_num; linarith)
            exact h1.trans (rpow_neg_rat_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          have hr1 : Real.exp ((1 - p) * L) * L ≤ 1 / 16 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 7 / 4) (by linarith) hL0) hL0).trans ?_
            simpa [pow_one] using strip2_exp_N8 hL2 (α := 7 / 4) (by norm_num) 1 (M := 2) (C := 1 / 32) (rk := 1 / 16)
              (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 1 / 8 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 7 / 4) (by linarith) hL0) (sq_nonneg L)).trans ?_
            simpa using strip2_exp_N8 hL2 (α := 7 / 4) (by norm_num) 2 (M := 2) (C := 1 / 32) (rk := 1 / 8)
              (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 1 / 4 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 7 / 4) (by linarith) hL0) (pow_nonneg hL0 3)).trans ?_
            simpa using strip2_exp_N8 hL2 (α := 7 / 4) (by norm_num) 3 (M := 2) (C := 1 / 32) (rk := 1 / 4)
              (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 45 := by
            refine (mul_le_mul_of_nonneg_right (strip2_rho_mono' (α := 7 / 4) (by linarith) hL0) (sq_nonneg _)).trans ?_
            simpa using strip2_rm_N8 hL2 (α := 7 / 4) (by norm_num) (Mu := 8 / 7) (C := 49 / 2880) (rm := 1 / 45)
              (a := 41) (b := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hbc : -(2 / 3 : ℝ) * (1 / 16) + -(15 / 256) * (1 / 8) ≤ Real.exp ((1 - p) * L) *
              ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
            simpa using strip2_bc_lb_sep (p0 := 11 / 4) (rho_lo := 0) (c1_min := -(2 / 3)) (c2_min := -(15 / 256))
              (r1 := 1 / 16) (r2 := 1 / 8) (by norm_num) hp_lo hL0 (Real.exp_pos _).le (Real.exp_pos _).le
              hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
          exact strip2_box_core n hn p (11 / 4) 3 (1 / 32) (1 / 16) (1 / 8) (1 / 4) (1 / 45) (1 / 64)
            1 6 22 6 11 (by norm_num) (by norm_num) hp_lo hp3
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ht64 hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
            false (fun h => by cases h) (-(2 / 3) * (1 / 16) + -(15 / 256) * (1 / 8)) hbc
            false (fun h => by cases h) false (fun h => by cases h)
            (26 / 100) (9 / 100) (2 / 100) (1 / 14) 0
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by positivity) (by norm_num)
  · -- Finite cases n = 4 (N=5), n = 5 (N=6), n = 6 (N=7):
    have hn_le6 : n ≤ 6 := by omega
    interval_cases hn_eq : n
    · -- N = 5 (L in [8/5, 13/8], t = 1/25):
      rw [← hn_eq]
      have hn4 : 4 ≤ n := by omega
      have hN_eq : N = 5 := by dsimp only [N]; rw [hn_eq]; norm_num
      have hL_hi : L ≤ 13 / 8 := by dsimp only [L]; rw [hN_eq]; exact log_five_lt.le
      have hL_lo : 8 / 5 ≤ L := by dsimp only [L]; rw [hN_eq]; exact log_five_gt.le
      have ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = 1 / 25 := by rw [hn_eq]; norm_num
      by_cases hp_94 : p ≤ 9 / 4
      · obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q1 hp2 hp_94
        have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 5 := by
          refine (strip2_rho_mono hp2 hL0).trans ?_
          dsimp only [L]; rw [hN_eq]
          have h1 := rpow_neg_rat_le (N := 5) (C := 1 / 5) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
        have hrlo : 1 / 8 ≤ Real.exp ((1 - p) * L) := by
          refine (rpow_neg_rat_ge (N := 5) (C := 1 / 8) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
          apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_five_gt]
        have hr1 : Real.exp ((1 - p) * L) * L ≤ 13 / 40 := by
          have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
        have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 169 / 320 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
        have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 2197 / 2560 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
        have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 25 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 17 / 40 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
        have hbc := strip2_bc_lb_sep (p0 := 2) (rho_lo := 1 / 8) (c1_min := 0) (c2_min := -(1 / 16))
          (r1 := 13 / 40) (r2 := 169 / 320) (by norm_num) hp2 hL0 (Real.exp_pos _).le hrlo
          hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
        exact strip2_box_core n hn4 p 2 (9 / 4) (1 / 5) (13 / 40) (169 / 320) (2197 / 2560) (1 / 25) (1 / 25)
          1 (9 / 4) 2 1 4 (by norm_num) (by norm_num) hp2 hp_94
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
          false (fun h => by cases h) _ hbc
          false (fun h => by cases h) false (fun h => by cases h)
          (21 / 100) (95 / 1000) (4 / 100) (7 / 100) (1 / 25)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
      · by_cases hp_52 : p ≤ 5 / 2
        · have hp_lo : 9 / 4 ≤ p := le_of_not_ge hp_94
          obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q2 hp_lo hp_52
          have hr0 : Real.exp ((1 - p) * L) ≤ 7 / 50 := by
            refine (strip2_rho_mono hp_lo hL0).trans ?_
            dsimp only [L]; rw [hN_eq]
            have h1 := rpow_neg_rat_le (N := 5) (C := 7 / 50) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
          have hrlo : 2 / 23 ≤ Real.exp ((1 - p) * L) := by
            refine (rpow_neg_rat_ge (N := 5) (C := 2 / 23) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
            apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_five_gt]
          have hr1 : Real.exp ((1 - p) * L) * L ≤ 91 / 400 := by
            have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
          have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 1183 / 3200 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
          have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 61 / 100 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
          have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 3 / 100 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 17 / 40 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
          have hbc := strip2_bc_lb_sep (p0 := 9 / 4) (rho_lo := 2 / 23) (c1_min := 0) (c2_min := -(7 / 96))
            (r1 := 91 / 400) (r2 := 1183 / 3200) (by norm_num) hp_lo hL0 (Real.exp_pos _).le hrlo
            hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
          exact strip2_box_core n hn4 p (9 / 4) (5 / 2) (7 / 50) (91 / 400) (1183 / 3200) (61 / 100) (3 / 100) (1 / 25)
            1 (11 / 5) 7 2 6 (by norm_num) (by norm_num) hp_lo hp_52
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
            false (fun h => by cases h) _ hbc
            false (fun h => by cases h) false (fun h => by cases h)
            (22 / 100) (95 / 1000) (3 / 100) (1 / 14) (1 / 25)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
        · by_cases hp_114 : p ≤ 11 / 4
          · have hp_lo : 5 / 2 ≤ p := le_of_not_ge hp_52
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, _, _⟩ := strip2_poly_q3 hp_lo hp_114
            have hr0 : Real.exp ((1 - p) * L) ≤ 9 / 100 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 5) (C := 9 / 100) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 117 / 800 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 1521 / 6400 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 2 / 5 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 50 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 17 / 40 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc : (0 : ℝ) ≤ Real.exp ((1 - p) * L) *
                ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                  (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) :=
              mul_nonneg (Real.exp_pos _).le (strip2_bc_lin_56_q3 hp_lo hp_114 hL_lo (by linarith))
            exact strip2_box_core n hn4 p (5 / 2) (11 / 4) (9 / 100) (117 / 800) (1521 / 6400) (2 / 5) (1 / 50) (1 / 25)
              1 2 14 4 9 (by norm_num) (by norm_num) hp_lo hp_114
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) 0 hbc
              true (fun _ => ⟨by norm_num, by linarith⟩) false (fun h => by cases h)
              (235 / 1000) (9 / 100) (12 / 1000) (75 / 1000) (1 / 25)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
          · have hp_lo : 11 / 4 ≤ p := le_of_not_ge hp_114
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, _, _⟩ := strip2_poly_q4 hp_lo hp3
            have hr0 : Real.exp ((1 - p) * L) ≤ 3 / 50 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 5) (C := 3 / 50) (a := 7) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 39 / 400 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 507 / 3200 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 3 / 10 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 80 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 17 / 40 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc : -(1 / 4 : ℝ) * (3 / 50) ≤ Real.exp ((1 - p) * L) *
                ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                  (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
              have hmono := strip2_bc_lin_q4_mono hp_lo hp3 hL0 hL_hi
              set d1 : ℝ := 4 * (p - 11 / 4)
              set d2 : ℝ := 4 * (3 - p)
              have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
              have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
              have hlin : -(1 / 4 : ℝ) ≤ (3 * (p + 1) - 7) / 6 +
                  (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (13 / 8) +
                  (p + 1) * (p - 2) * (p - 3) / 12 * (13 / 8) ^ 2 := by
                have hid : (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (13 / 8) +
                    (p + 1) * (p - 2) * (p - 3) / 12 * (13 / 8) ^ 2 + 1 / 4 =
                    17035 / 49152 * d2 ^ 3 + 3 * (8381 / 36864) * d1 * d2 ^ 2 +
                    3 * (85 / 768) * d1 ^ 2 * d2 := by
                  dsimp only [d1, d2]; ring
                have : 0 ≤ (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (13 / 8) +
                    (p + 1) * (p - 2) * (p - 3) / 12 * (13 / 8) ^ 2 + 1 / 4 := by rw [hid]; positivity
                linarith
              have ha := mul_le_mul_of_nonneg_left (le_trans hlin hmono) (Real.exp_pos ((1 - p) * L)).le
              linarith [hr0]
            exact strip2_box_core n hn4 p (11 / 4) 3 (3 / 50) (39 / 400) (507 / 3200) (3 / 10) (1 / 80) (1 / 25)
              1 6 22 6 11 (by norm_num) (by norm_num) hp_lo hp3
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) (-(1 / 4) * (3 / 50)) hbc
              true (fun _ => ⟨by norm_num, by linarith⟩) true (fun _ => ⟨by norm_num, by linarith⟩)
              (26 / 100) (9 / 100) (1 / 100) (1 / 13) (1 / 25)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
    · -- N = 6 (L in [16/9, 9/5], t = 1/36):
      rw [← hn_eq]
      have hn4 : 4 ≤ n := by omega
      have hN_eq : N = 6 := by dsimp only [N]; rw [hn_eq]; norm_num
      have hL_hi : L ≤ 9 / 5 := by dsimp only [L]; rw [hN_eq]; exact log_six_lt.le
      have hL_lo : 16 / 9 ≤ L := by dsimp only [L]; rw [hN_eq]; exact log_six_gt.le
      have ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = 1 / 36 := by rw [hn_eq]; norm_num
      by_cases hp_94 : p ≤ 9 / 4
      · obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q1 hp2 hp_94
        have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 6 := by
          refine (strip2_rho_mono hp2 hL0).trans ?_
          dsimp only [L]; rw [hN_eq]
          have h1 := rpow_neg_rat_le (N := 6) (C := 1 / 6) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
        have hrlo : 1 / 10 ≤ Real.exp ((1 - p) * L) := by
          refine (rpow_neg_rat_ge (N := 6) (C := 1 / 10) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
          apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_six_gt]
        have hr1 : Real.exp ((1 - p) * L) * L ≤ 3 / 10 := by
          have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
        have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 27 / 50 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
        have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 243 / 250 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
        have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 3 / 50 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 3 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
        have hbc := strip2_bc_lb_sep (p0 := 2) (rho_lo := 1 / 10) (c1_min := 0) (c2_min := -(1 / 16))
          (r1 := 3 / 10) (r2 := 27 / 50) (by norm_num) hp2 hL0 (Real.exp_pos _).le hrlo
          hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
        exact strip2_box_core n hn4 p 2 (9 / 4) (1 / 6) (3 / 10) (27 / 50) (243 / 250) (3 / 50) (1 / 36)
          1 (9 / 4) 2 1 4 (by norm_num) (by norm_num) hp2 hp_94
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
          false (fun h => by cases h) _ hbc
          false (fun h => by cases h) false (fun h => by cases h)
          (22 / 100) (1 / 10) (4 / 100) (1 / 15) (1 / 36)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
      · by_cases hp_52 : p ≤ 5 / 2
        · have hp_lo : 9 / 4 ≤ p := le_of_not_ge hp_94
          obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q2 hp_lo hp_52
          have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 9 := by
            refine (strip2_rho_mono hp_lo hL0).trans ?_
            dsimp only [L]; rw [hN_eq]
            have h1 := rpow_neg_rat_le (N := 6) (C := 1 / 9) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
          have hrlo : 1 / 15 ≤ Real.exp ((1 - p) * L) := by
            refine (rpow_neg_rat_ge (N := 6) (C := 1 / 15) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
            apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_six_gt]
          have hr1 : Real.exp ((1 - p) * L) * L ≤ 1 / 5 := by
            have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
          have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 9 / 25 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
          have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 81 / 125 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
          have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 25 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 3 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
          have hbc := strip2_bc_lb_sep (p0 := 9 / 4) (rho_lo := 1 / 15) (c1_min := 0) (c2_min := -(7 / 96))
            (r1 := 1 / 5) (r2 := 9 / 25) (by norm_num) hp_lo hL0 (Real.exp_pos _).le hrlo
            hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
          exact strip2_box_core n hn4 p (9 / 4) (5 / 2) (1 / 9) (1 / 5) (9 / 25) (81 / 125) (1 / 25) (1 / 36)
            1 (11 / 5) 7 2 6 (by norm_num) (by norm_num) hp_lo hp_52
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
            false (fun h => by cases h) _ hbc
            false (fun h => by cases h) false (fun h => by cases h)
            (23 / 100) (1 / 10) (3 / 100) (1 / 15) (1 / 36)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
        · by_cases hp_114 : p ≤ 11 / 4
          · have hp_lo : 5 / 2 ≤ p := le_of_not_ge hp_52
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, _, _⟩ := strip2_poly_q3 hp_lo hp_114
            have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 14 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 6) (C := 1 / 14) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 9 / 70 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 81 / 350 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 729 / 1750 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 3 / 100 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 3 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc : (0 : ℝ) ≤ Real.exp ((1 - p) * L) *
                ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                  (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) :=
              mul_nonneg (Real.exp_pos _).le (strip2_bc_lin_56_q3 hp_lo hp_114 (by linarith) hL_hi)
            exact strip2_box_core n hn4 p (5 / 2) (11 / 4) (1 / 14) (9 / 70) (81 / 350) (729 / 1750) (3 / 100) (1 / 36)
              1 2 14 4 9 (by norm_num) (by norm_num) hp_lo hp_114
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) 0 hbc
              true (fun _ => ⟨by norm_num, hL_hi⟩) false (fun h => by cases h)
              (25 / 100) (95 / 1000) (2 / 100) (1 / 14) (1 / 36)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
          · have hp_lo : 11 / 4 ≤ p := le_of_not_ge hp_114
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, _, _⟩ := strip2_poly_q4 hp_lo hp3
            have hr0 : Real.exp ((1 - p) * L) ≤ 11 / 250 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 6) (C := 11 / 250) (a := 7) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 99 / 1250 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 891 / 6250 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 3 / 10 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 50 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 3 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc : -(2 / 5 : ℝ) * (11 / 250) ≤ Real.exp ((1 - p) * L) *
                ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                  (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
              have hmono := strip2_bc_lin_q4_mono hp_lo hp3 hL0 hL_hi
              set d1 : ℝ := 4 * (p - 11 / 4)
              set d2 : ℝ := 4 * (3 - p)
              have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
              have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
              have hlin : -(2 / 5 : ℝ) ≤ (3 * (p + 1) - 7) / 6 +
                  (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (9 / 5) +
                  (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 := by
                have hid : (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (9 / 5) +
                    (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 + 2 / 5 =
                    1583 / 3840 * d2 ^ 3 + 3 * (447 / 1600) * d1 * d2 ^ 2 +
                    3 * (91 / 600) * d1 ^ 2 * d2 + 1 / 30 * d1 ^ 3 := by
                  dsimp only [d1, d2]; ring
                have : 0 ≤ (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * (9 / 5) +
                    (p + 1) * (p - 2) * (p - 3) / 12 * (9 / 5) ^ 2 + 2 / 5 := by rw [hid]; positivity
                linarith
              have ha := mul_le_mul_of_nonneg_left (le_trans hlin hmono) (Real.exp_pos ((1 - p) * L)).le
              linarith [hr0]
            exact strip2_box_core n hn4 p (11 / 4) 3 (11 / 250) (99 / 1250) (891 / 6250) (3 / 10) (1 / 50) (1 / 36)
              1 6 22 6 11 (by norm_num) (by norm_num) hp_lo hp3
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) (-(2 / 5) * (11 / 250)) hbc
              true (fun _ => ⟨by norm_num, hL_hi⟩) true (fun _ => ⟨by norm_num, hL_hi⟩)
              (26 / 100) (9 / 100) (1 / 100) (1 / 13) (1 / 36)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
    · -- N = 7 (L in [19/10, 2], t = 1/49):
      rw [← hn_eq]
      have hn4 : 4 ≤ n := by omega
      have hN_eq : N = 7 := by dsimp only [N]; rw [hn_eq]; norm_num
      have hL_hi : L ≤ 2 := by dsimp only [L]; rw [hN_eq]; exact log_seven_lt.le
      have hL_lo : 19 / 10 ≤ L := by dsimp only [L]; rw [hN_eq]; exact log_seven_gt.le
      have ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = 1 / 49 := by rw [hn_eq]; norm_num
      by_cases hp_94 : p ≤ 9 / 4
      · obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q1 hp2 hp_94
        have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 7 := by
          refine (strip2_rho_mono hp2 hL0).trans ?_
          dsimp only [L]; rw [hN_eq]
          have h1 := rpow_neg_rat_le (N := 7) (C := 1 / 7) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
        have hrlo : 1 / 12 ≤ Real.exp ((1 - p) * L) := by
          refine (rpow_neg_rat_ge (N := 7) (C := 1 / 12) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
          apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_seven_gt]
        have hr1 : Real.exp ((1 - p) * L) * L ≤ 2 / 7 := by
          have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
        have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 4 / 7 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
        have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 8 / 7 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
        have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 10 := by
          have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 4 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
        have hbc := strip2_bc_lb_sep (p0 := 2) (rho_lo := 1 / 12) (c1_min := 0) (c2_min := -(1 / 16))
          (r1 := 2 / 7) (r2 := 4 / 7) (by norm_num) hp2 hL0 (Real.exp_pos _).le hrlo
          hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
        exact strip2_box_core n hn4 p 2 (9 / 4) (1 / 7) (2 / 7) (4 / 7) (8 / 7) (1 / 10) (1 / 49)
          1 (9 / 4) 2 1 4 (by norm_num) (by norm_num) hp2 hp_94
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
          false (fun h => by cases h) _ hbc
          false (fun h => by cases h) false (fun h => by cases h)
          (22 / 100) (1 / 10) (4 / 100) (1 / 15) (1 / 49)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
      · by_cases hp_52 : p ≤ 5 / 2
        · have hp_lo : 9 / 4 ≤ p := le_of_not_ge hp_94
          obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q2 hp_lo hp_52
          have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 11 := by
            refine (strip2_rho_mono hp_lo hL0).trans ?_
            dsimp only [L]; rw [hN_eq]
            have h1 := rpow_neg_rat_le (N := 7) (C := 1 / 11) (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
          have hrlo : 1 / 19 ≤ Real.exp ((1 - p) * L) := by
            refine (rpow_neg_rat_ge (N := 7) (C := 1 / 19) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
            apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_seven_gt]
          have hr1 : Real.exp ((1 - p) * L) * L ≤ 2 / 11 := by
            have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
          have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 4 / 11 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
          have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 8 / 11 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
          have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 16 := by
            have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 4 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
          have hbc := strip2_bc_lb_sep (p0 := 9 / 4) (rho_lo := 1 / 19) (c1_min := 0) (c2_min := -(7 / 96))
            (r1 := 2 / 11) (r2 := 4 / 11) (by norm_num) hp_lo hL0 (Real.exp_pos _).le hrlo
            hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
          exact strip2_box_core n hn4 p (9 / 4) (5 / 2) (1 / 11) (2 / 11) (4 / 11) (8 / 11) (1 / 16) (1 / 49)
            1 (11 / 5) 7 2 6 (by norm_num) (by norm_num) hp_lo hp_52
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
            false (fun h => by cases h) _ hbc
            false (fun h => by cases h) false (fun h => by cases h)
            (23 / 100) (1 / 10) (3 / 100) (1 / 15) (1 / 49)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
        · by_cases hp_114 : p ≤ 11 / 4
          · have hp_lo : 5 / 2 ≤ p := le_of_not_ge hp_52
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, hc1, hc2⟩ := strip2_poly_q3 hp_lo hp_114
            have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 18 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 7) (C := 1 / 18) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hrlo : 1 / 31 ≤ Real.exp ((1 - p) * L) := by
              refine (rpow_neg_rat_ge (N := 7) (C := 1 / 31) (a := 7) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
              apply Real.exp_le_exp.mpr; dsimp only [L]; rw [hN_eq]; push_cast; nlinarith [log_seven_gt]
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 1 / 9 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 2 / 9 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 4 / 9 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 25 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 4 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc := strip2_bc_lb_sep (p0 := 5 / 2) (rho_lo := 1 / 31) (c1_min := -(9 / 32)) (c2_min := -(3 / 40))
              (r1 := 1 / 9) (r2 := 2 / 9) (by norm_num) hp_lo hL0 (Real.exp_pos _).le hrlo
              hc1 (by norm_num) hc2 (by norm_num) hr1 hr2
            exact strip2_box_core n hn4 p (5 / 2) (11 / 4) (1 / 18) (1 / 9) (2 / 9) (4 / 9) (1 / 25) (1 / 49)
              1 2 14 4 9 (by norm_num) (by norm_num) hp_lo hp_114
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) _ hbc
              false (fun h => by cases h) false (fun h => by cases h)
              (25 / 100) (95 / 1000) (2 / 100) (1 / 14) (1 / 49)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)
          · have hp_lo : 11 / 4 ≤ p := le_of_not_ge hp_114
            obtain ⟨hp4, hp4p, hp4pp, hc30, hc31, _, _⟩ := strip2_poly_q4 hp_lo hp3
            have hr0 : Real.exp ((1 - p) * L) ≤ 1 / 29 := by
              refine (strip2_rho_mono hp_lo hL0).trans ?_
              dsimp only [L]; rw [hN_eq]
              have h1 := rpow_neg_rat_le (N := 7) (C := 1 / 29) (a := 7) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (le_of_eq (congrArg Real.exp (by push_cast; ring))) h1
            have hr1 : Real.exp ((1 - p) * L) * L ≤ 2 / 29 := by
              have := mul_le_mul hr0 hL_hi hL0 (by norm_num); linarith
            have hr2 : Real.exp ((1 - p) * L) * L ^ 2 ≤ 4 / 29 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 2) (sq_nonneg L) (by norm_num); linarith
            have hr3 : Real.exp ((1 - p) * L) * L ^ 3 ≤ 8 / 29 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (by norm_num); linarith
            have hrm : Real.exp ((1 - p) * L) * (L - 6 / 5) ^ 2 ≤ 1 / 40 := by
              have := mul_le_mul hr0 (pow_le_pow_left₀ (by linarith) (show L - 6 / 5 ≤ 4 / 5 by linarith) 2) (sq_nonneg _) (by norm_num); linarith
            have hbc : -(1 / 2 : ℝ) * (1 / 29) ≤ Real.exp ((1 - p) * L) *
                ((3 * (p + 1) - 7) / 6 + (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * L +
                  (p + 1) * (p - 2) * (p - 3) / 12 * L ^ 2) := by
              have hmono := strip2_bc_lin_q4_mono hp_lo hp3 hL0 hL_hi
              set d1 : ℝ := 4 * (p - 11 / 4)
              set d2 : ℝ := 4 * (3 - p)
              have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
              have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
              have hlin : -(1 / 2 : ℝ) ≤ (3 * (p + 1) - 7) / 6 +
                  (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * 2 +
                  (p + 1) * (p - 2) * (p - 3) / 12 * 2 ^ 2 := by
                have hid : (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * 2 +
                    (p + 1) * (p - 2) * (p - 3) / 12 * 2 ^ 2 + 1 / 2 =
                    79 / 192 * d2 ^ 3 + 3 * (19 / 72) * d1 * d2 ^ 2 +
                    3 * (1 / 8) * d1 ^ 2 * d2 := by
                  dsimp only [d1, d2]; ring
                have : 0 ≤ (3 * (p + 1) - 7) / 6 +
                    (-3 * (p + 1) ^ 2 + 14 * (p + 1) - 12) / 6 * 2 +
                    (p + 1) * (p - 2) * (p - 3) / 12 * 2 ^ 2 + 1 / 2 := by rw [hid]; positivity
                linarith
              have ha := mul_le_mul_of_nonneg_left (le_trans hlin hmono) (Real.exp_pos ((1 - p) * L)).le
              linarith [hr0]
            exact strip2_box_core n hn4 p (11 / 4) 3 (1 / 29) (2 / 29) (4 / 29) (8 / 29) (1 / 40) (1 / 49)
              1 6 22 6 11 (by norm_num) (by norm_num) hp_lo hp3
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              ht_eq.le hr0 hr1 hr2 hr3 hrm hp4 hp4p hp4pp hc30 hc31
              false (fun h => by cases h) (-(1 / 2) * (1 / 29)) hbc
              false (fun h => by cases h) false (fun h => by cases h)
              (26 / 100) (9 / 100) (2 / 100) (1 / 14) (1 / 49)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) ht_eq.symm.le (by norm_num)

/-! ### Part 8: Strip 3 (3 ≤ p ≤ 7/2, all n ≥ 4) -/

private lemma strip3_alg_bounds {p L : ℝ} (hp3 : 3 ≤ p) (hp35 : p ≤ 7 / 2) (hL5 : 8 / 5 ≤ L) :
    let s : ℝ := p + 1
    (-(s - 3) * (s - 4) / (12 * s) ≤ 0 ∧
    -(L - 8 / 5) / 72 ≤ (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L ∧
    -2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s) ≤ L / 24 ∧
    p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6) ≤
      14 * (L - 6 / 5) ^ 2) := by
  intro s
  have hs4 : 4 ≤ s := by dsimp only [s]; linarith
  have hs45 : s ≤ 9 / 2 := by dsimp only [s]; linarith
  set d1 : ℝ := 2 * (p - 3)
  set d2 : ℝ := 2 * (7 / 2 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (s - 3) * (s - 4) / (12 * s) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show -(s - 3) * (s - 4) / (12 * s) = -((s - 3) * (s - 4) / (12 * s)) by ring]
  · have hslope : 0 ≤ 1 / 72 - (s - 3) * (s - 4) / (12 * s) := by
      have heq : 1 / 72 - (s - 3) * (s - 4) / (12 * s) = (9 / 2 - s) * (6 * s - 16) / (72 * s) := by
        field_simp [show s ≠ 0 by linarith]; ring
      rw [heq]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hat85 : 0 ≤ (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * (8 / 5) := by
      have heq : (s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * (8 / 5) =
          (5 * (s ^ 2 - 12) - 8 * s * (s - 3) * (s - 4)) / (60 * s ^ 2) := by
        field_simp [show s ≠ 0 by linarith]; ring
      rw [heq]
      refine div_nonneg ?_ (by positivity)
      have hid : 5 * (s ^ 2 - 12) - 8 * s * (s - 3) * (s - 4) =
          20 * d2 ^ 3 + 3 * (64 / 3) * d1 * d2 ^ 2 + 3 * (79 / 4) * d1 ^ 2 * d2 + 57 / 4 * d1 ^ 3 := by
        dsimp only [s, d1, d2]; ring
      rw [hid]; positivity
    have hdiff : ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) + (L - 8 / 5) / 72 =
        ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * (8 / 5)) +
        (1 / 72 - (s - 3) * (s - 4) / (12 * s)) * (L - 8 / 5) := by ring
    linarith [mul_nonneg hslope (show 0 ≤ L - 8 / 5 by linarith)]
  · suffices h24 : 0 ≤ 24 * s ^ 3 * (L / 24 - (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) -
        L ^ 2 * (s - 3) * (s - 4) / (12 * s))) by
      have := nonneg_of_mul_nonneg_right h24 (by positivity : (0 : ℝ) < 24 * s ^ 3)
      linarith
    have hrew : 24 * s ^ 3 * (L / 24 - (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) -
        L ^ 2 * (s - 3) * (s - 4) / (12 * s))) =
        48 - 3 * s * (s + 4) * (s - 4) * L + 2 * s ^ 2 * (s - 3) * (s - 4) * L ^ 2 := by
      field_simp [show s ≠ 0 by linarith]; ring
    rw [hrew]
    have hcs : 8 * (s - 3) * (48 - 3 * s * (s + 4) * (s - 4) * L + 2 * s ^ 2 * (s - 3) * (s - 4) * L ^ 2) =
        (s - 4) * (4 * s * (s - 3) * L - 3 * (s + 4)) ^ 2 +
        (384 * (s - 3) - 9 * (s + 4) ^ 2 * (s - 4)) := by ring
    have hdisc : 0 ≤ 384 * (s - 3) - 9 * (s + 4) ^ 2 * (s - 4) := by
      have hid : 384 * (s - 3) - 9 * (s + 4) ^ 2 * (s - 4) =
          384 * d2 ^ 3 + 3 * 352 * d1 * d2 ^ 2 + 3 * 308 * d1 ^ 2 * d2 + 2007 / 8 * d1 ^ 3 := by
        dsimp only [s, d1, d2]; ring
      rw [hid]; positivity
    have hprod : 0 ≤ 8 * (s - 3) * (48 - 3 * s * (s + 4) * (s - 4) * L + 2 * s ^ 2 * (s - 3) * (s - 4) * L ^ 2) := by
      rw [hcs]; exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hdisc
    exact nonneg_of_mul_nonneg_right hprod (by linarith)
  · set A : ℝ := 14 - p * (p - 1) * (p - 2)
    set B : ℝ := 2 * (3 * p ^ 2 - 6 * p + 2) - 168 / 5
    set C : ℝ := 504 / 25 - (6 * p - 6)
    have hA_pos : 0 < A := by
      dsimp only [A]
      have h1 : p * (p - 1) ≤ (7 / 2) * (5 / 2) := by nlinarith
      have h2 : p * (p - 1) * (p - 2) ≤ (7 / 2) * (5 / 2) * (3 / 2) :=
        mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
      linarith
    have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by
      have hid : 4 * A * C - B ^ 2 =
          3164 / 25 * d2 ^ 4 + 4 * (3182 / 25) * d1 * d2 ^ 3 +
          6 * (2816 / 25) * d1 ^ 2 * d2 ^ 2 + 4 * (1928 / 25) * d1 ^ 3 * d2 + 289 / 20 * d1 ^ 4 := by
        dsimp only [A, B, C, d1, d2]; ring
      rw [hid]; positivity
    have hcs : 4 * A * (14 * (L - 6 / 5) ^ 2 -
        (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6))) =
        (2 * A * L + B) ^ 2 + (4 * A * C - B ^ 2) := by
      dsimp only [A, B, C]; ring
    have hprod : 0 ≤ 4 * A * (14 * (L - 6 / 5) ^ 2 -
        (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6))) := by
      rw [hcs]; exact add_nonneg (sq_nonneg _) hdisc
    have := nonneg_of_mul_nonneg_right hprod (by linarith)
    linarith

private lemma strip3_f32_nonpos {p L : ℝ} (hp3 : 3 ≤ p) (hp35 : p ≤ 7 / 2)
    (hL0 : 8 / 5 ≤ L) (hL1 : L ≤ 9 / 5) :
    p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6) ≤ 0 := by
  set d1 : ℝ := 2 * (p - 3)
  set d2 : ℝ := 2 * (7 / 2 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  have hf85 : p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6) ≤ 0 := by
    have hid : -(p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) =
        196 / 25 * d2 ^ 3 + 3 * (641 / 75) * d1 * d2 ^ 2 + 3 * (658 / 75) * d1 ^ 2 * d2 + 41 / 5 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ -(p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) := by
      rw [hid]; positivity
    linarith
  have hf95 : p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6) ≤ 0 := by
    have hid : -(p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) =
        204 / 25 * d2 ^ 3 + 3 * (421 / 50) * d1 * d2 ^ 2 + 3 * (199 / 25) * d1 ^ 2 * d2 + 51 / 8 * d1 ^ 3 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ -(p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) := by
      rw [hid]; positivity
    linarith
  have hconv : p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6) =
      5 * (9 / 5 - L) * (p * (p - 1) * (p - 2) * (8 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (8 / 5) + (6 * p - 6)) +
      5 * (L - 8 / 5) * (p * (p - 1) * (p - 2) * (9 / 5) ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * (9 / 5) + (6 * p - 6)) -
      p * (p - 1) * (p - 2) * (L - 8 / 5) * (9 / 5 - L) := by ring
  rw [hconv]
  have hC30 : 0 ≤ p * (p - 1) * (p - 2) := by nlinarith
  have c1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5 * (9 / 5 - L) by linarith) hf85
  have c2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5 * (L - 8 / 5) by linarith) hf95
  have c3 : 0 ≤ p * (p - 1) * (p - 2) * (L - 8 / 5) * (9 / 5 - L) :=
    mul_nonneg (mul_nonneg hC30 (by linarith)) (by linarith)
  linarith

set_option maxHeartbeats 800000 in
private lemma strip3_core_algebra (n : ℕ) (hn : 4 ≤ n) (p p0 p1 t_max du dv dw wf : ℝ)
    (hp0_ge : 3 ≤ p0) (hp1_le : p1 ≤ 7 / 2) (hp_lo : p0 ≤ p) (hp_hi : p ≤ p1)
    (hdu : 0 ≤ du) (hdv : 0 ≤ dv) (hdw : 0 ≤ dw) (hwf_nn : 0 ≤ wf)
    (ht_le : 1 / ((n : ℝ) + 1) ^ 2 ≤ t_max)
    (hM1_nn : t_max * (1 / 12 + dv) ≤ 4 / 81)
    (hu_hi : ((n : ℝ) + 1) ^ 2 *
      ((1 / 2 + ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))) /
        ((n : ℝ) + 1) - 1 / (p + 1)) ≤ p / 12 + du)
    (hv_lo : -1 / 12 - dv ≤ ((n : ℝ) + 1) ^ 2 *
      ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (Real.log ((n : ℝ) + 1) - Real.log k)) / ((n : ℝ) + 1) - (1 / (p + 1)) ^ 2))
    (hw_hi : ((n : ℝ) + 1) ^ 2 *
      ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2) / ((n : ℝ) + 1) - 2 * (1 / (p + 1)) ^ 3) ≤ dw)
    (hwf : (1 + (1 / ((n : ℝ) + 1) ^ 2) * (p + 1) * (p / 12 + du)) ^ 2 -
      (1 / ((n : ℝ) + 1) ^ 2) * (p + 1) ^ 2 / 4 ≤ wf)
    (hnum :
      let s0 := p0 + 1
      let s1 := p1 + 1
      let U := p1 / 12 + du
      let V := 1 / 12 + dv
      0 ≤ 1 / 6 - 2 * du - 4 * s1 * dv - s1 ^ 2 * wf * dw -
        t_max * (4 * s1 ^ 2 * U * V + 2 * s1 * U ^ 2 - 2 * s0 ^ 3 * (1 / 12) ^ 2)) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  set N : ℝ := (n : ℝ) + 1
  set s : ℝ := p + 1
  set a : ℝ := 1 / s
  set t : ℝ := 1 / N ^ 2
  set M1 : ℝ := ∑ k ∈ Icc 1 n, w k * g k
  set M2 : ℝ := ∑ k ∈ Icc 1 n, w k * g k ^ 2
  have hn1 : 1 ≤ n := by omega
  have hN0 : 0 < N := by dsimp only [N]; positivity
  have hs0 : p0 + 1 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ p1 + 1 := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hM2_nn : 0 ≤ M2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  set u_hi : ℝ := p / 12 + du
  set v_lo : ℝ := -1 / 12 - dv
  have hu_nn : 0 ≤ u_hi := by dsimp only [u_hi]; linarith
  have hu_le : u_hi ≤ p1 / 12 + du := by dsimp only [u_hi]; linarith
  have hB_hi : (S + 1 / 2) / N ≤ a + t * u_hi := by
    have hmul := mul_le_mul_of_nonneg_left hu_hi ht0.le
    have hrew : t * (N ^ 2 * ((1 / 2 + S) / N - a)) = (S + 1 / 2) / N - a := by
      dsimp only [t]; field_simp [hN0.ne']; ring
    linarith
  have hM1_lo : a ^ 2 + t * v_lo ≤ M1 / N := by
    have hmul := mul_le_mul_of_nonneg_left hv_lo ht0.le
    have hrew : t * (N ^ 2 * (M1 / N - a ^ 2)) = M1 / N - a ^ 2 := by
      dsimp only [t]; field_simp [hN0.ne']
    linarith
  have hM2_hi : M2 / N ≤ 2 * a ^ 3 + t * dw := by
    have hmul := mul_le_mul_of_nonneg_left hw_hi ht0.le
    have hrew : t * (N ^ 2 * (M2 / N - 2 * a ^ 3)) = M2 / N - 2 * a ^ 3 := by
      dsimp only [t]; field_simp [hN0.ne']
    linarith
  have hM1_pos : 0 ≤ a ^ 2 + t * v_lo := by
    have ha_ge : 2 / 9 ≤ a := by
      dsimp only [a]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have ha2 : 4 / 81 ≤ a ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) ha_ge 2; linarith
    have htv : t * (1 / 12 + dv) ≤ t_max * (1 / 12 + dv) :=
      mul_le_mul_of_nonneg_right ht_le (by linarith)
    dsimp only [v_lo]; linarith
  refine curvature_of_one_sided S M1 M2 N a u_hi v_lo dw hN0 hS_pos hM2_nn ha0
    hB_hi hM1_pos hM1_lo hM2_hi ?_
  suffices hs4 : 0 ≤ s ^ 4 * (-2 * a ^ 4 * u_hi + 4 * a ^ 3 * v_lo - a ^ 2 * dw + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u_hi * v_lo + 2 * a * v_lo ^ 2 - 2 * a ^ 3 * u_hi ^ 2 -
        2 * a * u_hi * dw + dw / 4) +
      t ^ 2 * (2 * u_hi * v_lo ^ 2 - u_hi ^ 2 * dw)) by
    exact nonneg_of_mul_nonneg_right hs4 (pow_pos (by linarith) 4)
  have hrew : s ^ 4 * (-2 * a ^ 4 * u_hi + 4 * a ^ 3 * v_lo - a ^ 2 * dw + a ^ 3 / 2 +
      t * (4 * a ^ 2 * u_hi * v_lo + 2 * a * v_lo ^ 2 - 2 * a ^ 3 * u_hi ^ 2 -
        2 * a * u_hi * dw + dw / 4) +
      t ^ 2 * (2 * u_hi * v_lo ^ 2 - u_hi ^ 2 * dw)) =
      (1 / 6 - 2 * du - 4 * s * dv) -
      s ^ 2 * ((1 + t * s * u_hi) ^ 2 - t * s ^ 2 / 4) * dw +
      t * (4 * s ^ 2 * u_hi * v_lo + 2 * s ^ 3 * v_lo ^ 2 - 2 * s * u_hi ^ 2) +
      2 * t ^ 2 * s ^ 4 * u_hi * v_lo ^ 2 := by
    dsimp only [a, s, u_hi, v_lo]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
  rw [hrew]
  have hdrop : 0 ≤ 2 * t ^ 2 * s ^ 4 * u_hi * v_lo ^ 2 := by positivity
  have hlin : 1 / 6 - 2 * du - 4 * (p1 + 1) * dv ≤ 1 / 6 - 2 * du - 4 * s * dv := by
    linarith [mul_le_mul_of_nonneg_right hs1 hdv]
  have hw_term : -(p1 + 1) ^ 2 * wf * dw ≤ -s ^ 2 * ((1 + t * s * u_hi) ^ 2 - t * s ^ 2 / 4) * dw := by
    have h1 : ((1 + t * s * u_hi) ^ 2 - t * s ^ 2 / 4) ≤ wf := hwf
    have h2 : s ^ 2 * ((1 + t * s * u_hi) ^ 2 - t * s ^ 2 / 4) ≤ (p1 + 1) ^ 2 * wf := by
      have ha := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hs1 2) hwf_nn
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hdw
    linarith
  have huv : -(4 * (p1 + 1) ^ 2 * (p1 / 12 + du) * (1 / 12 + dv)) ≤ 4 * s ^ 2 * u_hi * v_lo := by
    have hs12 : s ^ 2 ≤ (p1 + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hs1 2
    have h1 : s ^ 2 * u_hi ≤ (p1 + 1) ^ 2 * (p1 / 12 + du) :=
      mul_le_mul hs12 hu_le hu_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / 12 + dv by linarith)
    dsimp only [v_lo]; linarith
  have hv2 : 2 * (p0 + 1) ^ 3 * (1 / 12) ^ 2 ≤ 2 * s ^ 3 * v_lo ^ 2 := by
    have hs03 : (p0 + 1) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by linarith) hs0 3
    have h1 : (1 / 12 : ℝ) ^ 2 ≤ v_lo ^ 2 := by
      have : (1 / 12 : ℝ) ≤ -v_lo := by dsimp only [v_lo]; linarith
      have := pow_le_pow_left₀ (by norm_num) this 2
      linarith [show (-v_lo) ^ 2 = v_lo ^ 2 by ring]
    exact mul_le_mul (by linarith) h1 (by norm_num) (by positivity)
  have hu2 : 2 * s * u_hi ^ 2 ≤ 2 * (p1 + 1) * (p1 / 12 + du) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hu_nn hu_le 2) (sq_nonneg u_hi) (by linarith)
  have hbr_nn : 0 ≤ 4 * (p1 + 1) ^ 2 * (p1 / 12 + du) * (1 / 12 + dv) +
      2 * (p1 + 1) * (p1 / 12 + du) ^ 2 - 2 * (p0 + 1) ^ 3 * (1 / 12) ^ 2 := by
    have hs02 : (p0 + 1) ^ 2 ≤ (p1 + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hp0_ge]) (by linarith only [hp_lo, hp_hi]) 2
    have h1 : 2 * (p0 + 1) ^ 3 * (1 / 12) ^ 2 ≤ 2 * (p0 + 1) ^ 2 * (9 / 2) * (1 / 144) := by
      have h92 : p0 + 1 ≤ 9 / 2 := by linarith only [hp1_le, hp_lo, hp_hi]
      have hmul := mul_le_mul_of_nonneg_left h92 (show 0 ≤ 2 * (p0 + 1) ^ 2 by positivity)
      linarith only [hmul]
    have h2 : 4 * (p0 + 1) ^ 2 * (1 / 4) * (1 / 12) ≤ 4 * (p1 + 1) ^ 2 * (p1 / 12 + du) * (1 / 12 + dv) := by
      have ha : (p0 + 1) ^ 2 * (1 / 4) ≤ (p1 + 1) ^ 2 * (p1 / 12 + du) :=
        mul_le_mul hs02 (by linarith only [hp0_ge, hp_lo, hp_hi, hdu]) (by norm_num) (by positivity)
      have hb := mul_le_mul ha (show (1 / 12 : ℝ) ≤ 1 / 12 + dv by linarith only [hdv]) (by norm_num)
        (mul_nonneg (sq_nonneg _) (by linarith only [hp0_ge, hp_lo, hp_hi, hdu]))
      linarith only [hb]
    have hnn_u2 : 0 ≤ 2 * (p1 + 1) * (p1 / 12 + du) ^ 2 :=
      mul_nonneg (by linarith only [hp0_ge, hp_lo, hp_hi]) (sq_nonneg _)
    linarith only [h1, h2, hnn_u2, sq_nonneg (p0 + 1)]
  have hquad : -(t_max * (4 * (p1 + 1) ^ 2 * (p1 / 12 + du) * (1 / 12 + dv) +
      2 * (p1 + 1) * (p1 / 12 + du) ^ 2 - 2 * (p0 + 1) ^ 3 * (1 / 12) ^ 2)) ≤
      t * (4 * s ^ 2 * u_hi * v_lo + 2 * s ^ 3 * v_lo ^ 2 - 2 * s * u_hi ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (show -(4 * (p1 + 1) ^ 2 * (p1 / 12 + du) * (1 / 12 + dv) +
        2 * (p1 + 1) * (p1 / 12 + du) ^ 2 - 2 * (p0 + 1) ^ 3 * (1 / 12) ^ 2) ≤
        4 * s ^ 2 * u_hi * v_lo + 2 * s ^ 3 * v_lo ^ 2 - 2 * s * u_hi ^ 2 by linarith) ht0.le
    have h2 := mul_le_mul_of_nonneg_right ht_le hbr_nn
    linarith
  linarith [hnum]

set_option maxHeartbeats 1600000 in
private lemma strip3_large_box (n : ℕ) (hn : 6 ≤ n) (p p0 p1 p4_0 p4_1 p4_2 : ℝ)
    (hp0_ge : 3 ≤ p0) (hp1_le : p1 ≤ 7 / 2) (hp_lo : p0 ≤ p) (hp_hi : p ≤ p1)
    (hp4_0_bd : p * (p - 1) * (p - 2) * (p - 3) ≤ p4_0)
    (hp4_1_bd : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ p4_1)
    (hp4_2_bd : 12 * p ^ 2 - 36 * p + 22 ≤ p4_2)
    (hp4_0_nn : 0 ≤ p4_0) (hp4_1_nn : 0 ≤ p4_1) (hp4_2_nn : 0 ≤ p4_2)
    (hnum :
      let t_max : ℝ := 1 / 49
      let tL : ℝ := 1 / 23
      let tL3 : ℝ := 4 / 25
      let tLm : ℝ := 1 / 80
      let tLm1 : ℝ := 1 / 130
      let denom : ℝ := 1 + (p0 - 3) * (19 / 10)
      let du : ℝ := p4_0 * tL / 768
      let dv : ℝ := tLm1 / 72 + (p4_1 * tL + p4_0 * tL3 / 12) / 768
      let dw : ℝ := tL / (24 * denom) + (14 * tLm + p4_2 * tL + (p4_0 + 1) * tL3 / 3) / 768
      let s0 := p0 + 1
      let s1 := p1 + 1
      let U := p1 / 12 + du
      let V := 1 / 12 + dv
      t_max * V ≤ 4 / 81 ∧
      2 * U / s0 + t_max * U ^ 2 ≤ 1 / 4 ∧
      0 ≤ 1 / 6 - 2 * du - 4 * s1 * dv - s1 ^ 2 * 1 * dw -
        t_max * (4 * s1 ^ 2 * U * V + 2 * s1 * U ^ 2 - 2 * s0 ^ 3 * (1 / 12) ^ 2)) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  set s : ℝ := p + 1
  set t : ℝ := 1 / N ^ 2
  set rho : ℝ := Real.exp ((1 - p) * L)
  have hn1 : 1 ≤ n := by omega
  have hN7 : 7 ≤ N := by dsimp only [N]; exact_mod_cast (show 7 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hL19 : 19 / 10 ≤ L := by
    have := Real.log_le_log (by norm_num) hN7; linarith [log_seven_gt]
  have hL0 : 0 ≤ L := by linarith
  have ht_eq : t = Real.exp (-2 * L) := by
    dsimp only [t, L]
    rw [show (-2 : ℝ) * Real.log N = -(Real.log N * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.exp_neg,
      Real.exp_mul, Real.exp_log hN0, Real.rpow_natCast, one_div]
  have ht_le : t ≤ 1 / 49 := by
    dsimp only [t]; rw [div_le_div_iff₀ (pow_pos hN0 2) (by norm_num)]; nlinarith
  have htL_le : t * L ≤ 1 / 23 := by
    rw [ht_eq, mul_comm]
    have h1 := pow_mul_exp_neg_le (α := 2) (L := L) (L0 := 19 / 10) (by norm_num) 1 (by norm_num) hL19
    dsimp only at h1
    have hmax : max (19 / 10 : ℝ) ((1 : ℕ) / (2 : ℝ)) = 19 / 10 := by norm_num
    rw [hmax, pow_one] at h1
    have he : Real.exp (-((19 : ℕ) / (5 : ℕ) : ℝ)) ≤ 10 / 437 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    have h19 : -(2 : ℝ) * (19 / 10 : ℝ) = -((19 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
    rw [h19] at h1; nlinarith
  have htL3_le : t * L ^ 3 ≤ 4 / 25 := by
    rw [ht_eq, mul_comm]
    have h1 := pow_mul_exp_neg_le (α := 2) (L := L) (L0 := 19 / 10) (by norm_num) 3 (by norm_num) hL19
    dsimp only at h1
    have hmax : max (19 / 10 : ℝ) ((3 : ℕ) / (2 : ℝ)) = 19 / 10 := by norm_num
    rw [hmax] at h1
    have he : Real.exp (-((19 : ℕ) / (5 : ℕ) : ℝ)) ≤ 160 / 6859 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    have h19 : -(2 : ℝ) * (19 / 10 : ℝ) = -((19 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
    rw [h19] at h1; nlinarith
  have htLm1_le : t * (L - 8 / 5) ≤ 1 / 130 := by
    set u : ℝ := L - 8 / 5
    have hu : 3 / 10 ≤ u := by dsimp only [u]; linarith
    have h1 := pow_mul_exp_neg_le (α := 2) (L := u) (L0 := 3 / 10) (by norm_num) 1 (by norm_num) hu
    dsimp only at h1
    have hmax : max (3 / 10 : ℝ) ((1 : ℕ) / (2 : ℝ)) = 1 / 2 := by norm_num
    simp only [hmax, pow_one] at h1
    have hrew : t * u = Real.exp (-16 / 5) * (u * Real.exp (-2 * u)) := by
      rw [ht_eq, show (-2 : ℝ) * L = -16 / 5 + (-2 * u) by dsimp only [u]; ring, Real.exp_add]; ring
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-16 / 5)).le
    have hrew2 : Real.exp (-16 / 5) * ((1 / 2) * Real.exp (-(2 : ℝ) * (1 / 2))) =
        (1 / 2) * Real.exp (-((21 : ℕ) / (5 : ℕ) : ℝ)) := by
      rw [show (1 / 2 : ℝ) * Real.exp (-((21 : ℕ) / (5 : ℕ) : ℝ)) =
        (1 / 2) * (Real.exp (-16 / 5) * Real.exp (-(2 : ℝ) * (1 / 2))) by
          rw [← Real.exp_add]; congr 1; norm_num]; ring
    rw [hrew2] at h2
    have he : Real.exp (-((21 : ℕ) / (5 : ℕ) : ℝ)) ≤ 1 / 65 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have htLm_le : t * (L - 6 / 5) ^ 2 ≤ 1 / 80 := by
    set u : ℝ := L - 6 / 5
    have hu : 7 / 10 ≤ u := by dsimp only [u]; linarith
    have h1 := pow_mul_exp_neg_le (α := 2) (L := u) (L0 := 7 / 10) (by norm_num) 2 (by norm_num) hu
    dsimp only at h1
    have hmax : max (7 / 10 : ℝ) ((2 : ℕ) / (2 : ℝ)) = 1 := by norm_num
    rw [hmax] at h1
    have hrew : t * u ^ 2 = Real.exp (-12 / 5) * (u ^ 2 * Real.exp (-2 * u)) := by
      rw [ht_eq, show (-2 : ℝ) * L = -12 / 5 + (-2 * u) by dsimp only [u]; ring, Real.exp_add]; ring
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-12 / 5)).le
    have hrew2 : Real.exp (-12 / 5) * (1 ^ 2 * Real.exp (-(2 : ℝ) * 1)) =
        Real.exp (-((22 : ℕ) / (5 : ℕ) : ℝ)) := by
      simp only [one_pow, one_mul]; rw [← Real.exp_add]; congr 1; norm_num
    rw [hrew2] at h2
    have he : Real.exp (-((22 : ℕ) / (5 : ℕ) : ℝ)) ≤ 1 / 80 :=
      exp_neg_rat_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hrho_le_t : rho ≤ t := by
    rw [ht_eq]; dsimp only [rho]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hrho_div : rho ≤ t / (1 + (p0 - 3) * (19 / 10)) := by
    have hexp : 1 + (p0 - 3) * (19 / 10) ≤ Real.exp ((p - 3) * L) := by
      have h1 : (p0 - 3) * (19 / 10) ≤ (p - 3) * L :=
        mul_le_mul (by linarith) hL19 (by norm_num) (by linarith)
      linarith [Real.add_one_le_exp ((p - 3) * L)]
    have hrew : rho = t / Real.exp ((p - 3) * L) := by
      rw [ht_eq, ← Real.exp_sub]; dsimp only [rho]; congr 1; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (by dsimp only [t]; positivity) (by nlinarith) hexp
  have hp4_nn : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) := by
    have : 0 ≤ p * (p - 1) * (p - 2) := by nlinarith
    exact mul_nonneg this (by linarith)
  have hp4p_pos : 0 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    have : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 =
        4 * (p - 3) ^ 3 + 18 * (p - 3) ^ 2 + 22 * (p - 3) + 6 := by ring
    have hd : 0 ≤ p - 3 := by linarith
    rw [this]; positivity
  have hp4pp_pos : 0 ≤ 12 * p ^ 2 - 36 * p + 22 := by nlinarith
  obtain ⟨hJ0, _, hJ2⟩ := integral_J_le_strip3 p N hN1 (by linarith)
  obtain ⟨hbc0_np, hbc1_lb, hbc2_ub, hF3_2_ub⟩ := strip3_alg_bounds (p := p) (L := L) (by linarith) (by linarith) (by linarith)
  obtain ⟨hS_eq, hM1_eq, hM2_eq⟩ := raw_moments_eq n p
  set denom : ℝ := 1 + (p0 - 3) * (19 / 10)
  set du : ℝ := p4_0 * (1 / 23) / 768
  set dv : ℝ := (1 / 130) / 72 + (p4_1 * (1 / 23) + p4_0 * (4 / 25) / 12) / 768
  set dw : ℝ := (1 / 23) / (24 * denom) + (14 * (1 / 80) + p4_2 * (1 / 23) + (p4_0 + 1) * (4 / 25) / 3) / 768
  -- Moment 0 upper bound:
  have hu_hi : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N))) / N - 1 / s) ≤ p / 12 + du := by
    have h := moment_centered_bound n hn1 p 0 0 1 (by linarith)
      (fun x => p4_0 * x ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_nonneg hp4_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hp4_0_bd (Real.rpow_pos_of_pos hx0 _).le)
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hbc0_eq : rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 1 / s) +
        (0 * L ^ 2 - 0 * L + 1) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * 0) * L + (0 + p * 1)) / 12) =
        rho * (-(s - 3) * (s - 4) / (12 * s)) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hb4_0_np : -(p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
          (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
          (p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0)) / 768 ≤ 0 := by
      have heq : -(p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
            (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
            (p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0)) / 768 =
          -(p * (p - 1) * (p - 2)) * (t - rho) / 768 := by dsimp only [t]; ring
      rw [heq]
      have : 0 ≤ p * (p - 1) * (p - 2) * (t - rho) := mul_nonneg (by nlinarith) (by linarith)
      linarith
    have hbc0' : rho * (-(s - 3) * (s - 4) / (12 * s)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbc0_np
    have hrhs : 1 / (768 * N ^ 2) * (p4_0 * ∫ x in (1 / N)..1, x ^ (p - 4)) ≤ du := by
      dsimp only [du]
      have h1 : 1 / (768 * N ^ 2) * (p4_0 * ∫ x in (1 / N)..1, x ^ (p - 4)) =
          p4_0 / 768 * (t * ∫ x in (1 / N)..1, x ^ (p - 4)) := by dsimp only [t]; ring
      rw [h1]
      have h2 : t * (∫ x in (1 / N)..1, x ^ (p - 4)) ≤ t * L := mul_le_mul_of_nonneg_left hJ0 (by dsimp only [t]; positivity)
      have h3 := mul_le_mul_of_nonneg_left (h2.trans htL_le) (show 0 ≤ p4_0 / 768 by positivity)
      linarith
    have hmatch : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, F p 0 0 1 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - 0 / s ^ 2 + 1 / s)) =
        N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N))) / N - 1 / s) := by
      rw [← hS_eq]; ring
    rw [hmatch, hbc0_eq] at h
    linarith only [(abs_le.mp h).2, hbc0', hb4_0_np, hrhs]
  -- Moment 1 lower bound:
  have hv_lo : -1 / 12 - dv ≤ N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
      (Real.log N - Real.log k)) / N - (1 / s) ^ 2) := by
    have h := moment_centered_bound n hn1 p 0 (-1) 0 (by linarith)
      (fun x => p4_1 * x ^ (p - 4) + (p4_0 / 4) * (x ^ (p - 4) * (Real.log x) ^ 2))
      ((continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)).add
        (continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2))))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        have hu0 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2)
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        set u : ℝ := -Real.log x
        have heq : p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log x +
            ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1) =
            (p * (p - 1) * (p - 2) * (p - 3)) * u - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by
          dsimp only [u]; ring
        rw [heq]
        have hval : |(p * (p - 1) * (p - 2) * (p - 3)) * u - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)| ≤
            p4_1 + p4_0 / 4 * (Real.log x) ^ 2 := by
          rw [abs_le, show (Real.log x) ^ 2 = u ^ 2 by dsimp only [u]; ring]
          constructor
          · have : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * u := mul_nonneg hp4_nn hu0
            have : 0 ≤ p4_0 / 4 * u ^ 2 := by positivity
            linarith
          · have h2p : p * (p - 1) * (p - 2) * (p - 3) ≤ 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by
              have h1 : p * (p - 1) * (p - 2) * (p - 3) ≤ (7 / 2) * (5 / 2) * (3 / 2) * (1 / 2) := by
                have ha : p * (p - 1) ≤ (7 / 2) * (5 / 2) := by nlinarith
                have hb : p * (p - 1) * (p - 2) ≤ (7 / 2) * (5 / 2) * (3 / 2) :=
                  mul_le_mul ha (by linarith only [hp_hi, hp1_le]) (by linarith only [hp0_ge, hp_lo]) (by norm_num)
                exact mul_le_mul hb (by linarith only [hp_hi, hp1_le]) (by linarith only [hp0_ge, hp_lo]) (by norm_num)
              have h2 : 6 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
                have : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 - 6 =
                    (p - 3) * (4 * (p - 3) ^ 2 + 18 * (p - 3) + 22) := by ring
                have hd : 0 ≤ p - 3 := by linarith
                linarith [show 0 ≤ (p - 3) * (4 * (p - 3) ^ 2 + 18 * (p - 3) + 22) by positivity]
              linarith
            have hsq : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * (u / 2 - 1) ^ 2 := mul_nonneg hp4_nn (sq_nonneg _)
            have h3 : p * (p - 1) * (p - 2) * (p - 3) * u ^ 2 ≤ p4_0 * u ^ 2 :=
              mul_le_mul_of_nonneg_right hp4_0_bd (sq_nonneg u)
            linarith
        have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos hx0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    have hi0 : IntervalIntegrable (fun x => x ^ (p - 4)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
    have hi2 : IntervalIntegrable (fun x => x ^ (p - 4) * (Real.log x) ^ 2) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
    rw [intervalIntegral.integral_add (hi0.const_mul p4_1) (hi2.const_mul (p4_0 / 4)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have hbc1_eq : rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
        (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + (-1 + p * 0)) / 12) =
        rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hb4_1_nn : 0 ≤ -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
          (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
          (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768 := by
      have heq : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
            (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
            (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768 =
          ((3 * p ^ 2 - 6 * p + 2) * (t - rho) + rho * (p * (p - 1) * (p - 2)) * L) / 768 := by
        dsimp only [t]; ring
      rw [heq]
      have h1 : 0 ≤ (3 * p ^ 2 - 6 * p + 2) * (t - rho) := mul_nonneg (by nlinarith) (by linarith)
      have h2 : 0 ≤ rho * (p * (p - 1) * (p - 2)) * L :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (by nlinarith)) hL0
      linarith
    have hbc1' : -(1 / 130 : ℝ) / 72 ≤ rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) := by
      have h1 := mul_le_mul_of_nonneg_left hbc1_lb (show 0 ≤ rho from (Real.exp_pos _).le)
      have h2 : rho * (L - 8 / 5) ≤ t * (L - 8 / 5) := mul_le_mul_of_nonneg_right hrho_le_t (by linarith only [hL19])
      have hring : rho * (-(L - 8 / 5) / 72) = -(rho * (L - 8 / 5)) / 72 := by ring
      dsimp only [s]
      linarith only [h1, h2, htLm1_le, hring]
    have hrhs : 1 / (768 * N ^ 2) * (p4_1 * (∫ x in (1 / N)..1, x ^ (p - 4)) +
        p4_0 / 4 * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) ≤
        (p4_1 * (1 / 23) + p4_0 * (4 / 25) / 12) / 768 := by
      have hrew : 1 / (768 * N ^ 2) * (p4_1 * (∫ x in (1 / N)..1, x ^ (p - 4)) +
          p4_0 / 4 * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) =
          p4_1 / 768 * (t * ∫ x in (1 / N)..1, x ^ (p - 4)) +
          p4_0 / (4 * 768) * (t * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) := by
        dsimp only [t]; ring
      rw [hrew]
      have c1 : t * (∫ x in (1 / N)..1, x ^ (p - 4)) ≤ 1 / 23 :=
        (mul_le_mul_of_nonneg_left hJ0 (by dsimp only [t]; positivity)).trans htL_le
      have c2 : t * (∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) ≤ (4 / 25) / 3 := by
        have ht0' : 0 ≤ t := by dsimp only [t]; positivity
        have ha := mul_le_mul_of_nonneg_left hJ2 ht0'
        have hb : t * (L ^ 3 / 3) = (t * L ^ 3) / 3 := by ring
        linarith only [ha, hb, htL3_le]
      have m1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ p4_1 / 768 by positivity)
      have m2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ p4_0 / (4 * 768) by positivity)
      linarith
    have hmatch : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 0 (-1) 0 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - (-1) / s ^ 2 + 0 / s)) =
        N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
          (Real.log N - Real.log k)) / N - (1 / s) ^ 2) := by
      rw [← hM1_eq, one_div_pow]; ring
    rw [hmatch, hbc1_eq] at h
    dsimp only [dv]
    linarith only [(abs_le.mp h).1, hbc1', hb4_1_nn, hrhs]
  -- Moment 2 upper bound:
  have hw_hi : N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
      (Real.log N - Real.log k) ^ 2) / N - 2 * (1 / s) ^ 3) ≤ dw := by
    have h := moment_centered_bound n hn1 p 1 0 0 (by linarith)
      (fun x => p4_2 * x ^ (p - 4) + (p4_0 + 1) * (x ^ (p - 4) * (Real.log x) ^ 2))
      ((continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0)).add
        (continuousOn_const.mul ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2))))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        have hu0 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2)
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        set u : ℝ := -Real.log x
        have heq : p * (p - 1) * (p - 2) * (p - 3) * Real.log x ^ 2 +
            2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log x +
            2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
              p * (p - 3) + p * (p - 2) + p * (p - 1)) =
            (p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 -
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u + (12 * p ^ 2 - 36 * p + 22) := by
          dsimp only [u]; ring
        rw [heq]
        have hval : |(p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 -
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u + (12 * p ^ 2 - 36 * p + 22)| ≤
            p4_2 + (p4_0 + 1) * (Real.log x) ^ 2 := by
          rw [abs_le, show (Real.log x) ^ 2 = u ^ 2 by dsimp only [u]; ring]
          constructor
          · set A : ℝ := 2 * (p * (p - 1) * (p - 2) * (p - 3)) + 1
            set B : ℝ := 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6
            set C : ℝ := 12 * p ^ 2 - 36 * p + 22
            have hA_pos : 0 < A := by dsimp only [A]; linarith
            set d1 : ℝ := 2 * (p - 3)
            set d2 : ℝ := 2 * (7 / 2 - p)
            have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
            have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
            have hdisc : 0 ≤ 2 * A * C - B ^ 2 := by
              have hid : 2 * A * C - B ^ 2 =
                  8 * d2 ^ 6 + 6 * 36 * d1 * d2 ^ 5 + 15 * (1249 / 15) * d1 ^ 2 * d2 ^ 4 +
                  20 * (3191 / 20) * d1 ^ 3 * d2 ^ 3 + 15 * (16721 / 60) * d1 ^ 4 * d2 ^ 2 +
                  6 * (5521 / 12) * d1 ^ 5 * d2 + 2923 / 4 * d1 ^ 6 := by
                dsimp only [A, B, C, d1, d2]; ring
              rw [hid]; positivity
            have hcs : A * (A * u ^ 2 - 2 * B * u + 2 * C) = (A * u - B) ^ 2 + (2 * A * C - B ^ 2) := by ring
            have hnn : 0 ≤ A * u ^ 2 - 2 * B * u + 2 * C :=
              nonneg_of_mul_nonneg_right (by rw [hcs]; exact add_nonneg (sq_nonneg _) hdisc) hA_pos
            have h1 : p * (p - 1) * (p - 2) * (p - 3) * u ^ 2 ≤ p4_0 * u ^ 2 :=
              mul_le_mul_of_nonneg_right hp4_0_bd (sq_nonneg u)
            dsimp only [A, B, C] at hnn; linarith
          · have h1 : p * (p - 1) * (p - 2) * (p - 3) * u ^ 2 ≤ p4_0 * u ^ 2 :=
              mul_le_mul_of_nonneg_right hp4_0_bd (sq_nonneg u)
            have h2 : 0 ≤ 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u := mul_nonneg (by linarith only [hp4p_pos]) hu0
            linarith only [h1, h2, hp4_2_bd, sq_nonneg u]
        have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos hx0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    have hi0 : IntervalIntegrable (fun x => x ^ (p - 4)) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        (continuousOn_rpow_pos (p - 4) hc0).integrableOn_Icc
    have hi2 : IntervalIntegrable (fun x => x ^ (p - 4) * (Real.log x) ^ 2) volume (1 / N) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by rw [div_le_one hN0]; exact hN1)).mpr
        ((continuousOn_rpow_pos (p - 4) hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
    rw [intervalIntegral.integral_add (hi0.const_mul p4_2) (hi2.const_mul (p4_0 + 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have hbc2_eq : rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
        (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) =
        rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s)) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hbc2' : rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s)) ≤
        (1 / 23) / (24 * denom) := by
      have h1 := mul_le_mul_of_nonneg_left hbc2_ub (show 0 ≤ rho from (Real.exp_pos _).le)
      have h2 : rho * L ≤ (t * L) / denom := by
        have := mul_le_mul_of_nonneg_right hrho_div hL0
        rwa [div_mul_eq_mul_div] at this
      have h3 : (t * L) / denom ≤ (1 / 23) / denom :=
        div_le_div_of_nonneg_right htL_le (by dsimp only [denom]; nlinarith)
      have h4 : rho * (L / 24) ≤ (1 / 23) / (24 * denom) := by
        have : rho * (L / 24) = (rho * L) / 24 := by ring
        rw [this, show (1 / 23 : ℝ) / (24 * denom) = ((1 / 23) / denom) / 24 by ring]
        exact div_le_div_of_nonneg_right (h2.trans h3) (by norm_num)
      exact h1.trans h4
    have hb4_2' : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
          (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
          (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768 ≤
        14 * (1 / 80) / 768 := by
      have hdrop : 0 ≤ (6 * p - 6) / (768 * N ^ 2) :=
        div_nonneg (by linarith only [hp0_ge, hp_lo]) (by positivity)
      have h1 : rho * (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) ≤
          14 * (t * (L - 6 / 5) ^ 2) := by
        have ha := mul_le_mul_of_nonneg_left hF3_2_ub (show 0 ≤ rho from (Real.exp_pos _).le)
        have hb := mul_le_mul_of_nonneg_right hrho_le_t (sq_nonneg (L - 6 / 5))
        have hring : rho * (14 * (L - 6 / 5) ^ 2) = 14 * (rho * (L - 6 / 5) ^ 2) := by ring
        linarith only [ha, hb, hring]
      have hrew : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
            (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
            (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768 =
          -((6 * p - 6) / (768 * N ^ 2)) +
          rho * (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) / 768 := by ring
      rw [hrew]
      linarith only [hdrop, h1, htLm_le]
    have hrhs : 1 / (768 * N ^ 2) * (p4_2 * (∫ x in (1 / N)..1, x ^ (p - 4)) +
        (p4_0 + 1) * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) ≤
        (p4_2 * (1 / 23) + (p4_0 + 1) * (4 / 25) / 3) / 768 := by
      have hrew : 1 / (768 * N ^ 2) * (p4_2 * (∫ x in (1 / N)..1, x ^ (p - 4)) +
          (p4_0 + 1) * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) =
          p4_2 / 768 * (t * ∫ x in (1 / N)..1, x ^ (p - 4)) +
          (p4_0 + 1) / 768 * (t * ∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) := by
        dsimp only [t]; ring
      rw [hrew]
      have c1 : t * (∫ x in (1 / N)..1, x ^ (p - 4)) ≤ 1 / 23 :=
        (mul_le_mul_of_nonneg_left hJ0 (by dsimp only [t]; positivity)).trans htL_le
      have c2 : t * (∫ x in (1 / N)..1, x ^ (p - 4) * (Real.log x) ^ 2) ≤ (4 / 25) / 3 := by
        have ht0' : 0 ≤ t := by dsimp only [t]; positivity
        have ha := mul_le_mul_of_nonneg_left hJ2 ht0'
        have hb : t * (L ^ 3 / 3) = (t * L ^ 3) / 3 := by ring
        linarith only [ha, hb, htL3_le]
      have m1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ p4_2 / 768 by positivity)
      have m2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ (p4_0 + 1) / 768 by positivity)
      linarith
    have hmatch : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 1 0 0 ((k : ℝ) / N)) / N -
        (2 * 1 / s ^ 3 - 0 / s ^ 2 + 0 / s)) =
        N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
          (Real.log N - Real.log k) ^ 2) / N - 2 * (1 / s) ^ 3) := by
      rw [← hM2_eq, one_div_pow]; ring
    rw [hmatch, hbc2_eq] at h
    dsimp only [dw]
    linarith only [(abs_le.mp h).2, hbc2', hb4_2', hrhs]
  have hwf1 : (1 + t * s * (p / 12 + du)) ^ 2 - t * s ^ 2 / 4 ≤ 1 := by
    have hdu_nn : 0 ≤ du := by dsimp only [du]; positivity
    have hU_nn : 0 ≤ p / 12 + du := by linarith only [hp0_ge, hp_lo, hdu_nn]
    have hU_le : p / 12 + du ≤ p1 / 12 + du := by linarith only [hp_hi]
    have hdiv : 2 * (p / 12 + du) / s ≤ 2 * (p1 / 12 + du) / (p0 + 1) := by
      calc 2 * (p / 12 + du) / s ≤ 2 * (p1 / 12 + du) / s :=
            div_le_div_of_nonneg_right (by linarith only [hU_le]) (by dsimp only [s]; linarith only [hp0_ge, hp_lo])
        _ ≤ 2 * (p1 / 12 + du) / (p0 + 1) :=
            div_le_div_of_nonneg_left (by linarith only [hU_nn, hU_le]) (by linarith only [hp0_ge]) (by dsimp only [s]; linarith only [hp_lo])
    have htu2 : t * (p / 12 + du) ^ 2 ≤ (1 / 49) * (p1 / 12 + du) ^ 2 :=
      mul_le_mul ht_le (pow_le_pow_left₀ hU_nn hU_le 2) (sq_nonneg _) (by norm_num)
    have hnum21 : 2 * (p1 / 12 + du) / (p0 + 1) + (1 / 49) * (p1 / 12 + du) ^ 2 ≤ 1 / 4 := hnum.2.1
    have hsum : 2 * (p / 12 + du) / s + t * (p / 12 + du) ^ 2 ≤ 1 / 4 := by
      linarith only [hdiv, htu2, hnum21]
    have ht0' : 0 ≤ t := by dsimp only [t]; positivity
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg ht0' (sq_nonneg s))
    have heq : t * s ^ 2 * (2 * (p / 12 + du) / s + t * (p / 12 + du) ^ 2) =
        2 * t * s * (p / 12 + du) + t ^ 2 * s ^ 2 * (p / 12 + du) ^ 2 := by
      field_simp [show s ≠ 0 by dsimp only [s]; linarith only [hp0_ge, hp_lo]]
    have hsq_id : (1 + t * s * (p / 12 + du)) ^ 2 - t * s ^ 2 / 4 - 1 =
        (2 * t * s * (p / 12 + du) + t ^ 2 * s ^ 2 * (p / 12 + du) ^ 2) - t * s ^ 2 * (1 / 4) := by ring
    linarith only [hmul, heq, hsq_id]
  have hden_pos : 0 < denom := by dsimp only [denom]; nlinarith only [hp0_ge]
  exact strip3_core_algebra n (by omega) p p0 p1 (1 / 49) du dv dw 1 hp0_ge hp1_le hp_lo hp_hi
    (by dsimp only [du]; positivity) (by dsimp only [dv]; positivity)
    (by dsimp only [dw]; positivity)
    (by norm_num) ht_le hnum.1 hu_hi hv_lo hw_hi hwf1 hnum.2.2

set_option maxHeartbeats 3200000 in
private lemma strip3_small_box (n : ℕ) (hn : 4 ≤ n) (p p0 p1 L_lo L_hi t_val p4_0 p4_1 p4_2 : ℝ)
    (hp0_ge : 3 ≤ p0) (hp1_le : p1 ≤ 7 / 2) (hp_lo : p0 ≤ p) (hp_hi : p ≤ p1)
    (hL_lo_ge : 8 / 5 ≤ L_lo) (hL_hi_le : L_hi ≤ 9 / 5)
    (hL_lo : L_lo ≤ Real.log ((n : ℝ) + 1)) (hL_hi : Real.log ((n : ℝ) + 1) ≤ L_hi)
    (ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = t_val) (ht_pos : 0 < t_val)
    (hp4_0_bd : p * (p - 1) * (p - 2) * (p - 3) ≤ p4_0)
    (hp4_1_bd : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ p4_1)
    (hp4_2_bd : 12 * p ^ 2 - 36 * p + 22 ≤ p4_2)
    (hp4_0_nn : 0 ≤ p4_0) (hp4_1_nn : 0 ≤ p4_1) (hp4_2_nn : 0 ≤ p4_2)
    (hnum :
      let r_lo := p0 - 3
      let r_hi := p1 - 3
      let J0 := L_hi - r_lo * L_lo ^ 2 / 2 + r_hi ^ 2 * L_hi ^ 3 / 6
      let rho_hi := t_val / (1 + r_lo * L_lo)
      let du := t_val * (p4_0 * J0 / 768)
      let dv := rho_hi * (L_hi - 8 / 5) / 72 + t_val * (p4_1 * J0 / 768)
      let dw := rho_hi * (L_hi / 24) + t_val * (-(6 * p0 - 6) + p4_2 * J0) / 768
      let s0 := p0 + 1
      let s1 := p1 + 1
      let U := p1 / 12 + du
      let V := 1 / 12 + dv
      let wf := (1 + t_val * s1 * U) ^ 2 - t_val * s0 ^ 2 / 4
      0 ≤ J0 ∧ 0 ≤ dw ∧ 0 ≤ wf ∧ t_val * V ≤ 4 / 81 ∧
      0 ≤ 1 / 6 - 2 * du - 4 * s1 * dv - s1 ^ 2 * wf * dw -
        t_val * (4 * s1 ^ 2 * U * V + 2 * s1 * U ^ 2 - 2 * s0 ^ 3 * (1 / 12) ^ 2)) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  set s : ℝ := p + 1
  set t : ℝ := 1 / N ^ 2
  set rho : ℝ := Real.exp ((1 - p) * L)
  have hn1 : 1 ≤ n := by omega
  have hN5 : 5 ≤ N := by dsimp only [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hL0 : 0 ≤ L := by linarith
  have ht_exp : t = Real.exp (-2 * L) := by
    dsimp only [t, L]
    rw [show (-2 : ℝ) * Real.log N = -(Real.log N * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.exp_neg,
      Real.exp_mul, Real.exp_log hN0, Real.rpow_natCast, one_div]
  have hrho_le_t : rho ≤ t := by
    rw [ht_exp]; dsimp only [rho]; exact Real.exp_le_exp.mpr (by nlinarith)
  set r_lo := p0 - 3
  set r_hi := p1 - 3
  set J0 := L_hi - r_lo * L_lo ^ 2 / 2 + r_hi ^ 2 * L_hi ^ 3 / 6
  set rho_hi := t_val / (1 + r_lo * L_lo)
  set du := t_val * (p4_0 * J0 / 768)
  set dv := rho_hi * (L_hi - 8 / 5) / 72 + t_val * (p4_1 * J0 / 768)
  set dw := rho_hi * (L_hi / 24) + t_val * (-(6 * p0 - 6) + p4_2 * J0) / 768
  set wf := (1 + t_val * (p1 + 1) * (p1 / 12 + du)) ^ 2 - t_val * (p0 + 1) ^ 2 / 4
  have hrho_le_hi : rho ≤ rho_hi := by
    have hexp : 1 + r_lo * L_lo ≤ Real.exp ((p - 3) * L) := by
      have h1 : r_lo * L_lo ≤ (p - 3) * L :=
        mul_le_mul (by dsimp only [r_lo]; linarith) hL_lo (by linarith) (by linarith)
      linarith [Real.add_one_le_exp ((p - 3) * L)]
    have hrew : rho = t_val / Real.exp ((p - 3) * L) := by
      rw [← ht_eq, ht_exp, ← Real.exp_sub]; dsimp only [rho]; congr 1; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left ht_pos.le (by dsimp only [r_lo]; nlinarith) hexp
  obtain ⟨_, hJ0_q, _⟩ := integral_J_le_strip3 p N hN1 (by linarith)
  have hJ0_le : (∫ x in (1 / N)..1, x ^ (p - 4)) ≤ J0 := by
    have h1 : r_lo * L_lo ^ 2 ≤ (p - 3) * L ^ 2 :=
      mul_le_mul (by dsimp only [r_lo]; linarith) (pow_le_pow_left₀ (by linarith) hL_lo 2) (sq_nonneg _) (by linarith)
    have h2 : (p - 3) ^ 2 * L ^ 3 ≤ r_hi ^ 2 * L_hi ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) (by dsimp only [r_hi]; linarith) 2)
        (pow_le_pow_left₀ hL0 hL_hi 3) (pow_nonneg hL0 3) (sq_nonneg _)
    dsimp only [J0]; linarith
  have hp4_nn : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) := mul_nonneg (by nlinarith) (by linarith)
  set d1 : ℝ := 2 * (p - 3)
  set d2 : ℝ := 2 * (7 / 2 - p)
  have hd1 : 0 ≤ d1 := by dsimp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by dsimp only [d2]; linarith
  have hp4p_ge : 9 / 5 * (p * (p - 1) * (p - 2) * (p - 3)) ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    have hid : (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) - 9 / 5 * (p * (p - 1) * (p - 2) * (p - 3)) =
        6 * d2 ^ 4 + 4 * (37 / 5) * d1 * d2 ^ 3 + 6 * (349 / 40) * d1 ^ 2 * d2 ^ 2 +
        4 * (781 / 80) * d1 ^ 3 * d2 + 163 / 16 * d1 ^ 4 := by
      dsimp only [d1, d2]; ring
    have : 0 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) - 9 / 5 * (p * (p - 1) * (p - 2) * (p - 3)) := by
      rw [hid]; positivity
    linarith
  have hg95 : 0 ≤ 2 * (12 * p ^ 2 - 36 * p + 22) - 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * (9 / 5) +
      (p * (p - 1) * (p - 2) * (p - 3)) * (9 / 5) ^ 2 := by
    have hid : 2 * (12 * p ^ 2 - 36 * p + 22) - 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * (9 / 5) +
        (p * (p - 1) * (p - 2) * (p - 3)) * (9 / 5) ^ 2 =
        112 / 5 * d2 ^ 4 + 4 * (2393 / 100) * d1 * d2 ^ 3 + 6 * (5049 / 200) * d1 ^ 2 * d2 ^ 2 +
        4 * (10601 / 400) * d1 ^ 3 * d2 + 449 / 16 * d1 ^ 4 := by
      dsimp only [d1, d2]; ring
    rw [hid]; positivity
  obtain ⟨hbc0_np, hbc1_lb, hbc2_ub, _⟩ := strip3_alg_bounds (p := p) (L := L) (by linarith) (by linarith) (by linarith)
  have hF3_2_np := strip3_f32_nonpos (p := p) (L := L) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hS_eq, hM1_eq, hM2_eq⟩ := raw_moments_eq n p
  have h1N768 : 1 / (768 * N ^ 2) = t_val / 768 := by
    have : 1 / (768 * N ^ 2) = t / 768 := by dsimp only [t]; ring
    rw [this, ht_eq]
  -- Moment 0 upper bound:
  have hu_hi : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N))) / N - 1 / s) ≤ p / 12 + du := by
    have h := moment_centered_bound n hn1 p 0 0 1 (by linarith)
      (fun x => p4_0 * x ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_nonneg hp4_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hp4_0_bd (Real.rpow_pos_of_pos hx0 _).le)
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hbc0_eq : rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 1 / s) +
        (0 * L ^ 2 - 0 * L + 1) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * 0) * L + (0 + p * 1)) / 12) =
        rho * (-(s - 3) * (s - 4) / (12 * s)) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hb4_0_np : -(p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
          (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
          (p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0)) / 768 ≤ 0 := by
      have heq : -(p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
            (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
            (p * (p - 1) * (p - 2) * 1 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 0)) / 768 =
          -(p * (p - 1) * (p - 2)) * (t - rho) / 768 := by dsimp only [t]; ring
      rw [heq]
      have : 0 ≤ p * (p - 1) * (p - 2) * (t - rho) := mul_nonneg (by nlinarith) (by linarith)
      linarith
    have hbc0' : rho * (-(s - 3) * (s - 4) / (12 * s)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbc0_np
    have hrhs : 1 / (768 * N ^ 2) * (p4_0 * ∫ x in (1 / N)..1, x ^ (p - 4)) ≤ du := by
      dsimp only [du]
      have h1 : 1 / (768 * N ^ 2) * (p4_0 * ∫ x in (1 / N)..1, x ^ (p - 4)) =
          t_val * (p4_0 * (∫ x in (1 / N)..1, x ^ (p - 4)) / 768) := by
        rw [h1N768]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ0_le hp4_0_nn) (by norm_num)) ht_pos.le
    have hmatch : N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, F p 0 0 1 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - 0 / s ^ 2 + 1 / s)) =
        N ^ 2 * ((1 / 2 + ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N))) / N - 1 / s) := by
      rw [← hS_eq]; ring
    rw [hmatch, hbc0_eq] at h
    linarith only [(abs_le.mp h).2, hbc0', hb4_0_np, hrhs]
  -- Moment 1 lower bound:
  have hv_lo : -1 / 12 - dv ≤ N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
      (Real.log N - Real.log k)) / N - (1 / s) ^ 2) := by
    have h := moment_centered_bound n hn1 p 0 (-1) 0 (by linarith)
      (fun x => p4_1 * x ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        have hu0 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2)
        have hu95 : -Real.log x ≤ 9 / 5 := by
          have := Real.log_le_log hc0 hx.1; rw [one_div, Real.log_inv] at this; dsimp only [L] at hL_hi; linarith
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        set u : ℝ := -Real.log x
        have heq : p * (p - 1) * (p - 2) * (p - 3) * (-1) * Real.log x +
            ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * (-1) =
            (p * (p - 1) * (p - 2) * (p - 3)) * u - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) := by
          dsimp only [u]; ring
        rw [heq]
        have hval : |(p * (p - 1) * (p - 2) * (p - 3)) * u - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)| ≤ p4_1 := by
          rw [abs_le]
          have h1 : (p * (p - 1) * (p - 2) * (p - 3)) * u ≤ 9 / 5 * (p * (p - 1) * (p - 2) * (p - 3)) := by
            have := mul_le_mul_of_nonneg_left hu95 hp4_nn; linarith
          constructor <;> nlinarith [mul_nonneg hp4_nn hu0]
        have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos hx0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hbc1_eq : rho * (-(0 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - (-1) * (L / s + 1 / s ^ 2) + 0 / s) +
        (0 * L ^ 2 - (-1) * L + 0) / 2 - (p * 0 * L ^ 2 - (2 * 0 + p * (-1)) * L + (-1 + p * 0)) / 12) =
        rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hb4_1_nn : 0 ≤ -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
          (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
          (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768 := by
      have heq : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 0 * L ^ 2 -
            (p * (p - 1) * (p - 2) * (-1) + 2 * (3 * p ^ 2 - 6 * p + 2) * 0) * L +
            (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * (-1) + (6 * p - 6) * 0)) / 768 =
          ((3 * p ^ 2 - 6 * p + 2) * (t - rho) + rho * (p * (p - 1) * (p - 2)) * L) / 768 := by
        dsimp only [t]; ring
      rw [heq]
      have h1 : 0 ≤ (3 * p ^ 2 - 6 * p + 2) * (t - rho) := mul_nonneg (by nlinarith) (by linarith)
      have h2 : 0 ≤ rho * (p * (p - 1) * (p - 2)) * L :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (by nlinarith)) hL0
      linarith
    have hbc1' : -(rho_hi * (L_hi - 8 / 5) / 72) ≤
        rho * ((s ^ 2 - 12) / (12 * s ^ 2) - (s - 3) * (s - 4) / (12 * s) * L) := by
      have h1 := mul_le_mul_of_nonneg_left hbc1_lb (show 0 ≤ rho from (Real.exp_pos _).le)
      have h2 : rho * (L - 8 / 5) ≤ rho_hi * (L_hi - 8 / 5) :=
        mul_le_mul hrho_le_hi (by linarith only [hL_hi]) (by linarith only [hL_lo_ge, hL_lo]) (le_trans (Real.exp_pos _).le hrho_le_hi)
      have hring : rho * (-(L - 8 / 5) / 72) = -(rho * (L - 8 / 5)) / 72 := by ring
      dsimp only [s]
      linarith only [h1, h2, hring]
    have hrhs : 1 / (768 * N ^ 2) * (p4_1 * ∫ x in (1 / N)..1, x ^ (p - 4)) ≤ t_val * (p4_1 * J0 / 768) := by
      have h1 : 1 / (768 * N ^ 2) * (p4_1 * ∫ x in (1 / N)..1, x ^ (p - 4)) =
          t_val * (p4_1 * (∫ x in (1 / N)..1, x ^ (p - 4)) / 768) := by
        rw [h1N768]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ0_le hp4_1_nn) (by norm_num)) ht_pos.le
    have hmatch : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 0 (-1) 0 ((k : ℝ) / N)) / N -
        (2 * 0 / s ^ 3 - (-1) / s ^ 2 + 0 / s)) =
        N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
          (Real.log N - Real.log k)) / N - (1 / s) ^ 2) := by
      rw [← hM1_eq, one_div_pow]; ring
    rw [hmatch, hbc1_eq] at h
    dsimp only [dv]
    linarith only [(abs_le.mp h).1, hbc1', hb4_1_nn, hrhs]
  -- Moment 2 upper bound:
  have hw_hi : N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
      (Real.log N - Real.log k) ^ 2) / N - 2 * (1 / s) ^ 3) ≤ dw := by
    have h := moment_centered_bound n hn1 p 1 0 0 (by linarith)
      (fun x => p4_2 * x ^ (p - 4))
      (continuousOn_const.mul (continuousOn_rpow_pos (p - 4) hc0))
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
        have hu0 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2)
        have hu95 : -Real.log x ≤ 9 / 5 := by
          have := Real.log_le_log hc0 hx.1; rw [one_div, Real.log_inv] at this; dsimp only [L] at hL_hi; linarith
        dsimp only [F]; simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        set u : ℝ := -Real.log x
        have heq : p * (p - 1) * (p - 2) * (p - 3) * Real.log x ^ 2 +
            2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
              p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * Real.log x +
            2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
              p * (p - 3) + p * (p - 2) + p * (p - 1)) =
            (p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 -
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u + (12 * p ^ 2 - 36 * p + 22) := by
          dsimp only [u]; ring
        rw [heq]
        have hval : |(p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 -
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u + (12 * p ^ 2 - 36 * p + 22)| ≤ p4_2 := by
          rw [abs_le]
          constructor
          · -- g(u) - g(9/5) = (9/5 - u) * (2*p4p - p4*(u + 9/5)) >= 0!
            have hdiff : ((p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 -
                2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u + 2 * (12 * p ^ 2 - 36 * p + 22)) -
                ((p * (p - 1) * (p - 2) * (p - 3)) * (9 / 5) ^ 2 -
                2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * (9 / 5) + 2 * (12 * p ^ 2 - 36 * p + 22)) =
                (9 / 5 - u) * (2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) -
                  (p * (p - 1) * (p - 2) * (p - 3)) * (u + 9 / 5)) := by ring
            have hfac : 0 ≤ 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) -
                (p * (p - 1) * (p - 2) * (p - 3)) * (u + 9 / 5) := by
              have : (p * (p - 1) * (p - 2) * (p - 3)) * (u + 9 / 5) ≤
                  (p * (p - 1) * (p - 2) * (p - 3)) * (18 / 5) :=
                mul_le_mul_of_nonneg_left (by linarith) hp4_nn
              linarith
            have hnn := mul_nonneg (show 0 ≤ 9 / 5 - u by linarith) hfac
            linarith
          · have h1 : (p * (p - 1) * (p - 2) * (p - 3)) * u ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
              have := mul_le_mul_of_nonneg_left hu95 hp4_nn; linarith only [this, hp4p_ge]
            have h2 := mul_le_mul_of_nonneg_right h1 hu0
            have h2' : (p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 ≤ (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * u := by
              linarith only [h2, show (p * (p - 1) * (p - 2) * (p - 3)) * u * u =
                (p * (p - 1) * (p - 2) * (p - 3)) * u ^ 2 by ring]
            have hp4p_nn : 0 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by linarith only [hp4p_ge, hp4_nn]
            linarith only [h2', hp4_2_bd, mul_nonneg hp4p_nn hu0]
        have hmul := mul_le_mul_of_nonneg_left hval (Real.rpow_pos_of_pos hx0 (p - 4)).le
        exact hmul.trans_eq (by ring))
    dsimp only at h
    rw [intervalIntegral.integral_const_mul] at h
    have hbc2_eq : rho * (-(1 * (L ^ 2 / s + 2 * L / s ^ 2 + 2 / s ^ 3) - 0 * (L / s + 1 / s ^ 2) + 0 / s) +
        (1 * L ^ 2 - 0 * L + 0) / 2 - (p * 1 * L ^ 2 - (2 * 1 + p * 0) * L + (0 + p * 0)) / 12) =
        rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s)) := by
      dsimp only [s]; field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring
    have hbc2' : rho * (-2 / s ^ 3 + 2 * L * (s ^ 2 - 12) / (12 * s ^ 2) - L ^ 2 * (s - 3) * (s - 4) / (12 * s)) ≤
        rho_hi * (L_hi / 24) := by
      have h1 := mul_le_mul_of_nonneg_left hbc2_ub (show 0 ≤ rho from (Real.exp_pos _).le)
      have h2 := mul_le_mul hrho_le_hi (show L / 24 ≤ L_hi / 24 by linarith only [hL_hi]) (by linarith only [hL0])
        (le_trans (Real.exp_pos _).le hrho_le_hi)
      exact h1.trans h2
    have hb4_2' : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
        rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
          (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
          (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768 ≤
        t_val * (-(6 * p0 - 6)) / 768 := by
      have hrew : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) +
          rho * (p * (p - 1) * (p - 2) * 1 * L ^ 2 -
            (p * (p - 1) * (p - 2) * 0 + 2 * (3 * p ^ 2 - 6 * p + 2) * 1) * L +
            (p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1)) / 768 =
          -(6 * p - 6) * t_val / 768 +
          rho * (p * (p - 1) * (p - 2) * L ^ 2 - 2 * (3 * p ^ 2 - 6 * p + 2) * L + (6 * p - 6)) / 768 := by
        have : -(p * (p - 1) * (p - 2) * 0 + (3 * p ^ 2 - 6 * p + 2) * 0 + (6 * p - 6) * 1) / (768 * N ^ 2) =
            -(6 * p - 6) * (1 / (768 * N ^ 2)) := by ring
        rw [this, h1N768]; ring
      rw [hrew]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ rho from (Real.exp_pos _).le) hF3_2_np
      nlinarith only [h1, hp_lo, ht_pos]
    have hrhs : 1 / (768 * N ^ 2) * (p4_2 * ∫ x in (1 / N)..1, x ^ (p - 4)) ≤ t_val * (p4_2 * J0 / 768) := by
      have h1 : 1 / (768 * N ^ 2) * (p4_2 * ∫ x in (1 / N)..1, x ^ (p - 4)) =
          t_val * (p4_2 * (∫ x in (1 / N)..1, x ^ (p - 4)) / 768) := by
        rw [h1N768]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ0_le hp4_2_nn) (by norm_num)) ht_pos.le
    have hmatch : N ^ 2 * ((0 / 2 + ∑ k ∈ Icc 1 n, F p 1 0 0 ((k : ℝ) / N)) / N -
        (2 * 1 / s ^ 3 - 0 / s ^ 2 + 0 / s)) =
        N ^ 2 * ((∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) *
          (Real.log N - Real.log k) ^ 2) / N - 2 * (1 / s) ^ 3) := by
      rw [← hM2_eq, one_div_pow]; ring
    rw [hmatch, hbc2_eq] at h
    dsimp only [dw]
    linarith only [(abs_le.mp h).2, hbc2', hb4_2', hrhs]
  have hwf_le : (1 + t * s * (p / 12 + du)) ^ 2 - t * s ^ 2 / 4 ≤ wf := by
    dsimp only [wf]
    have hdu_nn : 0 ≤ du := by dsimp only [du]; have := hnum.1; positivity
    have h1 : 1 + t * s * (p / 12 + du) ≤ 1 + t_val * (p1 + 1) * (p1 / 12 + du) := by
      rw [show t = t_val from ht_eq]
      have ha : s * (p / 12 + du) ≤ (p1 + 1) * (p1 / 12 + du) :=
        mul_le_mul (by dsimp only [s]; linarith only [hp_hi]) (by linarith only [hp_hi])
          (by linarith only [hp0_ge, hp_lo, hdu_nn]) (by linarith only [hp0_ge, hp_lo, hp_hi])
      have hmul := mul_le_mul_of_nonneg_left ha ht_pos.le
      rw [← mul_assoc t_val s, ← mul_assoc t_val (p1 + 1)] at hmul
      exact add_le_add le_rfl hmul
    have hsq : (1 + t * s * (p / 12 + du)) ^ 2 ≤ (1 + t_val * (p1 + 1) * (p1 / 12 + du)) ^ 2 :=
      pow_le_pow_left₀ (by
        have hs0' : 0 ≤ s := by dsimp only [s]; linarith only [hp0_ge, hp_lo]
        have hu0' : 0 ≤ p / 12 + du := by linarith only [hp0_ge, hp_lo, hdu_nn]
        have ht0' : 0 ≤ t := by dsimp only [t]; positivity
        positivity) h1 2
    have hs2 : (p0 + 1) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith only [hp0_ge]) (by dsimp only [s]; linarith only [hp_lo]) 2
    have hsub : t_val * (p0 + 1) ^ 2 / 4 ≤ t * s ^ 2 / 4 := by
      rw [show t = t_val from ht_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 ht_pos.le) (by norm_num)
    linarith only [hsq, hsub]
  have hdu_nn : 0 ≤ du := by dsimp only [du]; have := hnum.1; positivity
  have hdv_nn : 0 ≤ dv := by
    dsimp only [dv, rho_hi, r_lo]
    have h1 : 0 ≤ t_val / (1 + (p0 - 3) * L_lo) := div_nonneg ht_pos.le (by nlinarith only [hp0_ge, hL_lo_ge])
    have h2 : 0 ≤ L_hi - 8 / 5 := by linarith only [hL_lo_ge, hL_lo, hL_hi]
    have h3 := hnum.1
    positivity
  exact strip3_core_algebra n hn p p0 p1 t_val du dv dw wf hp0_ge hp1_le hp_lo hp_hi
    hdu_nn hdv_nn hnum.2.1 hnum.2.2.1 ht_eq.le hnum.2.2.2.1 hu_hi hv_lo hw_hi hwf_le hnum.2.2.2.2

private lemma strip3_poly_ub {p p1 : ℝ} (hp3 : 3 ≤ p) (hp1 : p ≤ p1) :
    p * (p - 1) * (p - 2) * (p - 3) ≤ p1 * (p1 - 1) * (p1 - 2) * (p1 - 3) ∧
    4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ 4 * p1 ^ 3 - 18 * p1 ^ 2 + 22 * p1 - 6 ∧
    12 * p ^ 2 - 36 * p + 22 ≤ 12 * p1 ^ 2 - 36 * p1 + 22 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : p * (p - 1) ≤ p1 * (p1 - 1) := by nlinarith
    have h2 : p * (p - 1) * (p - 2) ≤ p1 * (p1 - 1) * (p1 - 2) :=
      mul_le_mul h1 (by linarith) (by linarith) (by nlinarith)
    exact mul_le_mul h2 (by linarith) (by linarith) (mul_nonneg (by nlinarith) (by linarith))
  · have hid : (4 * p1 ^ 3 - 18 * p1 ^ 2 + 22 * p1 - 6) - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
        (p1 - p) * (4 * (p1 - 3) ^ 2 + 4 * (p1 - 3) * (p - 3) + 4 * (p - 3) ^ 2 +
          18 * (p1 - 3) + 18 * (p - 3) + 22) := by ring
    have h1 : 0 ≤ p1 - p := by linarith
    have h2 : 0 ≤ p1 - 3 := by linarith
    have h3 : 0 ≤ p - 3 := by linarith
    have hnn : 0 ≤ (p1 - p) * (4 * (p1 - 3) ^ 2 + 4 * (p1 - 3) * (p - 3) + 4 * (p - 3) ^ 2 +
        18 * (p1 - 3) + 18 * (p - 3) + 22) := by positivity
    linarith
  · nlinarith

private lemma strip3_main (n : ℕ) (hn : 4 ≤ n) (p : ℝ) (hp3 : 3 ≤ p) (hp35 : p ≤ 7 / 2) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  by_cases hn6 : 6 ≤ n
  · -- N >= 7 (2 boxes: [3, 13/4] and [13/4, 7/2]):
    by_cases hp13 : p ≤ 13 / 4
    · obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp13
      exact strip3_large_box n hn6 p 3 (13 / 4) (23 / 10) 13 32
        (by norm_num) (by norm_num) hp3 hp13
        (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩
    · have hp_lo : 13 / 4 ≤ p := le_of_not_ge hp13
      obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp35
      exact strip3_large_box n hn6 p (13 / 4) (7 / 2) (27 / 4) 22 43
        (by norm_num) (by norm_num) hp_lo hp35
        (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩
  · have hn_le5 : n ≤ 5 := by omega
    interval_cases hn_eq : n
    · -- N = 5 (3 boxes: [3, 13/4], [13/4, 27/8], [27/8, 7/2]):
      rw [← hn_eq]
      have hn4 : 4 ≤ n := by omega
      have hN5 : ((n : ℝ) + 1) = 5 := by rw [hn_eq]; norm_num
      have hL_lo : 8 / 5 ≤ Real.log ((n : ℝ) + 1) := by rw [hN5]; exact log_five_gt.le
      have hL_hi : Real.log ((n : ℝ) + 1) ≤ 13 / 8 := by rw [hN5]; exact log_five_lt.le
      have ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = 1 / 25 := by rw [hN5]; norm_num
      by_cases hp13 : p ≤ 13 / 4
      · obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp13
        exact strip3_small_box n hn4 p 3 (13 / 4) (8 / 5) (13 / 8) (1 / 25) (23 / 10) 13 32
          (by norm_num) (by norm_num) hp3 hp13 (by norm_num) (by norm_num) hL_lo hL_hi
          ht_eq (by norm_num) (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · by_cases hp27 : p ≤ 27 / 8
        · have hp_lo : 13 / 4 ≤ p := le_of_not_ge hp13
          obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp27
          exact strip3_small_box n hn4 p (13 / 4) (27 / 8) (8 / 5) (13 / 8) (1 / 25) (17 / 4) 17 38
            (by norm_num) (by norm_num) hp_lo hp27 (by norm_num) (by norm_num) hL_lo hL_hi
            ht_eq (by norm_num) (by linarith) (by linarith) (by linarith)
            (by norm_num) (by norm_num) (by norm_num)
            ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        · have hp_lo : 27 / 8 ≤ p := le_of_not_ge hp27
          obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp35
          exact strip3_small_box n hn4 p (27 / 8) (7 / 2) (8 / 5) (13 / 8) (1 / 25) (27 / 4) 22 43
            (by norm_num) (by norm_num) hp_lo hp35 (by norm_num) (by norm_num) hL_lo hL_hi
            ht_eq (by norm_num) (by linarith) (by linarith) (by linarith)
            (by norm_num) (by norm_num) (by norm_num)
            ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · -- N = 6 (2 boxes: [3, 13/4] and [13/4, 7/2]):
      rw [← hn_eq]
      have hn4 : 4 ≤ n := by omega
      have hN6 : ((n : ℝ) + 1) = 6 := by rw [hn_eq]; norm_num
      have hL_lo : 16 / 9 ≤ Real.log ((n : ℝ) + 1) := by rw [hN6]; exact log_six_gt.le
      have hL_hi : Real.log ((n : ℝ) + 1) ≤ 9 / 5 := by rw [hN6]; exact log_six_lt.le
      have ht_eq : 1 / ((n : ℝ) + 1) ^ 2 = 1 / 36 := by rw [hN6]; norm_num
      by_cases hp13 : p ≤ 13 / 4
      · obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp13
        exact strip3_small_box n hn4 p 3 (13 / 4) (16 / 9) (9 / 5) (1 / 36) (23 / 10) 13 32
          (by norm_num) (by norm_num) hp3 hp13 (by norm_num) (by norm_num) hL_lo hL_hi
          ht_eq (by norm_num) (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · have hp_lo : 13 / 4 ≤ p := le_of_not_ge hp13
        obtain ⟨h0, h1, h2⟩ := strip3_poly_ub hp3 hp35
        exact strip3_small_box n hn4 p (13 / 4) (7 / 2) (16 / 9) (9 / 5) (1 / 36) (27 / 4) 22 43
          (by norm_num) (by norm_num) hp_lo hp35 (by norm_num) (by norm_num) hL_lo hL_hi
          ht_eq (by norm_num) (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end MO107534H2

theorem OMA.solution : OMA.R_mo_107534_R3.H2 := by
  intro n hn x hx1 hx2
  by_cases h1 : x ≤ 2
  · exact MO107534H2.strip1_main n hn x hx1.le h1
  · by_cases h2 : x ≤ 3
    · exact MO107534H2.strip2_main n hn x (le_of_not_ge h1) h2
    · exact MO107534H2.strip3_main n hn x (le_of_not_ge h2) hx2.le
