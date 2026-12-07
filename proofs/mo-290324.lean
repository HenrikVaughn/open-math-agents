import OMAStatements.S_mo_290324
import Mathlib

namespace OMA.P290324

open Real

theorem cos_moments (k : ℕ) :
    (∫ x in (0 : ℝ)..2 * π, cos x ^ (2 * k)) =
        2 * π * ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * i + 2) ∧
      (∫ x in (0 : ℝ)..2 * π, cos x ^ (2 * k + 1)) = 0 := by
  have hrec : ∀ n : ℕ, (∫ x in (0 : ℝ)..2 * π, cos x ^ (n + 2)) =
      (n + 1) / (n + 2) * ∫ x in (0 : ℝ)..2 * π, cos x ^ n := by
    intro n
    rw [integral_cos_pow]
    simp
  induction k with
  | zero =>
    constructor
    · simp
    · simp [integral_cos]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e, hrec, h1, Finset.prod_range_succ]
      push_cast
      ring
    · have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [e, hrec, h2, mul_zero]

theorem cos_moment_eq (d : ℕ) :
    (∫ x in (0 : ℝ)..2 * π, cos x ^ d) = OMA.S_mo_290324.cosineMoment d := by
  unfold OMA.S_mo_290324.cosineMoment
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [if_pos (by omega), show 2 * k / 2 = k by omega, (cos_moments k).1]
  · rw [if_neg (by omega), (cos_moments k).2]

theorem summable_sin_norm (x : ℝ) :
    Summable fun n : ℕ => ‖(-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)‖ := by
  have h := (Real.summable_pow_div_factorial |x|).comp_injective
    (i := fun n : ℕ => 2 * n + 1) (fun a b h => by simp at h; omega)
  refine h.congr fun n => ?_
  simp [abs_div, abs_mul, abs_pow, Nat.cast_nonneg]

theorem summable_geom_norm {r : ℝ} (hr : |r| < 1) : Summable fun n : ℕ => ‖r ^ n‖ := by
  simp only [norm_pow, Real.norm_eq_abs]
  exact summable_geometric_of_lt_one (abs_nonneg r) hr

end OMA.P290324

open OMA.P290324 Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb1 hb2
  have hbabs : |b| < 1 := by rw [abs_lt]; constructor <;> linarith
  set c : ℕ × ℕ → ℝ := fun ij =>
    (-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / ((2 * ij.1 + 1).factorial : ℝ) * (-b) ^ ij.2 with hc
  set u : ℕ × ℕ → ℝ → ℝ := fun ij φ => c ij * cos φ ^ (2 * ij.1 + 1 + ij.2) with hu
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π)) with hμ
  -- pointwise expansion
  have hpt : ∀ φ : ℝ, HasSum (fun ij => u ij φ) (sin (a * cos φ) / (1 + b * cos φ)) := by
    intro φ
    have hcos : |(-b) * cos φ| < 1 := by
      rw [abs_mul, abs_neg]
      calc |b| * |cos φ| ≤ |b| * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one φ) (abs_nonneg b)
        _ < 1 := by linarith
    have hs := Real.hasSum_sin (a * cos φ)
    have hg := hasSum_geometric_of_abs_lt_one hcos
    have hm := hs.mul hg (summable_mul_of_summable_norm (summable_sin_norm _)
      (summable_geom_norm hcos))
    have key : (fun ij => u ij φ) = fun x : ℕ × ℕ =>
        (-1) ^ x.1 * (a * cos φ) ^ (2 * x.1 + 1) / ((2 * x.1 + 1).factorial : ℝ) *
          ((-b) * cos φ) ^ x.2 := by
      funext ij
      simp only [hu, hc]
      ring
    have val : sin (a * cos φ) / (1 + b * cos φ) = sin (a * cos φ) * (1 - (-b) * cos φ)⁻¹ := by
      rw [div_eq_mul_inv]; ring_nf
    rw [key, val]
    exact hm
  -- integrability
  have hint : ∀ ij, Integrable (u ij) μ := by
    intro ij
    have hcont : Continuous (u ij) := by
      show Continuous fun φ => c ij * cos φ ^ (2 * ij.1 + 1 + ij.2)
      exact continuous_const.mul (continuous_cos.pow _)
    exact (hcont.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Set.Ioc_subset_Icc_self
  have hμuniv : (μ Set.univ).toReal = 2 * π := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbound : ∀ ij, ∫ φ, ‖u ij φ‖ ∂μ ≤ |c ij| * (2 * π) := by
    intro ij
    have h1 : ∀ φ, ‖u ij φ‖ ≤ |c ij| := by
      intro φ
      simp only [hu, Real.norm_eq_abs, abs_mul, abs_pow]
      calc |c ij| * |cos φ| ^ (2 * ij.1 + 1 + ij.2) ≤ |c ij| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one φ))
              (abs_nonneg _)
        _ = |c ij| := mul_one _
    calc ∫ φ, ‖u ij φ‖ ∂μ ≤ ∫ φ, |c ij| ∂μ :=
          integral_mono (hint ij).norm (integrable_const _) h1
      _ = |c ij| * (2 * π) := by
          rw [integral_const, smul_eq_mul, measureReal_def, hμuniv, mul_comm]
  have hcsum : Summable fun ij => |c ij| := by
    have := summable_mul_of_summable_norm (f := fun n : ℕ =>
      (-1) ^ n * a ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) (g := fun n : ℕ => (-b) ^ n)
      (summable_sin_norm a) (summable_geom_norm (by rw [abs_neg]; exact hbabs))
    refine this.norm.congr fun ij => ?_
    simp only [hc, Real.norm_eq_abs]
  have hnsum : Summable fun ij => ∫ φ, ‖u ij φ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun ij => integral_nonneg fun φ => norm_nonneg _) hbound
      (hcsum.mul_right _)
  have hmain := hasSum_integral_of_summable_integral_norm hint hnsum
  rw [intervalIntegral.integral_of_le hpi]
  have hlim : (∫ φ, ∑' ij, u ij φ ∂μ) =
      ∫ φ in Set.Ioc 0 (2 * π), sin (a * cos φ) / (1 + b * cos φ) := by
    rw [hμ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    exact (hpt φ).tsum_eq
  rw [← hlim]
  have hfun : (fun ij : ℕ × ℕ => (-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / ((2 * ij.1 + 1).factorial : ℝ) *
      (-b) ^ ij.2 * OMA.S_mo_290324.cosineMoment (2 * ij.1 + 1 + ij.2)) =
      fun ij => ∫ φ, u ij φ ∂μ := by
    funext ij
    simp only [hu]
    rw [integral_const_mul, hμ, ← intervalIntegral.integral_of_le hpi, cos_moment_eq]
  rw [hfun]
  exact hmain
