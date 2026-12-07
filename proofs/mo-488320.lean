import OMAStatements.S_mo_488320

open Filter MeasureTheory Set OMA.S_mo_488320

private def bump (y : ℝ) : ℝ := max (1 - |y|) 0

private theorem bump_continuous : Continuous bump :=
  (continuous_const.sub continuous_abs).max continuous_const

private noncomputable def intervalAverage (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, f x

private noncomputable def operator (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  intervalAverage f * bump y

private theorem operator_local (p : ℝ) (hp : 1 ≤ p) : LocalOperator p operator := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hInt (f : ℝ → ℝ) (hf : LocalP p f) :
      IntegrableOn f (Icc (0 : ℝ) 1) := by
    exact (hf 0 1).integrable hp'
  refine ⟨?_, ?_, ?_, ?_, 0, 1, 1, by norm_num, ?_⟩
  · intro f g hf hg
    ext y
    simp [operator, intervalAverage, integral_add (hInt f hf) (hInt g hg), add_mul]
  · intro c f _
    ext y
    change (∫ x, c • f x ∂μ) * bump y = c * (intervalAverage f * bump y)
    rw [integral_smul]
    exact mul_assoc c (intervalAverage f) (bump y)
  · intro f g _ _ heq
    have havg : intervalAverage f = intervalAverage g := integral_congr_ae (ae_restrict_of_ae heq)
    exact congrArg (fun a y => a * bump y) havg
  · intro f _
    refine ⟨continuous_const.mul bump_continuous, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [isCompact_Icc.compl_mem_cocompact
      (s := Icc (-1 : ℝ) 1)] with y hy
    have hy' : ¬ |y| ≤ 1 := fun hy' => hy (abs_le.mp hy')
    simp [operator, bump, max_eq_right (sub_nonpos.mpr (le_of_not_ge hy'))]
  · intro f hf y
    have hb : |bump y| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
    have ha : |intervalAverage f| ≤
        (eLpNorm f 1 (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
      unfold intervalAverage
      rw [eLpNorm_one_eq_lintegral_enorm,
        ← integral_norm_eq_lintegral_enorm (hInt f hf).aestronglyMeasurable]
      exact norm_integral_le_integral_norm f
    rw [operator, abs_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ((mul_one _).le.trans
      (ha.trans ?_))
    exact ENNReal.toReal_mono (hf 0 1).2.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) hp' (hf 0 1).1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  obtain ⟨K, _, bound⟩ := h 2 (by norm_num) operator (operator_local 2 (by norm_num))
  have hPlane : PlaneP 2 (fun _ _ => 1) := fun _ _ _ _ => memLp_const 1
  have hOsc : squareOsc (fun _ _ => 1) 0 := by
    intro a b l _
    exact ⟨1, by simp⟩
  have havg : intervalAverage (fun _ => 1) = 1 := by
    simp [intervalAverage]
  have hOut : tensor operator (fun _ _ => 1) = fun _ y => bump y := by
    ext x y
    simp [tensor, operator, havg]
  have hBmo := (bound (fun _ _ => 1) 0 hPlane le_rfl hOsc).2
  rw [hOut] at hBmo
  obtain ⟨c, hc⟩ := hBmo 0 (-1) 3 (by norm_num)
  let f : ℝ → ℝ := fun y => |bump y - c|
  have hf : Continuous f := (bump_continuous.sub continuous_const).abs
  have hpos : ∃ y ∈ Icc (-1 : ℝ) 2, (0 : ℝ) < f y := by
    by_cases hzero : c = 0
    · refine ⟨0, by norm_num, ?_⟩
      norm_num [f, bump, hzero]
    · refine ⟨1, by norm_num, ?_⟩
      simpa [f, bump, abs_pos] using neg_ne_zero.mpr hzero
  have hInt : 0 < ∫ y in (-1 : ℝ)..2, f y := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := f) (by norm_num : (-1 : ℝ) < 2)
      continuous_const.continuousOn hf.continuousOn (fun y _ => abs_nonneg _) hpos
  have hle : 3 * (∫ y in (-1 : ℝ)..2, f y) ≤ 0 := by
    norm_num [f, intervalIntegral.integral_const] at hc ⊢
    exact hc
  linarith
