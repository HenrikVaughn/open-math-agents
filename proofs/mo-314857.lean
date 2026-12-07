import OMAStatements.S_mo_314857

-- Proof of statement mo-314857
-- Credit: @fomamarkov-creator

/-!
# Vanishing of Continuous Degree-Minus-One Vector Fields on ℝ³
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
-/

open OMA.S_mo_314857 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hcont hhom x
  have h1 : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • u 0)) := by
    refine Tendsto.smul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_
    refine hcont.tendsto.comp ?_
    have hsmul : Tendsto (fun c : ℝ => c • x) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • x)) :=
      Tendsto.smul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds
    simpa only [zero_smul] using hsmul
  rw [zero_smul] at h1
  have h2 : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] (0 : ℝ)) (𝓝 (u x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    rw [hhom c hc x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  exact tendsto_nhds_unique h2 h1
