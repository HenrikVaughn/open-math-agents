import OMAStatements.S_arxiv_2607_06688
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _hU J hJ ω hω _htame μ p t hp df v hd hdual hflow
  have hchain := hd.comp_hasDerivAt t hflow
  have hanti : ω (p t) (J v) v = -(ω (p t) v (J v)) := by
    have h := hω (p t) hp (v + J v)
    have h1 := hω (p t) hp v
    have h2 := hω (p t) hp (J v)
    simp only [map_add, ContinuousLinearMap.add_apply] at h
    linarith
  have hval : -OMA.S_arxiv_2607_06688.metricSq J (ω (p t) v) (ω (p t) (J v)) v =
      df (-(J v)) := by
    unfold OMA.S_arxiv_2607_06688.metricSq
    rw [hJ, ← hdual, map_neg, map_neg, hanti]
    ring
  rw [hval]
  exact hchain
