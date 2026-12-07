import OMAStatements.S_mo_397881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hscale
  constructor
  · intro hS x hx y hy
    have hm : (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ S :=
      hS hx hy (by norm_num) (by norm_num) (by norm_num)
    have h2 := hscale 2 (by norm_num) _ hm
    have heq : (2 : ℝ) • ((1/2 : ℝ) • x + (1/2 : ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [heq] at h2
    exact h2
  · intro hadd x hx y hy a b ha hb _
    exact hadd _ (hscale a ha x hx) _ (hscale b hb y hy)
