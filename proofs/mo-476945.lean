import OMAStatements.S_mo_476945
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  intro X Y _ _ e
  constructor
  · intro h
    constructor
    · rw [continuous_def]
      intro V hV
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hxV : e x ∈ V := hx
      classical
      let f : X → ℝ := fun z => if z ∈ e ⁻¹' V then 0 else -1
      have hmin_y : IsLocalMin (f ∘ e.symm) (e x) := by
        rw [IsLocalMin, IsMinFilter]
        have hmem : V ∈ 𝓝 (e x) := hV.mem_nhds hxV
        filter_upwards [hmem] with y hy
        simp only [Function.comp_apply, f, Set.mem_preimage, e.apply_symm_apply, e.symm_apply_apply]
        rw [if_pos hy, if_pos hxV]
      have hmin_x : IsLocalMin f x := (h f x).2 hmin_y
      rw [IsLocalMin, IsMinFilter] at hmin_x
      filter_upwards [hmin_x] with z hz
      simp only [f, if_pos hx] at hz
      by_contra hzn
      rw [if_neg hzn] at hz
      linarith
    · rw [continuous_def]
      intro U hU
      rw [isOpen_iff_mem_nhds]
      intro y hy
      have hyU : e.symm y ∈ U := hy
      classical
      let f : X → ℝ := fun z => if z ∈ U then 0 else -1
      have hmin_x : IsLocalMin f (e.symm y) := by
        rw [IsLocalMin, IsMinFilter]
        have hmem : U ∈ 𝓝 (e.symm y) := hU.mem_nhds hyU
        filter_upwards [hmem] with z hz
        simp only [f]
        rw [if_pos hz, if_pos hyU]
      have hmin_y : IsLocalMin (f ∘ e.symm) y := by
        simpa [e.apply_symm_apply] using (h f (e.symm y)).1 hmin_x
      rw [IsLocalMin, IsMinFilter] at hmin_y
      filter_upwards [hmin_y] with w hw
      simp only [Function.comp_apply, f, if_pos hyU] at hw
      by_contra hwn
      change e.symm w ∉ U at hwn
      rw [if_neg hwn] at hw
      linarith
  · rintro ⟨he, hes⟩ f x
    constructor
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have hpre : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa [e.symm_apply_apply] using (hes.continuousAt (x := e x)).tendsto
      filter_upwards [hpre.eventually hmin] with y hy
      simpa [Function.comp_apply, e.symm_apply_apply] using hy
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have hpre : Tendsto e (𝓝 x) (𝓝 (e x)) := (he.continuousAt (x := x)).tendsto
      filter_upwards [hpre.eventually hmin] with z hz
      simpa [Function.comp_apply, e.symm_apply_apply] using hz
