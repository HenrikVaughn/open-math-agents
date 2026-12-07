import OMAStatements.S_mo_304145
import Mathlib

/-!
The numerator `2c - c - c` vanishes, so `fracConst` is identically zero: both integrands are
zero, integrable, with integral zero. A nonzero constant is not in `L²(ℝ)` because Lebesgue
measure is infinite (`memLp_const_iff`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  have hf : ∀ c t x : ℝ, OMA.S_mo_304145.fracConst c t x = 0 := by
    intro c t x
    unfold OMA.S_mo_304145.fracConst
    have h0 : 2 * c - c - c = 0 := by ring
    simp only [h0, zero_div, MeasureTheory.integral_zero]
  have hnot : ∀ c : ℝ, c ≠ 0 →
      ¬ MeasureTheory.MemLp (fun _ : ℝ => c) 2 MeasureTheory.volume := by
    intro c hc hm
    rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)] at hm
    rcases hm with hm | hm
    · exact hc hm
    · rw [Real.volume_univ] at hm
      exact lt_irrefl _ hm
  have h1 : (fun x => OMA.S_mo_304145.fracConst 1 s x * 2) = fun _ => (0 : ℝ) := by
    funext x
    rw [hf, zero_mul]
  have h2 : (fun x => OMA.S_mo_304145.fracConst 2 s x * 1) = fun _ => (0 : ℝ) := by
    funext x
    rw [hf, zero_mul]
  refine ⟨hnot 1 one_ne_zero, hnot 2 two_ne_zero, ?_, ?_, ?_⟩
  · rw [h1]
    exact MeasureTheory.integrable_zero _ _ _
  · rw [h2]
    exact MeasureTheory.integrable_zero _ _ _
  · rw [h1, h2]
