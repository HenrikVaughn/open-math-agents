import OMAStatements.S_mo_308475
import Mathlib

/-!
The product measure of Ioi 0 ×ˢ univ is volume (Ioi 0) * volume univ = ⊤ * ⊤ = ⊤, and a
nonzero multiple of ⊤ is ⊤, which is not 1.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top]
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  exact ENNReal.top_ne_one
