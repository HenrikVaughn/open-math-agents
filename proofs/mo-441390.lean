import OMAStatements.S_mo_441390
import Mathlib

/-!
Expand all 2x2 products entrywise with `Matrix.mul_fin_two` and compute traces with
`Matrix.trace_fin_two_of`; the identities then follow by ring arithmetic using the
determinant hypotheses.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2
  refine ⟨?_, ?_, ?_⟩
  · show (!![a, b; c, d] * !![e, f; g, h]).trace + (!![a, b; c, d] * !![h, -f; -g, e]).trace
        = (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).trace * (!![e, f; g, h] : Matrix (Fin 2) (Fin 2) ℝ).trace
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of, Matrix.trace_fin_two_of,
      Matrix.trace_fin_two_of, Matrix.trace_fin_two_of]
    ring
  · show (!![a, b; c, d] * !![a, b; c, d]).trace
        = (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 2
    rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of, Matrix.trace_fin_two_of]
    linear_combination (-2) * h1
  · show (!![e, f; g, h] : Matrix (Fin 2) (Fin 2) ℝ) * !![h, -f; -g, e] = 1
    have k1 : e * h + f * -g = 1 := by linear_combination h2
    have k2 : e * -f + f * e = 0 := by ring
    have k3 : g * h + h * -g = 0 := by ring
    have k4 : g * -f + h * e = 1 := by linear_combination h2
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, k1, k2, k3, k4]
