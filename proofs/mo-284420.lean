import OMAStatements.S_mo_284420
import Mathlib

/-!
Completing the square: with y₀ = -b x₁ / c we have c y₀ = -b x₁, and the difference between the
value at y and the value at y₀ equals c (y - y₀)², which is nonnegative. The second part is the
identity -b x₂/c + b x₁/c = (b/c) (-(x₂ - x₁)).
-/

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ _ hc _
  have hcy : c * (-b * x₁ / c) = -b * x₁ := mul_div_cancel₀ _ hc.ne'
  refine ⟨fun y => ?_, ?_⟩
  · have e : (a*x₁^2+2*b*x₁*y+c*y^2) - (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2)
        = c * (y - (-b*x₁/c))^2 := by
      linear_combination (2 * (y - (-b*x₁/c))) * hcy
    have : 0 ≤ c * (y - (-b*x₁/c))^2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  · rw [show -b*x₂/c - (-b*x₁/c) = b/c * (-(x₂-x₁)) by ring, abs_mul, abs_neg]
