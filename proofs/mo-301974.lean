import OMAStatements.S_mo_301974
import Mathlib

/-!
Positivity of exp, periodicity of sine, the chain rule for exp (-sin x) at 0,
and the derivative of a constant function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => by rw [Real.sin_add_two_pi], ?_,
    fun x => hasDerivAt_const x 1⟩
  rw [show (-1 : ℝ) = Real.exp ((-Real.sin) 0) * -Real.cos 0 by simp]
  exact (Real.hasDerivAt_sin 0).neg.exp
