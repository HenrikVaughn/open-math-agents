import OMAStatements.S_mo_307750
import Mathlib

/-!
Direct computation: the first derivative of (x+y-1)^2 in x is 2(x+y-1), whose derivative is 2;
the derivatives of the zero function are zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    exact ((((hasDerivAt_id' x).add_const y).sub_const 1).pow 2).deriv.trans (by norm_num)
  rw [h1]
  exact ((((hasDerivAt_id' (1 - y)).add_const y).sub_const 1).const_mul (2 : ℝ)).deriv.trans
    (mul_one 2)
