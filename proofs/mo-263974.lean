import OMAStatements.S_mo_263974
import Mathlib

/-!
Direct computation with 2x2 matrices: u(x) u(y) = u(x+y), det u(x) = 1, and the (0,1) entry of
u(t) is t, which gives injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ?_⟩
  · show !![1, x + y; 0, 1] = !![1, x; 0, 1] * !![1, y; 0, 1]
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  · show Matrix.det !![1, x; 0, 1] = 1
    rw [Matrix.det_fin_two_of]
    ring
  · constructor
    · intro h
      have h2 := congrFun (congrFun h 0) 1
      exact h2
    · rintro rfl
      rfl
