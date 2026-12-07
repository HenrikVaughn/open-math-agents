import OMAStatements.S_mo_128985
import Mathlib

/-!
Each part follows from the pseudometric axioms: nonnegativity of the distance, symmetry,
the triangle inequality together with `0 < c`, and `dist x x = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_, fun x => ?_⟩
  · have := dist_nonneg (x := x) (y := y)
    linarith
  · rw [dist_comm]
  · have := dist_triangle x y z
    linarith
  · simp
