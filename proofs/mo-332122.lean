import OMAStatements.S_mo_332122
import Mathlib

/-!
The shift (x+1, y+1) leaves x - y - 1 unchanged. On the unit square x - y - 1 is at most 0,
so the max is 0. At (2, 0) the max is max 1 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨fun x y => ?_, fun x y hx0 hx1 hy0 hy1 => ?_, ?_⟩
  · show (max ((x + 1) - (y + 1) - 1) 0) ^ 2 = (max (x - y - 1) 0) ^ 2
    rw [show (x + 1) - (y + 1) - 1 = x - y - 1 by ring]
  · show (max (x - y - 1) 0) ^ 2 = 0
    rw [max_eq_right (by linarith)]
    norm_num
  · show (max ((2 : ℝ) - 0 - 1) 0) ^ 2 = 1
    rw [max_eq_left (by norm_num)]
    norm_num
