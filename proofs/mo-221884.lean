import OMAStatements.S_mo_221884
import Mathlib

/-!
The first two identities are polynomial identities (ring). For the third,
the expression equals -36 (x^2+y^2), and x^2+y^2 > 0 when x or y is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, ?_⟩
  intro h
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x]
  nlinarith
