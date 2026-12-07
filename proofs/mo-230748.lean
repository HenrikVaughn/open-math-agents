import OMAStatements.S_mo_230748
import Mathlib

/-!
Evaluate the identity at (0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1) and solve the resulting
linear system: all coefficients vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h1 := h 0 0
  have h2 := h 1 0
  have h3 := h (-1) 0
  have h4 := h 0 1
  have h5 := h 0 (-1)
  have h6 := h 1 1
  norm_num at h1 h2 h3 h4 h5 h6
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
