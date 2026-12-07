import OMAStatements.S_mo_132093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, ?_⟩
  intro a b c d h
  have ha := h 1 0 1 0
  have hb := h 1 0 0 1
  have hc := h 0 1 1 0
  have hd := h 0 1 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩
