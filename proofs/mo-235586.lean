import OMAStatements.S_mo_235586
import Mathlib

/-!
If the map descends, take x = 1 and y = 0: the difference a is an integer. Conversely, if
a = k is an integer and x - y = n, the difference of the images is k n, an integer.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    exact ⟨k * n, by push_cast; linear_combination (k : ℝ) * hn⟩
