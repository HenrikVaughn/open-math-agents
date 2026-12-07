import OMAStatements.S_mo_445748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  subst hdiv
  refine ⟨hne, ?_, ?_⟩
  · calc y + y + y + y = y + y + (y + y) := by abel
      _ = 0 := ht
  · rintro rfl
    simp at hne
