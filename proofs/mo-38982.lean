import OMAStatements.S_mo_38982
import Mathlib

/-!
A point of `(a,c)` outside `(a,b)` and `(b,c)` satisfies `b ≤ x` and `x ≤ b`, hence equals `b`;
conversely `b` lies in `(a,c)` but in neither open piece.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff, not_or, not_and,
    not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact le_antisymm (not_lt.1 fun h => absurd (h4 h) (not_le.2 h2)) (h3 h1)
  · rintro rfl
    exact ⟨⟨hab, hbc⟩, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
