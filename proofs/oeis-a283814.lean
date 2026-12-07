import OMAStatements.S_oeis_a283814
import Mathlib

open OMA.S_oeis_a283814

theorem tbl_eq : tbl = [(1, 1), (2, 1), (3, 2), (4, 2), (5, 3), (6, 3), (7, 4), (8, 2), (9, 4),
    (10, 4), (11, 3), (12, 5), (13, 5), (14, 5), (15, 5), (16, 6), (17, 6), (18, 4), (19, 6),
    (20, 8)] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := by
  intro k hk
  rw [a, tbl_eq]
  simp only [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> rfl
