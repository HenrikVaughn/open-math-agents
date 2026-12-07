import OMAStatements.S_mo_128231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hφ hI hL x y hxy
  have h1 : I (φ x) - I (φ y) = I x - I y := by
    rw [hI x, hI y]; ring
  have h2 := hL (φ x) (φ y)
  rw [h1, hxy] at h2
  exact le_antisymm (hφ x y) h2
