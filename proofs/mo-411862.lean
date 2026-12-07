import OMAStatements.S_mo_411862
import Mathlib

/-!
Expand the products in a noncommutative ring: the cross terms in x₁ t and t x₃ cancel,
leaving t x₂ + x₂ t + t².
-/

theorem OMA.solution : type_of% @OMA.S_mo_411862.main := by
  intro R _ x₁ x₂ x₃ t
  noncomm_ring
