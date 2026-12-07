import OMAStatements.S_mo_202834
import Mathlib

/-!
Since σ is additive, σ (w - z) = σ w - σ z; both numerators are then the same product
up to two sign changes, and the denominators differ by commutativity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  rw [map_sub, map_sub]
  ring
