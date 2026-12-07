import OMAStatements.S_mo_425996
import Mathlib

/-!
Reindex the sum by k ↦ k + t to get the sum over j of χ (j - t) * f j, move χ t inside the sum,
and use χ t * χ (j - t) = χ (j - t + t) = χ j.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  have h : ∑ k, χ k * f (k + t) = ∑ j, χ (j - t) * f j :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun k => by simp)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (χ t), ← hχ, sub_add_cancel]
