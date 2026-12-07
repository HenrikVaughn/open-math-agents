import OMAStatements.S_mo_423769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring
