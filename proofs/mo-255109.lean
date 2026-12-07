import OMAStatements.S_mo_255109
import Mathlib
open OMA.S_mo_255109
private theorem degAdd (a b : Divisor) : degree (a+b) = degree a + degree b := by
  classical
  exact Finsupp.sum_add_index' (by simp) (by simp)
private theorem degPt (p : Option ℂ) (c : ℚ) : degree (Finsupp.single p c) = c := by
  classical
  simp [degree, Finsupp.sum_single_index]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255109.main) := by
  classical
  intro h
  let s : Finset (Option ℂ) := (Finset.range 6).map ⟨fun n : ℕ => some (n : ℂ), by intro a b e; simpa using e⟩
  let D : Divisor := ∑ p ∈ s, Finsupp.single p (1/2 : ℚ)
  have hc : degree canonical = -2 := degPt _ _
  have hsum (t : Finset (Option ℂ)) : degree (∑ p ∈ t, Finsupp.single p (1/2 : ℚ)) = t.card * (1/2 : ℚ) := by
    induction t using Finset.induction_on with
    | empty => simp [degree]
    | insert a t ha ih => rw [Finset.sum_insert ha, degAdd, degPt, ih, Finset.card_insert_of_notMem ha]; push_cast; ring
  have hd : degree D = 3 := by rw [show degree D = _ from hsum s]; norm_num [s]
  have hb (p : Option ℂ) : 0 ≤ D p ∧ D p < 1 := by
    by_cases hp : p ∈ s <;> simp [D, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', hp] <;> norm_num
  have := h D hb (by rw [degAdd, hc, hd]; norm_num)
  linarith
