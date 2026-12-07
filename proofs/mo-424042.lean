import OMAStatements.S_mo_424042
import Mathlib

/-!
Summing the identity (u-v)^2+(v-w)^2+(u-w)^2 = 3(u^2+v^2+w^2) - (u+v+w)^2 over the coordinates
gives 3+3+3-9 = 0, a sum of nonnegative terms, so every term vanishes and u = v = w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw h9
  have e : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2)
      = 3 * (∑ i, (u i)^2) + 3 * (∑ i, (v i)^2) + 3 * (∑ i, (w i)^2)
        - ∑ i, (u i + v i + w i)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have key : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2) = 0 := by
    rw [e, hu, hv, hw, h9]
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 key
  have h1 : ∀ i, (u i - v i)^2 = 0 ∧ (v i - w i)^2 = 0 := by
    intro i
    have := hz i (Finset.mem_univ _)
    constructor <;> nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
  constructor
  · funext i
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h1 i).1)
  · funext i
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h1 i).2)
