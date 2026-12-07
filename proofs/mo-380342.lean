import OMAStatements.S_mo_380342
import Mathlib

/-!
On (0,L) we have |x| = x and |x-L| = L-x, so the set is (0,r) ∪ (L-r,L). These intervals are
disjoint since r ≤ L-r, so the measure is r + r = 2r.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L-r) L := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · rw [abs_of_pos h0] at h
        exact Or.inl ⟨h0, h⟩
      · rw [abs_of_neg (by linarith)] at h
        exact Or.inr ⟨by linarith, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl (by rw [abs_of_pos h0]; exact h)⟩
      · refine ⟨⟨by linarith, h2⟩, Or.inr ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith
  have hdisj : Disjoint (Set.Ioo (0:ℝ) r) (Set.Ioo (L-r) L) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    sub_sub_cancel, ← ENNReal.ofReal_add hr hr, two_mul]
