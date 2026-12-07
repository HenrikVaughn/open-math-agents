import OMAStatements.S_mo_238861
import Mathlib

/-!
Symmetry: numerator and denominator both change sign. Limit: off the diagonal the quotient equals
slope f a x * g a - f a * slope g a x, and the slopes tend to the derivatives.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => ?_, ?_⟩
  · rw [← neg_sub (f x * g y) (f y * g x), ← neg_sub x y, neg_div_neg_eq]
  · have h1 := hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt
    have h2 := hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt
    refine ((h1.mul_const (g a)).sub (h2.const_mul (f a))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxa : x - a ≠ 0 := sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hx)
    rw [slope_def_field, slope_def_field, eq_div_iff hxa]
    linear_combination ((f x - f a) * g a - f a * (g x - g a)) * inv_mul_cancel₀ hxa
