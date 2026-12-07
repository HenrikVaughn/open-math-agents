import OMAStatements.S_mo_103888
import Mathlib

/-!
Compute every distance as an absolute value of a difference: the first inequality is
1 + 1 < 10 + 10 and the second is 10 + 11 + 9 + 10 > 1 + 11 + 9 + 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  have h1 : dist (0 : ℝ) 1 = 1 := by rw [Real.dist_eq]; norm_num
  have h2 : dist (10 : ℝ) 11 = 1 := by rw [Real.dist_eq]; norm_num
  have h3 : dist (0 : ℝ) 10 = 10 := by rw [Real.dist_eq]; norm_num
  have h4 : dist (1 : ℝ) 11 = 10 := by rw [Real.dist_eq]; norm_num
  have h5 : dist (0 : ℝ) 11 = 11 := by rw [Real.dist_eq]; norm_num
  have h6 : dist (1 : ℝ) 10 = 9 := by rw [Real.dist_eq]; norm_num
  have h7 : dist (10 : ℝ) 1 = 9 := by rw [Real.dist_eq]; norm_num
  rw [h1, h2, h3, h4, h5, h6, h7]
  norm_num
