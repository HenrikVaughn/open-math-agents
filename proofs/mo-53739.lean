import OMAStatements.S_mo_53739
import Mathlib

/-!
Chain rule: the inverse of y+c has derivative -1/(y+c)^2, and the derivative of -1/(y+c)^2 is
2/(y+c)^3; both need only y+c ≠ 0, which holds since y ≥ 0 and c > 0.
The three numeric facts are checked by norm_num.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx0 => ?_, by norm_num, by norm_num, by norm_num⟩
  have hx : x + c ≠ 0 := by
    have : 0 < x + c := by linarith
    exact this.ne'
  have h1 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id' x).add_const c
  constructor
  · have h : HasDerivAt (fun y : ℝ => (y + c)⁻¹) (-1 / (x + c) ^ 2) x := h1.inv hx
    convert h using 1
    ring
  · have h2' : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (((2 : ℕ) : ℝ) * (x + c) ^ (2 - 1) * 1) x :=
      h1.pow 2
    have h2 : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (2 * (x + c)) x := by
      convert h2' using 1
      norm_num
    have h3 : HasDerivAt (fun y : ℝ => ((y + c) ^ 2)⁻¹) (-(2 * (x + c)) / ((x + c) ^ 2) ^ 2) x :=
      h2.inv (pow_ne_zero 2 hx)
    have h : HasDerivAt (fun y : ℝ => -((y + c) ^ 2)⁻¹)
        (-(-(2 * (x + c)) / ((x + c) ^ 2) ^ 2)) x := h3.neg
    convert h using 1
    generalize x + c = a at hx ⊢
    linear_combination (-2 * a⁻¹ ^ 3) * mul_inv_cancel₀ hx
