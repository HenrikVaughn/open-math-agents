import OMAStatements.S_mo_123038
import Mathlib

/-!
With D = 1 - x^2 - y^2 > 0 the numerator equals D, and 1 + (x^2+y^2)/D = 1/D,
so the quotient is (D / D^3) / (1/D)^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hpos : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  have hD : 1 - x ^ 2 - y ^ 2 ≠ 0 := hpos.ne'
  have e1 : (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 := by ring
  have e2 : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    ring
  rw [e1, e2, div_eq_one_iff_eq (pow_ne_zero 2 (one_div_ne_zero hD)), div_pow, one_pow,
    eq_div_iff (pow_ne_zero 2 hD), div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 3 hD)]
  ring
