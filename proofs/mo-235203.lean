import OMAStatements.S_mo_235203
import Mathlib

/-! In the field `ℂ` units are the nonzero elements. `1 + a * I` has real part `1`, so it is not
zero. If `z ≠ 0`, then `u = -z` is a unit while `u + 1 * z = 0` is not; and for `z = 0` the sum
`u + a * z` is `u`. -/

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨fun a => ?_, fun z => ⟨fun h => ?_, fun hz a u hu => ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 (fun h => ?_)
    have h1 := congrArg Complex.re h
    simp at h1
  · by_contra hz
    have h1 := h 1 (-z) (isUnit_iff_ne_zero.2 (neg_ne_zero.2 hz))
    rw [Complex.ofReal_one, one_mul, neg_add_cancel] at h1
    exact not_isUnit_zero h1
  · rw [hz, mul_zero, add_zero]
    exact hu
