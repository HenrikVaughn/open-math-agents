import OMAStatements.S_mo_279514
import Mathlib

/-!
The first two parts are polynomial identities (`ring`, `linear_combination`). On the slice
`z = 0` the function `v ↦ F a v y 0` is `v ↦ 2 * v - (3 * y + 1)`, whose derivative is `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_279514.F]
    ring
  · simp only [OMA.S_mo_279514.F]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  · have hf : (fun v : ℂ => OMA.S_mo_279514.F a v y 0) = fun v => 2 * v - (3 * y + 1) := by
      funext v
      simp only [OMA.S_mo_279514.F]
      ring
    have h : HasDerivAt (fun v : ℂ => 2 * v - (3 * y + 1)) 2 x := by
      have := ((hasDerivAt_id x).const_mul (2 : ℂ)).sub_const (3 * y + 1)
      rwa [mul_one] at this
    rw [hf]
    exact h.deriv
