import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : Real.sqrt (n^3) = n * Real.sqrt n := by
    rw [show n^3 = n^2*n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [hs] at h
  have hsq := Real.sq_sqrt hn.le
  have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h1 : n/2 ≤ C * Real.sqrt n :=
    le_of_mul_le_mul_left (by nlinarith : n*(n/2) ≤ n*(C*Real.sqrt n)) hn
  have h2 : Real.sqrt n/2 ≤ C :=
    le_of_mul_le_mul_left (by nlinarith : Real.sqrt n*(Real.sqrt n/2) ≤ Real.sqrt n*C) hp
  nlinarith
