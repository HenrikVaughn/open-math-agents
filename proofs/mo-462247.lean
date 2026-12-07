import OMAStatements.S_mo_462247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h : (n+1) * Nat.choose (2*(n+1)) (n+1) = 2*(2*n+1)*Nat.choose (2*n) n := by
    have := Nat.succ_mul_centralBinom_succ n
    simpa only [Nat.centralBinom_eq_two_mul_choose] using this
  refine ⟨h, ?_⟩
  calc (n+1)^2 * (Nat.choose (2*(n+1)) (n+1))^2
      = ((n+1) * Nat.choose (2*(n+1)) (n+1))^2 := by ring
    _ = (2*(2*n+1)*Nat.choose (2*n) n)^2 := by rw [h]
    _ = 4*(2*n+1)^2*(Nat.choose (2*n) n)^2 := by ring
