import OMAStatements.S_mo_212557
import Mathlib

-- MathOverflow 212557, the answer's general-position claim. With c_t = 2cos(2πt/p), the double
-- angle formula gives a_t = c_t² - 4 and b_t = c_t - 2, so the determinant is, up to sign, the
-- Vandermonde determinant (c_i - c_j)(c_j - c_k)(c_k - c_i). The angles 2πt/p, 1 ≤ t ≤ (p-1)/2,
-- lie in (0, π), where cos is injective, so the c_t are distinct.

namespace OMA.Proof_mo_212557

open OMA.S_mo_212557

lemma a_eq (p t : ℕ) : a p t = (2 * Real.cos (2 * Real.pi * t / p)) ^ 2 - 4 := by
  unfold a
  rw [show 4 * Real.pi * t / p = 2 * (2 * Real.pi * t / p) by ring, Real.cos_two_mul]
  ring

lemma c_inj (p : ℕ) (hp : 3 ≤ p) (i j : ℕ) (hi : i ∈ Finset.Icc 1 ((p - 1) / 2))
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) (hij : i ≠ j) :
    2 * Real.cos (2 * Real.pi * i / p) ≠ 2 * Real.cos (2 * Real.pi * j / p) := by
  rw [Finset.mem_Icc] at hi hj
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hmem : ∀ t : ℕ, t ≤ (p - 1) / 2 → 2 * Real.pi * t / p ∈ Set.Icc 0 Real.pi := by
    intro t ht
    have h2t : (2 * t : ℝ) ≤ p := by
      have : 2 * t ≤ p := by omega
      exact_mod_cast this
    constructor
    · positivity
    · rw [div_le_iff₀ hp0]
      nlinarith [Real.pi_pos]
  intro h
  have h' : Real.cos (2 * Real.pi * i / p) = Real.cos (2 * Real.pi * j / p) := by linarith
  have := Real.injOn_cos (hmem i hi.2) (hmem j hj.2) h'
  apply hij
  have h2 : (i : ℝ) = j := by
    field_simp at this
    nlinarith [Real.pi_pos, this]
  exact_mod_cast h2

theorem main_proof : ∀ p : ℕ, Odd p → 3 ≤ p → ∀ i j k : ℕ,
    i ∈ Finset.Icc 1 ((p - 1) / 2) → j ∈ Finset.Icc 1 ((p - 1) / 2) →
    k ∈ Finset.Icc 1 ((p - 1) / 2) → i ≠ j → j ≠ k → i ≠ k →
    (!![a p i, b p i, 1; a p j, b p j, 1; a p k, b p k, 1] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
  intro p _ hp i j k hi hj hk hij hjk hik
  have ci := c_inj p hp i j hi hj hij
  have cj := c_inj p hp j k hj hk hjk
  have ck := c_inj p hp i k hi hk hik
  set x := 2 * Real.cos (2 * Real.pi * i / p)
  set y := 2 * Real.cos (2 * Real.pi * j / p)
  set z := 2 * Real.cos (2 * Real.pi * k / p)
  have hb : ∀ t : ℕ, b p t = 2 * Real.cos (2 * Real.pi * t / p) - 2 := fun t => rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  rw [a_eq, a_eq, a_eq, hb, hb, hb]
  have hprod : (x - y) * (y - z) * (x - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ci) (sub_ne_zero.mpr cj)) (sub_ne_zero.mpr ck)
  intro h
  apply hprod
  first
  | linear_combination h
  | linear_combination -h

end OMA.Proof_mo_212557

open OMA.Proof_mo_212557 in
theorem OMA.solution : type_of% @OMA.S_mo_212557.main := main_proof
