import OMAStatements.S_mo_230335
import Mathlib

/-!
The m-th coefficient of P*Q is a sum over the m+1 pairs (i, j) with i + j = m of
P.coeff i * Q.coeff j; each term has absolute value at most A * B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA _ hP hQ
  rw [Polynomial.coeff_mul]
  calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff x.1 * Q.coeff x.2|
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff x.1 * Q.coeff x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal m, A * B :=
        Finset.sum_le_sum (fun x _ => by
          rw [abs_mul]
          exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA)
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
