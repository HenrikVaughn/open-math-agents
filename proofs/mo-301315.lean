import OMAStatements.S_mo_301315
import Mathlib

/-!
The divisors of 9 are 1, 3, 9 and 9 has one prime factor, so psi 9 2 is
(J(2/1) + J(2/3) + J(2/9)) / 2 = (1 - 1 + 1) / 2 = 1/2. A finite check shows 2 is not a square mod 9.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  have hdiv : Nat.divisors 9 = {1, 3, 9} := by decide
  have hcard : (Nat.primeFactors 9).card = 1 := by
    rw [show (9:ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Finset.card_singleton]
  refine ⟨?_, by decide⟩
  rw [OMA.S_mo_301315.psi, hdiv, hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num
