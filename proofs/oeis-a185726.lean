import OMAStatements.S_oeis_a185726

open OMA.S_oeis_a185726 Polynomial
open scoped Polynomial PowerSeries

private theorem product_eq {F : ℚ⟦X⟧} {D S : ℚ[X]}
    (hD : (D : ℚ⟦X⟧) * F = (numerator : ℚ⟦X⟧))
    (hS : (annihilator : ℚ⟦X⟧) * F = (S : ℚ⟦X⟧)) :
    D * S = annihilator * numerator := by
  apply Polynomial.coe_injective ℚ
  simp only [Polynomial.coe_mul]
  rw [← hS, ← hD]
  ring

private theorem quadratic_prime : Prime (1 + (X : ℚ[X]) ^ 2) := by
  have hd : (1 + (X : ℚ[X]) ^ 2).natDegree = 2 := by
    simpa [add_comm] using
      (Polynomial.natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := 1))
  apply Irreducible.prime
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega : 2 ≤ (1 + (X : ℚ[X]) ^ 2).natDegree)
    (by omega : (1 + (X : ℚ[X]) ^ 2).natDegree ≤ 3)]
  by_contra h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  have hne : (1 + (X : ℚ[X]) ^ 2) ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hx := (Polynomial.mem_roots hne).mp hx
  simp [Polynomial.IsRoot] at hx
  nlinarith [sq_nonneg x]

private theorem divisor_shape {S : ℚ[X]} (hd : S ∣ annihilator * numerator)
    (hzero : S.coeff 0 = 1) :
    ∃ a ≤ 5, ∃ b ≤ 1, ∃ c ≤ 1,
      S = (1 - X) ^ a * ((1 + X) ^ b * (1 + X ^ 2) ^ c) := by
  have hp : Prime (1 - (X : ℚ[X])) := by
    have eq : (1 - (X : ℚ[X])) = -(X - C 1) := by simp [neg_sub]
    apply Irreducible.prime
    apply Polynomial.irreducible_of_degree_eq_one
    rw [eq, Polynomial.degree_neg, Polynomial.degree_X_sub_C]
  have hq : Prime (1 + (X : ℚ[X])) := by
    simpa [add_comm] using (Polynomial.irreducible_X_sub_C (-1 : ℚ)).prime
  have hfactor : annihilator * numerator =
      (1 - X) ^ 5 * ((1 + X) ^ 1 * (1 + X ^ 2) ^ 1) := by
    unfold annihilator numerator
    ring
  rw [hfactor] at hd
  obtain ⟨U, VW, hU, hVW, rfl⟩ := dvd_mul.mp hd
  obtain ⟨V, W, hV, hW, rfl⟩ := dvd_mul.mp hVW
  obtain ⟨a, ha, hA⟩ := (dvd_prime_pow hp 5).mp hU
  obtain ⟨b, hb, hB⟩ := (dvd_prime_pow hq 1).mp hV
  obtain ⟨c, hc, hC⟩ := (dvd_prime_pow quadratic_prime 1).mp hW
  obtain ⟨u, hu⟩ := (hA.mul_mul (hB.mul_mul hC)).symm
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have hr1 : r = 1 := calc
    r = (((1 - X) ^ a * ((1 + X) ^ b * (1 + X ^ 2) ^ c)) * C r).eval 0 := by simp
    _ = (U * (V * W)).eval 0 := congrArg (Polynomial.eval 0) hu
    _ = 1 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans hzero
  exact ⟨a, ha, b, hb, c, hc, by simpa [hr1] using hu.symm⟩

private theorem coefficient_of_product {F : ℚ⟦X⟧} {D S : ℚ[X]}
    (h : (D : ℚ⟦X⟧) * F = (S : ℚ⟦X⟧)) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), D.coeff i * PowerSeries.coeff (n - i) F) =
      S.coeff n := by
  have he := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simpa only [Polynomial.coeff_coe] using he

set_option maxHeartbeats 1500000 in
private theorem three_coefficient_obstruction {F : ℚ⟦X⟧} {D S : ℚ[X]}
    (h0 : PowerSeries.coeff 0 F = 1) (h1 : PowerSeries.coeff 1 F = 3)
    (h2 : PowerSeries.coeff 2 F = 8)
    (hD : (D : ℚ⟦X⟧) * F = (numerator : ℚ⟦X⟧))
    (hS : (annihilator : ℚ⟦X⟧) * F = (S : ℚ⟦X⟧)) : False := by
  have p0 := coefficient_of_product hS 0
  have p1 := coefficient_of_product hS 1
  have p2 := coefficient_of_product hS 2
  have pol : annihilator =
      1 - C 4 * X + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4 := by
    simp only [annihilator, map_ofNat]
    ring
  norm_num [pol, Finset.sum_range_succ, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
    h0, h1, h2] at p0 p1 p2
  have hprod := product_eq hD hS
  have hdiv : S ∣ annihilator * numerator := ⟨D, (mul_comm S D).trans hprod |>.symm⟩
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := divisor_shape hdiv p0.symm
  rw [hshape] at p1 p2
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at p1
  all_goals
    norm_num [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at p2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hF, hD, hS⟩
  have h0 : PowerSeries.coeff 0 F = 1 := hF 0 (by decide)
  have h1 : PowerSeries.coeff 1 F = 3 := hF 1 (by decide)
  have h2 : PowerSeries.coeff 2 F = 8 := hF 2 (by decide)
  exact three_coefficient_obstruction h0 h1 h2 hD hS
