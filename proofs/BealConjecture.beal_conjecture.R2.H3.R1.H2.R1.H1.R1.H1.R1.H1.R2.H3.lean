import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3

/-! Factorization island for primitive integer solutions of `x^3 + y^3 = z^5`:
writing `s = x + y` and `q = x^2 - x * y + y^2`, we have `s * q = z^5` and
`4 * q = s^2 + 3 * (x - y)^2`. Because `q = s^2 - 3 * x * y`, any common prime
divisor of `s` and `q` divides `3 * x * y`, which forces either `3 ∣ s` or a
common divisor of `x` and `y`. Hence `s` and `q` are positive coprime factors
of `z^5`, so unique factorization yields positive naturals `u, v` with
`s = u^5`, `q = v^5`, `z = u * v`, and `4 * v^5 = u^10 + 3 * (x - y)^2`. -/

private theorem coprime_sum_quad (x y : ℤ) (hxy : IsCoprime x y)
    (h3 : ¬ (3 : ℤ) ∣ x + y) :
    Nat.Coprime (x + y).natAbs (x ^ 2 - x * y + y ^ 2).natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hps_nat hpq_nat
  have hps : (p : ℤ) ∣ x + y :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hps_nat) (Int.natAbs_dvd.mpr (dvd_refl (x + y)))
  have hpq : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpq_nat)
      (Int.natAbs_dvd.mpr (dvd_refl (x ^ 2 - x * y + y ^ 2)))
  have h3xy : (p : ℤ) ∣ 3 * (x * y) := by
    have hident : 3 * (x * y) = (x + y) ^ 2 - (x ^ 2 - x * y + y ^ 2) := by ring
    rw [hident]
    exact dvd_sub (dvd_pow hps (by norm_num : (2 : ℕ) ≠ 0)) hpq
  have hzp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hcases : (p : ℤ) ∣ 3 ∨ (p : ℤ) ∣ x * y := hzp.dvd_mul.mp h3xy
  rcases hcases with hp3 | hpxy
  · have hp3n : p ∣ 3 := by exact_mod_cast hp3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3n with hp1 | hp3eq
    · exact hp.ne_one hp1
    · exact h3 (by simpa [hp3eq] using hps)
  · have hgcd1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hboth : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
      rcases hzp.dvd_mul.mp hpxy with hpx | hpy
      · refine ⟨hpx, ?_⟩
        have hy : y = (x + y) - x := by ring
        rw [hy]
        exact dvd_sub hps hpx
      · refine ⟨?_, hpy⟩
        have hx : x = (x + y) - y := by ring
        rw [hx]
        exact dvd_sub hps hpy
    have hpgcd : p ∣ Int.gcd x y := Int.dvd_gcd hboth.1 hboth.2
    rw [hgcd1] at hpgcd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)

private theorem coprime_mul_eq_pow_five {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 5) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a = u ^ 5 ∧ b = v ^ 5 ∧ c = u * v := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := by omega
    rw [hu0] at hu
    norm_num at hu
    omega
  have hv_pos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    rw [hv0] at hv
    norm_num at hv
    omega
  have hc : c = u * v := by
    apply (Nat.pow_left_inj (by decide : (5 : ℕ) ≠ 0)).mp
    rw [mul_pow, ← hu, ← hv, hmul]
  exact ⟨u, v, hu_pos, hv_pos, hu, hv, hc⟩

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro x y z hxy heq hs hz h3
  set s : ℤ := x + y with hs_def
  set q : ℤ := x ^ 2 - x * y + y ^ 2 with hq_def
  have hprod : s * q = z ^ 5 := by
    calc
      s * q = x ^ 3 + y ^ 3 := by rw [hs_def, hq_def]; ring
      _ = z ^ 5 := heq
  have hq_pos : 0 < q := by
    have h4q : 4 * q = s ^ 2 + 3 * (x - y) ^ 2 := by rw [hs_def, hq_def]; ring
    have h1 : 0 < s ^ 2 := pow_pos hs 2
    have h2 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    linarith
  have hsc : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by linarith)
  have hqc : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg (by linarith)
  have hzc : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by linarith)
  have hs_nat_pos : 0 < s.natAbs := by
    have h : (0 : ℤ) < (s.natAbs : ℤ) := by rw [hsc]; exact hs
    exact_mod_cast h
  have hq_nat_pos : 0 < q.natAbs := by
    have h : (0 : ℤ) < (q.natAbs : ℤ) := by rw [hqc]; exact hq_pos
    exact_mod_cast h
  have hcop : Nat.Coprime s.natAbs q.natAbs := by
    rw [hs_def, hq_def]
    exact coprime_sum_quad x y hxy h3
  have hmul_nat : s.natAbs * q.natAbs = z.natAbs ^ 5 := by
    have hcast : (s.natAbs : ℤ) * (q.natAbs : ℤ) = (z.natAbs : ℤ) ^ 5 := by
      rw [hsc, hqc, hzc]
      exact hprod
    exact_mod_cast hcast
  obtain ⟨u, v, hu_pos, hv_pos, hu5, hv5, hzuv⟩ :=
    coprime_mul_eq_pow_five hs_nat_pos hq_nat_pos hcop hmul_nat
  have hs_eq : s = (u : ℤ) ^ 5 := by
    rw [← hsc, hu5]
    norm_cast
  have hq_eq : q = (v : ℤ) ^ 5 := by
    rw [← hqc, hv5]
    norm_cast
  have hz_eq : z = (u : ℤ) * v := by
    rw [← hzc, hzuv]
    norm_cast
  refine ⟨u, v, x - y, hu_pos, hv_pos, ?_, ?_, hz_eq⟩
  · exact hs_eq
  · calc
      4 * (v : ℤ) ^ 5 = 4 * q := by rw [hq_eq]
      _ = s ^ 2 + 3 * (x - y) ^ 2 := by rw [hs_def, hq_def]; ring
      _ = ((u : ℤ) ^ 5) ^ 2 + 3 * (x - y) ^ 2 := by rw [hs_eq]
      _ = (u : ℤ) ^ 10 + 3 * (x - y) ^ 2 := by ring
