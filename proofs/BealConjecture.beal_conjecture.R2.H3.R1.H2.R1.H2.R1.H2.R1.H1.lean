import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1`:
For positive `v, m` with `Nat.Coprime (25 * m) v`, `¬ 5 ∣ t`, and
`5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = 5 * t ^ 3`
where `d = 25 * m`, proves `t ^ 3 % 25 = v ^ 4 % 25`, every prime `p ∣ t` satisfies
`p % 5 = 1`, `t % 10 = 1`, and `11 ≤ t`.
-/

namespace BealR2H3H1Aux

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem mod_ten_eq_one_of_prime_dvd :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p % 10 = 1) → n % 10 = 1 := by
  apply Nat.recOnMul
  · intro h
    exact absurd rfl h
  · intro _ _
    rfl
  · intro p hp _ hsupp
    exact hsupp p hp (dvd_refl p)
  · intro a b ha hb hne hsupp
    have hne' := mul_ne_zero_iff.mp hne
    have ha1 : a % 10 = 1 := ha hne'.1 (fun p hp d => hsupp p hp (dvd_mul_of_dvd_left d b))
    have hb1 : b % 10 = 1 := hb hne'.2 (fun p hp d => hsupp p hp (dvd_mul_of_dvd_right d a))
    rw [Nat.mul_mod, ha1, hb1]

end BealR2H3H1Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v m t hv hm hcop h5t
  dsimp only
  intro heq
  set K : ℕ := m * (2 * v ^ 3 + 50 * v ^ 2 * m + 625 * v * m ^ 2 + 3125 * m ^ 3)
  have h5eq : 5 * (v ^ 4 + 25 * K) = 5 * t ^ 3 := by
    calc
      5 * (v ^ 4 + 25 * K) =
          5 * v ^ 4 + 25 * m * (10 * v ^ 3 + 10 * v ^ 2 * (25 * m) +
            5 * v * (25 * m) ^ 2 + (25 * m) ^ 3) := by
        dsimp [K]
        ring
      _ = 5 * t ^ 3 := heq
  have ht3_eq : t ^ 3 = v ^ 4 + 25 * K := by omega
  have h25 : t ^ 3 % 25 = v ^ 4 % 25 := by omega
  have hpow5 : (v + 25 * m) ^ 5 = v ^ 5 + 25 * m * (5 * t ^ 3) := by
    calc
      (v + 25 * m) ^ 5 =
          v ^ 5 + 25 * m * (5 * v ^ 4 + 25 * m * (10 * v ^ 3 + 10 * v ^ 2 * (25 * m) +
            5 * v * (25 * m) ^ 2 + (25 * m) ^ 3)) := by ring
      _ = v ^ 5 + 25 * m * (5 * t ^ 3) := by rw [heq]
  have hp5 : ∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1 := by
    intro p hp hpt
    have : Fact p.Prime := ⟨hp⟩
    have ht0 : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff t p).mpr hpt
    have heqZ :
        ((5 * v ^ 4 + 25 * m * (10 * v ^ 3 + 10 * v ^ 2 * (25 * m) +
          5 * v * (25 * m) ^ 2 + (25 * m) ^ 3) : ℕ) : ZMod p) = ((5 * t ^ 3 : ℕ) : ZMod p) :=
      congrArg (fun x : ℕ => (x : ZMod p)) heq
    push_cast at heqZ
    have hv_ne : (v : ZMod p) ≠ 0 := by
      intro hv0
      have hd4 : ((25 * m : ℕ) : ZMod p) ^ 4 = 0 := by
        rw [hv0, ht0] at heqZ
        push_cast
        linear_combination heqZ
      have hd0 : ((25 * m : ℕ) : ZMod p) = 0 := by
        by_contra hn
        exact pow_ne_zero 4 hn hd4
      have hpd : p ∣ 25 * m := (ZMod.natCast_eq_zero_iff (25 * m) p).mp hd0
      have hpv : p ∣ v := (ZMod.natCast_eq_zero_iff v p).mp hv0
      have hpg : p ∣ (25 * m).gcd v := Nat.dvd_gcd hpd hpv
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hd_ne : ((25 * m : ℕ) : ZMod p) ≠ 0 := by
      intro hd0
      have h5v4 : (5 : ZMod p) * (v : ZMod p) ^ 4 = 0 := by
        push_cast at hd0
        rw [hd0, ht0] at heqZ
        linear_combination heqZ
      have h5z : (5 : ZMod p) = 0 :=
        (mul_eq_zero.mp h5v4).resolve_right (pow_ne_zero 4 hv_ne)
      have hp5dvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5z
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5dvd with h1 | h5
      · exact hp.ne_one h1
      · exact h5t (h5 ▸ hpt)
    have hne : (v : ZMod p) + ((25 * m : ℕ) : ZMod p) ≠ (v : ZMod p) := by
      intro h
      apply hd_ne
      linear_combination h
    have h5Z : ((v : ZMod p) + ((25 * m : ℕ) : ZMod p)) ^ 5 = (v : ZMod p) ^ 5 := by
      have h := congrArg (fun x : ℕ => (x : ZMod p)) hpow5
      push_cast at h
      rw [ht0] at h
      push_cast
      linear_combination h
    have h5dvd : 5 ∣ p - 1 :=
      (BealR2H3H1Aux.equal_or_split (by decide : Nat.Prime 5) hv_ne h5Z).resolve_left hne
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨q, hq⟩ := h5dvd
    omega
  have hv4 : 0 < v ^ 4 := pow_pos hv 4
  have hv3 : 0 < v ^ 3 := pow_pos hv 3
  have hKpos : 0 < K := Nat.mul_pos hm (by omega)
  have ht3_ge : 26 ≤ t ^ 3 := by omega
  have ht_ne_zero : t ≠ 0 := by
    intro ht0
    rw [ht0] at ht3_ge
    exact absurd ht3_ge (by decide)
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    rw [ht1] at ht3_ge
    exact absurd ht3_ge (by decide)
  have ht10 : t % 10 = 1 := by
    apply BealR2H3H1Aux.mod_ten_eq_one_of_prime_dvd t ht_ne_zero
    intro p hp hpt
    have h5 : p % 5 = 1 := hp5 p hp hpt
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    omega
  have ht11 : 11 ≤ t := by omega
  exact ⟨h25, hp5, ht10, ht11⟩
