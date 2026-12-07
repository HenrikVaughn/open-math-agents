import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1
import Mathlib

/-! The first `n` integers with all prime factors in `P` are `n` distinct positive divisors of
their least common multiple `D`, and every positive integer `D` has at most `2 * √D` divisors
(a divisor above `√D` is paired with one below). Hence `n ^ 2 ≤ 4 * D`, and
`(n + 1) * (n + 2) ≤ 30 * D`. The sequence is infinite because it contains all powers of any
prime of `P`. -/

namespace OMA.P_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H1

open Finset

theorem card_divisors_sq_le (D : ℕ) : D.divisors.card ^ 2 ≤ 4 * D := by
  set s := Nat.sqrt D with hs
  have hsD : s * s ≤ D := Nat.sqrt_le D
  have hDs : D < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D
  have h1 : (D.divisors.filter (fun x => x ≤ s)).card ≤ s := by
    calc _ ≤ (Finset.Icc 1 s).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Nat.mem_divisors] at hx
          simp only [Finset.mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2), hx.2⟩
      _ = s := by simp
  have h2 : (D.divisors.filter (fun x => ¬ x ≤ s)).card ≤ s := by
    calc _ ≤ (Finset.Icc 1 s).card := by
          apply Finset.card_le_card_of_injOn (fun x => D / x)
          · intro x hx
            simp only [Finset.coe_filter, Nat.mem_divisors] at hx
            obtain ⟨⟨hxd, hD0⟩, hxs⟩ := hx
            obtain ⟨y, hyD⟩ := hxd
            have hx0 : 0 < x := by
              rcases Nat.eq_zero_or_pos x with h | h
              · subst h; simp at hyD; exact absurd hyD hD0
              · exact h
            simp only [Finset.coe_Icc, Set.mem_Icc]
            rw [hyD, Nat.mul_div_cancel_left y hx0]
            have hy0 : 0 < y := by
              rcases Nat.eq_zero_or_pos y with h | h
              · subst h; simp at hyD; exact absurd hyD hD0
              · exact h
            refine ⟨hy0, ?_⟩
            by_contra hy
            have h1' : s + 1 ≤ x := by omega
            have h2' : s + 1 ≤ y := by omega
            have := Nat.mul_le_mul h1' h2'
            rw [← hyD] at this
            omega
          · intro x hx y hy hxy
            simp only [Finset.coe_filter, Nat.mem_divisors] at hx hy
            have ex := Nat.div_mul_cancel hx.1.1
            have ey := Nat.div_mul_cancel hy.1.1
            simp only at hxy
            have hD0 : 0 < D := Nat.pos_of_ne_zero hx.1.2
            have hq : 0 < D / x := Nat.div_pos (Nat.le_of_dvd hD0 hx.1.1)
              (Nat.pos_of_dvd_of_pos hx.1.1 hD0)
            rw [hxy] at ex
            have : D / y * x = D / y * y := by rw [ex, ey]
            exact Nat.eq_of_mul_eq_mul_left (by rwa [hxy] at hq) this
      _ = s := by simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := D.divisors) (fun x => x ≤ s)
  have hc : D.divisors.card ≤ 2 * s := by omega
  calc D.divisors.card ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hc 2
    _ = 4 * (s * s) := by ring
    _ ≤ 4 * D := by omega

theorem key (P : Set ℕ) (hinf : (Set.ofPred (Erdos269.HasPrimeFactorsIn P)).Infinite) (n : ℕ) :
    n ^ 2 ≤ 4 * Erdos269.partialLcm P n ∧ 0 < Erdos269.partialLcm P n := by
  have hpos : ∀ i, 0 < Erdos269.a P i := fun i => (Nat.nth_mem_of_infinite hinf i).1
  have hinj : Function.Injective (Erdos269.a P) := Nat.nth_injective hinf
  set D := Erdos269.partialLcm P n with hD
  have hD0 : D ≠ 0 := by
    intro h
    rw [hD, Erdos269.partialLcm, Finset.lcm_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact (hpos i).ne' hi
  have hsub : (Finset.range n).image (Erdos269.a P) ⊆ D.divisors := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm hi, hD0⟩
  have hcard : n ≤ D.divisors.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  refine ⟨?_, Nat.pos_of_ne_zero hD0⟩
  calc n ^ 2 ≤ D.divisors.card ^ 2 := Nat.pow_le_pow_left hcard 2
    _ ≤ 4 * D := card_divisors_sq_le D

end OMA.P_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H1

open OMA.P_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1.H1 := by
  intro P hP hcard
  obtain ⟨p, hpP⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
  have hp := hP p hpP
  have hinf : (Set.ofPred (Erdos269.HasPrimeFactorsIn (P : Set ℕ))).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => p ^ k)
      (Nat.pow_right_injective hp.two_le)
    intro k
    show Erdos269.HasPrimeFactorsIn (P : Set ℕ) (p ^ k)
    refine ⟨pow_pos hp.pos k, fun r hr hrd => ?_⟩
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrd)
    rw [hrp]
    exact Finset.mem_coe.mpr hpP
  refine ⟨30, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := key (P : Set ℕ) hinf n
  show (n + 1) * (n + 2) ≤ 30 * Erdos269.partialLcm (P : Set ℕ) n
  have h3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  nlinarith [h1, h2, h3]
