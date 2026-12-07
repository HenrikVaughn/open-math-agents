import OMAStatements.S_mo_434018
import Mathlib

namespace OMA.P_mo_434018

open ArithmeticFunction

private lemma sum_moebius_div (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  have hdiv : ∀ n ∈ Finset.Icc 1 N,
      ((N / n : ℕ) : ℤ) = ∑ m ∈ Finset.Icc 1 N, if n ∣ m then (1 : ℤ) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hcard : ((Finset.Icc 1 N).filter (fun m => n ∣ m)).card = N / n := by
      have heq : (Finset.Icc 1 N).filter (fun m => n ∣ m) =
          (Finset.Icc 1 (N / n)).image (fun k => n * k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra hk0
            have hk : k = 0 := by omega
            subst hk; simp at hm1
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hmN)
        · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
          · exact Nat.mul_pos (by omega) (by omega)
          · have := (Nat.le_div_iff_mul_le (by omega)).mp hkdiv
            linarith
      rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : n ≠ 0)),
        Nat.card_Icc]
      exact Nat.add_sub_cancel (N / n) 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  calc ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
      = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) *
          ∑ m ∈ Finset.Icc 1 N, if n ∣ m then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun n hn => by rw [hdiv n hn]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          if n ∣ m then (moebius n : ℤ) else 0 :=
        Finset.sum_congr rfl fun n _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if n ∣ m then (moebius n : ℤ) else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ m.divisors, (moebius n : ℤ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        constructor
        · rintro ⟨⟨_, _⟩, hdvd⟩
          exact ⟨hdvd, by omega⟩
        · rintro ⟨hdvd, _⟩
          have hn1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hnm : n ≤ m := Nat.le_of_dvd (by omega) hdvd
          exact ⟨⟨hn1, le_trans hnm hmN⟩, hdvd⟩
    _ = ∑ m ∈ Finset.Icc 1 N, if m = 1 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmul := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
        have hsum : ∑ x ∈ m.divisorsAntidiagonal, (moebius x.1 : ℤ) * ((zeta : ArithmeticFunction ℤ) x.2) =
            ∑ d ∈ m.divisors, (moebius d : ℤ) := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun d k => (moebius d : ℤ) * ((zeta : ArithmeticFunction ℤ) k))]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
          have hdm : d ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          have hq : m / d ≠ 0 := (Nat.div_pos hdm hd0).ne'
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq]
        rw [← hsum]
        simpa using hmul
    _ = 1 := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Icc, hN]

private lemma moebius_abs_le_one (n : ℕ) : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
  have h : (moebius n : ℤ) = 0 ∨ (moebius n : ℤ) = 1 ∨ (moebius n : ℤ) = -1 := by
    by_cases hsq : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · right; left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; right; rw [hk, pow_succ, pow_mul]; norm_num
    · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  rcases h with h | h | h <;> rw [h] <;> norm_num

end OMA.P_mo_434018

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hpart1 := OMA.P_mo_434018.sum_moebius_div N hN
  refine ⟨hpart1, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdecomp : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) =
      1 + ∑ n ∈ Finset.Icc 2 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (N : ℝ) * (((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) =
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) +
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ) := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1
        positivity
      have hdiv_mod : (N : ℝ) = (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N n).symm
      rw [hdiv_mod]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1R : ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
      calc ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)
          = ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) : ℤ) : ℝ) := by
              push_cast; rfl
        _ = ((1 : ℤ) : ℝ) := by rw [hpart1]
        _ = 1 := by norm_num
    rw [h1R]
    congr 1
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [Nat.mod_one]
  have htail_bound : |∑ n ∈ Finset.Icc 2 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ)| ≤ (N : ℝ) - 1 := by
    calc |∑ n ∈ Finset.Icc 2 N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 2 N,
            |((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 2 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hmod_abs : |((N % n : ℕ) : ℝ)| = ((N % n : ℕ) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg (N % n))
          rw [abs_div, abs_mul, abs_of_pos hn_pos, hmod_abs, div_le_one hn_pos]
          have hmod_le : ((N % n : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_of_lt (Nat.mod_lt N (by omega))
          have hmu := OMA.P_mo_434018.moebius_abs_le_one n
          nlinarith [Nat.cast_nonneg (α := ℝ) (N % n)]
      _ = ((N - 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hmul_le : |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ (N : ℝ) := by
    rw [hdecomp]
    calc |1 + ∑ n ∈ Finset.Icc 2 N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ)|
        ≤ |(1 : ℝ)| + |∑ n ∈ Finset.Icc 2 N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / (n : ℝ)| :=
          abs_add_le _ _
      _ ≤ 1 + ((N : ℝ) - 1) := by norm_num; linarith
      _ = (N : ℝ) := by ring
  rw [abs_mul, abs_of_pos hN_pos] at hmul_le
  nlinarith
