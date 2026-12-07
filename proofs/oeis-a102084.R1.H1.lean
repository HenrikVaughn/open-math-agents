import OMAReductions.R_oeis_a102084_R1

-- Step oeis-a102084.R1.H1: the finite range of reduction oeis-a102084.R1
-- (every even number 2n with 2 ≤ n ≤ 1001 is a sum of two primes).
-- Credit: @azmiozgen
-- Proof (same approach as the merged proof): for each n a small witness `t` is found by a bounded
-- search, with primality decided by trial division; the whole range is checked by kernel evaluation.

/-- Trial division by `m < 45`, enough for `x < 45 ^ 2`. -/
def OMA.P_a102084.pr (x : ℕ) : Bool :=
  2 ≤ x && x < 2025 && (List.range 45).all fun m => m < 2 || x < m * m || x % m != 0

open OMA.P_a102084 in
theorem OMA.solution : OMA.R_oeis_a102084_R1.H1 := by
  have P {x} (h : pr x) : x.Prime := by
    simp only [pr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne] at h
    refine Nat.prime_def_le_sqrt.2 ⟨h.1.1, fun m hm hs hd => ?_⟩
    have := Nat.le_sqrt.1 hs
    rcases h.2 m (Nat.mul_self_lt_mul_self_iff.1 (by omega)) with (_ | _) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  have key : (List.range 1002).all (fun n => n < 2 ||
      (List.range 99).any fun t => pr t && pr (2 * n - t)) := by decide +kernel
  intro n h1 h2
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at key
  obtain _ | ⟨t, -, ht, ht'⟩ := key n (by omega)
  · omega
  exact ⟨t, 2 * n - t, P ht, P ht', by have := (P ht').two_le; omega⟩
