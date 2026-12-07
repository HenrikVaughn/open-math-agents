import OMAStatements.S_mo_458768
import Mathlib

/-!
The terms satisfy `term (k+1) = term k * ratio k`, with `ratio` nonnegative and antitone. By
induction, `term n * ratio (n+m) ^ j ≤ term (n+j) ≤ term n * ratio n ^ j` for `j ≤ m`, and summing
the geometric progressions gives the block bounds (`geometric r m` is the sum of `r ^ j`, `j < m`).
When `H < n + 1`, `ratio n < 1`, so the tail is dominated by a convergent geometric series; this also
gives summability.
-/

open OMA.S_mo_458768 in
theorem OMA.solution : type_of% @OMA.S_mo_458768.main := by
  intro H β hH hβ _
  have ht0 : ∀ k : ℕ, 0 ≤ term H β k := fun k =>
    Real.rpow_nonneg (div_nonneg (pow_nonneg hH k) (Nat.cast_nonneg _)) β
  have hρ0 : ∀ k : ℕ, 0 ≤ ratio H β k := fun k =>
    Real.rpow_nonneg (div_nonneg hH (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)) β
  have hrec : ∀ k : ℕ, term H β (k + 1) = term H β k * ratio H β k := by
    intro k
    unfold term ratio
    rw [← Real.mul_rpow (div_nonneg (pow_nonneg hH k) (Nat.cast_nonneg _))
      (div_nonneg hH (by positivity))]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_div_comm, pow_succ,
      mul_comm ((k.factorial : ℕ) : ℝ)]
  have hanti : ∀ i j : ℕ, i ≤ j → ratio H β j ≤ ratio H β i := by
    intro i j hij
    have hc : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact Real.rpow_le_rpow (div_nonneg hH (by positivity))
      (div_le_div_of_nonneg_left hH (by positivity) (by linarith)) hβ.le
  have hr1 : ∀ n : ℕ, H < (n : ℝ) + 1 → ratio H β n < 1 := fun n h =>
    Real.rpow_lt_one (div_nonneg hH (by positivity)) ((div_lt_one (by positivity)).2 h) hβ
  have hup : ∀ n j : ℕ, term H β (n + j) ≤ term H β n * ratio H β n ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hrec, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hanti n (n + j) (Nat.le_add_right n j)) (hρ0 _)
        (mul_nonneg (ht0 n) (pow_nonneg (hρ0 n) j))
  have hlow : ∀ n m j : ℕ, j ≤ m → term H β n * ratio H β (n + m) ^ j ≤ term H β (n + j) := by
    intro n m j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [← add_assoc, hrec, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih (by omega)) (hanti (n + j) (n + m) (by omega)) (hρ0 _) (ht0 _)
  have hgeo : ∀ (r : ℝ) (m : ℕ), geometric r m = ∑ j ∈ Finset.range m, r ^ j := by
    intro r m
    unfold geometric
    split_ifs with h
    · subst h
      simp
    · rw [geom_sum_eq h, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hsum : Summable (term H β) := by
    obtain ⟨N, hN⟩ := exists_nat_gt H
    have hN' : H < (N : ℝ) + 1 := by linarith
    have hs : Summable (fun j => term H β (j + N)) :=
      Summable.of_nonneg_of_le (fun j => ht0 _) (fun j => by rw [add_comm]; exact hup N j)
        ((summable_geometric_of_lt_one (hρ0 N) (hr1 N hN')).mul_left (term H β N))
    exact (summable_nat_add_iff N).mp hs
  refine ⟨hsum, ?_, ?_⟩
  · intro n m
    rw [hgeo, hgeo, Finset.mul_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum (fun j hj => hlow n m j (Finset.mem_range.mp hj).le)
    · exact Finset.sum_le_sum (fun j _ => hup n j)
  · intro n hn
    have hr := hr1 n hn
    rw [← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left]
    constructor
    · exact tsum_nonneg (fun i => ht0 _)
    · calc ∑' i, term H β (i + n) ≤ ∑' i, term H β n * ratio H β n ^ i :=
            Summable.tsum_le_tsum (fun i => by rw [add_comm]; exact hup n i)
              ((summable_nat_add_iff n).mpr hsum)
              ((summable_geometric_of_lt_one (hρ0 n) hr).mul_left _)
        _ = term H β n / (1 - ratio H β n) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (hρ0 n) hr, div_eq_mul_inv]
