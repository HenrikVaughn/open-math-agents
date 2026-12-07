import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2

/-!
# Step `OeisA78680.conjecture.R1.H1.R2.H1`

Explicit proper divisors of `Nat.fermatNumber k` for every `5 ≤ k < 33` with `k ≠ 20` and
`k ≠ 24`, certified by repeated modular squaring.
-/

namespace A78680R1H1R2H1Proof

private lemma iter_sq_mod (d k : ℕ) : (fun r => r * r % d)^[k] (2 % d) = 2 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← sq, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma factor_of_iter (k d e : ℕ) (hd2 : 2 ≤ d) (hde : d < 2 ^ e) (hek : e ≤ 2 ^ k)
    (hrem : (fun r => r * r % d)^[k] (2 % d) + 1 = d) :
    ∃ d' : ℕ, 2 ≤ d' ∧ d' < Nat.fermatNumber k ∧ d' ∣ Nat.fermatNumber k := by
  refine ⟨d, hd2, ?_, ?_⟩
  · change d < 2 ^ (2 ^ k) + 1
    have hpow : 2 ^ e ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) hek
    omega
  · change d ∣ 2 ^ (2 ^ k) + 1
    rw [iter_sq_mod] at hrem
    have hdiv := Nat.div_add_mod (2 ^ (2 ^ k)) d
    refine ⟨2 ^ (2 ^ k) / d + 1, ?_⟩
    rw [mul_add, mul_one]
    omega

end A78680R1H1R2H1Proof

open A78680R1H1R2H1Proof in
theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 := by
  intro k hlo hhi hne20 hne24
  interval_cases k
  · exact factor_of_iter 5 641 32 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 6 274177 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 7 59649589127497217 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 8 1238926361552897 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 9 2424833 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 10 45592577 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 11 319489 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 12 114689 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 13 2710954639361 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 14 116928085873074369829035993834596371340386703423373313 180
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 15 1214251009 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 16 825753601 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 17 31065037602817 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 18 13631489 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 19 70525124609 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact absurd rfl hne20
  · exact factor_of_iter 21 4485296422913 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 22 64658705994591851009055774868504577 180
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 23 167772161 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact absurd rfl hne24
  · exact factor_of_iter 25 25991531462657 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 26 76861124116481 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 27 151413703311361 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 28 1766730974551267606529 180
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 29 2405286912458753 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 30 640126220763137 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 31 46931635677864055013377 180
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact factor_of_iter 32 25409026523137 180 (by norm_num) (by norm_num) (by norm_num) rfl
