import OMAStatements.S_oeis_a309952

open OMA.S_oeis_a309952

private def p (r : ℕ) : ℕ := r % 2 ^^^ r / 2

private theorem pb (r : ℕ) (h : r < 4) : p r ≤ 1 ∧ p r ≤ r := by
  interval_cases r <;> decide

private theorem a_rec (n : ℕ) : a n = p (n % 4) + 2 * a (n / 4) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> decide
  · unfold a
    rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega),
      Nat.div_div_eq_div_mul, pairXor, Nat.ofDigits_cons, p]
    congr 2 <;> omega

private theorem mdb_rec (k : ℕ) : mdb k = k % 2 + 4 * mdb (k / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rfl
  · rw [mdb, Nat.digits_def' (by decide) h, Nat.ofDigits_cons, mdb]

private theorem a_mdb (k : ℕ) : a (mdb k) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · decide
    · rw [a_rec, mdb_rec, show (k % 2 + 4 * mdb (k / 2)) / 4 = mdb (k / 2) by omega, ih _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e, p] <;> omega

private theorem mdb_le (m : ℕ) : mdb (a m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · decide
    · rw [mdb_rec, a_rec]
      obtain ⟨one, low⟩ := pb (m % 4) (by omega)
      rw [show (p (m % 4) + 2 * a (m / 4)) % 2 = p (m % 4) by omega,
        show (p (m % 4) + 2 * a (m / 4)) / 2 = a (m / 4) by omega]
      have := ih (m / 4) (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a309952.main :=
  fun k => ⟨a_mdb k, fun m hm h => hm.not_ge (h ▸ mdb_le m)⟩
