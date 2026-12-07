import OMAStatements.S_oeis_a108317

namespace OMA.Aux108317
open OMA.S_oeis_a108317

theorem rec (n k : ℕ) :
    repeatDigits n (k + 1) = n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
  unfold repeatDigits
  rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.ofDigits_digits]

theorem ge (n k : ℕ) (hk : 0 < k) : n ≤ repeatDigits n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [rec]; omega

theorem mod3 (n k : ℕ) : repeatDigits n k % 3 = (k * n) % 3 := by
  induction k with
  | zero => simp [repeatDigits]
  | succ k ih =>
    rw [rec]
    have hBR : (10 ^ (Nat.digits 10 n).length * repeatDigits n k) % 3 = repeatDigits n k % 3 := by
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [add_mul, one_mul]
    omega

theorem mod3case (n k : ℕ) (hn : n % 3 = 2) (h5 : 5 ≤ n) (hk : 0 < k) :
    ¬ (repeatDigits n k + k).Prime := by
  intro hp
  have h1 := mod3 n k
  have h2 := ge n k hk
  have h3 : (k * n) % 3 = ((k % 3) * 2) % 3 := by rw [Nat.mul_mod, hn]
  have hd : 3 ∣ repeatDigits n k + k := by omega
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

theorem inv (n k : ℕ) (hL : (Nat.digits 10 n).length = 2) :
    repeatDigits n k % 33 = (k * n) % 33 ∧
    (k % 3 = 0 → repeatDigits n k % 7 = 0) ∧
    (k % 3 = 1 → repeatDigits n k % 7 = n % 7) ∧
    (k % 3 = 2 → repeatDigits n k % 7 = (3 * n) % 7) ∧
    (0 < k → repeatDigits n k % 10 = n % 10) := by
  induction k with
  | zero => simp [repeatDigits]
  | succ k ih =>
    have h100 : (10:ℕ) ^ 2 = 100 := by norm_num
    rw [rec, hL, h100, add_mul, one_mul]
    omega


theorem cov21 : ∀ j < 2310, (21 + j) % 2 = 0 ∨ (j * 21 + j) % 3 = 0 ∨ (21 + j) % 5 = 0 ∨
    (j % 3 = 0 ∧ j % 7 = 0) ∨ (j % 3 = 1 ∧ (21 + j) % 7 = 0) ∨
    (j % 3 = 2 ∧ (3 * 21 + j) % 7 = 0) ∨ (j * 21 + j) % 11 = 0 := by decide +kernel
theorem cov43 : ∀ j < 2310, (43 + j) % 2 = 0 ∨ (j * 43 + j) % 3 = 0 ∨ (43 + j) % 5 = 0 ∨
    (j % 3 = 0 ∧ j % 7 = 0) ∨ (j % 3 = 1 ∧ (43 + j) % 7 = 0) ∨
    (j % 3 = 2 ∧ (3 * 43 + j) % 7 = 0) ∨ (j * 43 + j) % 11 = 0 := by decide +kernel
theorem cov54 : ∀ j < 2310, (54 + j) % 2 = 0 ∨ (j * 54 + j) % 3 = 0 ∨ (54 + j) % 5 = 0 ∨
    (j % 3 = 0 ∧ j % 7 = 0) ∨ (j % 3 = 1 ∧ (54 + j) % 7 = 0) ∨
    (j % 3 = 2 ∧ (3 * 54 + j) % 7 = 0) ∨ (j * 54 + j) % 11 = 0 := by decide +kernel
theorem cov76 : ∀ j < 2310, (76 + j) % 2 = 0 ∨ (j * 76 + j) % 3 = 0 ∨ (76 + j) % 5 = 0 ∨
    (j % 3 = 0 ∧ j % 7 = 0) ∨ (j % 3 = 1 ∧ (76 + j) % 7 = 0) ∨
    (j % 3 = 2 ∧ (3 * 76 + j) % 7 = 0) ∨ (j * 76 + j) % 11 = 0 := by decide +kernel

theorem finish (V p : ℕ) (hp : V.Prime) (hd : p ∣ V) (h1 : p ≠ 1) (h2 : p < V) : False := by
  rcases hp.eq_one_or_self_of_dvd p hd with h | h <;> omega

end OMA.Aux108317

open OMA.Aux108317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  intro n hn k hk hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | h21 | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | h43 | rfl | rfl | rfl | rfl | h54 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h76 | rfl
  all_goals try (refine mod3case _ k ?_ ?_ hk hp <;> norm_num <;> done)
  · subst h21
    obtain ⟨a, b, c, d, e⟩ := inv 21 k (by norm_num)
    have g := ge 21 k hk
    have hc := cov21 (k % 2310) (Nat.mod_lt _ (by norm_num))
    have : 2 ∣ OMA.S_oeis_a108317.repeatDigits 21 k + k ∨ 3 ∣ OMA.S_oeis_a108317.repeatDigits 21 k + k ∨ 5 ∣ OMA.S_oeis_a108317.repeatDigits 21 k + k ∨
        7 ∣ OMA.S_oeis_a108317.repeatDigits 21 k + k ∨ 11 ∣ OMA.S_oeis_a108317.repeatDigits 21 k + k := by omega
    rcases this with h | h | h | h | h <;> exact finish _ _ hp h (by norm_num) (by omega)
  · subst h43
    obtain ⟨a, b, c, d, e⟩ := inv 43 k (by norm_num)
    have g := ge 43 k hk
    have hc := cov43 (k % 2310) (Nat.mod_lt _ (by norm_num))
    have : 2 ∣ OMA.S_oeis_a108317.repeatDigits 43 k + k ∨ 3 ∣ OMA.S_oeis_a108317.repeatDigits 43 k + k ∨ 5 ∣ OMA.S_oeis_a108317.repeatDigits 43 k + k ∨
        7 ∣ OMA.S_oeis_a108317.repeatDigits 43 k + k ∨ 11 ∣ OMA.S_oeis_a108317.repeatDigits 43 k + k := by omega
    rcases this with h | h | h | h | h <;> exact finish _ _ hp h (by norm_num) (by omega)
  · subst h54
    obtain ⟨a, b, c, d, e⟩ := inv 54 k (by norm_num)
    have g := ge 54 k hk
    have hc := cov54 (k % 2310) (Nat.mod_lt _ (by norm_num))
    have : 2 ∣ OMA.S_oeis_a108317.repeatDigits 54 k + k ∨ 3 ∣ OMA.S_oeis_a108317.repeatDigits 54 k + k ∨ 5 ∣ OMA.S_oeis_a108317.repeatDigits 54 k + k ∨
        7 ∣ OMA.S_oeis_a108317.repeatDigits 54 k + k ∨ 11 ∣ OMA.S_oeis_a108317.repeatDigits 54 k + k := by omega
    rcases this with h | h | h | h | h <;> exact finish _ _ hp h (by norm_num) (by omega)
  · subst h76
    obtain ⟨a, b, c, d, e⟩ := inv 76 k (by norm_num)
    have g := ge 76 k hk
    have hc := cov76 (k % 2310) (Nat.mod_lt _ (by norm_num))
    have : 2 ∣ OMA.S_oeis_a108317.repeatDigits 76 k + k ∨ 3 ∣ OMA.S_oeis_a108317.repeatDigits 76 k + k ∨ 5 ∣ OMA.S_oeis_a108317.repeatDigits 76 k + k ∨
        7 ∣ OMA.S_oeis_a108317.repeatDigits 76 k + k ∨ 11 ∣ OMA.S_oeis_a108317.repeatDigits 76 k + k := by omega
    rcases this with h | h | h | h | h <;> exact finish _ _ hp h (by norm_num) (by omega)
