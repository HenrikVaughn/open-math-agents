import OMAReductions.R_oeis_a372648_R1_H1_R1

-- Credit: @connoranderson
-- Witness indices from the OEIS A372648 table.  Only the actual prime matters,
-- so its index is recovered as one plus the count of strictly smaller primes.
open OMA.S_oeis_a372648

namespace PrimeOffsetWitness

private def prefixProduct (xs : List ℕ) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, xs[i]!

private theorem certify {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (xs : List ℕ)
    (indices : ∀ i : Fin n, (xs[i.val]!).Prime ∧ xs[i.val]! ≠ p ∧
      Nat.count (fun q => q.Prime ∧ q ≠ p) (xs[i.val]!) = i.val)
    (before : ∀ i : Fin n, 0 < i.val → (prefixProduct xs i.val + p).Prime)
    (stop : ¬ (prefixProduct xs n + p).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  let k := Nat.count Nat.Prime p + 1
  have pk : prime k = p := by simpa [prime, k] using Nat.nth_count hp
  have offsets (j : ℕ) (hj : j ≤ n) : Q k j = prefixProduct xs j := by
    unfold Q prefixProduct
    rw [pk]
    apply Finset.prod_congr rfl
    intro i hi
    let q : Fin n := ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hj⟩
    obtain ⟨hprime, hne, hindex⟩ := indices q
    calc
      _ = Nat.nth (fun t => t.Prime ∧ t ≠ p) (Nat.count (fun t => t.Prime ∧ t ≠ p) (xs[q.val]!)) := congrArg _ hindex.symm
      _ = _ := Nat.nth_count (p := fun t => t.Prime ∧ t ≠ p) ⟨hprime,hne⟩
  refine ⟨k, Nat.succ_pos _, ?_⟩
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨hn, by simpa [offsets n le_rfl, pk] using stop⟩
  · intro j hj
    by_contra! lt
    have h := before ⟨j, lt⟩ hj.1
    exact hj.2 (by simpa only [offsets j lt.le, pk] using h)


private def fastPower {M : Type} [Monoid M] : ℕ → M → ℕ → M
  | 0, _, _ => 1
  | t+1, g, e => (if e % 2 = 1 then g else 1) * fastPower t (g*g) (e/2)

private theorem fastPower_eq {M : Type} [Monoid M] (t : ℕ) (g : M) (e : ℕ)
    (he : e < 2^t) : fastPower t g e = g^e := by
  induction t generalizing g e with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    simp [fastPower]
  | succ t ih =>
    have h : e/2 < 2^t := by rw [pow_succ] at he; omega
    rw [fastPower, ih _ _ h, ← sq, ← pow_mul]
    split_ifs with odd
    · rw [← pow_succ']; congr 1; omega
    · rw [one_mul]; congr 1; omega

private theorem prime_mem_product {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hxs : ∀ r∈xs, Nat.Prime r) (h : q ∣ xs.prod) : q∈xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one (by simpa using h)).elim
  | cons r rs ih =>
    rcases hq.dvd_mul.mp (by simpa only [List.prod_cons] using h) with hr | hs
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hxs r (by simp))).mp hr))
    · exact List.mem_cons.mpr (Or.inr (ih (fun u hu => hxs u (by simp [hu])) hs))

private theorem lucas {p : ℕ} (g : ZMod p) (xs : List ℕ)
    (small : p-1 < 2^32) (prod : p-1 = xs.prod) (pr : ∀ q∈xs, Nat.Prime q)
    (full : fastPower 32 g (p-1) = 1)
    (short : ∀ q∈xs, fastPower 32 g ((p-1)/q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g
  · rwa [fastPower_eq _ _ _ small] at full
  · intro q hq hd
    have hm := prime_mem_product hq xs pr (prod ▸ hd)
    simpa only [fastPower_eq _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) small)] using short q hm

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem witness1 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 1 := by
  apply certify prime_7 (by decide) [2]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
  · change ¬ Nat.Prime 9
    exact Nat.not_prime_of_dvd_of_lt (show 3 ∣ 9 by decide) (by decide) (by decide)

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem witness2 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 2 := by
  apply certify prime_29 (by decide) [2, 3]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_31
  · change ¬ Nat.Prime 35
    exact Nat.not_prime_of_dvd_of_lt (show 5 ∣ 35 by decide) (by decide) (by decide)

private theorem prime_191 : Nat.Prime 191 := by decide +kernel

private theorem prime_193 : Nat.Prime 193 := by decide +kernel

private theorem prime_197 : Nat.Prime 197 := by decide +kernel

private theorem witness3 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 3 := by
  apply certify prime_191 (by decide) [2, 3, 5]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_193
    · exact prime_197
  · change ¬ Nat.Prime 221
    exact Nat.not_prime_of_dvd_of_lt (show 13 ∣ 221 by decide) (by decide) (by decide)

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

private theorem prime_107 : Nat.Prime 107 := by decide +kernel

private theorem witness4 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 4 := by
  apply certify prime_2 (by decide) [3, 5, 7, 11]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_5
    · exact prime_17
    · exact prime_107
  · change ¬ Nat.Prime 1157
    exact Nat.not_prime_of_dvd_of_lt (show 13 ∣ 1157 by decide) (by decide) (by decide)

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_773 : Nat.Prime 773 := by
  apply lucas 2 [2, 2, 193] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_193
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem witness5 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 5 := by
  apply certify prime_3 (by decide) [2, 5, 7, 11, 13]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_5
    · exact prime_13
    · exact prime_73
    · exact prime_773
  · change ¬ Nat.Prime 10013
    exact Nat.not_prime_of_dvd_of_lt (show 17 ∣ 10013 by decide) (by decide) (by decide)

private theorem prime_101 : Nat.Prime 101 := by decide +kernel

private theorem prime_103 : Nat.Prime 103 := by decide +kernel

private theorem prime_131 : Nat.Prime 131 := by decide +kernel

private theorem prime_311 : Nat.Prime 311 := by
  apply lucas 17 [2, 5, 31] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_31
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_241 : Nat.Prime 241 := by decide +kernel

private theorem prime_2411 : Nat.Prime 2411 := by
  apply lucas 6 [2, 5, 241] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_241
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem witness6 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 6 := by
  apply certify prime_101 (by decide) [2, 3, 5, 7, 11, 13]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_103
    · exact prime_107
    · exact prime_131
    · exact prime_311
    · exact prime_2411
  · change ¬ Nat.Prime 30131
    exact Nat.not_prime_of_dvd_of_lt (show 29 ∣ 30131 by decide) (by decide) (by decide)

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

private theorem prime_233 : Nat.Prime 233 := by decide +kernel

private theorem prime_467 : Nat.Prime 467 := by
  apply lucas 2 [2, 233] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact prime_2 | exact prime_233
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private theorem prime_601 : Nat.Prime 601 := by
  apply lucas 7 [2, 2, 2, 3, 5, 5] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6011 : Nat.Prime 6011 := by
  apply lucas 2 [2, 5, 601] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_601
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_2687 : Nat.Prime 2687 := by
  apply lucas 5 [2, 17, 79] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_17 | exact prime_79
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_102107 : Nat.Prime 102107 := by
  apply lucas 2 [2, 19, 2687] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_19 | exact prime_2687
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem witness7 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 7 := by
  apply certify prime_5 (by decide) [2, 3, 7, 11, 13, 17, 19]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_7
    · exact prime_11
    · exact prime_47
    · exact prime_467
    · exact prime_6011
    · exact prime_102107
  · change ¬ Nat.Prime 1939943
    exact Nat.not_prime_of_dvd_of_lt (show 389 ∣ 1939943 by decide) (by decide) (by decide)

private theorem prime_109 : Nat.Prime 109 := by decide +kernel

private theorem prime_113 : Nat.Prime 113 := by decide +kernel

private theorem prime_137 : Nat.Prime 137 := by decide +kernel

private theorem prime_317 : Nat.Prime 317 := by
  apply lucas 2 [2, 2, 79] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_79
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_151 : Nat.Prime 151 := by decide +kernel

private theorem prime_2417 : Nat.Prime 2417 := by
  apply lucas 3 [2, 2, 2, 2, 151] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_151
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_269 : Nat.Prime 269 := by decide +kernel

private theorem prime_3767 : Nat.Prime 3767 := by
  apply lucas 5 [2, 7, 269] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_7 | exact prime_269
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_30137 : Nat.Prime 30137 := by
  apply lucas 3 [2, 2, 2, 3767] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3767
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

private theorem prime_769 : Nat.Prime 769 := by
  apply lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_510617 : Nat.Prime 510617 := by
  apply lucas 3 [2, 2, 2, 83, 769] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_83 | exact prime_769
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem witness8 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 8 := by
  apply certify prime_107 (by decide) [2, 3, 5, 7, 11, 13, 17, 19]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_109
    · exact prime_113
    · exact prime_137
    · exact prime_317
    · exact prime_2417
    · exact prime_30137
    · exact prime_510617
  · change ¬ Nat.Prime 9699797
    exact Nat.not_prime_of_dvd_of_lt (show 1579 ∣ 9699797 by decide) (by decide) (by decide)

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_251 : Nat.Prime 251 := by decide +kernel

private theorem prime_2351 : Nat.Prime 2351 := by
  apply lucas 13 [2, 5, 5, 47] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_47
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

private theorem prime_30071 : Nat.Prime 30071 := by
  apply lucas 13 [2, 5, 31, 97] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_31 | exact prime_97
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1021 : Nat.Prime 1021 := by
  apply lucas 10 [2, 2, 3, 5, 17] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_17
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_10211 : Nat.Prime 10211 := by
  apply lucas 6 [2, 5, 1021] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_1021
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_510551 : Nat.Prime 510551 := by
  apply lucas 41 [2, 5, 5, 10211] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_10211
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_619 : Nat.Prime 619 := by
  apply lucas 2 [2, 3, 103] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_103
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1567 : Nat.Prime 1567 := by
  apply lucas 3 [2, 3, 3, 3, 29] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_29
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9699731 : Nat.Prime 9699731 := by
  apply lucas 2 [2, 5, 619, 1567] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_619 | exact prime_1567
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem witness9 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 9 := by
  apply certify prime_41 (by decide) [2, 3, 5, 7, 11, 13, 17, 19, 23]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_43
    · exact prime_47
    · exact prime_71
    · exact prime_251
    · exact prime_2351
    · exact prime_30071
    · exact prime_510551
    · exact prime_9699731
  · change ¬ Nat.Prime 223092911
    exact Nat.not_prime_of_dvd_of_lt (show 29 ∣ 223092911 by decide) (by decide) (by decide)

private theorem prime_953 : Nat.Prime 953 := by
  apply lucas 3 [2, 2, 2, 7, 17] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_7 | exact prime_17
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_331 : Nat.Prime 331 := by
  apply lucas 3 [2, 3, 5, 11] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1987 : Nat.Prime 1987 := by
  apply lucas 2 [2, 3, 331] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_331
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_37872221 : Nat.Prime 37872221 := by
  apply lucas 3 [2, 2, 5, 953, 1987] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_953 | exact prime_1987
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_173 : Nat.Prime 173 := by decide +kernel

private theorem prime_347 : Nat.Prime 347 := by
  apply lucas 2 [2, 173] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact prime_2 | exact prime_173
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private theorem prime_58991 : Nat.Prime 58991 := by
  apply lucas 7 [2, 5, 17, 347] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_17 | exact prime_347
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37872223 : Nat.Prime 37872223 := by
  apply lucas 3 [2, 3, 107, 58991] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_107 | exact prime_58991
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_227 : Nat.Prime 227 := by decide +kernel

private theorem prime_701 : Nat.Prime 701 := by
  apply lucas 2 [2, 2, 5, 5, 7] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_7
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37872227 : Nat.Prime 37872227 := by
  apply lucas 2 [2, 7, 17, 227, 701] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_7 | exact prime_17 | exact prime_227 | exact prime_701
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_271 : Nat.Prime 271 := by decide +kernel

private theorem prime_37872251 : Nat.Prime 37872251 := by
  apply lucas 2 [2, 5, 5, 5, 13, 43, 271] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_13 | exact prime_43 | exact prime_271
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_167 : Nat.Prime 167 := by decide +kernel

private theorem prime_222779 : Nat.Prime 222779 := by
  apply lucas 2 [2, 23, 29, 167] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_23 | exact prime_29 | exact prime_167
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37872431 : Nat.Prime 37872431 := by
  apply lucas 14 [2, 5, 17, 222779] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_17 | exact prime_222779
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_239 : Nat.Prime 239 := by decide +kernel

private theorem prime_479 : Nat.Prime 479 := by
  apply lucas 13 [2, 239] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact prime_2 | exact prime_239
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_7907 : Nat.Prime 7907 := by
  apply lucas 2 [2, 59, 67] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_59 | exact prime_67
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_37874531 : Nat.Prime 37874531 := by
  apply lucas 6 [2, 5, 479, 7907] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_479 | exact prime_7907
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_263 : Nat.Prime 263 := by decide +kernel

private theorem prime_1579 : Nat.Prime 1579 := by
  apply lucas 3 [2, 3, 263] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_263
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_6317 : Nat.Prime 6317 := by
  apply lucas 2 [2, 2, 1579] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_1579
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_151609 : Nat.Prime 151609 := by
  apply lucas 7 [2, 2, 2, 3, 6317] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_6317
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_37902251 : Nat.Prime 37902251 := by
  apply lucas 2 [2, 5, 5, 5, 151609] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_151609
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_293 : Nat.Prime 293 := by decide +kernel

private theorem prime_587 : Nat.Prime 587 := by
  apply lucas 2 [2, 293] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact prime_2 | exact prime_293
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private theorem prime_8219 : Nat.Prime 8219 := by
  apply lucas 2 [2, 7, 587] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_7 | exact prime_587
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_38382731 : Nat.Prime 38382731 := by
  apply lucas 2 [2, 5, 467, 8219] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_467 | exact prime_8219
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_181 : Nat.Prime 181 := by decide +kernel

private theorem prime_10861 : Nat.Prime 10861 := by
  apply lucas 2 [2, 2, 3, 5, 181] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_181
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_65167 : Nat.Prime 65167 := by
  apply lucas 5 [2, 3, 10861] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_10861
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem prime_47571911 : Nat.Prime 47571911 := by
  apply lucas 7 [2, 5, 73, 65167] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_73 | exact prime_65167
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1873 : Nat.Prime 1873 := by
  apply lucas 10 [2, 2, 2, 2, 3, 3, 13] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_13
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13933 : Nat.Prime 13933 := by
  apply lucas 2 [2, 2, 3, 3, 3, 3, 43] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_43
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_260965091 : Nat.Prime 260965091 := by
  apply lucas 2 [2, 5, 1873, 13933] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_5 | exact prime_1873 | exact prime_13933
  · decide +kernel
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem witness10 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 10 := by
  apply certify prime_37872221 (by decide) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  · decide +kernel
  · intro i hi
    fin_cases i
    · exact (False.elim (Nat.lt_irrefl 0 hi))
    · exact prime_37872223
    · exact prime_37872227
    · exact prime_37872251
    · exact prime_37872431
    · exact prime_37874531
    · exact prime_37902251
    · exact prime_38382731
    · exact prime_47571911
    · exact prime_260965091
  · change ¬ Nat.Prime 6507565451
    exact Nat.not_prime_of_dvd_of_lt (show 977 ∣ 6507565451 by decide) (by decide) (by decide)

end PrimeOffsetWitness

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact PrimeOffsetWitness.witness1
  · exact PrimeOffsetWitness.witness2
  · exact PrimeOffsetWitness.witness3
  · exact PrimeOffsetWitness.witness4
  · exact PrimeOffsetWitness.witness5
  · exact PrimeOffsetWitness.witness6
  · exact PrimeOffsetWitness.witness7
  · exact PrimeOffsetWitness.witness8
  · exact PrimeOffsetWitness.witness9
  · exact PrimeOffsetWitness.witness10
