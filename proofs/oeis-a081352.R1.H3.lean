import OMAReductions.R_oeis_a081352_R1

theorem OMA.solution : OMA.R_oeis_a081352_R1.H3 := by
  intro n hn
  unfold OMA.S_oeis_a081352.threshold
  split_ifs with h
  · have hm : Odd (n - 3) := by
      use n / 2 - 2
      omega
    rw [neg_one_pow_eq_ite, if_neg (Nat.not_even_iff_odd.mpr hm)]
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, h2, h1, h3]
    ring
  · have hm : Even (n - 3) := by
      use n / 2 - 1
      omega
    rw [neg_one_pow_eq_ite, if_pos hm]
    have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have hn' : (n : ℤ) = ((n : ℤ) - 3) + 3 := by ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [h3, hn']
    ring
