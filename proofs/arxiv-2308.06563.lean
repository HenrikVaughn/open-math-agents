import OMAStatements.S_arxiv_2308_06563

namespace OMA.S_arxiv_2308_06563

private def PP (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, sylvester i

private lemma syl_eq (n : ℕ) : sylvester n = PP n + 1 := by
  induction n with
  | zero => simp [sylvester, PP]
  | succ n ih =>
    have h1 : PP (n + 1) = PP n * sylvester n := by simp [PP, Finset.prod_range_succ]
    rw [sylvester, ih, h1, ← ih]; simp [ih]; ring

private lemma syl_sub (n : ℕ) : sylvester n - 1 = PP n := by
  have := syl_eq n; omega

private lemma PP_pos (n : ℕ) : 0 < PP n :=
  Finset.prod_pos (fun i _ => by have := syl_eq i; omega)

private lemma PP_succ (n : ℕ) : PP (n + 1) = PP n * sylvester n := by
  simp [PP, Finset.prod_range_succ]

private lemma dvd_PP {i n : ℕ} (h : i < n) : sylvester i ∣ PP n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

private lemma cop {i k : ℕ} (h : i ≠ k) : Nat.Coprime (sylvester i) (sylvester k) := by
  have key : ∀ i k : ℕ, i < k → Nat.Coprime (sylvester i) (sylvester k) := by
    intro i k hik
    have h1 := dvd_PP hik
    have h2 := syl_eq k
    have h3 : Nat.gcd (sylvester i) (sylvester k) ∣ 1 := by
      have a1 : Nat.gcd (sylvester i) (sylvester k) ∣ PP k := (Nat.gcd_dvd_left _ _).trans h1
      have a2 : Nat.gcd (sylvester i) (sylvester k) ∣ PP k + 1 := h2 ▸ Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right a1).1 a2
    exact Nat.dvd_one.1 h3
  rcases lt_or_gt_of_ne h with h | h
  · exact key i k h
  · exact (key k i h).symm

private lemma q_eq {i n : ℕ} (h : i < n) :
    PP n / sylvester i = ∏ j ∈ (Finset.range n).erase i, sylvester j := by
  have hp : 0 < sylvester i := by have := syl_eq i; omega
  apply Nat.div_eq_of_eq_mul_left hp
  exact (Finset.prod_erase_mul _ _ (Finset.mem_range.2 h)).symm

private lemma cop_q {i n : ℕ} (h : i < n) : Nat.Coprime (PP n / sylvester i) (sylvester i) := by
  rw [q_eq h]
  apply Nat.Coprime.prod_left
  intro j hj
  exact cop (Finset.ne_of_mem_erase hj)

private lemma L {m : ℕ} (hm : 1 ≤ m) {g : ℕ} (hg : ∀ i < m, g ∣ PP m / sylvester i) : g = 1 := by
  have hc : Nat.Coprime g (PP m) := by
    apply Nat.Coprime.prod_right
    intro k hk
    exact (cop_q (Finset.mem_range.1 hk)).coprime_dvd_left (hg k (Finset.mem_range.1 hk))
  have hd : g ∣ PP m := (hg 0 (by omega)).trans (Nat.div_dvd_of_dvd (dvd_PP (by omega)))
  exact Nat.Coprime.eq_one_of_dvd hc hd

private lemma T (n : ℕ) : ∑ i ∈ Finset.range n, PP n / sylvester i + 1 = PP n := by
  induction n with
  | zero => simp [PP]
  | succ n ih =>
    rw [Finset.sum_range_succ, PP_succ]
    have h1 : PP n * sylvester n / sylvester n = PP n :=
      Nat.mul_div_cancel _ (by have := syl_eq n; omega)
    have h2 : ∑ i ∈ Finset.range n, PP n * sylvester n / sylvester i =
        (∑ i ∈ Finset.range n, PP n / sylvester i) * sylvester n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Nat.div_mul_right_comm (dvd_PP (Finset.mem_range.1 hi))]
    rw [h1, h2]
    have h3 := syl_eq n
    generalize ∑ i ∈ Finset.range n, PP n / sylvester i = t at *
    generalize PP n = p at *
    rw [h3]
    subst ih
    ring

private lemma pre_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℚ) / sylvester i) = 1 - 1 / ((sylvester n : ℚ) - 1) := by
  induction n with
  | zero => simp [sylvester]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 ≤ sylvester n := by have := syl_eq n; have := PP_pos n; omega
    have hs : ((sylvester (n + 1) : ℕ) : ℚ) =
        (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) + 1 := by
      rw [sylvester]; push_cast [Nat.cast_sub (by omega : 1 ≤ sylvester n)]; ring
    rw [hs]
    have h2' : (2 : ℚ) ≤ sylvester n := by exact_mod_cast h2
    have a1 : (sylvester n : ℚ) - 1 ≠ 0 := by linarith
    have a2 : (sylvester n : ℚ) ≠ 0 := by linarith
    have a3 : (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) + 1 - 1 ≠ 0 := by
      simp only [add_sub_cancel_right]; exact mul_ne_zero a2 a1
    field_simp
    ring

private lemma part39 {n : ℕ} (hn : 1 ≤ n) :
    (∀ i < n, sylvester i ∣ h39 n) ∧
      (∀ i ≤ n, w39 n i ∣ h39 n) ∧
      (∑ i ∈ Finset.range (n + 1), w39 n i = h39 n) ∧
      (∀ j ≤ n, ((Finset.range (n + 1)).erase j).gcd (w39 n) = 1) := by
  have hh : h39 n = PP n := syl_sub n
  have hw : ∀ i < n, w39 n i = PP n / sylvester i := fun i hi => by simp [w39, hi, hh]
  have hwn : w39 n n = 1 := by simp [w39]
  refine ⟨fun i hi => hh ▸ dvd_PP hi, ?_, ?_, ?_⟩
  · intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · rw [hw i h, hh]; exact Nat.div_dvd_of_dvd (dvd_PP h)
    · rw [h, hwn]; exact one_dvd _
  · rw [Finset.sum_range_succ, hwn, hh, ← T n]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hw i (Finset.mem_range.1 hi)
  · intro j hj
    rcases lt_or_eq_of_le hj with h | h
    · have hm : n ∈ (Finset.range (n + 1)).erase j := by
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      have := Finset.gcd_dvd (f := w39 n) hm
      rw [hwn] at this
      exact Nat.dvd_one.1 this
    · apply L hn
      intro i hi
      have hm : i ∈ (Finset.range (n + 1)).erase j := by
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      have := Finset.gcd_dvd (f := w39 n) hm
      rwa [hw i hi] at this


private lemma PP_ge {m : ℕ} (hm : 1 ≤ m) : 2 ≤ PP m := by
  have := Nat.le_of_dvd (PP_pos m) (dvd_PP (i := 0) (n := m) (by omega))
  simpa [sylvester] using this

private lemma h32e (m : ℕ) : h32 (m + 1) = PP m * (2 * PP m - 1) := by
  have := syl_eq m
  simp only [h32, Nat.add_sub_cancel]
  rw [syl_sub]
  congr 1; omega

private lemma part32 {m : ℕ} (hm : 1 ≤ m) :
    (∀ i, i + 2 ≤ m + 1 → sylvester i ∣ h32 (m + 1)) ∧
      (∀ i < m + 1, w32 (m + 1) i ∣ h32 (m + 1)) ∧
      (∑ i ∈ Finset.range (m + 1 + 1), w32 (m + 1) i = h32 (m + 1)) ∧
      (∑ i ∈ Finset.range (m + 1 - 1), w32 (m + 1) i =
        (2 * sylvester (m + 1 - 1) - 3) * (sylvester (m + 1 - 1) - 2)) ∧
      (∀ j ≤ m + 1, ((Finset.range (m + 1 + 1)).erase j).gcd (w32 (m + 1)) = 1) := by
  have hP := PP_ge hm
  obtain ⟨r, hr⟩ : ∃ r, PP m = r + 2 := ⟨PP m - 2, by omega⟩
  have hs : sylvester m = r + 3 := by have := syl_eq m; omega
  have hR : 2 * PP m - 1 = 2 * r + 3 := by omega
  have hH : h32 (m + 1) = PP m * (2 * r + 3) := by rw [h32e, hR]
  have hw1 : ∀ i < m, w32 (m + 1) i = PP m / sylvester i * (2 * r + 3) := by
    intro i hi
    have : w32 (m + 1) i = h32 (m + 1) / sylvester i := by simp [w32]; omega
    rw [this, hH, Nat.mul_div_right_comm (dvd_PP hi)]
  have hw2 : w32 (m + 1) m = PP m := by
    simp [w32, hs]; omega
  have hw3 : w32 (m + 1) (m + 1) = r + 1 := by
    simp [w32, hs]
  have hsum : ∑ i ∈ Finset.range m, w32 (m + 1) i = (r + 1) * (2 * r + 3) := by
    have := T m
    rw [Finset.sum_congr rfl fun i hi => hw1 i (Finset.mem_range.1 hi), ← Finset.sum_mul]
    congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hH]
    exact (dvd_PP (by omega : i < m)).trans (dvd_mul_right _ _)
  · intro i hi
    rw [hH]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
    · rw [hw1 i h]; exact mul_dvd_mul_right (Nat.div_dvd_of_dvd (dvd_PP h)) _
    · rw [h, hw2]; exact dvd_mul_right _ _
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum, hw2, hw3, hH, hr]; ring
  · rw [Nat.add_sub_cancel, hsum, hs]
    have : 2 * (r + 3) - 3 = 2 * r + 3 := by omega
    rw [this, show r + 3 - 2 = r + 1 by omega]; ring
  · intro j hj
    have hcop1 : ∀ g, g ∣ r + 1 → g ∣ 2 * r + 3 → g = 1 := by
      intro g h1 h2
      have : g ∣ 2 * (r + 1) + 1 := by
        have : 2 * (r + 1) + 1 = 2 * r + 3 := by ring
        rw [this]; exact h2
      exact Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).1 this)
    have hcop2 : ∀ g, g ∣ r + 2 → g ∣ 2 * r + 3 → g = 1 := by
      intro g h1 h2
      have h3 : g ∣ 2 * r + 3 + 1 := by
        have : 2 * r + 3 + 1 = 2 * (r + 2) := by ring
        rw [this]; exact dvd_mul_of_dvd_right h1 2
      exact Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h3)
    have hmem : ∀ k, k ≤ m + 1 → k ≠ j → k ∈ (Finset.range (m + 1 + 1)).erase j := by
      intro k hk hkj
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have hg : ∀ k, k ≤ m + 1 → k ≠ j →
        ((Finset.range (m + 1 + 1)).erase j).gcd (w32 (m + 1)) ∣ w32 (m + 1) k :=
      fun k hk hkj => Finset.gcd_dvd (hmem k hk hkj)
    rcases lt_trichotomy j m with h | h | h
    · have a1 := hg m (by omega) (by omega)
      have a2 := hg (m + 1) le_rfl (by omega)
      rw [hw2, hr] at a1
      rw [hw3] at a2
      have : _ ∣ r + 2 - (r + 1) := Nat.dvd_sub a1 a2
      exact Nat.dvd_one.1 (by simpa using this)
    · subst h
      have a2 := hg (j + 1) le_rfl (by omega)
      rw [hw3] at a2
      apply L hm
      intro i hi
      have a1 := hg i (by omega) (by omega)
      rw [hw1 i hi] at a1
      have hc : Nat.Coprime (((Finset.range (j + 1 + 1)).erase j).gcd (w32 (j + 1))) (2 * r + 3) :=
        hcop1 _ ((Nat.gcd_dvd_left _ _).trans a2) ((Nat.gcd_dvd_right _ _))
      exact hc.dvd_of_dvd_mul_right a1
    · have h' : j = m + 1 := by omega
      subst h'
      have a2 := hg m (by omega) (by omega)
      rw [hw2, hr] at a2
      apply L hm
      intro i hi
      have a1 := hg i (by omega) (by omega)
      rw [hw1 i hi] at a1
      have hc : Nat.Coprime (((Finset.range (m + 1 + 1)).erase (m + 1)).gcd (w32 (m + 1))) (2 * r + 3) :=
        hcop2 _ ((Nat.gcd_dvd_left _ _).trans a2) ((Nat.gcd_dvd_right _ _))
      exact hc.dvd_of_dvd_mul_right a1

end OMA.S_arxiv_2308_06563

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563.main := by
  open OMA.S_arxiv_2308_06563 in
  refine ⟨fun n => by rw [syl_eq n]; rfl, pre_sum, fun n hn => part39 hn, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact part32 (by omega)
  all_goals decide
