import OMAReductions.R_mo_488583_R1

open OMA.S_mo_488583 Finset

namespace SeparatedClique

private theorem sum_gaps (f : ℕ → ℝ) (a : ℕ) (s : ℝ) (k : ℕ)
    (small : ∀ t, a ≤ t → t < a + k → f (t+1) - f t ≤ s) :
    f (a+k) - f a ≤ (k:ℝ)*s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last := small (a+k) (by omega) (by omega)
    have prev := ih (fun t lo hi => small t lo (by omega))
    change f (a+k+1) - f a ≤ ((k+1 : ℕ) : ℝ) * s
    push_cast
    linarith

private theorem isolated {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (ks : 0 < k) (size : S.card = k+1)
    (inside : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∉ S, dist (x i) (x j) < dist (x i) (x u))
    (outside : ∀ u ∉ S, ∃ G : Finset (Fin n), G.card = k+1 ∧
      ∀ j ∈ G, ∀ i ∈ S, dist (x u) (x j) < dist (x u) (x i)) :
    HasCliqueComponent x k := by
  classical
  let rank (i j : Fin n) := univ.filter fun l : Fin n => l ≠ i ∧
    (dist (x i) (x l) < dist (x i) (x j) ∨
      dist (x i) (x l) = dist (x i) (x j) ∧ l < j)
  have fills {i j : Fin n} (G : Finset (Fin n)) (sz : G.card = k+1)
      (near : ∀ a ∈ G, dist (x i) (x a) < dist (x i) (x j)) : ¬ chooses x k i j := by
    rintro ⟨_, h⟩
    change (rank i j).card < k at h
    have sub : G.erase i ⊆ rank i j := by
      intro a ha
      obtain ⟨ne,mem⟩ := mem_erase.mp ha
      exact mem_filter.mpr ⟨mem_univ _, ne, Or.inl (near a mem)⟩
    have b := card_le_card sub
    by_cases hi : i ∈ G
    · rw [card_erase_of_mem hi, sz] at b
      omega
    · rw [erase_eq_of_notMem hi, sz] at b
      omega
  refine ⟨S, size, ?_, ?_⟩
  · intro i hi j hj ne
    apply Or.inl
    refine ⟨ne, ?_⟩
    change (rank i j).card < k
    have sub : rank i j ⊆ (S.erase i).erase j := by
      intro a ha
      obtain ⟨hai, old⟩ := (mem_filter.mp ha).2
      have mem : a ∈ S := by
        by_contra h
        have farther := inside i hi j hj a h
        rcases old with old | ⟨old,_⟩ <;> linarith
      have hne : a ≠ j := by
        rintro rfl
        rcases old with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      exact mem_erase.mpr ⟨hne, mem_erase.mpr ⟨hai, mem⟩⟩
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hj⟩), card_erase_of_mem hi, size] at h
    omega
  · intro i hi u hu adj
    obtain ⟨G, count, near⟩ := outside u hu
    exact adj.elim (fills S size (fun j hj => inside i hi j hj u hu))
      (fills G count (fun j hj => near j hj i hi))

private theorem left_nearer {a b c q z w s : ℝ} (hq : q ≤ b) (lz : a ≤ z) (hz : z ≤ b)
    (hw : c ≤ w) (span : b-a ≤ s) (gap : s < c-b) (_sab : a ≤ b) :
    dist q z < dist q w := by
  have hqw : q ≤ w := by linarith
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hqw), abs_lt]
  constructor <;> linarith

private theorem right_nearer {a b c q z w s : ℝ} (hq : b ≤ q) (lz : b ≤ z) (hz : z ≤ a)
    (hw : w ≤ c) (span : a-b ≤ s) (gap : s < b-c) (_sba : b ≤ a) :
    dist q z < dist q w := by
  have hqw : w ≤ q := by linarith
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqw), abs_lt]
  constructor <;> linarith

end SeparatedClique

open SeparatedClique

theorem OMA.solution : OMA.R_mo_488583_R1.H1 := by
  classical
  intro n k hk x hx
  obtain ⟨σ, b, s, sorted, room, hs, gaps⟩ := hx
  let c := b + k + 1
  let r := b + 2*(k+1)
  have center : c = b+k+1 := rfl
  have right : r = c+k+1 := by dsimp [r,c]; omega
  let ix (u : Fin n) := (σ.symm u).val
  let f (t : ℕ) := if h : t < n then x (σ ⟨t,h⟩) else 0
  have value (u : Fin n) : f (ix u) = x u := by simp [f,ix]
  have order {i j : ℕ} (h : i ≤ j) (hn : j < n) : f i ≤ f j := by
    simpa [f,hn,h.trans_lt hn] using
      (sorted (show (⟨i,h.trans_lt hn⟩ : Fin n) ≤ ⟨j,hn⟩ from h))
  have step (t : ℕ) (lo : b ≤ t) (hi : t + 1 < b + 3 * (k+1)) :
      if t+1 = c ∨ t+1 = r then (k:ℝ)*s < f (t+1) - f t
      else f (t+1) - f t ≤ s := by
    have h0 : t < n := by omega
    have h1 : t+1 < n := by omega
    simpa [f,h0,h1,c,r] using gaps ⟨t,h0⟩ ⟨t+1,h1⟩ rfl lo hi
  have width (a : ℕ) (ha : a = b ∨ a = c ∨ a = r) : f (a+k) - f a ≤ (k:ℝ)*s := by
    apply sum_gaps
    intro t tl tr
    have z := step t (by omega) (by omega)
    rwa [if_neg (by omega)] at z
  have gapL : (k:ℝ)*s < f c - f (b+k) := by
    have z := step (b+k) (by omega) (by omega)
    rwa [if_pos (by omega), ← center] at z
  have gapR : (k:ℝ)*s < f r - f (c+k) := by
    have z := step (c+k) (by omega) (by omega)
    rwa [if_pos (by omega), ← right] at z
  let block (a : ℕ) (h : a+k < n) : Finset (Fin n) :=
    (Icc (⟨a,by omega⟩ : Fin n) ⟨a+k,h⟩).map σ.toEmbedding
  have mem (a : ℕ) (h : a+k < n) (u : Fin n) :
      u ∈ block a h ↔ a ≤ ix u ∧ ix u ≤ a+k := by
    simp only [block, mem_map_equiv, mem_Icc]
    rfl
  have size (a : ℕ) (h : a+k < n) : (block a h).card = k+1 := by
    simp [block, Fin.card_Icc]
    omega
  have rangeVal (a : ℕ) (h : a+k < n) (u : Fin n) (memU : u ∈ block a h) :
      f a ≤ x u ∧ x u ≤ f (a+k) := by
    rw [← value u]
    obtain ⟨l,h'⟩ := (mem a h u).mp memU
    exact ⟨order l (h'.trans_lt h), order h' h⟩
  have hb : b+k < n := by omega
  have hc : c+k < n := by omega
  have hr : r+k < n := by omega
  have outsideVal (u : Fin n) (hu : u ∉ block c hc) :
      x u ≤ f (b+k) ∨ f r ≤ x u := by
    rw [mem] at hu
    rw [← value]
    by_cases h : ix u < c
    · exact Or.inl (order (by omega) hb)
    · exact Or.inr (order (by omega) (σ.symm u).isLt)
  apply isolated x (block c hc) hk (size c hc)
  · intro i hi j hj u hu
    have iB := rangeVal c hc i hi
    have jB := rangeVal c hc j hj
    have w := width c (Or.inr (Or.inl rfl))
    rcases outsideVal u hu with leftU | rightU
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg k) hs.le] : 0 ≤ x i-x u), abs_lt]
      constructor <;> linarith
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [mul_nonneg (Nat.cast_nonneg k) hs.le] : x i-x u ≤ 0), abs_lt]
      constructor <;> linarith
  · intro u hu
    rcases outsideVal u hu with leftU | rightU
    · refine ⟨block b hb, size b hb, ?_⟩
      intro j hj i hi
      obtain ⟨jlo,jhi⟩ := rangeVal b hb j hj
      exact left_nearer leftU jlo jhi (rangeVal c hc i hi).1
        (width b (Or.inl rfl)) gapL (order (by omega) hb)
    · refine ⟨block r hr, size r hr, ?_⟩
      intro j hj i hi
      obtain ⟨jlo,jhi⟩ := rangeVal r hr j hj
      exact right_nearer rightU jlo jhi (rangeVal c hc i hi).2
        (width r (Or.inr (Or.inr rfl))) gapR (order (by omega) hr)
