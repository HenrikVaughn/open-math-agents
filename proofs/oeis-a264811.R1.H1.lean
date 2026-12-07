import OMAReductions.R_oeis_a264811_R1
import Mathlib

open OMA.S_oeis_a264811

/-! Proof of oeis-a264811.R1.H1: for 0 < n ≤ 10000 the alternating 3x+1 / 5x+1 orbit of n reaches 1
or is eventually periodic.

Every state `(m, b)` with `0 < m ≤ 10000` (both flags) is shown good by strong induction on `m`: its
orbit is followed by the kernel until it reaches the value 1, a state on one of the three 6-cycles
listed in `a264811_C`, or a smaller value (good by induction). Goodness passes back along the orbit
(`a264811_good_shift`). -/

/-- The orbit of `s` reaches the value 1 after at least one step, or is eventually periodic. -/
def a264811_Good (s : ℕ × Bool) : Prop :=
  (∃ k : ℕ, 0 < k ∧ (step^[k] s).1 = 1) ∨ ∃ N T : ℕ, 0 < T ∧ ∀ k ≥ N, step^[k + T] s = step^[k] s

/-- The states of the three 6-cycles reached from below 10000. -/
def a264811_C : List (ℕ × Bool) :=
  [(5, true), (7, false), (7, true), (9, false), (10, true), (11, true), (13, false), (14, false),
   (14, true), (18, false), (20, true), (22, true), (26, false), (28, false), (28, true),
   (36, false), (40, true), (56, false)]

theorem a264811_C_cycle : ∀ c ∈ a264811_C, step^[6] c = c := by
  decide +kernel

theorem a264811_good_shift (s : ℕ × Bool) (j : ℕ) (h : a264811_Good (step^[j] s)) : a264811_Good s := by
  rcases h with ⟨k, hk, h1⟩ | ⟨N, T, hT, hp⟩
  · refine Or.inl ⟨k + j, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    exact h1
  · refine Or.inr ⟨N + j, T, hT, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + j := ⟨k - j, by omega⟩
    rw [show k' + j + T = (k' + T) + j by omega, Function.iterate_add_apply step (k' + T) j s,
      Function.iterate_add_apply step k' j s, hp k' (by omega)]

theorem a264811_good_cycle (c : ℕ × Bool) (hc : c ∈ a264811_C) : a264811_Good c := by
  refine Or.inr ⟨0, 6, by norm_num, fun k _ => ?_⟩
  rw [Function.iterate_add_apply, a264811_C_cycle c hc]

/-- Follow the orbit of `s` until it reaches 1, a cycle state, or a value in `(0, m)`. -/
def a264811_walk (m : ℕ) : ℕ → ℕ × Bool → Bool
  | 0, _ => false
  | f + 1, s =>
    decide ((step s).1 = 1) || decide (0 < (step s).1 ∧ (step s).1 < m) ||
      (decide ((step s).1 ≤ 56) && decide (step s ∈ a264811_C)) || a264811_walk m f (step s)

theorem a264811_walk_sound (m : ℕ) (IH : ∀ s : ℕ × Bool, 0 < s.1 → s.1 < m → a264811_Good s) :
    ∀ (f : ℕ) (s : ℕ × Bool), a264811_walk m f s = true → a264811_Good s
  | 0, _, h => by simp [a264811_walk] at h
  | f + 1, s, h => by
    simp only [a264811_walk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hstep : a264811_Good (step s) → a264811_Good s := fun hg =>
      a264811_good_shift s 1 (by simpa using hg)
    rcases h with ((h1 | h3) | h2) | h4
    · exact Or.inl ⟨1, by norm_num, by simpa using h1⟩
    · exact hstep (IH _ h3.1 h3.2)
    · exact hstep (a264811_good_cycle _ h2.2)
    · exact hstep (a264811_walk_sound m IH f (step s) h4)

/-- All states with first coordinate in `[a, b)` are checked. -/
def a264811_chk (a b : ℕ) : Bool :=
  (List.range' a (b - a)).all fun m => a264811_walk m 12000 (m, false) && a264811_walk m 12000 (m, true)

theorem a264811_chk_spec (a b : ℕ) (h : a264811_chk a b = true) (m : ℕ) (h1 : a ≤ m) (h2 : m < b) (bb : Bool) :
    a264811_walk m 12000 (m, bb) = true := by
  simp only [a264811_chk, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨hf, ht⟩ := h m (by rw [List.mem_range'_1]; omega)
  cases bb
  · exact hf
  · exact ht

set_option maxRecDepth 100000 in
theorem a264811_c1 : a264811_chk 1 1001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c2 : a264811_chk 1001 2001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c3 : a264811_chk 2001 3001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c4 : a264811_chk 3001 4001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c5 : a264811_chk 4001 5001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c6 : a264811_chk 5001 6001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c7 : a264811_chk 6001 7001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c8 : a264811_chk 7001 8001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c9 : a264811_chk 8001 9001 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a264811_c10 : a264811_chk 9001 10001 = true := by decide +kernel

theorem a264811_table (m : ℕ) (h1 : 0 < m) (h2 : m ≤ 10000) (bb : Bool) :
    a264811_walk m 12000 (m, bb) = true := by
  rcases (show m < 1001 ∨ (1001 ≤ m ∧ m < 2001) ∨ (2001 ≤ m ∧ m < 3001) ∨ (3001 ≤ m ∧ m < 4001) ∨
      (4001 ≤ m ∧ m < 5001) ∨ (5001 ≤ m ∧ m < 6001) ∨ (6001 ≤ m ∧ m < 7001) ∨ (7001 ≤ m ∧ m < 8001) ∨
      (8001 ≤ m ∧ m < 9001) ∨ (9001 ≤ m ∧ m < 10001) by omega) with
    h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact a264811_chk_spec 1 1001 a264811_c1 m (by omega) h bb
  · exact a264811_chk_spec _ _ a264811_c2 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c3 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c4 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c5 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c6 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c7 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c8 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c9 m ha hb bb
  · exact a264811_chk_spec _ _ a264811_c10 m ha hb bb

theorem a264811_good : ∀ m : ℕ, 0 < m → m ≤ 10000 → ∀ bb : Bool, a264811_Good (m, bb) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h1 h2 bb
    refine a264811_walk_sound m (fun s hs1 hs2 => ?_) 12000 (m, bb) (a264811_table m h1 h2 bb)
    have := ih s.1 hs2 hs1 (by omega) s.2
    simpa using this

theorem OMA.solution : OMA.R_oeis_a264811_R1.H1 := by
  intro n hn hle
  rcases a264811_good n hn hle false with ⟨k, hk, h1⟩ | ⟨N, T, hT, hp⟩
  · exact Or.inl ⟨k, hk, h1⟩
  · exact Or.inr ⟨N, T, hT, fun k hk => congrArg Prod.fst (hp k hk)⟩
