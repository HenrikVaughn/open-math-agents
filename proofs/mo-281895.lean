import OMAStatements.S_mo_281895
import Mathlib

open OMA.S_mo_281895

theorem OMA.thrmono (c : ℕ∞) : Monotone (fun x : ℕ∞ => decide (c ≤ x)) := by
  intro a b hab
  show decide (c ≤ a) ≤ decide (c ≤ b)
  by_cases ha : c ≤ a
  · rw [decide_eq_true ha, decide_eq_true (le_trans ha hab)]
  · rw [decide_eq_false ha]
    exact Bool.false_le _

theorem OMA.thrpres (m : ℕ) : Pres (⟨fun x : ℕ∞ => decide ((m : ℕ∞) ≤ x), OMA.thrmono _⟩ : ℕ∞ →o Bool) := by
  intro s _hs _hd a ha
  show IsLUB ((fun x : ℕ∞ => decide ((m : ℕ∞) ≤ x)) '' s) (decide ((m : ℕ∞) ≤ a))
  by_cases hna : (m : ℕ∞) ≤ a
  · have : ∃ x ∈ s, (m : ℕ∞) ≤ x := by
      by_contra hc
      push Not at hc
      cases m with
      | zero =>
        have := hc _ _hs.some_mem
        exact absurd this (not_lt.mpr (by simp))
      | succ k =>
        have hub : (k : ℕ∞) ∈ upperBounds s := by
          intro x hx
          have h1 := hc x hx
          have h2 : x < (k : ℕ∞) + 1 := by exact_mod_cast h1
          exact Order.le_of_lt_add_one h2
        have h3 := le_trans hna (ha.2 hub)
        have h4 : k + 1 ≤ k := by exact_mod_cast h3
        omega
    obtain ⟨x, hx, hnx⟩ := this
    rw [decide_eq_true hna]
    refine ⟨fun y _ => Bool.le_true y, fun b hb => ?_⟩
    have := hb ⟨x, hx, decide_eq_true hnx⟩
    exact this
  · rw [decide_eq_false hna]
    refine ⟨?_, fun b _ => Bool.false_le b⟩
    rintro y ⟨x, hx, rfl⟩
    have hxa : x ≤ a := ha.1 hx
    have : ¬ (m : ℕ∞) ≤ x := fun h' => hna (le_trans h' hxa)
    show decide ((m : ℕ∞) ≤ x) ≤ false
    rw [decide_eq_false this]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  have fmono : Monotone (fun x : ℕ∞ => decide (x = ⊤)) := by
    intro a b hab
    show decide (a = ⊤) ≤ decide (b = ⊤)
    by_cases ha : a = ⊤
    · subst ha
      have : b = ⊤ := top_le_iff.mp hab
      rw [decide_eq_true rfl, decide_eq_true this]
    · rw [decide_eq_false ha]
      exact Bool.false_le _
  obtain ⟨r, hr, hfr, hmin⟩ := h ℕ∞ Bool ⟨fun x => decide (x = ⊤), fmono⟩
  have key : ∀ n : ℕ, r (n : ℕ∞) = false := by
    intro n
    have fg : (⟨fun x => decide (x = ⊤), fmono⟩ : ℕ∞ →o Bool) ≤
        ⟨fun x : ℕ∞ => decide (((n+1 : ℕ) : ℕ∞) ≤ x), OMA.thrmono _⟩ := by
      intro x
      show decide (x = ⊤) ≤ decide (((n+1 : ℕ) : ℕ∞) ≤ x)
      by_cases hx : x = ⊤
      · rw [hx, decide_eq_true rfl, decide_eq_true le_top]
      · rw [decide_eq_false hx]
        exact Bool.false_le _
    have h1 := hmin _ (OMA.thrpres (n+1)) fg (n : ℕ∞)
    have h2 : ¬ (((n+1 : ℕ) : ℕ∞) ≤ (n : ℕ∞)) := by
      intro h'
      have : n + 1 ≤ n := by exact_mod_cast h'
      omega
    change r (n : ℕ∞) ≤ decide (((n+1 : ℕ) : ℕ∞) ≤ (n : ℕ∞)) at h1
    rw [decide_eq_false h2] at h1
    exact le_bot_iff.mp h1
  have hs : IsLUB (Set.range (fun n : ℕ => (n : ℕ∞))) ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b using ENat.recTopCoe with
    | top => exact le_rfl
    | coe m =>
      have h7 : ((m+1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hb ⟨m+1, rfl⟩
      have : m + 1 ≤ m := by exact_mod_cast h7
      omega
  have hd : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => (n : ℕ∞))) := by
    apply directedOn_range.mpr
    exact Monotone.directed_le Nat.mono_cast
  have hl := hr _ (Set.range_nonempty _) hd ⊤ hs
  have hub : false ∈ upperBounds (r '' Set.range (fun n : ℕ => (n : ℕ∞))) := by
    rintro y ⟨x, ⟨n, rfl⟩, rfl⟩
    rw [key n]
  have h5 : r ⊤ ≤ false := hl.2 hub
  have h6 : decide ((⊤ : ℕ∞) = ⊤) ≤ r ⊤ := hfr ⊤
  rw [decide_eq_true rfl] at h6
  exact absurd (le_trans h6 h5) (by decide)
