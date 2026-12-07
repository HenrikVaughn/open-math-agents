import OMAStatements.S_oeis_a159619
import Mathlib.Tactic

open OMA.S_oeis_a159619

lemma h {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (ho : ∀ m < k, m ∉ s) : sInf s = k :=
  (Nat.sInf_le hk).antisymm (not_lt.mp fun lt => ho _ lt (Nat.sInf_mem ⟨k, hk⟩))

lemma v1 : a026491 1 = 4 := by
  rw [a026491]; apply h
  · decide
  · intro m hm; interval_cases m <;> decide

lemma v2 : a026491 2 = 5 := by
  rw [a026491, v1]; apply h
  · decide
  · intro m hm ⟨_, _⟩; omega

lemma v3 : a026491 3 = 8 := by
  rw [a026491, v2]; apply h
  · decide
  · intro m hm ⟨hi, he⟩
    have : m = 6 ∨ m = 7 := by omega
    rcases this with rfl | rfl <;> simp [a001285, thueBlock] at he

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  intro H
  have := H 1 le_rfl
  norm_num [a, v3] at this
