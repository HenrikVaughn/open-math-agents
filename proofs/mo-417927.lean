import OMAStatements.S_mo_417927
import Mathlib

/-!
It suffices to show f x₀ ≤ B. Otherwise f x₀ > B ≥ g x₀ and f x₀ > 0, so
f x₀ * (f x₀ - g x₀) > 0, contradicting 0 ≤ lap x₀ ≤ g x₀ * f x₀ - f x₀ ^ 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB _ hmax hg hlap hpde x
  have h : f x₀ ≤ B := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (lt_of_le_of_lt hB hc) (sub_pos.2 (lt_of_le_of_lt hg hc))]
  exact le_trans (hmax x) h
