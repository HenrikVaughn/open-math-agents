import OMAStatements.S_mo_437250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h1 h2
  have h3 : b₁ * (w₁^(q^n)*w₂^(q^m) - w₁^(q^m)*w₂^(q^n)) = 0 := by
    linear_combination w₂^(q^m) * h1 - w₂^(q^n) * h2
  have h4 := (mul_eq_zero.mp h3).resolve_left hb
  linear_combination h4
