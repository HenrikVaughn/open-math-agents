import OMAStatements.S_mo_210195
import Mathlib

/-! `100 * x ^ 99 = 0` forces `x = 0`, likewise `y = 0`, and then the first equation gives `c = 0`;
the converse is a substitution. -/

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · norm_num at h
      · exact (pow_eq_zero_iff (n := 99) (by norm_num)).1 h
    have hy : y = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · norm_num at h
      · exact (pow_eq_zero_iff (n := 99) (by norm_num)).1 h
    have z : (0 : ℝ) ^ 100 = 0 := by norm_num
    rw [hx, hy, z] at h1
    exact ⟨hx, hy, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
