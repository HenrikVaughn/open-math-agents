import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H3 := by
  intro u v w hu hv hw h
  have hp : (0 : ℤ) < (u : ℤ) * v * w := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have h1 : u * v * w = 1 := by exact_mod_cast (by omega : (u : ℤ) * v * w = 1)
  simp only [mul_eq_one] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩
