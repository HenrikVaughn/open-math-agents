import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y z _ _ _ heq hs
  have h4 : 0 < 4 * z ^ 5 := by
    rw [show 4 * z ^ 5 = (x + y) * ((x + y) ^ 2 + 3 * (x - y) ^ 2) by rw [← heq]; ring]
    positivity
  by_contra hz
  have hle : (z ^ 2) ^ 2 * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
  have h5 : z ^ 5 = (z ^ 2) ^ 2 * z := by ring
  omega
