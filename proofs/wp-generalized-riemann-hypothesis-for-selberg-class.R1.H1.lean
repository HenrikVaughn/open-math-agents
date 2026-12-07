import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open Complex OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro hcore a F hSel s hs0 hs1 hFs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have ⟨_, _, _, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, hω, hfe⟩, _, _⟩ := hSel
    set w : ℂ := 1 - starRingEnd ℂ s
    have hw_re : w.re = 1 - s.re := by simp [w]
    have hw_half : 1 / 2 < w.re := by linarith
    have hw_lt1 : w.re < 1 := by linarith
    have hFw_ne : F w ≠ 0 := hcore a F hSel w hw_half hw_lt1
    have hfe_s := hfe s hs0 hs1
    simp only [hFs, mul_zero] at hfe_s
    have hω_ne : ω ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hω
      norm_num at hω
    have hconj0 : starRingEnd ℂ ((Q : ℂ) ^ w * (∏ i, Gamma (lam i * w + mu i)) * F w) = 0 := by
      rcases mul_eq_zero.mp hfe_s.symm with h | h
      · exact absurd h hω_ne
      · exact h
    have hΦw0 : (Q : ℂ) ^ w * (∏ i, Gamma (lam i * w + mu i)) * F w = 0 := by
      simpa using congrArg (starRingEnd ℂ) hconj0
    have hQ_ne : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
    have hQpow_ne : (Q : ℂ) ^ w ≠ 0 := by
      rw [cpow_def_of_ne_zero hQ_ne]
      exact Complex.exp_ne_zero _
    have hΓ_ne : (∏ i : Fin k, Gamma (lam i * w + mu i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      apply Gamma_ne_zero_of_re_pos
      have hre : ((lam i : ℂ) * w + mu i).re = lam i * w.re + (mu i).re := by simp
      rw [hre]
      have h1 : 0 < lam i * w.re := mul_pos (hlam i) (by linarith)
      linarith [hmu i]
    exact mul_ne_zero (mul_ne_zero hQpow_ne hΓ_ne) hFw_ne hΦw0
  · exact heq
  · exact absurd hFs (hcore a F hSel s hgt hs1)
