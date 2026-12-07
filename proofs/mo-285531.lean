import OMAStatements.S_mo_285531

-- Problem: Nonautonomous wave equation of memory type
-- Upstream: formal-conjectures statements/mo-285531.lean:0 (declaration OMA.S_mo_285531.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma d2 (s : ℝ) : deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2 * s := by
  have h1 : deriv (fun x : ℝ => s * x ^ 2) = fun x => s * (2 * x) := by
    funext x
    have : HasDerivAt (fun x : ℝ => s * x ^ 2) (s * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul s
    exact this.deriv
  rw [h1]
  have : HasDerivAt (fun x : ℝ => s * (2 * x)) (s * (2 * 1)) 0 := by
    exact ((hasDerivAt_id 0).const_mul 2).const_mul s
  rw [this.deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  simp only [u, d2]
  rw [intervalIntegral.integral_const_mul]
  simp
