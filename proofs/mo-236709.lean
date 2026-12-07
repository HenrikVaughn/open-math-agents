import OMAStatements.S_mo_236709
open Set Filter Topology

namespace D7Eigen236709

theorem local_choice {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A P : T → E →L[ℝ] E) (eigenvalue : T → ℝ)
    (t₀ : T) (v₀ : E) (hP : ContinuousAt P t₀)
    (hEig : ∀ t x, A t (P t x) = eigenvalue t • P t x)
    (hv : ‖v₀‖ = 1) (hPv : P t₀ v₀ = v₀) :
    ∃ v : T → E, ContinuousAt v t₀ ∧ v t₀ = v₀ ∧
      ∀ᶠ t in nhds t₀, ‖v t‖ = 1 ∧ A t (v t) = eigenvalue t • v t := by
  let u : T → E := fun t => P t v₀
  have hu : ContinuousAt u t₀ := hP.clm_apply continuousAt_const
  have hn : ‖u t₀‖ ≠ 0 := by simpa [u, hPv, hv]
  refine ⟨fun t => ‖u t‖⁻¹ • u t, ?_, ?_, ?_⟩
  · exact (hu.norm.inv₀ hn).smul hu
  · simp [u, hPv, hv]
  · filter_upwards [hu.norm.eventually_ne hn] with t ht
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ ht]
    · simp only [u, map_smul, hEig]
      exact smul_comm _ _ _

end D7Eigen236709

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := @D7Eigen236709.local_choice
