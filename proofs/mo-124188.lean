import OMAStatements.S_mo_124188
import Mathlib

namespace OMA.P_mo_124188

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- the sign attached to a fair coin -/
def g (b : Bool) : ℂ := if b then 1 else -1

/-- the fair coin -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- the product space of coin tosses -/
noncomputable def PP : Measure (ℕ × ℕ → Bool) := Measure.infinitePi (fun _ => coin)

instance : IsProbabilityMeasure PP := by unfold PP; infer_instance

/-- the sign array -/
def X (i : ℕ × ℕ) (ω : ℕ × ℕ → Bool) : ℂ := g (ω i)

/-- the matrix built from a sign pattern -/
noncomputable def mat (n : ℕ) (M : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => g (M i j) / (Real.sqrt (n : ℝ) : ℂ)

/-- all eigenvalues of all scaled sign matrices -/
def E : Set ℂ := ⋃ n : ℕ, ⋃ M : Matrix (Fin n) (Fin n) Bool, {z | z ∈ (mat n M).charpoly.roots}

lemma E_countable : E.Countable := by
  refine Set.countable_iUnion fun n => Set.countable_iUnion fun M => ?_
  exact ((mat n M).charpoly.roots.toFinset.finite_toSet.subset (fun z hz => by simpa using hz)).countable

lemma mass_zero (F : Set ℂ) (hF : Disjoint F E) (n : ℕ) (ω : ℕ × ℕ → Bool) :
    OMA.S_mo_124188.spectralMass X n ω F = 0 := by
  classical
  unfold OMA.S_mo_124188.spectralMass
  have h : ∀ z ∈ (mat n (fun i j => ω (i.val, j.val))).charpoly.roots, ¬ z ∈ F := by
    intro z hz hzF
    refine Set.disjoint_left.1 hF hzF ?_
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨_, hz⟩⟩
  have h2 := Multiset.filter_eq_nil.2 h
  simp only [mat, X] at h2 ⊢
  simp only [div_eq_zero_iff, Nat.cast_eq_zero, Multiset.card_eq_zero]
  left
  convert h2
  rfl

lemma mean_zero : (∫ ω, X (0, 0) ω ∂PP) = 0 := by
  have h1 : (∫ ω, X (0, 0) ω ∂PP) = ∫ b, g b ∂(Measure.map (fun ω : ℕ × ℕ → Bool => ω (0, 0)) PP) := by
    rw [integral_map (measurable_pi_apply _).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
    rfl
  rw [h1, PP, Measure.infinitePi_map_eval, coin, integral_smul_measure,
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
  simp [g]

theorem key : ¬ (type_of% @OMA.S_mo_124188.main) := by
  intro h
  have hid : ∀ i : ℕ × ℕ, IdentDistrib (X i) (X (0, 0)) PP PP := by
    intro i
    have e : IdentDistrib (fun ω : ℕ × ℕ → Bool => ω i) (fun ω : ℕ × ℕ → Bool => ω (0, 0)) PP PP :=
      { aemeasurable_fst := (measurable_pi_apply _).aemeasurable
        aemeasurable_snd := (measurable_pi_apply _).aemeasurable
        map_eq := by simp [PP, Measure.infinitePi_map_eval] }
    exact e.comp (measurable_of_countable g)
  have hind : iIndepFun X PP :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => coin) (X := fun _ => g)
      (fun _ => measurable_of_countable g)
  have hvar : (∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂PP) = 1 := by
    have : ∀ ω : ℕ × ℕ → Bool, ‖X (0, 0) ω‖ ^ 2 = 1 := by
      intro ω
      unfold X g
      split_ifs <;> simp
    simp [this]
  -- the closed set
  have hE0 : volume E = 0 := E_countable.measure_zero volume
  obtain ⟨U, hEU, hUo, hUv⟩ := E.exists_isOpen_lt_of_lt (ENNReal.ofReal 1) (by rw [hE0]; simp)
  have hdisj : Disjoint Uᶜ E := Set.disjoint_left.2 fun z hz hzE => hz (hEU hzE)
  have hae := h (ℕ × ℕ → Bool) PP X (fun i => (measurable_of_countable g).comp (measurable_pi_apply i))
    hind hid mean_zero hvar Uᶜ hUo.isClosed_compl
  obtain ⟨ω, hω⟩ := hae.exists
  have hz : (fun n => OMA.S_mo_124188.spectralMass X n ω Uᶜ) = fun _ => (0 : ℝ) :=
    funext fun n => mass_zero _ hdisj n ω
  rw [hz] at hω
  have hlim := tendsto_nhds_unique hω tendsto_const_nhds
  -- the limit is positive
  have hball : volume (Metric.closedBall (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
    rw [Complex.volume_closedBall]
    simp [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hfin : volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hball]; simp) (measure_mono Set.inter_subset_right)
  have hpos : volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) ≠ 0 := by
    intro h0
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ U ∪ (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · exact Or.inr ⟨hzU, hz⟩
    have h3 : ENNReal.ofReal Real.pi < ENNReal.ofReal 1 := by
      calc ENNReal.ofReal Real.pi = volume (Metric.closedBall (0 : ℂ) 1) := hball.symm
        _ ≤ volume (U ∪ (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1)) := measure_mono hsub
        _ ≤ volume U + volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) := measure_union_le _ _
        _ = volume U := by rw [h0, add_zero]
        _ < ENNReal.ofReal 1 := hUv
    have h4 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h3
    linarith [Real.pi_gt_three]
  have : (volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi ≠ 0 :=
    div_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩) Real.pi_ne_zero
  exact this hlim

end OMA.P_mo_124188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124188.main) := OMA.P_mo_124188.key
