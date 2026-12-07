import OMAStatements.S_mo_324647

namespace OMA_mo_324647

open scoped BigOperators InnerProductSpace
open Filter Topology OMA.S_mo_324647

private lemma eigenComponent_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    eigenComponent K μ x ∈ Module.End.eigenspace K.toLinearMap μ :=
  (Module.End.eigenspace K.toLinearMap μ).starProjection_apply_mem x

private lemma K_eigenComponent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    K (eigenComponent K μ x) = μ • eigenComponent K μ x :=
  (Module.End.mem_eigenspace_iff.mp (eigenComponent_mem K μ x))

private lemma inner_eigenComponent_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    {μ ν : ℂ} (hμν : μ ≠ ν) (x y : H) :
    inner ℂ (eigenComponent K μ x) (eigenComponent K ν y) = 0 :=
  hK.orthogonalFamily_eigenspaces.pairwise hμν.symm (eigenComponent_mem K ν y) _
    (eigenComponent_mem K μ x)

private lemma eigenComponent_K {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) (μ : ℂ) (x : H) :
    eigenComponent K μ (K x) = μ • eigenComponent K μ x := by
  let E := Module.End.eigenspace K.toLinearMap μ
  have hmem : E.starProjection x ∈ E := E.starProjection_apply_mem x
  have horth : x - E.starProjection x ∈ Eᗮ := E.sub_starProjection_mem_orthogonal x
  have hK_orth : K (x - E.starProjection x) ∈ Eᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : K w = μ • w := Module.End.mem_eigenspace_iff.mp hw
    have hsymm : inner ℂ w (K (x - E.starProjection x)) =
        inner ℂ (K w) (x - E.starProjection x) := (hK w (x - E.starProjection x)).symm
    rw [hsymm, hKw, inner_smul_left]
    have hw0 : inner ℂ w (x - E.starProjection x) = 0 :=
      (Submodule.mem_orthogonal E _).mp horth w hw
    simp [hw0]
  have hdecomp : x = E.starProjection x + (x - E.starProjection x) := by abel
  have hKdecomp : K x = μ • E.starProjection x + K (x - E.starProjection x) := by
    have hKE : K (E.starProjection x) = μ • E.starProjection x :=
      Module.End.mem_eigenspace_iff.mp hmem
    conv_lhs => rw [hdecomp]
    rw [map_add, hKE]
  change E.starProjection (K x) = μ • E.starProjection x
  rw [hKdecomp, map_add, map_smul, E.starProjection_eq_self_iff.mpr hmem]
  have hzero : E.starProjection (K (x - E.starProjection x)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact hK_orth
  rw [hzero, add_zero]

private lemma eigenComponent_sub_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) (μ z : ℂ) (x : H) :
    eigenComponent K μ (K x - z • x) = (μ - z) • eigenComponent K μ x := by
  change (Module.End.eigenspace K.toLinearMap μ).starProjection (K x - z • x) =
    (μ - z) • eigenComponent K μ x
  rw [map_sub, map_smul]
  change eigenComponent K μ (K x) - z • eigenComponent K μ x =
    (μ - z) • eigenComponent K μ x
  rw [eigenComponent_K K hK μ x, sub_smul]

private lemma norm_sq_sum_eigenComponent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) (y : H) (S : Finset ℂ) :
    ‖∑ μ ∈ S, eigenComponent K μ y‖ ^ 2 = ∑ μ ∈ S, ‖eigenComponent K μ y‖ ^ 2 := by
  have hinner :
      inner ℂ (∑ μ ∈ S, eigenComponent K μ y) (∑ ν ∈ S, eigenComponent K ν y) =
        ∑ μ ∈ S, (‖eigenComponent K μ y‖ ^ 2 : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [inner_sum, Finset.sum_eq_single μ]
    · exact inner_self_eq_norm_sq_to_K (eigenComponent K μ y)
    · intro ν _ hνμ
      exact inner_eigenComponent_eq_zero K hK hνμ.symm y y
    · intro hnot
      exact absurd hμ hnot
  have hre := congrArg Complex.re hinner
  simpa [inner_self_eq_norm_sq, Complex.re_sum, ← Complex.ofReal_pow] using hre

private lemma sum_norm_sq_eigenComponent_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (y : H) (S : Finset ℂ) :
    ∑ μ ∈ S, ‖eigenComponent K μ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set u := ∑ μ ∈ S, eigenComponent K μ y
  have hu_orth : inner ℂ u (y - u) = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [inner_sub_right, inner_sum]
    have hsum :
        ∑ ν ∈ S, inner ℂ (eigenComponent K μ y) (eigenComponent K ν y) =
          inner ℂ (eigenComponent K μ y) (eigenComponent K μ y) := by
      rw [Finset.sum_eq_single μ]
      · intro ν _ hνμ
        exact inner_eigenComponent_eq_zero K hK hνμ.symm y y
      · intro hnot
        exact absurd hμ hnot
    rw [hsum, ← inner_sub_right]
    have horth := (Module.End.eigenspace K.toLinearMap μ).sub_starProjection_mem_orthogonal y
    exact (Submodule.mem_orthogonal _ _).mp horth _ (eigenComponent_mem K μ y)
  have hpyth : ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖y - u‖ ^ 2 := by
    have hy : y = u + (y - u) := by abel
    have h1 : ‖u + (y - u)‖ ^ 2 = ‖u‖ ^ 2 + 2 * RCLike.re (inner ℂ u (y - u)) + ‖y - u‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) u (y - u)
    rw [← hy, hu_orth] at h1
    simpa using h1
  rw [← norm_sq_sum_eigenComponent K hK y S]
  nlinarith [sq_nonneg ‖y - u‖]

private lemma summable_norm_sq_eigenComponent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) (y : H) :
    Summable (fun μ : ℂ => ‖eigenComponent K μ y‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (sum_norm_sq_eigenComponent_le K hK y)

private lemma summable_eigenComponent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K.IsSymmetric) (y : H) :
    Summable (fun μ : ℂ => eigenComponent K μ y) := by
  rw [summable_iff_vanishing_norm]
  intro η hη
  have hsum := (summable_iff_vanishing_norm.mp (summable_norm_sq_eigenComponent K hK y))
    (η ^ 2) (sq_pos_of_pos hη)
  rcases hsum with ⟨s, hs⟩
  refine ⟨s, fun t hts => ?_⟩
  have h1 := hs t hts
  have hnonneg : 0 ≤ ∑ μ ∈ t, ‖eigenComponent K μ y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg, ← norm_sq_sum_eigenComponent K hK y t] at h1
  nlinarith [norm_nonneg (∑ μ ∈ t, eigenComponent K μ y)]

private lemma tsum_eigenComponent_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H)
    (hK_comp : IsCompactOperator K) (hK_symm : K.IsSymmetric) (x : H) :
    (∑' μ : ℂ, eigenComponent K μ x) = x := by
  set y := ∑' μ : ℂ, eigenComponent K μ x
  have hsum : HasSum (fun μ : ℂ => eigenComponent K μ x) y :=
    (summable_eigenComponent K hK_symm x).hasSum
  have hdiff_orth : x - y ∈ (⨆ μ, Module.End.eigenspace K.toLinearMap μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hle : (⨆ μ, Module.End.eigenspace K.toLinearMap μ) ≤
        (Submodule.span ℂ ({x - y} : Set H))ᗮ := by
      refine iSup_le fun ν => ?_
      intro v hv
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hinner_y : inner ℂ v y = inner ℂ v (eigenComponent K ν x) := by
        have hcont : Continuous (fun u : H => inner ℂ v u) := continuous_const.inner continuous_id
        have hhs : HasSum (fun μ : ℂ => inner ℂ v (eigenComponent K μ x)) (inner ℂ v y) :=
          hsum.map (innerSL ℂ v) hcont
        rw [← hhs.tsum_eq, tsum_eq_single ν]
        intro μ hμν
        exact hK_symm.orthogonalFamily_eigenspaces.pairwise hμν (eigenComponent_mem K μ x) _ hv
      rw [inner_sub_right, hinner_y, ← inner_sub_right]
      have horth := (Module.End.eigenspace K.toLinearMap ν).sub_starProjection_mem_orthogonal x
      exact (Submodule.mem_orthogonal _ _).mp horth v hv
    have hmem := hle hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    exact hmem
  have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK_comp hK_symm
  rw [hbot, Submodule.mem_bot] at hdiff_orth
  exact (sub_eq_zero.mp hdiff_orth).symm

private lemma tsum_norm_sq_eigenComponent_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H)
    (hK_comp : IsCompactOperator K) (hK_symm : K.IsSymmetric) (x : H) :
    (∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2) = ‖x‖ ^ 2 := by
  have hsum : HasSum (fun μ : ℂ => eigenComponent K μ x) x := by
    simpa only [tsum_eigenComponent_eq_self K hK_comp hK_symm x] using
      (summable_eigenComponent K hK_symm x).hasSum
  have hinner : HasSum (fun μ : ℂ => inner ℂ x (eigenComponent K μ x)) (inner ℂ x x) :=
    hsum.map (innerSL ℂ x) (continuous_const.inner continuous_id)
  have hre : HasSum (fun μ : ℂ => (inner ℂ x (eigenComponent K μ x)).re) (inner ℂ x x).re :=
    hinner.map Complex.reCLM.toAddMonoidHom Complex.continuous_re
  have hterm : ∀ μ : ℂ, (inner ℂ x (eigenComponent K μ x)).re = ‖eigenComponent K μ x‖ ^ 2 := by
    intro μ
    have horth := (Module.End.eigenspace K.toLinearMap μ).sub_starProjection_mem_orthogonal x
    have h0 : inner ℂ (eigenComponent K μ x) (x - eigenComponent K μ x) = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth _ (eigenComponent_mem K μ x)
    have h1 : inner ℂ (eigenComponent K μ x) x =
        inner ℂ (eigenComponent K μ x) (eigenComponent K μ x) := by
      rw [← sub_eq_zero, ← inner_sub_right]
      exact h0
    have h2 : (inner ℂ x (eigenComponent K μ x)).re =
        (inner ℂ (eigenComponent K μ x) x).re :=
      inner_re_symm (𝕜 := ℂ) x (eigenComponent K μ x)
    rw [h2, h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm] at hre
  rw [hre.tsum_eq]
  simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) x)

private theorem main_proof : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hK_comp hK_symm x z ε hx hres
  have hε_nn : 0 ≤ ε := le_trans (norm_nonneg _) hres
  have hpart1 : ∀ δ : ℝ, 0 < δ →
      (∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
        (ε / δ) ^ 2 := by
    intro δ hδ
    have hfin : ∀ S : Finset ℂ,
        ∑ μ ∈ S, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
          (ε / δ) ^ 2 := by
      intro S
      have h1 :
          δ ^ 2 * ∑ μ ∈ S, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
            ∑ μ ∈ S, ‖eigenComponent K μ (K x - z • x)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [eigenComponent_sub_smul K hK_symm μ z x, norm_smul, mul_pow]
        by_cases hμ : δ ≤ ‖μ - z‖
        · simp only [hμ, ↓reduceIte]
          have hsq : δ ^ 2 ≤ ‖μ - z‖ ^ 2 := sq_le_sq' (by linarith) hμ
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        · simp only [hμ, ↓reduceIte, mul_zero]
          positivity
      have h2 : ∑ μ ∈ S, ‖eigenComponent K μ (K x - z • x)‖ ^ 2 ≤ ε ^ 2 := by
        calc
          ∑ μ ∈ S, ‖eigenComponent K μ (K x - z • x)‖ ^ 2
              ≤ ‖K x - z • x‖ ^ 2 := sum_norm_sq_eigenComponent_le K hK_symm (K x - z • x) S
          _ ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (K x - z • x)]) hres
      have h3 : δ ^ 2 * ∑ μ ∈ S, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ ε ^ 2 :=
        le_trans h1 h2
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hδ)]
      linarith
    have hsumm : Summable (fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) :=
      summable_of_sum_le (fun μ => by split_ifs <;> positivity) hfin
    exact hsumm.tsum_le_of_sum_le hfin
  refine ⟨hpart1, ?_⟩
  intro δ hδ
  have hδ_pos : 0 < δ := lt_of_le_of_lt hε_nn hδ
  by_contra hnone
  push Not at hnone
  have hzero : ∀ μ : ℂ, ‖μ - z‖ < δ → ‖eigenComponent K μ x‖ ^ 2 = 0 := by
    intro μ hμ
    have hinner0 : inner ℂ (eigenComponent K μ x) x = 0 :=
      hnone μ (eigenComponent K μ x) hμ (K_eigenComponent K μ x)
    have horth := (Module.End.eigenspace K.toLinearMap μ).sub_starProjection_mem_orthogonal x
    have h0 : inner ℂ (eigenComponent K μ x) (x - eigenComponent K μ x) = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth _ (eigenComponent_mem K μ x)
    have h1 : inner ℂ (eigenComponent K μ x) (eigenComponent K μ x) = 0 := by
      have heq : inner ℂ (eigenComponent K μ x) x =
          inner ℂ (eigenComponent K μ x) (eigenComponent K μ x) := by
        rw [← sub_eq_zero, ← inner_sub_right]
        exact h0
      rw [← heq]
      exact hinner0
    have hre := congrArg Complex.re h1
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  have hfull_eq :
      (∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2) =
        ∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0 := by
    congr 1
    funext μ
    by_cases hμ : δ ≤ ‖μ - z‖
    · simp [hμ]
    · simp [hμ, hzero μ (lt_of_not_ge hμ)]
  have h1 : (1 : ℝ) ≤ (ε / δ) ^ 2 := by
    calc
      (1 : ℝ) = ‖x‖ ^ 2 := by rw [hx]; norm_num
      _ = ∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2 :=
        (tsum_norm_sq_eigenComponent_eq K hK_comp hK_symm x).symm
      _ = ∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0 := hfull_eq
      _ ≤ (ε / δ) ^ 2 := hpart1 δ hδ_pos
  have hlt : (ε / δ) ^ 2 < 1 := by
    have hdiv : ε / δ < 1 := (div_lt_one hδ_pos).mpr hδ
    have hdiv_nn : 0 ≤ ε / δ := div_nonneg hε_nn hδ_pos.le
    nlinarith
  linarith

end OMA_mo_324647

theorem OMA.solution : type_of% @OMA.S_mo_324647.main := OMA_mo_324647.main_proof
