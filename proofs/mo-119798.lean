import OMAStatements.S_mo_119798
import Mathlib

namespace Mo119798

open OMA.S_mo_119798 Matrix Polynomial

private lemma two_mul_b_eq_three_mul_s {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    2 * b = 3 * s := by
  have hcard : ∀ j : Fin b, (Finset.univ.filter (fun h : HalfBranch s => τ.branch h = j)).card = 2 := by
    intro j
    obtain ⟨h, hh⟩ := τ.branch_surjective j
    have hset : Finset.univ.filter (fun k : HalfBranch s => τ.branch k = j) = {h, τ.opposite h} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [← hh, τ.branch_eq_iff]
      constructor
      · rintro (rfl | h2)
        · exact Or.inl rfl
        · right
          have := congrArg τ.opposite h2
          simpa [τ.opposite_involution k] using this
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (τ.opposite_involution h)
    rw [hset, Finset.card_pair (τ.opposite_ne h).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := τ.branch)
    (s := (Finset.univ : Finset (HalfBranch s))) (t := (Finset.univ : Finset (Fin b)))
    (fun _ _ => Finset.mem_univ _)
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  simp [HalfBranch] at hsum
  omega

private lemma three_mul_f_le_s {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    3 * f ≤ s := by
  have h1 : 3 * f ≤ ∑ j : Fin f,
      (Finset.univ.filter (fun h : HalfBranch s => τ.face h = j ∧ (τ.opposite h).2 = 1)).card := by
    calc 3 * f = ∑ _j : Fin f, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => τ.cusp_count j)
  have h2 : ∑ j : Fin f,
      (Finset.univ.filter (fun h : HalfBranch s => τ.face h = j ∧ (τ.opposite h).2 = 1)).card =
      (Finset.univ.filter (fun h : HalfBranch s => (τ.opposite h).2 = 1)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := τ.face)
      (s := Finset.univ.filter (fun h : HalfBranch s => (τ.opposite h).2 = 1))
      (t := (Finset.univ : Finset (Fin f)))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ext h
    simp [and_comm]
  have h3 : (Finset.univ.filter (fun h : HalfBranch s => (τ.opposite h).2 = 1)).card = s := by
    have h3' : (Finset.univ.filter (fun h : HalfBranch s => (τ.opposite h).2 = 1)).card =
        (Finset.univ : Finset (Fin s)).card := by
      refine Finset.card_bij (fun h _ => (τ.opposite h).1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
        have hopp : τ.opposite h₁ = τ.opposite h₂ := Prod.ext heq (hh₁.trans hh₂.symm)
        simpa [τ.opposite_involution h₁, τ.opposite_involution h₂] using congrArg τ.opposite hopp
      · intro i _
        refine ⟨τ.opposite (i, 1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [τ.opposite_involution (i, 1)]
        · rw [τ.opposite_involution (i, 1)]
    simpa using h3'
  linarith

private lemma s_le_bound {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    s ≤ 12 * g - 12 := by
  have h2b := two_mul_b_eq_three_mul_s τ
  have h3f := three_mul_f_le_s τ
  have heul := τ.euler
  omega

private def switchMatrixInt {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    Matrix (Fin s) (Fin b) ℤ :=
  fun i j =>
    (if τ.branch (i, 1) = j then 1 else 0) +
    (if τ.branch (i, 2) = j then 1 else 0) -
    (if τ.branch (i, 0) = j then 1 else 0)

private lemma switchMatrix_eq_map {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    switchMatrix τ = (switchMatrixInt τ).map (Int.castRingHom ℝ) := by
  ext i j
  simp [switchMatrix, switchMatrixInt]

private lemma gram_eq_map {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    switchMatrix τ * (switchMatrix τ).transpose =
      (switchMatrixInt τ * (switchMatrixInt τ).transpose).map (Int.castRingHom ℝ) := by
  rw [switchMatrix_eq_map]
  ext i j
  simp [Matrix.mul_apply]

private lemma gram_trace_le {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    (switchMatrix τ * (switchMatrix τ).transpose).trace ≤ 9 * (s : ℝ) := by
  rw [Matrix.trace]
  calc ∑ i : Fin s, (switchMatrix τ * (switchMatrix τ).transpose) i i
      = ∑ i : Fin s, ∑ j : Fin b, (switchMatrix τ i j) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Matrix.mul_apply, sq]
    _ ≤ ∑ _i : Fin s, (9 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hrow : ∀ j : Fin b, (switchMatrix τ i j) ^ 2 ≤
            3 * ((if τ.branch (i, 1) = j then (1 : ℝ) else 0) +
                 (if τ.branch (i, 2) = j then (1 : ℝ) else 0) +
                 (if τ.branch (i, 0) = j then (1 : ℝ) else 0)) := by
          intro j
          unfold switchMatrix
          split_ifs <;> norm_num
        calc ∑ j : Fin b, (switchMatrix τ i j) ^ 2
            ≤ ∑ j : Fin b, 3 * ((if τ.branch (i, 1) = j then (1 : ℝ) else 0) +
                                (if τ.branch (i, 2) = j then (1 : ℝ) else 0) +
                                (if τ.branch (i, 0) = j then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum (fun j _ => hrow j)
          _ = 3 * ((∑ j : Fin b, if τ.branch (i, 1) = j then (1 : ℝ) else 0) +
                   (∑ j : Fin b, if τ.branch (i, 2) = j then (1 : ℝ) else 0) +
                   (∑ j : Fin b, if τ.branch (i, 0) = j then (1 : ℝ) else 0)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = 9 := by simp; norm_num
    _ = 9 * (s : ℝ) := by simp [mul_comm]

private lemma charpoly_map_int {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) :
    (A.map (Int.castRingHom ℝ)).charpoly = A.charpoly.map (Int.castRingHom ℝ) := by
  unfold Matrix.charpoly Matrix.charmatrix
  change ((scalar (Fin s)) X - C.mapMatrix (A.map (Int.castRingHom ℝ))).det =
    (Polynomial.mapRingHom (Int.castRingHom ℝ)) ((scalar (Fin s)) X - C.mapMatrix A).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal]
  · simp [Matrix.diagonal, h]

private lemma coeff_prod_X_sub_C {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ S, (X - C (f i))).coeff 0 = (-1 : ℝ) ^ S.card * ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih, Finset.card_insert_of_notMem ha,
      Finset.prod_insert ha]
    simp [pow_succ]
    ring

private theorem proof_main :
  ∀ (g s b f : ℕ), 2 ≤ g → ∀ (τ : LargeTrainTrack g s b f) (eigenvalue : ℝ), 0 < eigenvalue →
    ∀ (x : Fin s → ℝ), x ≠ 0 →
    Matrix.mulVec (switchMatrix τ * (switchMatrix τ).transpose) x = eigenvalue • x →
    1 / ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (12 * g - 13) ≤ eigenvalue := by
  classical
  intro g s b f hg τ μ hμpos x hxne hxmul
  set M := switchMatrix τ
  set G := M * M.transpose
  have hG_herm : G.IsHermitian := by
    change (M * Mᵀ)ᴴ = M * Mᵀ
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  -- Every eigenvalue of G is nonnegative
  have heig_nonneg : ∀ i : Fin s, 0 ≤ hG_herm.eigenvalues i := by
    intro i
    have hmul := hG_herm.mulVec_eigenvectorBasis i
    set v : Fin s → ℝ := ⇑(hG_herm.eigenvectorBasis i)
    have hnorm : dotProduct v v = 1 := by
      have h1 := hG_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ j : Fin s, ‖v j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] using this
      simpa [dotProduct, sq] using hsq
    have hquad : dotProduct v (G.mulVec v) = hG_herm.eigenvalues i := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    have hpsd : 0 ≤ dotProduct v (G.mulVec v) := by
      have : dotProduct v (G.mulVec v) = dotProduct (Mᵀ.mulVec v) (Mᵀ.mulVec v) := by
        calc dotProduct v ((M * Mᵀ).mulVec v)
            = dotProduct v (M.mulVec (Mᵀ.mulVec v)) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct (v ᵥ* M) (Mᵀ.mulVec v) := by rw [Matrix.dotProduct_mulVec]
          _ = dotProduct (Mᵀ.mulVec v) (Mᵀ.mulVec v) := by rw [Matrix.mulVec_transpose]
      rw [this]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
    linarith
  -- μ is one of the eigenvalues of G
  have hμ_root : G.charpoly.eval μ = 0 := by
    have hdet : (Matrix.scalar (Fin s) μ - G).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨x, hxne, ?_⟩
      ext i
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hxmul]
    have hev : G.charpoly.eval μ = (Matrix.scalar (Fin s) μ - G).det := by
      change (Polynomial.evalRingHom μ) G.charmatrix.det = (Matrix.scalar (Fin s) μ - G).det
      rw [RingHom.map_det]
      congr 1
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.charmatrix, Matrix.diagonal]
      · simp [Matrix.charmatrix, Matrix.diagonal, h]
    rw [hev, hdet]
  rw [hG_herm.charpoly_eq, Polynomial.eval_prod] at hμ_root
  rw [Finset.prod_eq_zero_iff] at hμ_root
  obtain ⟨i₀, -, hi₀⟩ := hμ_root
  have hμ_eq : hG_herm.eigenvalues i₀ = μ := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀
    exact hi₀.symm
  -- Nonzero eigenvalues set P
  let P : Finset (Fin s) := Finset.univ.filter (fun i => hG_herm.eigenvalues i ≠ 0)
  have hi₀P : i₀ ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hμ_eq]
    exact hμpos.ne'
  -- Product of nonzero eigenvalues is an integer (up to sign), hence ≥ 1
  have hprod_ge_one : (1 : ℝ) ≤ ∏ i ∈ P, hG_herm.eigenvalues i := by
    let Z : Finset (Fin s) := Finset.univ.filter (fun i => hG_herm.eigenvalues i = 0)
    have hpart : (Finset.univ : Finset (Fin s)) = Z ∪ P := by
      ext i; simp [Z, P, em]
    have hdisj : Disjoint Z P := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hcp : G.charpoly = X ^ Z.card * ∏ i ∈ P, (X - C (hG_herm.eigenvalues i)) := by
      rw [hG_herm.charpoly_eq, hpart, Finset.prod_union hdisj]
      congr 1
      calc ∏ i ∈ Z, (X - C (hG_herm.eigenvalues i))
          = ∏ _i ∈ Z, (X : ℝ[X]) := by
            refine Finset.prod_congr rfl (fun i hi => ?_)
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
        _ = X ^ Z.card := by simp
    have hcoeff : G.charpoly.coeff Z.card = (-1 : ℝ) ^ P.card * ∏ i ∈ P, hG_herm.eigenvalues i := by
      rw [hcp, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_prod_X_sub_C]
    have hint : ∃ c : ℤ, G.charpoly.coeff Z.card = (c : ℝ) := by
      refine ⟨(switchMatrixInt τ * (switchMatrixInt τ).transpose).charpoly.coeff Z.card, ?_⟩
      rw [show G = (switchMatrixInt τ * (switchMatrixInt τ).transpose).map (Int.castRingHom ℝ) from
        gram_eq_map τ, charpoly_map_int, Polynomial.coeff_map]
      rfl
    obtain ⟨c, hc⟩ := hint
    have hprod_pos : 0 < ∏ i ∈ P, hG_herm.eigenvalues i :=
      Finset.prod_pos (fun i hi => lt_of_le_of_ne (heig_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2))
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, Int.cast_zero] at hc
      rw [hc] at hcoeff
      have h1 : (-1 : ℝ) ^ P.card ≠ 0 := pow_ne_zero _ (by norm_num)
      rcases mul_eq_zero.mp hcoeff.symm with h | h
      · exact h1 h
      · exact hprod_pos.ne' h
    have habs_c : (1 : ℝ) ≤ |(c : ℝ)| := by
      have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc_ne
      exact_mod_cast this
    have habs_eq : |(c : ℝ)| = ∏ i ∈ P, hG_herm.eigenvalues i := by
      rw [← hc, hcoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hprod_pos]
    linarith
  -- Upper bound on each eigenvalue via trace
  have hs_le : s ≤ 12 * g - 12 := s_le_bound τ
  have hB_ge_one : (1 : ℝ) ≤ ((9 * (12 * g - 12) : ℕ) : ℝ) := by
    have : 1 ≤ 9 * (12 * g - 12) := by omega
    exact_mod_cast this
  have htr : ∑ i : Fin s, hG_herm.eigenvalues i ≤ ((9 * (12 * g - 12) : ℕ) : ℝ) := by
    have htr_eq : G.trace = ∑ i : Fin s, hG_herm.eigenvalues i := by
      simpa using hG_herm.trace_eq_sum_eigenvalues
    rw [← htr_eq]
    calc G.trace ≤ 9 * (s : ℝ) := gram_trace_le τ
      _ ≤ 9 * ((12 * g - 12 : ℕ) : ℝ) := by gcongr
      _ = ((9 * (12 * g - 12) : ℕ) : ℝ) := by push_cast; rfl
  have heig_le : ∀ i : Fin s, hG_herm.eigenvalues i ≤ ((9 * (12 * g - 12) : ℕ) : ℝ) := by
    intro i
    calc hG_herm.eigenvalues i
        ≤ ∑ j : Fin s, hG_herm.eigenvalues j :=
          Finset.single_le_sum (fun j _ => heig_nonneg j) (Finset.mem_univ i)
      _ ≤ ((9 * (12 * g - 12) : ℕ) : ℝ) := htr
  -- Bound the product of the remaining eigenvalues in P.erase i₀
  have hP_card : (P.erase i₀).card ≤ 12 * g - 13 := by
    have h1 : P.card ≤ s := by
      calc P.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ P
        _ = s := by simp
    have h2 : (P.erase i₀).card = P.card - 1 := Finset.card_erase_of_mem hi₀P
    have h3 : 1 ≤ P.card := Finset.one_le_card.mpr ⟨i₀, hi₀P⟩
    omega
  have hrest_le : ∏ i ∈ P.erase i₀, hG_herm.eigenvalues i ≤
      ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (12 * g - 13) := by
    calc ∏ i ∈ P.erase i₀, hG_herm.eigenvalues i
        ≤ ∏ _i ∈ P.erase i₀, ((9 * (12 * g - 12) : ℕ) : ℝ) :=
          Finset.prod_le_prod (fun i _ => heig_nonneg i) (fun i _ => heig_le i)
      _ = ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (P.erase i₀).card := by simp
      _ ≤ ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (12 * g - 13) :=
          pow_le_pow_right₀ hB_ge_one hP_card
  have hsplit : ∏ i ∈ P, hG_herm.eigenvalues i = μ * ∏ i ∈ P.erase i₀, hG_herm.eigenvalues i := by
    rw [← hμ_eq, Finset.mul_prod_erase P _ hi₀P]
  have hBpow_pos : (0 : ℝ) < ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (12 * g - 13) := by positivity
  rw [div_le_iff₀ hBpow_pos]
  nlinarith

end Mo119798

theorem OMA.solution : type_of% @OMA.S_mo_119798.main := Mo119798.proof_main
