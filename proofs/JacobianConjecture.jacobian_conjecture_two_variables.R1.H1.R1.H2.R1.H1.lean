import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H1`

Extracts the `2 × 2` constant Jacobian matrix `J₀ = [[a, b], [c, d]]` at the origin with
`a * d - b * c = 1`, forms the inverse linear regular map
`L_inv = (d X₀ - c X₁, -b X₀ + a X₁)` and `L = (a X₀ + c X₁, b X₀ + d X₁)`, and verifies that
`F' := F.comp L_inv` satisfies `F'(0) = 0`, `F'.Jacobian.det = 1`, and `DF'(0) = I₂`. Any
polynomial inverse `G'` of `F'` yields the inverse `G := L_inv.comp G'` of `F` via associativity
of `RegularFunction.comp`.
-/

open MvPolynomial RegularFunction

private lemma reg_comp_assoc {k : Type*} [CommRing k] {σ τ ι μ : Type*}
    (A : RegularFunction k σ τ) (B : RegularFunction k τ ι) (C : RegularFunction k ι μ) :
    A.comp (B.comp C) = (A.comp B).comp C := by
  funext i
  exact MvPolynomial.bind₁_bind₁ B A (C i)

private lemma reg_id_comp {k : Type*} [CommRing k] {σ τ : Type*}
    (A : RegularFunction k σ τ) : (id k σ).comp A = A := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id, MvPolynomial.bind₁_X_left]

private lemma reg_comp_id {k : Type*} [CommRing k] {σ τ : Type*}
    (A : RegularFunction k σ τ) : A.comp (id k τ) = A := by
  funext i
  exact MvPolynomial.bind₁_X_right A i

theorem OMA.solution :
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1.H1 := by
  intro k _ F h0 hdet
  let a : k := MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (F 0))
  let b : k := MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (F 1))
  let c : k := MvPolynomial.constantCoeff (MvPolynomial.pderiv 1 (F 0))
  let d : k := MvPolynomial.constantCoeff (MvPolynomial.pderiv 1 (F 1))
  have hdet_eq : MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
      MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0) = 1 := by
    simpa [RegularFunction.Jacobian, Matrix.det_fin_two] using hdet
  have hadbc : a * d - b * c = 1 := by
    have h := congr_arg MvPolynomial.constantCoeff hdet_eq
    simpa only [a, b, c, d, map_sub, map_mul, map_one] using h
  let L_inv : RegularFunction k (Fin 2) (Fin 2) :=
    ![C d * X 0 - C c * X 1, -(C b * X 0) + C a * X 1]
  let L : RegularFunction k (Fin 2) (Fin 2) :=
    ![C a * X 0 + C c * X 1, C b * X 0 + C d * X 1]
  have hL_inv_L : L_inv.comp L = id k (Fin 2) := by
    funext i
    fin_cases i
    · change bind₁ L_inv (C a * X 0 + C c * X 1) = X 0
      simp only [map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, L_inv,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hC1 : (C (a * d - b * c) : MvPolynomial (Fin 2) k) = 1 := by rw [hadbc, map_one]
      trans (C (a * d - b * c) * X 0)
      · simp only [map_sub, map_mul]
        ring
      · rw [hC1, one_mul]
    · change bind₁ L_inv (C b * X 0 + C d * X 1) = X 1
      simp only [map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, L_inv,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hC1 : (C (a * d - b * c) : MvPolynomial (Fin 2) k) = 1 := by rw [hadbc, map_one]
      trans (C (a * d - b * c) * X 1)
      · simp only [map_sub, map_mul]
        ring
      · rw [hC1, one_mul]
  let F' : RegularFunction k (Fin 2) (Fin 2) := F.comp L_inv
  have hF'0_eq : F' 0 = C d * F 0 - C c * F 1 := by
    change bind₁ F (C d * X 0 - C c * X 1) = C d * F 0 - C c * F 1
    simp only [map_sub, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
  have hF'1_eq : F' 1 = -(C b * F 0) + C a * F 1 := by
    change bind₁ F (-(C b * X 0) + C a * X 1) = -(C b * F 0) + C a * F 1
    simp only [map_add, map_neg, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
  have hF'0 : ∀ i : Fin 2, MvPolynomial.constantCoeff (F' i) = 0 := by
    intro i
    fin_cases i
    · change MvPolynomial.constantCoeff (F' 0) = 0
      rw [hF'0_eq]
      simp [h0 0, h0 1]
    · change MvPolynomial.constantCoeff (F' 1) = 0
      rw [hF'1_eq]
      simp [h0 0, h0 1]
  have hp00 : MvPolynomial.pderiv 0 (F' 0) =
      C d * MvPolynomial.pderiv 0 (F 0) - C c * MvPolynomial.pderiv 0 (F 1) := by
    rw [hF'0_eq, map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
  have hp10 : MvPolynomial.pderiv 1 (F' 0) =
      C d * MvPolynomial.pderiv 1 (F 0) - C c * MvPolynomial.pderiv 1 (F 1) := by
    rw [hF'0_eq, map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
  have hp01 : MvPolynomial.pderiv 0 (F' 1) =
      -(C b * MvPolynomial.pderiv 0 (F 0)) + C a * MvPolynomial.pderiv 0 (F 1) := by
    rw [hF'1_eq, map_add, map_neg, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
  have hp11 : MvPolynomial.pderiv 1 (F' 1) =
      -(C b * MvPolynomial.pderiv 1 (F 0)) + C a * MvPolynomial.pderiv 1 (F 1) := by
    rw [hF'1_eq, map_add, map_neg, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
  have hF'det : F'.Jacobian.det = 1 := by
    rw [RegularFunction.Jacobian, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [hp00, hp10, hp01, hp11]
    have hC1 : (C (a * d - b * c) : MvPolynomial (Fin 2) k) = 1 := by rw [hadbc, map_one]
    have hfact : (C d * MvPolynomial.pderiv 0 (F 0) - C c * MvPolynomial.pderiv 0 (F 1)) *
          (-(C b * MvPolynomial.pderiv 1 (F 0)) + C a * MvPolynomial.pderiv 1 (F 1)) -
        (-(C b * MvPolynomial.pderiv 0 (F 0)) + C a * MvPolynomial.pderiv 0 (F 1)) *
          (C d * MvPolynomial.pderiv 1 (F 0) - C c * MvPolynomial.pderiv 1 (F 1)) =
        C (a * d - b * c) * (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
          MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0)) := by
      simp only [map_sub, map_mul]
      ring
    rw [hfact, hC1, hdet_eq, one_mul]
  have hF'lin : ∀ i j : Fin 2,
      MvPolynomial.constantCoeff (F'.Jacobian i j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change MvPolynomial.constantCoeff (F'.Jacobian 0 0) = if (0 : Fin 2) = 0 then 1 else 0
      rw [if_pos rfl]
      simp only [RegularFunction.Jacobian, Matrix.of_apply, hp00, map_sub, map_mul,
        MvPolynomial.constantCoeff_C]
      change d * a - c * b = 1
      linear_combination hadbc
    · change MvPolynomial.constantCoeff (F'.Jacobian 0 1) = if (0 : Fin 2) = 1 then 1 else 0
      rw [if_neg (by decide)]
      simp only [RegularFunction.Jacobian, Matrix.of_apply, hp01, map_add, map_neg, map_mul,
        MvPolynomial.constantCoeff_C]
      change -(b * a) + a * b = 0
      ring
    · change MvPolynomial.constantCoeff (F'.Jacobian 1 0) = if (1 : Fin 2) = 0 then 1 else 0
      rw [if_neg (by decide)]
      simp only [RegularFunction.Jacobian, Matrix.of_apply, hp10, map_sub, map_mul,
        MvPolynomial.constantCoeff_C]
      change d * c - c * d = 0
      ring
    · change MvPolynomial.constantCoeff (F'.Jacobian 1 1) = if (1 : Fin 2) = 1 then 1 else 0
      rw [if_pos rfl]
      simp only [RegularFunction.Jacobian, Matrix.of_apply, hp11, map_add, map_neg, map_mul,
        MvPolynomial.constantCoeff_C]
      change -(b * c) + a * d = 1
      linear_combination hadbc
  refine ⟨F', hF'0, hF'det, hF'lin, fun ⟨G', hGF', hF'G⟩ => ?_⟩
  have hF'_def : F.comp L_inv = F' := rfl
  refine ⟨L_inv.comp G', ?_, ?_⟩
  · calc (L_inv.comp G').comp F
        = ((L_inv.comp G').comp F).comp (id k (Fin 2)) := (reg_comp_id _).symm
    _ = ((L_inv.comp G').comp F).comp (L_inv.comp L) := by rw [← hL_inv_L]
    _ = (((L_inv.comp G').comp F).comp L_inv).comp L := reg_comp_assoc _ _ _
    _ = ((L_inv.comp G').comp (F.comp L_inv)).comp L :=
          congrArg (·.comp L) (reg_comp_assoc (L_inv.comp G') F L_inv).symm
    _ = ((L_inv.comp G').comp F').comp L := by rw [hF'_def]
    _ = (L_inv.comp (G'.comp F')).comp L :=
          congrArg (·.comp L) (reg_comp_assoc L_inv G' F').symm
    _ = (L_inv.comp (id k (Fin 2))).comp L := by rw [hGF']
    _ = L_inv.comp L := by rw [reg_comp_id]
    _ = id k (Fin 2) := hL_inv_L
  · calc F.comp (L_inv.comp G')
        = (F.comp L_inv).comp G' := reg_comp_assoc _ _ _
    _ = F'.comp G' := by rw [hF'_def]
    _ = id k (Fin 2) := hF'G
