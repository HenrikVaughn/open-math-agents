import OMAStatements.S_mo_232844
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_232844

open Polynomial WeierstrassCurve

private theorem j_congr {F : Type*} [Field F] {E E' : WeierstrassCurve F}
    [E.IsElliptic] [E'.IsElliptic] (h : E = E') : E.j = E'.j := by
  subst E'
  rfl

/-- A given Vélu quotient preserves the j-invariant exactly when it admits
a pointed isomorphism back to the original curve over the algebraic closure. -/
theorem veluPreservesJ_iff_variableChange {F : Type*} [Field F] [IsAlgClosed F]
    {E : WeierstrassCurve F} [E.IsElliptic] {ℓ : ℕ} (H : CyclicKernel E ℓ) :
    VeluPreservesJ H ↔ ∃ C : VariableChange F, C • veluQuotient H = E := by
  constructor
  · rintro ⟨hEll, hj⟩
    exact exists_variableChange_of_j_eq _ _ hj
  · rintro ⟨C, hC⟩
    have hΔ : (veluQuotient H).Δ ≠ 0 := by
      intro h
      have he : (C • veluQuotient H).Δ = 0 := by
        rw [variableChange_Δ, h, mul_zero]
      rw [hC] at he
      exact E.isUnit_Δ.ne_zero he
    have hEll : (veluQuotient H).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    exact ⟨hEll, (variableChange_j (veluQuotient H) C).symm.trans (j_congr hC)⟩

/-- At any fixed elliptic curve and degree, the two geometric existence questions agree. -/
theorem primeDegreeEndomorphism_iff_veluPreservesJ {F : Type*} [Field F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (ℓ : ℕ) :
    HasPrimeDegreeEndomorphism E ℓ ↔ ∃ H : CyclicKernel E ℓ, VeluPreservesJ H :=
  exists_congr (fun H => (veluPreservesJ_iff_variableChange H).symm)

private def shortModel {F : Type*} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, a, b⟩

private theorem shortModel_Δ {F : Type*} [Field F] (a b : F) :
    (shortModel a b).Δ = -64 * a ^ 3 - 432 * b ^ 2 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, shortModel]
  ring

private theorem shortModel_c₄ {F : Type*} [Field F] (a b : F) :
    (shortModel a b).c₄ = -48 * a := by
  simp only [c₄, b₂, b₄, shortModel]
  ring

private theorem shortModel_baseChange {F L : Type*} [Field F] [Field L] [Algebra F L] (a b : F) :
    (shortModel a b).baseChange L = shortModel (algebraMap F L a) (algebraMap F L b) := by
  ext <;> simp [shortModel, baseChange, WeierstrassCurve.map]

private theorem natCast_ne_zero_char11 {F : Type*} [Field F] [CharP F 11]
    (n : ℕ) (h : ¬11 ∣ n) : (n : F) ≠ 0 :=
  (CharP.cast_eq_zero_iff F 11 n).not.mpr h

private theorem zeroModel_supersingular {F : Type*} [Field F] :
    Supersingular 11 (shortModel (0 : F) 1) := by
  have coeffZero (a b : F) : ((C a * X ^ 3 + C b) ^ 5).coeff 10 = 0 := by
    have hexpand :
        (C a * X ^ 3 + C b) ^ 5 =
          C a ^ 5 * X ^ 15 + 5 * C a ^ 4 * C b * X ^ 12 +
          10 * C a ^ 3 * C b ^ 2 * X ^ 9 + 10 * C a ^ 2 * C b ^ 3 * X ^ 6 +
          5 * C a * C b ^ 4 * X ^ 3 + C b ^ 5 := by ring
    rw [hexpand]
    simp only [← map_ofNat C, ← map_pow, ← map_mul, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_C]
    norm_num
  rw [Supersingular, if_neg (by decide : 11 ≠ 2)]
  have hpoly : (4 : Polynomial F) * X ^ 3 + C (shortModel (0 : F) 1).b₂ * X ^ 2 +
      C (2 * (shortModel (0 : F) 1).b₄) * X + C (shortModel (0 : F) 1).b₆ =
      C (4 : F) * X ^ 3 + C (4 : F) := by
    simp only [shortModel, b₂, b₄, b₆, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, mul_one, add_zero, zero_add, C_0, C_ofNat]
  rw [hpoly]
  exact coeffZero 4 4

open Classical in
private theorem twoKernel_points {F : Type*} [Field F] {E : WeierstrassCurve F}
    (H : CyclicKernel E 2) :
    ∃ P : E.toAffine.Point, P ≠ 0 ∧ -P = P ∧ H.points = {P} := by
  obtain ⟨P, hP, hUnique⟩ := (Nat.card_eq_two_iff' (0 : H.subgroup)).mp H.card
  have hP0 : (P : E.toAffine.Point) ≠ 0 := fun h => hP (Subtype.ext h)
  have hNeg : -P = P := hUnique (-P) (neg_ne_zero.mpr hP)
  refine ⟨P, hP0, congrArg (fun Q : H.subgroup => (Q : E.toAffine.Point)) hNeg, ?_⟩
  ext Q
  simp only [CyclicKernel.points, Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hmem⟩
    exact congrArg (fun Q : H.subgroup => (Q : E.toAffine.Point))
      (hUnique ⟨Q, hmem⟩ (fun h => hne (congrArg Subtype.val h)))
  · intro h
    subst Q
    exact ⟨hP0, P.property⟩

open Classical in
private theorem veluQuotient_singleton {F : Type*} [Field F] {a b x : F}
    {h : (shortModel a b).toAffine.Nonsingular x 0}
    {H : CyclicKernel (shortModel a b) 2}
    (hpoints : H.points = {Affine.Point.some x 0 h}) :
    veluQuotient H = shortModel (a - 5 * (3 * x ^ 2 + a)) (b - 7 * (x * (3 * x ^ 2 + a))) := by
  unfold veluQuotient
  dsimp only
  rw [hpoints]
  simp only [@Finset.image_singleton, Finset.sum_singleton, pointCoordinates]
  ext <;> simp [shortModel, b₂]

private theorem nonzero_x_of_orderTwo_on_zeroModel {F : Type*} [Field F] [CharP F 11]
    {x y : F} (h : (shortModel (0 : F) 1).toAffine.Nonsingular x y)
    (hNeg : -Affine.Point.some x y h = Affine.Point.some x y h) : y = 0 ∧ x ≠ 0 := by
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hNeg
  have hY : -y = y := by simpa [Affine.negY, shortModel] using hNeg.2
  have htwo : (2 : F) ≠ 0 := natCast_ne_zero_char11 2 (by decide)
  have hy : y = 0 := by
    have hmul : (2 : F) * y = 0 := by
      calc
        (2 : F) * y = -y + y := by rw [hY, two_mul]
        _ = 0 := neg_add_cancel y
    exact (mul_eq_zero.mp hmul).resolve_left htwo
  refine ⟨hy, ?_⟩
  intro hx
  have he := (Affine.equation_iff x y).mp h.1
  simp [shortModel, hx, hy] at he

private theorem zeroModel_no_velu_preservesJ {F : Type*} [Field F] [CharP F 11]
    [(shortModel (0 : F) 1).IsElliptic] (H : CyclicKernel (shortModel (0 : F) 1) 2) :
    ¬ VeluPreservesJ H := by
  obtain ⟨P, hP, hNeg, hpoints⟩ := twoKernel_points H
  cases P with
  | zero => exact False.elim (hP rfl)
  | some x y h =>
    obtain ⟨rfl, hx⟩ := nonzero_x_of_orderTwo_on_zeroModel h hNeg
    have hc₄ : (veluQuotient H).c₄ = (48 * 5 * 3 : F) * x ^ 2 := by
      rw [veluQuotient_singleton hpoints, shortModel_c₄]
      ring
    have hne : (veluQuotient H).c₄ ≠ 0 := by
      rw [hc₄]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (natCast_ne_zero_char11 48 (by decide))
          (natCast_ne_zero_char11 5 (by decide))) (natCast_ne_zero_char11 3 (by decide)))
        (pow_ne_zero _ hx)
    rintro ⟨hEll, hj⟩
    apply hne
    apply (j_eq_zero_iff (W := veluQuotient H)).mp
    exact hj.trans (j_eq_zero (W := shortModel 0 1) (by rw [shortModel_c₄, mul_zero]))

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Field121 := GaloisField 11 2

private noncomputable abbrev zeroModel : WeierstrassCurve Field121 := shortModel 0 1

private instance {F : Type*} [Field F] [CharP F 11] :
    (shortModel (0 : F) 1).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortModel_Δ]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub, one_pow, mul_one, neg_ne_zero]
  exact natCast_ne_zero_char11 432 (by decide)

private theorem geometric_zeroModel_eq :
    geometricCurve zeroModel =
      shortModel (0 : AlgebraicClosure Field121) 1 := by
  change (shortModel (0 : Field121) 1).baseChange _ = _
  rw [shortModel_baseChange, map_zero, map_one]

/-- In characteristic 11 the square-field model (y^2=x^3+1) has no degree-two
geometric endomorphism. -/
theorem no_degree_two_endomorphism :
    ¬ HasPrimeDegreeEndomorphism (geometricCurve zeroModel) 2 := by
  rw [geometric_zeroModel_eq]
  intro h
  obtain ⟨H, hj⟩ := (primeDegreeEndomorphism_iff_veluPreservesJ _ _).mp h
  exact zeroModel_no_velu_preservesJ H hj

private instance {F : Type*} [Field F] [CharP F 11] :
    (shortModel (1 : F) 0).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortModel_Δ]
  simp only [one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, neg_ne_zero]
  exact natCast_ne_zero_char11 64 (by decide)

end OMA.S_mo_232844

open OMA.S_mo_232844 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232844.main) := by
  intro h
  exact no_degree_two_endomorphism (h 11 2 (by decide) (by decide) zeroModel
    zeroModel_supersingular).1
