import OMAStatements.S_mo_384776

open scoped TensorProduct
open OMA.S_mo_384776

/-- The inclusion of the integers into the rationals. -/
noncomputable def cexIota : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ

theorem cexIota_injective : Function.Injective cexIota := by
  intro a b h
  simpa [cexIota] using h

/-- The filtration of the rationals: everything, then the integers, then zero. -/
noncomputable def cexFM : ℕ → Submodule ℤ ℚ
  | 0 => ⊤
  | 1 => LinearMap.range cexIota
  | _ + 2 => ⊥

/-- The trivial filtration of `ZMod 2`. -/
def cexFN : ℕ → Submodule ℤ (ZMod 2)
  | 0 => ⊤
  | _ + 1 => ⊥

theorem cexFM_antitone : Antitone cexFM := by
  intro a b hab
  match a, b, hab with
  | 0, _, _ => exact le_top
  | 1, 1, _ => exact le_rfl
  | 1, _ + 2, _ => exact bot_le
  | _ + 2, 0, h => omega
  | _ + 2, 1, h => omega
  | _ + 2, _ + 2, _ => exact le_rfl

theorem cexFN_antitone : Antitone cexFN := by
  intro a b hab
  match a, b, hab with
  | 0, _, _ => exact le_top
  | _ + 1, 0, h => omega
  | _ + 1, _ + 1, _ => exact le_rfl

theorem two_zsmul_zmod2 (n : ZMod 2) : (2 : ℤ) • n = 0 := by
  revert n; decide

theorem tensor_subsingleton : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : ℚ ⊗[ℤ] ZMod 2, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul q n =>
      have hq : q = (2 : ℤ) • (q / 2) := by rw [zsmul_eq_mul]; push_cast; ring
      rw [hq, TensorProduct.smul_tmul, two_zsmul_zmod2, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [key x, key y]

/-- The first graded piece of `cexFM` maps onto `ZMod 2`, reading off the integer mod 2. -/
noncomputable def cexAlpha : grPiece cexFM 1 →ₗ[ℤ] ZMod 2 :=
  Submodule.liftQ _
    ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
      (LinearEquiv.ofInjective cexIota cexIota_injective).symm.toLinearMap)
    (by
      intro x hx
      have hx' : (x : ℚ) = 0 := by
        change (x : ℚ) ∈ (⊥ : Submodule ℤ ℚ) at hx
        exact (Submodule.mem_bot ℤ).mp hx
      have : x = 0 := Subtype.ext hx'
      simp [this])

noncomputable def cexBeta : grPiece cexFN 0 →ₗ[ℤ] ZMod 2 :=
  Submodule.liftQ _ (cexFN 0).subtype
    (by
      intro x hx
      have hx' : (x : ZMod 2) = 0 := by
        change (x : ZMod 2) ∈ (⊥ : Submodule ℤ (ZMod 2)) at hx
        exact (Submodule.mem_bot ℤ).mp hx
      have : x = 0 := Subtype.ext hx'
      simp [this])

noncomputable def cexPhi : gradedSum cexFM cexFN 1 →ₗ[ℤ] ZMod 2 :=
  TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₁₂ cexAlpha cexBeta) ∘ₗ
    DirectSum.component ℤ (Fin 2) _ 1

theorem one_mem_FM1 : (1 : ℚ) ∈ cexFM 1 := ⟨1, by simp [cexIota]⟩

noncomputable def cexElem : gradedSum cexFM cexFN 1 :=
  DirectSum.lof ℤ (Fin 2) _ 1
    ((Submodule.Quotient.mk ⟨1, one_mem_FM1⟩ : grPiece cexFM 1) ⊗ₜ
      (Submodule.Quotient.mk ⟨1, trivial⟩ : grPiece cexFN 0))

theorem cexPhi_elem : cexPhi cexElem = 1 := by
  have h1 : (⟨1, one_mem_FM1⟩ : LinearMap.range cexIota) =
      LinearEquiv.ofInjective cexIota cexIota_injective 1 := by
    apply Subtype.ext
    rw [LinearEquiv.ofInjective_apply]
    simp [cexIota]
  simp only [cexPhi, cexElem, LinearMap.comp_apply, DirectSum.component.lof_self,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  simp only [cexAlpha, cexBeta, Submodule.liftQ_apply]
  change ((Int.castAddHom (ZMod 2)).toIntLinearMap
      ((LinearEquiv.ofInjective cexIota cexIota_injective).symm ⟨1, one_mem_FM1⟩)) * 1 = 1
  rw [h1, LinearEquiv.symm_apply_apply]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384776.main) := by
  intro h
  obtain ⟨FT, -, -, hk⟩ := h ℤ ℚ (ZMod 2) cexFM cexFN cexFM_antitone cexFN_antitone rfl rfl
  obtain ⟨e⟩ := hk 1
  have hz : e.symm cexElem = 0 := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm cexElem)
    have hsub := tensor_subsingleton
    have : y = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [← hy, this, Submodule.Quotient.mk_zero]
  have : cexElem = 0 := by
    rw [← e.apply_symm_apply cexElem, hz, map_zero]
  have h1 := cexPhi_elem
  rw [this, map_zero] at h1
  exact absurd h1 (by decide)
