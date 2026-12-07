import OMAStatements.S_mo_487238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487238.main := by
  intro n k I V _ _ b a D hD p hp μ
  subst hp
  constructor
  · rintro ⟨f, hf, hfD⟩
    have hex : ∃ j, f ((Submodule.span ℂ (b '' {i | a i k ≤ 0})).mkQ (b j)) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      apply hf
      have h2 : f.comp (Submodule.span ℂ (b '' {i | a i k ≤ 0})).mkQ = 0 :=
        b.ext (fun j => by simpa using hcon j)
      ext x
      have := LinearMap.congr_fun h2 x
      simpa using this
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_, ?_⟩
    · by_contra hle
      rw [not_lt] at hle
      apply hj
      have : b j ∈ Submodule.span ℂ (b '' {i | a i k ≤ 0}) :=
        Submodule.subset_span ⟨j, hle, rfl⟩
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr this, map_zero]
    · intro H
      have h1 := hfD H (b j)
      rw [hD, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul] at h1
      have h3 : μ H * f ((Submodule.span ℂ (b '' {i | a i k ≤ 0})).mkQ (b j))
          = (-OMA.S_mo_487238.evalRoot (a j) H) * f ((Submodule.span ℂ (b '' {i | a i k ≤ 0})).mkQ (b j)) := by
        rw [← h1]; ring
      exact mul_right_cancel₀ hj h3
  · rintro ⟨i, hi, hμ⟩
    have hle : Submodule.span ℂ (b '' {i | a i k ≤ 0}) ≤ LinearMap.ker (b.coord i) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ i := by
        rintro rfl
        exact absurd hj (not_le.mpr hi)
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hne]
    have key : ∀ H, (b.coord i).comp (D H) = OMA.S_mo_487238.evalRoot (a i) H • b.coord i := by
      intro H
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, hD, LinearMap.map_smul, LinearMap.smul_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Finsupp.single_apply, hij, Ne.symm hij]
    refine ⟨(Submodule.span ℂ (b '' {i | a i k ≤ 0})).liftQ (b.coord i) hle, ?_, ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 ((Submodule.span ℂ (b '' {i | a i k ≤ 0})).mkQ (b i))
      simp [Submodule.liftQ_apply] at this
    · intro H x
      have := LinearMap.congr_fun (key H) x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, this, hμ]
      ring
