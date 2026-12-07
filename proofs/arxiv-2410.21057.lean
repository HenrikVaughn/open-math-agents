import OMAStatements.S_arxiv_2410_21057
import Mathlib

open OMA.S_arxiv_2410_21057

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus hMP hPM F
  have hmem : ∀ x : P × N, x ∈ F ↔ -γMinus x.2 = x.1 ∧ γPlus x.1 = x.2 := by
    intro x
    simp only [F, fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.prod_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
      LinearMap.neg_apply, LinearMap.id_apply, sub_eq_zero, Prod.ext_iff]
    rfl
  have h1 : (F : Set (P × N)) = {x | x.2 = γPlus x.1} := by
    ext x
    simp only [SetLike.mem_coe, hmem, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, h⟩
      exact h.symm
    · intro h
      refine ⟨?_, h.symm⟩
      rw [h, hMP, neg_neg]
  have h2 : (F : Set (P × N)) = {x | x.1 = -(γMinus x.2)} := by
    ext x
    simp only [SetLike.mem_coe, hmem, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h, _⟩
      exact h.symm
    · intro h
      refine ⟨h.symm, ?_⟩
      rw [h, map_neg, hPM, neg_neg]
  let e1 : F ≃ₗ[ℝ] P :=
      { toFun := fun x => x.val.1
        invFun := fun p => ⟨(p, γPlus p), (hmem _).2 ⟨by simp [hMP], rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by
          apply Subtype.ext
          have := ((hmem x.val).1 x.2).2
          ext
          · rfl
          · exact this
        right_inv := fun _ => rfl }
  let e2 : F ≃ₗ[ℝ] N :=
      { toFun := fun x => x.val.2
        invFun := fun n => ⟨(-γMinus n, n), (hmem _).2 ⟨rfl, by simp [map_neg, hPM]⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by
          apply Subtype.ext
          have := ((hmem x.val).1 x.2).1
          ext
          · exact this
          · rfl
        right_inv := fun _ => rfl }
  exact ⟨h1, h2, e1, e2, fun _ => rfl, fun _ => rfl⟩
