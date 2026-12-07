import OMAStatements.S_mo_440773
import Mathlib

/-!
Pick a representative of each connected component (a section of the quotient map). The range of
f is contained in the range of f composed with that section, which is finite since there are
finitely many components.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  have hs := ConnectedComponents.surjective_coe (α := X)
  refine (Set.finite_range (fun c : ConnectedComponents X => f (Function.surjInv hs c))).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨ConnectedComponents.mk x, ?_⟩
  apply hf
  exact ConnectedComponents.coe_eq_coe'.mp (Function.surjInv_eq hs _)
