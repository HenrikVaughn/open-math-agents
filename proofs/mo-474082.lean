import OMAStatements.S_mo_474082
import Mathlib

/-!
Every point `x` of `[a, c]` satisfies `x ≤ b` or `b ≤ x`, so it is covered. Hence two functions
agreeing on the covered points agree everywhere, for every codomain, and both sides of the
equivalence hold.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474082.main := by
  intro a b c _ _
  have hcov : ∀ x : Set.Icc a c, OMA.S_mo_474082.Covered a b c x := by
    intro x
    show x.val ∈ Set.Icc a b ∪ Set.Icc b c
    rcases le_total x.val b with h | h
    · exact Or.inl ⟨x.2.1, h⟩
    · exact Or.inr ⟨h, x.2.2⟩
  have hinj : ∀ S : Type, OMA.S_mo_474082.RestrictionInjective a b c S :=
    fun S f g h => funext fun x => h x (hcov x)
  exact ⟨fun S _ => hinj S, fun _ => hcov, fun _ => hinj⟩
