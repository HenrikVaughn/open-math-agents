import OMAStatements.S_mo_193957
import Mathlib

/-!
The closure of `{g}` is `zpowers g`, whose elements commute with each other. If it were everything,
the transpositions `swap 0 1` and `swap 1 2` would commute, which they do not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ htop
  have hz : Subgroup.zpowers g = ⊤ := by
    rw [Subgroup.zpowers_eq_closure]
    exact htop
  have h1 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers g := by
    rw [hz]
    exact Subgroup.mem_top _
  have h2 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.zpowers g := by
    rw [hz]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h2
  have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rw [← hm, ← hn, zpow_mul_comm]
  exact absurd hc (by decide)
