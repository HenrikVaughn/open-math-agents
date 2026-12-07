import OMAStatements.S_mo_408829
import Mathlib

namespace OMA.P408829

theorem nbr (V : Type) [DecidableEq V] (k D : ℕ) (a : Finset V) (s : Finset (Finset V))
    (ha : a ∉ s) (hk : a.card = k)
    (hD : ∀ v : V, ((insert a s).filter (fun e => v ∈ e)).card ≤ D) :
    (s.filter (fun f => (a ∩ f).Nonempty)).card ≤ k * (D - 1) := by
  have h1 : s.filter (fun f => (a ∩ f).Nonempty) ⊆
      a.biUnion (fun v => s.filter (fun e => v ∈ e)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨v, hv⟩ := hf.2
    rw [Finset.mem_inter] at hv
    exact Finset.mem_biUnion.2 ⟨v, hv.1, Finset.mem_filter.2 ⟨hf.1, hv.2⟩⟩
  have h2 : ∀ v ∈ a, (s.filter (fun e => v ∈ e)).card ≤ D - 1 := by
    intro v hv
    have := hD v
    rw [Finset.filter_insert, if_pos hv,
      Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1)] at this
    omega
  calc (s.filter (fun f => (a ∩ f).Nonempty)).card
      ≤ (a.biUnion (fun v => s.filter (fun e => v ∈ e))).card := Finset.card_le_card h1
    _ ≤ ∑ v ∈ a, (s.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ a, (D - 1) := Finset.sum_le_sum h2
    _ = k * (D - 1) := by rw [Finset.sum_const, smul_eq_mul, hk]

end OMA.P408829

open OMA.P408829 in
theorem OMA.solution : type_of% @OMA.S_mo_408829.main := by
  intro V _ k D H
  refine Finset.induction_on H ?_ ?_
  · intro _ _
    exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
  · intro a s ha ih hk hD
    obtain ⟨c, hc⟩ := ih (fun e he => hk e (Finset.mem_insert_of_mem he))
      (fun v => le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert a s))) (hD v))
    have hN := nbr V k D a s ha (hk a (Finset.mem_insert_self a s)) hD
    have hU : ((s.filter (fun f => (a ∩ f).Nonempty)).image c).card <
        (Finset.univ : Finset (Fin (k * (D - 1) + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
    refine ⟨Function.update c a x, ?_⟩
    have key : ∀ g ∈ s, (a ∩ g).Nonempty →
        Function.update c a x a ≠ Function.update c a x g := by
      intro g hg hag
      have hga : g ≠ a := fun h => ha (h ▸ hg)
      rw [Function.update_self, Function.update_of_ne hga]
      intro h
      apply hx
      rw [h]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hg, hag⟩)
    intro e he f hf hef hne
    rw [Finset.mem_insert] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact absurd (he.trans hf.symm) hef
    · subst he
      exact key f hf hne
    · subst hf
      exact (key e he (by rwa [Finset.inter_comm])).symm
    · have hea : e ≠ a := fun h => ha (h ▸ he)
      have hfa : f ≠ a := fun h => ha (h ▸ hf)
      rw [Function.update_of_ne hea, Function.update_of_ne hfa]
      exact hc e he f hf hef hne
