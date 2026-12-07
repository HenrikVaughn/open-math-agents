import OMAStatements.S_mo_284300

open scoped BigOperators

namespace HyperplaneIncidences284300

open Finset OMA.S_mo_284300

open Classical in
private theorem nonzero_vectors_card {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    ((univ.erase (0 : V n)).filter (fun x => x ∈ W)).card =
      2 ^ Module.finrank (ZMod 2) W - 1 := by
  classical
  let vectors : Finset (V n) := univ.filter (fun x => x ∈ W)
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : vectors.card = Fintype.card W :=
    (Fintype.card_of_subtype vectors (fun x => by simp [vectors])).symm
  rw [filter_erase, card_erase_of_mem (by simp), hcard,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private theorem incidence_sum {n d : ℕ} (H : Fin d → Submodule (ZMod 2) (V n))
    (hdim : ∀ i, Module.finrank (ZMod 2) (H i) = n) :
    ∑ x ∈ univ.erase (0 : V n), mult H x = d * (2 ^ n - 1) := by
  classical
  let points : Finset (V n) := univ.erase 0
  change ∑ x ∈ points, mult H x = _
  calc
    _ = ∑ x ∈ points, ∑ i : Fin d, if x ∈ H i then 1 else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [mult, card_eq_sum_ones, sum_filter]
    _ = ∑ i : Fin d, ∑ x ∈ points, if x ∈ H i then 1 else 0 := sum_comm
    _ = d * (2 ^ n - 1) := by
      rw [sum_const_nat (m := 2 ^ n - 1), card_univ, Fintype.card_fin]
      intro i _
      change (∑ x ∈ univ.erase (0 : V n), if x ∈ H i then 1 else 0) = _
      rw [← sum_filter, ← card_eq_sum_ones, nonzero_vectors_card, hdim i]

end HyperplaneIncidences284300

open Finset OMA.S_mo_284300 HyperplaneIncidences284300 in
theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  intro n d m _ _ _ H _ hdim
  classical
  let points : Finset (V n) := univ.erase 0
  let rich := points.filter (fun x => mult H x ∈ Icc m d)
  have hcount : ∑ k ∈ Icc m d, t H k = rich.card := by
    exact sum_card_fiberwise_eq_card_filter points (Icc m d) (mult H)
  rw [hcount, card_eq_sum_ones, mul_sum]
  calc
    (∑ x ∈ rich, m * 1) ≤ ∑ x ∈ rich, mult H x := by
      refine sum_le_sum (fun x hx => ?_)
      simpa only [mul_one] using (mem_Icc.mp (mem_filter.mp hx).2).1
    _ ≤ ∑ x ∈ points, mult H x := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := incidence_sum H hdim
import Mathlib

open OMA.S_mo_284300 in
theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m hn hnm hmd H hH hdim
  set S : Finset (V n) := (Finset.univ : Finset (V n)).erase 0 with hS
  have hmult : ∀ x, mult H x = ∑ i : Fin d, if x ∈ H i then 1 else 0 := by
    intro x
    simp only [mult, Finset.card_filter]
  have hcardH : ∀ i, (S.filter fun x => x ∈ H i).card = 2 ^ n - 1 := by
    intro i
    have h1 : Fintype.card (H i) = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H i), ZMod.card, hdim i]
    have h2 : (Finset.univ.filter fun x => x ∈ H i).card = 2 ^ n := by
      rw [← h1, Fintype.card_subtype]
    rw [hS, Finset.filter_erase, Finset.card_erase_of_mem (by simp), h2]
  have hsum : ∑ x ∈ S, mult H x = d * (2 ^ n - 1) := by
    simp_rw [hmult]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hcardH]
    simp
  have hle : m * (∑ k ∈ Finset.Icc m d, t H k) ≤ ∑ x ∈ S, mult H x := by
    have e1 : ∀ k, t H k = (S.filter fun x => mult H x = k).card := by
      intro k; simp only [t, hS]
    simp_rw [e1]
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc m d, m * (S.filter fun x => mult H x = k).card
        ≤ ∑ k ∈ Finset.Icc m d, ∑ x ∈ S.filter (fun x => mult H x = k), mult H x := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          omega
      _ = ∑ x ∈ S.filter (fun x => mult H x ∈ Finset.Icc m d), mult H x :=
          Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ ≤ ∑ x ∈ S, mult H x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [← hsum]
  exact hle
