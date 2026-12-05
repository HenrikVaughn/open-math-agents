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
