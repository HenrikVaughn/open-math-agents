import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib

/-!
Greedy selection in two pencils. Since `T` has no five collinear points, for a fixed `p` at most
four points `q` of `Q` satisfy `line[v, q] = line[v, p]` (all of them lie on `line[v, p]`), and
likewise for `w`. Choosing `p`, discarding the at most `8` points sharing a line through `v` or
`w` with it, and recursing gives `R` with `Q.card ≤ 8 * R.card`.
-/

namespace OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H2

open EuclideanGeometry Finset
open scoped Classical

theorem col_line (x y : ℝ²) : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
  rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
    direction_affineSpan]
  exact collinear_pair ℝ x y

theorem card_le_four {T S : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) (hST : S ⊆ T)
    (x y : ℝ²) (hS : ∀ q ∈ S, q ∈ line[ℝ, x, y]) : S.card ≤ 4 := by
  by_contra h
  obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  apply hT (U : Set ℝ²) (fun z hz => hST (hUS hz)) U.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hU)
  exact (col_line x y).subset (fun z hz => hS z (hUS hz))

theorem greedy_pencils (T : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (v w : ℝ²) :
    ∀ n : ℕ, ∀ Q : Finset ℝ², Q.card ≤ n → Q ⊆ T →
      ∃ R ⊆ Q, (∀ p ∈ R, ∀ q ∈ R, p ≠ q →
        line[ℝ,v,p] ≠ line[ℝ,v,q] ∧ line[ℝ,w,p] ≠ line[ℝ,w,q]) ∧ Q.card ≤ 8 * R.card := by
  intro n
  induction n with
  | zero =>
    intro Q hQ _
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    omega
  | succ n ih =>
    intro Q hQ hQT
    rcases Q.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    have hss : Q.filter (fun q => line[ℝ,v,q] ≠ line[ℝ,v,p] ∧ line[ℝ,w,q] ≠ line[ℝ,w,p]) ⊂ Q :=
      Finset.filter_ssubset.mpr ⟨p, hp, by simp⟩
    have hlt := Finset.card_lt_card hss
    obtain ⟨R', hR'Q', hR'prop, hR'card⟩ :=
      ih (Q.filter (fun q => line[ℝ,v,q] ≠ line[ℝ,v,p] ∧ line[ℝ,w,q] ≠ line[ℝ,w,p]))
        (by omega) ((Finset.filter_subset _ _).trans hQT)
    have hpR' : p ∉ R' := by
      intro h
      have := (Finset.mem_filter.mp (hR'Q' h)).2
      exact this.1 rfl
    refine ⟨insert p R', Finset.insert_subset hp (hR'Q'.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · have := (Finset.mem_filter.mp (hR'Q' hb)).2
        exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩
      · exact (Finset.mem_filter.mp (hR'Q' ha)).2
      · exact hR'prop a ha b hb hab
    · rw [Finset.card_insert_of_notMem hpR']
      have hsplit : Q ⊆ (Q.filter (fun q => line[ℝ,v,q] ≠ line[ℝ,v,p] ∧
          line[ℝ,w,q] ≠ line[ℝ,w,p])) ∪ (Q.filter (fun q => line[ℝ,v,q] = line[ℝ,v,p])) ∪
          (Q.filter (fun q => line[ℝ,w,q] = line[ℝ,w,p])) := by
        intro q hq
        by_cases h1 : line[ℝ,v,q] = line[ℝ,v,p]
        · simp [h1, hq]
        by_cases h2 : line[ℝ,w,q] = line[ℝ,w,p]
        · simp [h2, hq]
        · simp [hq, h1, h2]
      have hv4 : (Q.filter (fun q => line[ℝ,v,q] = line[ℝ,v,p])).card ≤ 4 :=
        card_le_four hT ((Finset.filter_subset _ _).trans hQT) v p (fun q hq => by
          rw [← (Finset.mem_filter.mp hq).2]; exact right_mem_affineSpan_pair ℝ v q)
      have hw4 : (Q.filter (fun q => line[ℝ,w,q] = line[ℝ,w,p])).card ≤ 4 :=
        card_le_four hT ((Finset.filter_subset _ _).trans hQT) w p (fun q hq => by
          rw [← (Finset.mem_filter.mp hq).2]; exact right_mem_affineSpan_pair ℝ w q)
      have h1 := Finset.card_le_card hsplit
      have h2 := Finset.card_union_le ((Q.filter (fun q => line[ℝ,v,q] ≠ line[ℝ,v,p] ∧
          line[ℝ,w,q] ≠ line[ℝ,w,p])) ∪ (Q.filter (fun q => line[ℝ,v,q] = line[ℝ,v,p])))
          (Q.filter (fun q => line[ℝ,w,q] = line[ℝ,w,p]))
      have h3 := Finset.card_union_le (Q.filter (fun q => line[ℝ,v,q] ≠ line[ℝ,v,p] ∧
          line[ℝ,w,q] ≠ line[ℝ,w,p])) (Q.filter (fun q => line[ℝ,v,q] = line[ℝ,v,p]))
      omega

end OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H2

open OMA.P_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2_H2 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 := by
  intro T Q v w hT hQT
  exact greedy_pencils T hT v w Q.card Q le_rfl hQT
