import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic

open SimpleGraph Filter Set
open scoped SimpleGraph

private theorem alternatePath : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
    ∃ c d : Fin 4, (cycleGraph 4).Adj a c ∧ (cycleGraph 4).Adj c d ∧
      (cycleGraph 4).Adj d b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ b ∧ c ≠ d ∧ c ≠ b ∧ d ≠ b := by
  decide +kernel

/-- Adding an absent edge to an extremal four-cycle-free graph must create a
four-cycle through this edge. The other three edges lie in the original graph. -/
theorem c4Saturation {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hfree : (cycleGraph 4).Free F)
    (hsize : F.edgeSet.ncard = extremalNumber n (cycleGraph 4))
    (u v : Fin n) (huv : u ≠ v) (hnon : ¬ F.Adj u v) :
    1 ≤ ({p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v} :
       Set (Fin n × Fin n)).ncard := by
  classical
  have hc : F.edgeFinset.card = extremalNumber n (cycleGraph 4) := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using hsize
  have hmore : extremalNumber (Fintype.card (Fin n)) (cycleGraph 4) <
      (F ⊔ edge u v).edgeFinset.card := by
    rw [F.card_edgeFinset_sup_edge hnon huv, hc, Fintype.card_fin]
    omega
  obtain ⟨f⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset (G := F ⊔ edge u v) (H := cycleGraph 4) (by
    convert hmore using 1
    congr 2
    exact Subsingleton.elim _ _)
  have hex : ∃ a b : Fin 4, (cycleGraph 4).Adj a b ∧ ¬ F.Adj (f a) (f b) := by
    by_contra! h
    exact hfree ⟨⟨⟨f, fun he => h _ _ he⟩, f.injective⟩⟩
  obtain ⟨a,b,hab,hnot⟩ := hex
  have hnew := ((sup_adj _ _ _ _).mp (f.toHom.map_adj hab)).resolve_left hnot
  have hent := ((edge_adj _ _ _ _).mp hnew).1
  obtain ⟨c,d,hac,hcd,hdb,hac',had',_,hcd',hcb',hdb'⟩ := alternatePath a b hab
  have old' (x y : Fin 4) (hx : (cycleGraph 4).Adj x y)
      (no : ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)) : F.Adj (f x) (f y) := by
    rcases (sup_adj _ _ _ _).mp (f.toHom.map_adj hx) with he | he
    · exact he
    have eqs := ((edge_adj _ _ _ _).mp he).1
    exfalso
    apply no
    rcases hent with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rcases eqs with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
    · exact Or.inl ⟨f.injective (hx'.trans ha.symm), f.injective (hy'.trans hb.symm)⟩
    · exact Or.inr ⟨f.injective (hx'.trans hb.symm), f.injective (hy'.trans ha.symm)⟩
    · exact Or.inr ⟨f.injective (hx'.trans hb.symm), f.injective (hy'.trans ha.symm)⟩
    · exact Or.inl ⟨f.injective (hx'.trans ha.symm), f.injective (hy'.trans hb.symm)⟩
  have eac := old' a c hac (by grind)
  have ecd := old' c d hcd (by grind)
  have edb := old' d b hdb (by grind)
  apply (Set.ncard_pos (s := _)).mpr
  rcases hent with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨(f c,f d), ?_, ecd, ?_⟩
    · exact Eq.subst (motive := fun z => F.Adj z (f c)) ha eac
    · exact Eq.subst (motive := fun z => F.Adj (f d) z) hb edb
  · refine ⟨(f d,f c), ?_, ecd.symm, ?_⟩
    · exact Eq.subst (motive := fun z => F.Adj z (f d)) hb edb.symm
    · exact Eq.subst (motive := fun z => F.Adj (f c) z) ha eac.symm


theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1.H1 := by
  filter_upwards with n
  exact fun F _ hf he u v hne hn => c4Saturation F hf he u v hne hn
