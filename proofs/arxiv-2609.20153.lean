import OMAStatements.S_arxiv_2609_20153
import Mathlib

open OMA.S_arxiv_2609_20153

namespace OMA.P2609

lemma hall : ∀ x : ZMod 2 × ZMod 2, x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by
  decide

lemma huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  decide

lemma hneg : ∀ x : ZMod 2 × ZMod 2, -x = x := by decide

lemma cTC : counts qTC = (3, 1, 0) := by
  classical
  have h1 : (Finset.univ.filter fun x => qTC x = 1) = {(0, 0), (1, 0), (0, 1)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTC, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h2 : (Finset.univ.filter fun x => qTC x = -1) = {(1, 1)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTC, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h3 : (Finset.univ.filter fun x => qTC x = Complex.I ∨ qTC x = -Complex.I) = ∅ := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTC, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  unfold counts
  convert_to ((Finset.univ.filter fun x => qTC x = 1).card, (Finset.univ.filter fun x => qTC x = -1).card,
    (Finset.univ.filter fun x => qTC x = Complex.I ∨ qTC x = -Complex.I).card) = (3, 1, 0)
  rw [h1, h2, h3]; rfl

lemma cDS : counts qDS = (2, 0, 2) := by
  classical
  have h1 : (Finset.univ.filter fun x => qDS x = 1) = {(0, 0), (1, 1)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qDS, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h2 : (Finset.univ.filter fun x => qDS x = -1) = ∅ := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qDS, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h3 : (Finset.univ.filter fun x => qDS x = Complex.I ∨ qDS x = -Complex.I) = {(1, 0), (0, 1)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qDS, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  unfold counts
  convert_to ((Finset.univ.filter fun x => qDS x = 1).card, (Finset.univ.filter fun x => qDS x = -1).card,
    (Finset.univ.filter fun x => qDS x = Complex.I ∨ qDS x = -Complex.I).card) = (2, 0, 2)
  rw [h1, h2, h3]; rfl

lemma cTF : counts qTF = (1, 3, 0) := by
  classical
  have h1 : (Finset.univ.filter fun x => qTF x = 1) = {(0, 0)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTF, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h2 : (Finset.univ.filter fun x => qTF x = -1) = {(1, 0), (0, 1), (1, 1)} := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTF, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  have h3 : (Finset.univ.filter fun x => qTF x = Complex.I ∨ qTF x = -Complex.I) = ∅ := by
    ext x; rcases hall x with rfl | rfl | rfl | rfl <;> simp [qTF, Prod.ext_iff] <;> norm_num [Complex.ext_iff]
  unfold counts
  convert_to ((Finset.univ.filter fun x => qTF x = 1).card, (Finset.univ.filter fun x => qTF x = -1).card,
    (Finset.univ.filter fun x => qTF x = Complex.I ∨ qTF x = -Complex.I).card) = (1, 3, 0)
  rw [h1, h2, h3]; rfl

end OMA.P2609

open OMA.P2609

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20153.main := by
  classical
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, cTC⟩, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, cDS⟩, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, cTF⟩⟩
  all_goals first
    | (simp [qTC, qDS, qTF, Prod.ext_iff]; done)
    | (intro x; rw [hneg x]; done)
    | (intro x y z
       rcases hall x with rfl | rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl | rfl <;>
         rcases hall z with rfl | rfl | rfl | rfl <;>
         simp [bil, qTC, qDS, qTF, Prod.ext_iff, show (1 : ZMod 2) + 1 = 0 from rfl]
       done)
    | (intro x hx
       rcases hall x with rfl | rfl | rfl | rfl
       · exact absurd rfl hx
       all_goals first
         | (refine ⟨(1, 0), ?_⟩
            simp [bil, qTC, qDS, qTF, Prod.ext_iff, show (1 : ZMod 2) + 1 = 0 from rfl] <;>
              norm_num [Complex.ext_iff]
            done)
         | (refine ⟨(0, 1), ?_⟩
            simp [bil, qTC, qDS, qTF, Prod.ext_iff, show (1 : ZMod 2) + 1 = 0 from rfl] <;>
              norm_num [Complex.ext_iff]
            done)
         | (refine ⟨(1, 1), ?_⟩
            simp [bil, qTC, qDS, qTF, Prod.ext_iff, show (1 : ZMod 2) + 1 = 0 from rfl] <;>
              norm_num [Complex.ext_iff]
            done)
       done)
    | (rw [huniv]; simp [qTC, qDS, qTF, Prod.ext_iff]; norm_num; done)
    | (simp only [counts]
       rw [huniv]
       simp [Finset.filter_insert, Finset.filter_singleton, qTC, qDS, qTF, Prod.ext_iff,
         Complex.ext_iff]
       done)
    | skip
