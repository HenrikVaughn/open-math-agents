import OMAStatements.S_mo_207749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207749.main := by
  refine ⟨fun α _ => IsEmpty α ∨ (∃ t : α, ∀ x, x ≤ t) ∨ (∃ t : α, ∀ x, t ≤ x) ∨
      ∃ S : Set α, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, ¬ x ≤ y ∧ ¬ y ≤ x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ h; exact Or.inl h
  · intro α β _ _ e h
    rcases h with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨S, ⟨s, hs⟩, ⟨u, hu⟩, hS⟩
    · exact Or.inl e.symm.isEmpty
    · refine Or.inr (Or.inl ⟨e t, fun x => ?_⟩)
      simpa using e.monotone (ht (e.symm x))
    · refine Or.inr (Or.inr (Or.inl ⟨e t, fun x => ?_⟩))
      simpa using e.monotone (ht (e.symm x))
    · refine Or.inr (Or.inr (Or.inr ⟨e.symm ⁻¹' S, ⟨e s, by simpa using hs⟩,
        ⟨e u, by simpa using hu⟩, fun x hx y hy => ?_⟩))
      have := hS _ hx _ hy
      simpa using this
  · intro α β _ _ hα hβ
    rcases isEmpty_or_nonempty α with hae | hne
    · rcases hβ with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨S, ⟨s, hs⟩, ⟨u, hu⟩, hS⟩
      · exact Or.inl inferInstance
      · refine Or.inr (Or.inl ⟨Sum.inr t, fun x => ?_⟩)
        rcases x with x | x
        · exact isEmptyElim x
        · exact Sum.inr_le_inr_iff.mpr (ht x)
      · refine Or.inr (Or.inr (Or.inl ⟨Sum.inr t, fun x => ?_⟩))
        rcases x with x | x
        · exact isEmptyElim x
        · exact Sum.inr_le_inr_iff.mpr (ht x)
      · refine Or.inr (Or.inr (Or.inr ⟨Sum.inr '' S, ⟨Sum.inr s, s, hs, rfl⟩,
          ⟨Sum.inr u, by simpa using hu⟩, fun x hx y hy => ?_⟩))
        obtain ⟨x, hx, rfl⟩ := hx
        rcases y with y | y
        · exact isEmptyElim y
        · have hy' : y ∉ S := fun h => hy ⟨y, h, rfl⟩
          simpa using hS x hx y hy'
    obtain ⟨a0⟩ := hne
    rcases isEmpty_or_nonempty β with hbe | hnb
    · rcases hα with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨S, ⟨s, hs⟩, ⟨u, hu⟩, hS⟩
      · exact isEmptyElim a0
      · refine Or.inr (Or.inl ⟨Sum.inl t, fun x => ?_⟩)
        rcases x with x | x
        · exact Sum.inl_le_inl_iff.mpr (ht x)
        · exact isEmptyElim x
      · refine Or.inr (Or.inr (Or.inl ⟨Sum.inl t, fun x => ?_⟩))
        rcases x with x | x
        · exact Sum.inl_le_inl_iff.mpr (ht x)
        · exact isEmptyElim x
      · refine Or.inr (Or.inr (Or.inr ⟨Sum.inl '' S, ⟨Sum.inl s, s, hs, rfl⟩,
          ⟨Sum.inl u, by simpa using hu⟩, fun x hx y hy => ?_⟩))
        obtain ⟨x, hx, rfl⟩ := hx
        rcases y with y | y
        · have hy' : y ∉ S := fun h => hy ⟨y, h, rfl⟩
          simpa using hS x hx y hy'
        · exact isEmptyElim y
    obtain ⟨b0⟩ := hnb
    refine Or.inr (Or.inr (Or.inr ⟨Set.range Sum.inl, ⟨Sum.inl a0, a0, rfl⟩,
      ⟨Sum.inr b0, by simp⟩, fun x hx y hy => ?_⟩))
    obtain ⟨x, rfl⟩ := hx
    rcases y with y | y
    · exact absurd ⟨y, rfl⟩ hy
    · simp
  · intro α _ _
    exact Or.inr (Or.inl ⟨⊤, fun x => le_top⟩)
  · intro α _ _
    exact Or.inr (Or.inr (Or.inl ⟨⊥, fun x => bot_le⟩))
  · intro α _ a b c d hab hac had hbc hbd hcd hcov hle h
    rcases h with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨S, ⟨s, hs⟩, ⟨u, hu⟩, hS⟩
    · exact h.false a
    · have h1 := (hle c t).mp (ht c)
      have h2 := (hle d t).mp (ht d)
      rcases h1 with h1 | ⟨h1 | h1, -⟩ <;> rcases h2 with h2 | ⟨h2 | h2, -⟩ <;> simp_all
    · have h1 := (hle t a).mp (ht a)
      have h2 := (hle t b).mp (ht b)
      rcases h1 with h1 | ⟨-, h1 | h1⟩ <;> rcases h2 with h2 | ⟨-, h2 | h2⟩ <;> simp_all
    · have key : ∀ x y : α, x ≤ y → (x ∈ S ↔ y ∈ S) := by
        intro x y hxy
        constructor
        · intro hx; by_contra hy; exact (hS x hx y hy).1 hxy
        · intro hy; by_contra hx; exact (hS y hy x hx).2 hxy
      have ha := key a c ((hle a c).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
      have hb := key b c ((hle b c).mpr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
      have hd := key a d ((hle a d).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
      have all : ∀ x, x ∈ S ↔ c ∈ S := by
        intro x
        rcases hcov x with rfl | rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact Iff.rfl
        · exact hd.symm.trans ha
      exact hu ((all u).mpr ((all s).mp hs))
  · intro α _ a b c d hab hac had hbc hbd hcd hcov hle h
    rcases h with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨S, ⟨s, hs⟩, ⟨u, hu⟩, hS⟩
    · exact h.false a
    · have h1 := (hle a t).mp (ht a)
      have h2 := (hle d t).mp (ht d)
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp_all
    · have h1 := (hle t a).mp (ht a)
      have h2 := (hle t d).mp (ht d)
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp_all
    · have key : ∀ x y : α, x ≤ y → (x ∈ S ↔ y ∈ S) := by
        intro x y hxy
        constructor
        · intro hx; by_contra hy; exact (hS x hx y hy).1 hxy
        · intro hy; by_contra hx; exact (hS y hy x hx).2 hxy
      have ha := key a b ((hle a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hc := key c b ((hle c b).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hd := key c d ((hle c d).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      have all : ∀ x, x ∈ S ↔ b ∈ S := by
        intro x
        rcases hcov x with rfl | rfl | rfl | rfl
        · exact ha
        · exact Iff.rfl
        · exact hc
        · exact hd.symm.trans hc
      exact hu ((all u).mpr ((all s).mp hs))
