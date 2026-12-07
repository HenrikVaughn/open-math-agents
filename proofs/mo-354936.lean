import OMAStatements.S_mo_354936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m hp hq hpq A hA P Q vanish
  have mem : ∀ (u : Fin n → ZMod p) (v : Fin m → ZMod q) i (x : A),
      x ∈ OMA.S_mo_354936.choices A u v i ↔ OMA.S_mo_354936.compatible u v i x.val := by
    intro u v i x
    classical
    unfold OMA.S_mo_354936.choices
    simp
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p), fun i => ((d (.inr i)).val : ZMod q), h1, h2, ?_⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    refine ⟨d, d.injective, ?_⟩
    intro i
    rw [mem]
    cases i <;> simp [OMA.S_mo_354936.compatible]
  · rintro ⟨u, v, h1, h2, hall⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective] at hall
    obtain ⟨f, hf, hfm⟩ := hall
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hf, ?_⟩
      simp [hA]
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · have e : (fun i => (((Equiv.ofBijective f hbij) (.inl i)).val : ZMod p)) = u := by
        funext i
        have := (mem u v _ _).1 (hfm (.inl i))
        simpa [OMA.S_mo_354936.compatible] using this
      rw [e]; exact h1
    · have e : (fun i => (((Equiv.ofBijective f hbij) (.inr i)).val : ZMod q)) = v := by
        funext i
        have := (mem u v _ _).1 (hfm (.inr i))
        simpa [OMA.S_mo_354936.compatible] using this
      rw [e]; exact h2
