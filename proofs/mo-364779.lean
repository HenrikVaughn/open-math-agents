import OMAStatements.S_mo_364779

namespace OMA.S_mo_364779_Proof

theorem aux (S : Type) (F : Set (ℝ → S)) :
    (∃ T : TopologicalSpace S, ∀ f : ℝ → S,
        f ∈ F ↔ @Continuous ℝ S inferInstance T f) ↔
      ∀ f : ℝ → S, (∀ U : Set S, (∀ g ∈ F, IsOpen (g ⁻¹' U)) →
        IsOpen (f ⁻¹' U)) → f ∈ F := by
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT]
    refine ⟨fun U hU => hf U fun g hg => ?_⟩
    exact ((hT g).1 hg).isOpen_preimage U hU
  · intro h
    letI T : TopologicalSpace S := ⨆ g ∈ F, TopologicalSpace.coinduced g inferInstance
    refine ⟨T, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · rw [continuous_iff_coinduced_le]
      exact le_iSup₂ (f := fun g (_ : g ∈ F) => TopologicalSpace.coinduced g inferInstance) f hf
    · apply h
      intro U hU
      apply hf.isOpen_preimage
      rw [isOpen_iSup_iff]
      intro g
      rw [isOpen_iSup_iff]
      intro hg
      exact hU g hg

end OMA.S_mo_364779_Proof

theorem OMA.solution : type_of% @OMA.S_mo_364779.main :=
  OMA.S_mo_364779_Proof.aux
