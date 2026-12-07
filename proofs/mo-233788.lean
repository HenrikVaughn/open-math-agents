import OMAStatements.S_mo_233788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro X K _ _ _ _ ι hι f
  have hc : IsClosed ((Set.range ι)ᶜ) := hι.isOpen_range.isClosed_compl
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hc f
  refine ⟨F, fun ξ => ?_⟩
  have := congrArg (fun g => g ξ) hF
  simpa using this
