import OMAStatements.S_mo_404084
import Mathlib

/-! Krull's intersection theorem for Noetherian local rings, applied to the maximal ideal (a proper
ideal). -/

theorem OMA.solution : type_of% @OMA.S_mo_404084.main := by
  intro R _ _ _
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
    (h := (IsLocalRing.maximalIdeal.isMaximal R).ne_top)
