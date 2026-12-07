import OMAStatements.S_mo_336468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336468.main := by
  intro K _ W _ C
  exact WeierstrassCurve.variableChange_j W C
