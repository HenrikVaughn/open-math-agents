import OMAStatements.S_oeis_a160480

open OMA.S_oeis_a160480

theorem OMA.solution : type_of% @OMA.S_oeis_a160480.main := by
  intro r hlo hhi
  interval_cases r <;> decide
