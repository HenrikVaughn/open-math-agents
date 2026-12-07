import OMAStatements.S_mo_393270
import Mathlib

/-!
Both integrands vanish pointwise (sinh 0 = 0 in the first, sin 0 = 0 in the second),
so both integrals are the integral of zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393270.main := by
  intro s c
  simp
