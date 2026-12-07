import OMAStatements.S_mo_239959
import Mathlib

/-!
A finite computation: the products and images are explicit finite sets of
integers, so the two counts are checked by the kernel, and 6/4 = 3/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩
