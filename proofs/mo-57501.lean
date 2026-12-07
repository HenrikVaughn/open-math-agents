import OMAStatements.S_mo_57501
import Mathlib

open OMA.S_mo_57501 in
theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, -, h3⟩
  simp only [one_mul] at h3
  subst h3
  have e := congrArg QuaternionAlgebra.re h1
  have a1 : qi.re = 0 := rfl
  have a2 : qi.imI = 1 := rfl
  have a3 : qi.imJ = 0 := rfl
  have a4 : qi.imK = 0 := rfl
  have b1 : qj.re = 0 := rfl
  have b2 : qj.imI = 0 := rfl
  have b3 : qj.imJ = 1 := rfl
  have b4 : qj.imK = 0 := rfl
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    a1, a2, a3, a4, b1, b2, b3, b4] at e
  norm_num at e
