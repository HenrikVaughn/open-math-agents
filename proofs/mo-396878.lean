import OMAStatements.S_mo_396878
import Mathlib

open OMA.S_mo_396878 in
theorem OMA.comps (a b c d : ℝ) :
    examplePoly (cplx a b) (cplx c d) = 0 ↔
      ((qmul (qmul qj (cplx c d)) qj).re - (qmul (cplx c d) (cplx a b)).re
          + (qmul (qmul qi (cplx a b)) qi).re + (qmul qk (cplx a b)).re = 0 ∧
       (qmul (qmul qj (cplx c d)) qj).imI - (qmul (cplx c d) (cplx a b)).imI
          + (qmul (qmul qi (cplx a b)) qi).imI + (qmul qk (cplx a b)).imI = 0 ∧
       (qmul (qmul qj (cplx c d)) qj).imJ - (qmul (cplx c d) (cplx a b)).imJ
          + (qmul (qmul qi (cplx a b)) qi).imJ + (qmul qk (cplx a b)).imJ = 0 ∧
       (qmul (qmul qj (cplx c d)) qj).imK - (qmul (cplx c d) (cplx a b)).imK
          + (qmul (qmul qi (cplx a b)) qi).imK + (qmul qk (cplx a b)).imK = 0) := by
  constructor
  · intro h
    exact ⟨congrArg QuaternionAlgebra.re h, congrArg QuaternionAlgebra.imI h,
      congrArg QuaternionAlgebra.imJ h, congrArg QuaternionAlgebra.imK h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact QuaternionAlgebra.ext h1 h2 h3 h4

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  have hm : ∀ x y : OMA.S_mo_396878.H, OMA.S_mo_396878.qmul x y = x*y := by
    intro x y
    ext <;> simp [OMA.S_mo_396878.qmul] <;> ring
  refine ⟨hm, ?_⟩
  intro a b c d
  rw [OMA.comps]
  simp only [OMA.S_mo_396878.qmul, OMA.S_mo_396878.cplx,
      OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    ring_nf at h1 h2 h3 h4
    have hb : b = 0 := by linarith
    have ha : a = 0 := by linarith
    subst ha hb
    ring_nf at h1 h2
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num
