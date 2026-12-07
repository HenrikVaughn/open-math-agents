import OMAStatements.S_mo_389501
import Mathlib

/-!
Direct computation. With the Cayley-Dickson product, e1 e2 = (k, 0) and (k, 0) e4 = (0, k),
while e2 e4 = (0, j) and e1 (0, j) = (0, j i) = (0, -k). The last coordinates are 1 and -1.
-/

open OMA.S_mo_389501 in
theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  intro e₁ e₂ e₄ h
  have h2 := congrArg (fun p : Q × Q => p.2.2.2.2) h
  norm_num [e₁, e₂, e₄, om, qmul, qc, qa, qs] at h2
