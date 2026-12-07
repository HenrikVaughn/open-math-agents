import OMAStatements.S_mo_445547
import Mathlib

/-!
The family is the rows of the Vandermonde matrix of t, whose determinant is nonzero
since t is injective; rows of a matrix with nonzero determinant are linearly independent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.vandermonde t)
    (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
