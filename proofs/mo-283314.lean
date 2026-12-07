import OMAStatements.S_mo_283314
import Mathlib

/-!
The derivative of fp - w f at t is fpp - (w' f + w fp) by the product rule; the identity is then
a ring computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  exact ⟨fpp - (wp * f t + w t * fp t), hfp.sub (hw.mul hf), by ring⟩
