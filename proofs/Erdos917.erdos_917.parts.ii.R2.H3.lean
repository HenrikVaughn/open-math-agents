import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2
import Mathlib

open Filter Asymptotics

namespace OMA.P_Erdos917PartsIIR2H3

theorem h3 : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 := by
  intro hup hlow
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hup (c / 4) (by positivity), hlow (c / 4) (by positivity)] with n h1 h2
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4 by positivity), abs_le]
  constructor <;> nlinarith

end OMA.P_Erdos917PartsIIR2H3

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 :=
  OMA.P_Erdos917PartsIIR2H3.h3
