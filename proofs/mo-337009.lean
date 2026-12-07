import OMAStatements.S_mo_337009
import Mathlib

/-! Since `g` is trivial its kernel is everything, so every element of `G` lies in the range of `f`;
the source of `f` is commutative, hence so is `G`. -/

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.1 (hker (MonoidHom.mem_ker.2 (hg x)))
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.1 (hker (MonoidHom.mem_ker.2 (hg y)))
  rw [← map_mul, ← map_mul, mul_comm]
