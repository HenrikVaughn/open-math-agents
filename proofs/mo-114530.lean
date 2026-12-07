import OMAStatements.S_mo_114530
import Mathlib

open OMA.S_mo_114530

/-!
The set `{x | ∑ |xᵢ| = 1}` contains `e₀` and `-e₀` but not their midpoint `0`, while the feasible set of a
linear system is convex: if `(e₀, y₁)` and `(-e₀, y₂)` satisfy the constraints, so does `(0, (y₁ + y₂)/2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S h
  have hv : ∑ i, |Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) i| = 1 := by
    simp [Pi.single_apply, apply_ite abs]
  have hm : ∀ v : Fin n → ℝ, ∑ i, |v i| = 1 → v ∈ S.feasibleX := fun v hv => h ▸ hv
  obtain ⟨y₁, a₁, b₁⟩ := hm _ hv
  obtain ⟨y₂, a₂, b₂⟩ := hm (-Pi.single ⟨0, hn⟩ 1) (by simpa using hv)
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(2 : ℝ)⁻¹ • (y₁ + y₂), ?_⟩
    simp only [LinearSystem.Sat, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_neg, Pi.zero_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      at a₂ b₂ ⊢
    exact ⟨fun i => by linarith [a₁ i, a₂ i], fun j => by linarith [b₁ j, b₂ j]⟩
  rw [h] at h0
  simp [AbsSumOne] at h0
