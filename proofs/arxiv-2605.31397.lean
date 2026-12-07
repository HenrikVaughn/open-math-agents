import OMAStatements.S_arxiv_2605_31397
import Mathlib

open OMA.S_arxiv_2605_31397 in
theorem OMA.key (c d v s t : ℝ) :
    timedRotation v (surface c d (s, t)) = surface c (-d) (-s, -(t + v)) := by
  have h1 : -s + -(t + v) = -((s + t) + v) := by ring
  simp only [surface, timedRotation, h1, Real.cosh_neg, Real.sinh_neg, Real.cosh_add,
    Real.sinh_add, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

open OMA.S_arxiv_2605_31397 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_31397.main := by
  intro c d v
  ext q
  constructor
  · rintro ⟨_, ⟨⟨s, t⟩, rfl⟩, rfl⟩
    exact ⟨(-s, -(t + v)), (OMA.key c d v s t).symm⟩
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨surface c d (-s, -t - v), ⟨(-s, -t - v), rfl⟩, ?_⟩
    rw [OMA.key]
    congr 1
    ext <;> simp
