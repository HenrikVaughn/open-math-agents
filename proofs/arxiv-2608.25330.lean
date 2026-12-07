import OMAStatements.S_arxiv_2608_25330
import Mathlib

open Matrix

theorem OMA.blockdet (d : ℕ) (β g : ℝ) (x : Fin d → ℝ) :
    (fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1)
      (of fun _ j => -(β - 1) * x j)
      (of fun i _ => -(β - 1) * x i)
      (of fun i j => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).det
      = (β - 1) * (-g) ^ d := by
  have h : (fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1)
      (of fun _ j => -(β - 1) * x j)
      (of fun i _ => -(β - 1) * x i)
      (of fun i j => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j))
      = fromBlocks (1 : Matrix Unit Unit ℝ) 0 (of fun i (_ : Unit) => -x i) (1 : Matrix (Fin d) (Fin d) ℝ) *
        fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1) (of fun _ j => -(β - 1) * x j) 0 ((-g) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [fromBlocks_multiply]
    congr 1
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp [Matrix.mul_apply]; ring
    · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]; ring
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul, det_one, det_one,
    Matrix.det_unique]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d _hd β x₁ x hg
  unfold OMA.S_arxiv_2608_25330.hessianEntries
  generalize OMA.S_arxiv_2608_25330.parabolicHeight x₁ x = g at hg ⊢
  rw [det_smul, OMA.blockdet]
  have hc : Fintype.card (Unit ⊕ Fin d) = d + 1 := by simp; ring
  rw [hc, mul_pow, neg_pow, ← Real.rpow_natCast (g ^ (β - 2)), ← Real.rpow_mul hg.le,
    ← Real.rpow_natCast g d]
  have he : ((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1 = (β - 2) * ((d + 1 : ℕ) : ℝ) + (d : ℝ) := by
    push_cast; ring
  rw [he, Real.rpow_add hg]
  ring
