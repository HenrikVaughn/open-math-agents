import OMAStatements.S_arxiv_1902_09203
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Sign

/-!
The compact polynomial family has only one singular fast root at its central
parameter. Positive constant rescaling preserves all global parameterized
factorizations. Direct differentiation of the printed W gives 24s² − 6s,
so one representative has exactly one listed subtype while another has none.
This contradicts the published characterization of codimension one. The
geometric mechanism itself is a cusp tangency. The PR also gives a separate
proof that the explicit family realizes the minimum codimension one.
-/

namespace OMA.S_arxiv_1902_09203

namespace Jets

open scoped ContDiff
noncomputable section

def G (s a : ℝ) : Field := fun p =>
  s * (p.2.2 - (p.1 + p.2.1) ^ 3 - (p.2.1 ^ 2 + a) * (p.1 + p.2.1))

theorem G_smooth (s a : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (G s a) := by
  unfold G
  fun_prop

theorem G_unfolding_smooth (s : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun q : P × ℝ => G s q.2 q.1) := by
  unfold G
  fun_prop

theorem G_scale (s a : ℝ) (p : P) : G s a p = s * G 1 a p := by simp [G]

theorem critical_graph {s : ℝ} (hs : 0 < s) (a : ℝ) (p : P) :
    G s a p = 0 ↔ p.2.2 = (p.1 + p.2.1) ^ 3 + (p.2.1 ^ 2 + a) * (p.1 + p.2.1) := by
  simp only [G, mul_eq_zero, hs.ne', false_or]
  constructor <;> intro h <;> linarith

theorem dx_G (s a : ℝ) (p : P) :
    dx (G s a) p = -s * (3 * (p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + a) := by
  unfold dx G
  dsimp only
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
      deriv_const, deriv_id'', Nat.cast_ofNat]
  all_goals ring

theorem parameter_deriv_dx (s a : ℝ) (p : P) :
    deriv (fun b => dx (G s b) p) a = -s := by
  simp only [dx_G]
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_const_add_id, deriv_const]
  all_goals ring

theorem du_G (s a : ℝ) (p : P) :
    du (G s a) p =
      -s * (3 * (p.1 + p.2.1) ^ 2 + 2 * p.2.1 * (p.1 + p.2.1) + p.2.1 ^ 2 + a) := by
  unfold du G
  dsimp only
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
      deriv_const_add_id, deriv_const, deriv_id'', Nat.cast_ofNat]
  all_goals ring

theorem dv_G (s a : ℝ) (p : P) : dv (G s a) p = s := by
  unfold dv G
  dsimp only
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
      deriv_const, deriv_id'', Nat.cast_ofNat]
  all_goals ring

theorem dxx_G (s a : ℝ) (p : P) :
    dx (dx (G s a)) p = -6 * s * (p.1 + p.2.1) := by
  rw [dx]
  simp only [dx_G]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_const,
      deriv_id'', Nat.cast_ofNat]
  all_goals ring

theorem dxxx_G (s a : ℝ) (p : P) : dx (dx (dx (G s a))) p = -6 * s := by
  rw [dx]
  simp only [dxx_G]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_const, deriv_id'']
  all_goals ring

theorem dux_G (s a : ℝ) (p : P) :
    du (dx (G s a)) p = -s * (6 * (p.1 + p.2.1) + 2 * p.2.1) := by
  rw [du]
  simp only [dx_G]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_const_add_id,
      deriv_const, deriv_id'', Nat.cast_ofNat]
  all_goals ring

theorem dvx_G (s a : ℝ) (p : P) : dv (dx (G s a)) p = 0 := by
  rw [dv]
  simp [dx_G]

theorem duux_G (s a : ℝ) (p : P) : du (du (dx (G s a))) p = -8 * s := by
  rw [du]
  simp only [dux_G]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_const_mul_id, deriv_const_add_id,
      deriv_const]
  all_goals ring

theorem duxx_G (s a : ℝ) (p : P) : du (dx (dx (G s a))) p = -6 * s := by
  rw [du]
  simp only [dxx_G]
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_const_add_id, deriv_const]
  all_goals ring

theorem dvxx_G (s a : ℝ) (p : P) : dv (dx (dx (G s a))) p = 0 := by
  rw [dv]
  simp [dxx_G]

theorem gradY_G_ne_zero {s : ℝ} (hs : 0 < s) (a : ℝ) (p : P) : gradY (G s a) p ≠ 0 := by
  intro h
  have := congrArg Prod.snd h
  simp [gradY, dv_G, hs.ne'] at this

theorem cusp_transversality (s a : ℝ) (p : P) :
    dot (perp (gradY (G s a) p)) (gradY (dx (G s a)) p) =
      s ^ 2 * (6 * (p.1 + p.2.1) + 2 * p.2.1) := by
  simp only [dot, perp, gradY, dv_G, dux_G, dvx_G]
  ring

theorem unitPerp_G_zero {s : ℝ} (hs : 0 < s) : unitPerp (G s 0) 0 = (-1, 0) := by
  simp [unitPerp, perp, gradY, dot, du_G, dv_G, Real.sqrt_mul_self (le_of_lt hs), hs.ne']

theorem publishedW_G {s : ℝ} (hs : 0 < s) :
    publishedW (G s 0) 0 = 24 * s ^ 2 - 6 * s := by
  simp [publishedW, slowHessAlong, gradY, dot, unitPerp_G_zero hs,
    dxxx_G, duux_G, duxx_G]
  ring

theorem publishedW_three_scales :
    publishedW (G 1 0) 0 = 18 ∧ publishedW (G (1 / 4) 0) 0 = 0 ∧
      publishedW (G (1 / 8) 0) 0 = -(3 / 8) := by
  norm_num [publishedW_G (s := 1) (by norm_num),
    publishedW_G (s := 1 / 4) (by norm_num), publishedW_G (s := 1 / 8) (by norm_num)]

/-- At the singular point the graph `g = 0` uses coordinates `(x,u)`.
Since `g_x` is independent of `v`, this is the Hessian determinant of its restriction. -/
theorem restricted_hessian_det {s : ℝ} (hs : 0 < s) :
    let f := G s 0
    let D := dx (dx (dx f)) 0 * du (du (dx f)) 0 - (du (dx (dx f)) 0) ^ 2
    D = 12 * s ^ 2 ∧ 0 < D := by
  dsimp only
  rw [dxxx_G, duux_G, duxx_G]
  constructor
  · ring
  · nlinarith [sq_pos_of_pos hs]

/-- Exact equations for the fold locus in the coordinates `z=x+u` and `u`. -/
theorem fold_iff {s : ℝ} (hs : 0 < s) (a : ℝ) (p : P) :
    Fold (G s a) p ↔
      3 * (p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 = -a ∧
      p.2.2 = -2 * (p.1 + p.2.1) ^ 3 := by
  rcases p with ⟨x, u, v⟩
  simp only [Fold, dx_G, G, mul_eq_zero, neg_eq_zero, hs.ne', false_or]
  constructor
  · rintro ⟨hg, hx⟩
    have e : u ^ 2 + a = -3 * (x + u) ^ 2 := by linarith
    rw [e] at hg
    exact ⟨by linarith, by linear_combination hg⟩
  · rintro ⟨hx, hv⟩
    have e : u ^ 2 + a = -3 * (x + u) ^ 2 := by linarith
    rw [e, hv]
    exact ⟨by ring, by linarith⟩

/-- On the negative side this is the ellipse with semiaxes `sqrt(-a/3)` and
`sqrt(-a)`, embedded in the critical surface. The coordinates of the inverse
on the image are `(x+u,u)`. -/
theorem fold_locus_image {s : ℝ} (hs : 0 < s) (a : ℝ) :
    {p : P | Fold (G s a) p} =
    (fun q : Slow => (q.1 - q.2, q.2, -2 * q.1 ^ 3)) ''
      {q : Slow | 3 * q.1 ^ 2 + q.2 ^ 2 = -a} := by
  ext p
  constructor
  · intro hf
    obtain ⟨he, hv⟩ := (fold_iff hs _ _).mp hf
    refine ⟨(p.1 + p.2.1, p.2.1), he, ?_⟩
    rcases p with ⟨x, u, v⟩
    dsimp only at hv ⊢
    simp [hv]
  · rintro ⟨⟨z,u⟩, h, rfl⟩
    change 3 * z ^ 2 + u ^ 2 = -a at h
    apply (fold_iff hs _ _).mpr
    simpa using h

/-- A singular fast fibre contains only its double root and the indicated third root.
At a cusp the formula gives the same root twice. -/
theorem folded_fibre_factorization {s a x : ℝ} (hs : 0 < s) {y : Slow}
    (hf : Fold (G s a) (x, y)) (t : ℝ) :
    G s a (t, y) = -s * (t - x) ^ 2 * (t + 2 * x + 3 * y.1) := by
  obtain ⟨he, hv⟩ := (fold_iff hs _ _).mp hf
  dsimp only at he hv
  have h : y.1 ^ 2 + a = -3 * (x + y.1) ^ 2 := by linarith
  unfold G
  dsimp only
  rw [hv, h]
  ring

theorem roots_in_folded_fibre {s a x : ℝ} (hs : 0 < s) {y : Slow}
    (hf : Fold (G s a) (x, y)) (t : ℝ) :
    G s a (t, y) = 0 ↔ t = x ∨ t = -2 * x - 3 * y.1 := by
  rw [folded_fibre_factorization hs hf]
  simp only [mul_eq_zero, neg_eq_zero, hs.ne', false_or, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem fold_zero_iff {s : ℝ} (hs : 0 < s) (p : P) : Fold (G s 0) p ↔ p = 0 := by
  rw [fold_iff hs]
  constructor
  · rcases p with ⟨x, u, v⟩
    rintro ⟨he, hv⟩
    change 3 * (x + u) ^ 2 + u ^ 2 = -(0 : ℝ) at he
    have hu : u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x + u), sq_nonneg u])
    have hz : x + u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x + u), sq_nonneg u])
    have hx : x = 0 := by linarith
    subst x
    subst u
    simpa using hv
  · rintro rfl
    norm_num

theorem central_singular_fibre {s : ℝ} (hs : 0 < s) (y : Slow) :
    (∃ x, Fold (G s 0) (x, y)) ↔ y = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact congrArg Prod.snd ((fold_zero_iff hs _).mp hx)
  · rintro rfl
    exact ⟨0, (fold_zero_iff hs _).mpr rfl⟩

theorem central_origin_root {s : ℝ} (hs : 0 < s) (x : ℝ) :
    G s 0 (x, 0) = 0 ↔ x = 0 := by simp [G, hs.ne']

theorem origin_jet {s : ℝ} (hs : 0 < s) :
    Fold (G s 0) 0 ∧ dx (dx (G s 0)) 0 = 0 ∧ dx (dx (dx (G s 0))) 0 < 0 ∧
    gradY (G s 0) 0 ≠ 0 ∧
    dot (perp (gradY (G s 0) 0)) (gradY (dx (G s 0)) 0) = 0 := by
  refine ⟨(fold_zero_iff hs _).mpr rfl, ?_, ?_, gradY_G_ne_zero hs _ _, ?_⟩
  · simp [dxx_G]
  · rw [dxxx_G]
    linarith
  · simp [cusp_transversality]

theorem no_folds_positive {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (p : P) :
    ¬ Fold (G s a) p := by
  intro h
  obtain ⟨he, _⟩ := (fold_iff hs a p).mp h
  nlinarith [sq_nonneg (p.1 + p.2.1), sq_nonneg p.2.1]

/-- No two folds in the entire unfolding share a slow coordinate. -/
theorem cofold_unique {s : ℝ} (hs : 0 < s) {a x x' : ℝ} {y : Slow}
    (hx : Fold (G s a) (x, y)) (hx' : Fold (G s a) (x', y)) : x = x' := by
  have h₁ := ((fold_iff hs _ _).mp hx).2
  have h₂ := ((fold_iff hs _ _).mp hx').2
  dsimp only at h₁ h₂
  have hpow : (x + y.1) ^ 3 = (x' + y.1) ^ 3 := by linarith
  exact add_right_cancel ((Odd.pow_inj (by decide : Odd 3)).mp hpow)

private theorem coords_of_disk {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 1) :
    -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (u + 1), sq_nonneg v]
  constructor
  · nlinarith [sq_nonneg (u - 1), sq_nonneg v]
  constructor
  · nlinarith [sq_nonneg (v + 1), sq_nonneg u]
  · nlinarith [sq_nonneg (v - 1), sq_nonneg u]

theorem fastBoundary_G {s a : ℝ} (hs : 0 < s) (ha : -(1 / 4 : ℝ) ≤ a)
    (y : Slow) (hy : y.1 ^ 2 + y.2 ^ 2 ≤ 1) :
    0 < G s a (-4, y) ∧ G s a (4, y) < 0 := by
  rcases y with ⟨u, v⟩
  dsimp only at hy
  obtain ⟨hul, huu, hvl, hvu⟩ := coords_of_disk hy
  have hl : -4 + u ≤ -3 := by linarith
  have hr : 3 ≤ 4 + u := by linarith
  have hb₁ : 8 ≤ (-4 + u) ^ 2 + (u ^ 2 + a) := by
    nlinarith [sq_nonneg ((-4 + u) + 3), sq_nonneg u]
  have hb₂ : 8 ≤ (4 + u) ^ 2 + (u ^ 2 + a) := by
    nlinarith [sq_nonneg ((4 + u) - 3), sq_nonneg u]
  constructor
  · apply mul_pos hs
    change 0 < v - (-4 + u) ^ 3 - (u ^ 2 + a) * (-4 + u)
    nlinarith only [hl, hvl, mul_le_mul_of_nonpos_left hb₁ (by linarith : -4 + u ≤ 0)]
  · apply mul_neg_of_pos_of_neg hs
    change v - (4 + u) ^ 3 - (u ^ 2 + a) * (4 + u) < 0
    nlinarith only [hr, hvu, mul_le_mul_of_nonneg_left hb₂ (by linarith : 0 ≤ 4 + u)]

/-- For every parameter near zero the complete ambient fold locus lies in the interior
of the chosen compact product. The displayed lower bound alone suffices. -/
theorem folds_interior {s a : ℝ} (hs : 0 < s) (ha : -(1 / 4 : ℝ) ≤ a)
    {p : P} (hf : Fold (G s a) p) :
    -4 < p.1 ∧ p.1 < 4 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := by
  rcases p with ⟨x, u, v⟩
  obtain ⟨he, hv⟩ := (fold_iff hs _ _).mp hf
  dsimp only at he hv ⊢
  set z := x + u with hz
  change 3 * z ^ 2 + u ^ 2 = -a at he
  change v = -2 * z ^ 3 at hv
  have hd : z ^ 2 + u ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
  obtain ⟨hzl, hzu, hul, huu⟩ := coords_of_disk hd
  have hzz : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hb : (z ^ 2) ^ 2 ≤ z ^ 2 :=
    by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hzz)]
  have hc : (z ^ 2) ^ 3 ≤ z ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg z), hb]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hv]
  nlinarith only [hc, he, ha, sq_nonneg u]

theorem slowBoundary_G {s a : ℝ} (hs : 0 < s) (ha : -(1 / 4 : ℝ) ≤ a)
    (p : P) (hy : p.2.1 ^ 2 + p.2.2 ^ 2 = 1) (hg : G s a p = 0) :
    dx (G s a) p ≠ 0 := by
  intro hx
  have hi := (folds_interior hs ha (p := p) ⟨hg, hx⟩).2.2
  linarith

def cuspPoint (u : ℝ) : P := (-u, u, 0)

/-- In the full unfolding these equations specify every root of fast multiplicity
at least three, including the exceptional point of the zero slice. -/
theorem cubic_iff {s : ℝ} (hs : 0 < s) (a : ℝ) (p : P) :
    Fold (G s a) p ∧ dx (dx (G s a)) p = 0 ↔
      ∃ u : ℝ, u ^ 2 = -a ∧ p = cuspPoint u := by
  rcases p with ⟨x, u, v⟩
  constructor
  · rintro ⟨hf, hx⟩
    obtain ⟨he, hv⟩ := (fold_iff hs _ _).mp hf
    rw [dxx_G] at hx
    dsimp only at he hv hx
    have hz : x + u = 0 :=
      (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hs.ne')
    have hu : u ^ 2 = -a := by simpa [hz] using he
    have hx' : x = -u := by linarith
    have hv' : v = 0 := by simpa [hz] using hv
    exact ⟨u, hu, by simp [cuspPoint, hx', hv']⟩
  · rintro ⟨w, hw, h⟩
    rw [h, dxx_G, fold_iff hs]
    simp [cuspPoint, hw]

theorem ordinary_iff_cubic_negative {s a : ℝ} (hs : 0 < s) (ha : a < 0) (p : P) :
    OrdinaryCusp (G s a) p ↔ Fold (G s a) p ∧ dx (dx (G s a)) p = 0 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro h
    obtain ⟨u, hu, rfl⟩ := (cubic_iff hs _ _).mp h
    refine ⟨h.1, h.2, ?_, ?_⟩
    · rw [dxxx_G]
      exact mul_ne_zero (by norm_num) hs.ne'
    · have hune : u ≠ 0 := by
        rintro rfl
        norm_num at hu
        linarith
      rw [cusp_transversality]
      simp [cuspPoint, hs.ne', hune]

theorem negative_ordinary_cusps {s a : ℝ} (hs : 0 < s) (ha : a < 0) (p : P) :
    OrdinaryCusp (G s a) p ↔
      p = cuspPoint (Real.sqrt (-a)) ∨ p = cuspPoint (-Real.sqrt (-a)) := by
  rw [ordinary_iff_cubic_negative hs ha, cubic_iff hs]
  have hr := Real.sq_sqrt (le_of_lt (neg_pos.mpr ha))
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : (u - Real.sqrt (-a)) * (u + Real.sqrt (-a)) = 0 := by nlinarith only [hu, hr]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (congrArg cuspPoint (by linarith))
    · exact Or.inr (congrArg cuspPoint (by linarith))
  · rintro (rfl | rfl)
    · exact ⟨_, hr, rfl⟩
    · exact ⟨_, by simpa only [neg_sq] using hr, rfl⟩

theorem negative_cusps_distinct {a : ℝ} (ha : a < 0) :
    cuspPoint (Real.sqrt (-a)) ≠ cuspPoint (-Real.sqrt (-a)) := by
  intro h
  have hu := congrArg (fun p : P => p.2.1) h
  dsimp [cuspPoint] at hu
  linarith [Real.sqrt_pos.2 (neg_pos.mpr ha)]

/-- Every other fold is quadratic on the negative side. -/
theorem remaining_folds_quadratic {s a : ℝ} (hs : 0 < s) (ha : a < 0)
    {p : P} (h : Fold (G s a) p) (h₁ : p ≠ cuspPoint (Real.sqrt (-a)))
    (h₂ : p ≠ cuspPoint (-Real.sqrt (-a))) : dx (dx (G s a)) p ≠ 0 := by
  intro hx
  have hc := (ordinary_iff_cubic_negative hs ha p).mpr ⟨h, hx⟩
  exact ((negative_ordinary_cusps hs ha p).mp hc).elim h₁ h₂

/-- At a nonnegative parameter the cubic is strictly decreasing on every fast fibre. -/
theorem fast_strictAnti {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (y : Slow) :
    StrictAnti (fun x : ℝ => G s a (x, y)) := by
  intro x x' hxx
  have hz := add_lt_add_right hxx y.1
  have hcube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)) hz
  have hlin := mul_le_mul_of_nonneg_left hz.le (add_nonneg (sq_nonneg y.1) ha)
  apply mul_lt_mul_of_pos_left _ hs
  dsimp only
  linarith

/-- Each slow coordinate in the disk has exactly one fast root in the interval on
the central and positive sides. Its simplicity fails only at the central origin. -/
theorem unique_fast_root {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (y : Slow) (hy : y.1 ^ 2 + y.2 ^ 2 ≤ 1) :
    ∃! x : ℝ, x ∈ Set.Icc (-4 : ℝ) 4 ∧ G s a (x, y) = 0 := by
  have hb := fastBoundary_G (a := a) hs (by linarith) y hy
  have hcon : Continuous (fun x : ℝ => G s a (x, y)) := by unfold G; fun_prop
  obtain ⟨x, hx, hzero⟩ :=
    intermediate_value_Icc' (f := fun x : ℝ => G s a (x, y)) (by norm_num : (-4 : ℝ) ≤ 4)
      hcon.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hb.2.le, hb.1.le⟩)
  refine ⟨x, ⟨hx, hzero⟩, ?_⟩
  intro x' hx'
  exact (fast_strictAnti hs ha y).injective (hx'.2.trans hzero.symm)

end
end Jets

namespace Classification

open Set Filter
open scoped Topology ContDiff
noncomputable section

def scale {E : Type*} (a : ℝ) (f : E → ℝ) : E → ℝ := fun p => a * f p

theorem rescaling_equivalent (d : Region) (g : FastField) {a : ℝ} (ha : 0 < a) :
    GloballyEquivalent d g (scale a g) := by
  refine ⟨Prod.fst, id, fun _ => a, ?_, contDiffOn_const, fun p _ => ⟨ha, rfl⟩⟩
  exact ⟨contDiffOn_id, mapsTo_id _, id, contDiffOn_id, mapsTo_id _, fun _ _ => rfl,
    fun _ _ => rfl⟩

private theorem unfolding_scale (d : Region) {g : FastField} {r : ℕ} {F : Family r}
    (hF : IsUnfolding d g F) (a : ℝ) : IsUnfolding d (scale a g) (scale a F) :=
  ⟨contDiffOn_const.mul hF.1, fun p hp => congrArg (a * ·) (hF.2 p hp)⟩

private theorem scale_cancel {E : Type*} {a : ℝ} (ha : a ≠ 0) (f : E → ℝ) :
    scale a⁻¹ (scale a f) = f := by
  funext p
  simp [scale, ha]

private theorem versal_scale (d : Region) {g : FastField} {r : ℕ} {F : Family r}
    (hF : IsVersal d g F) {a : ℝ} (ha : a ≠ 0) : IsVersal d (scale a g) (scale a F) := by
  refine ⟨unfolding_scale d hF.1 _, ?_⟩
  intro k H hH
  have hi := unfolding_scale d hH a⁻¹
  rw [scale_cancel ha] at hi
  obtain ⟨b, hb⟩ := hF.2 k (scale a⁻¹ H) hi
  refine ⟨b, ?_⟩
  intro t ht p hp
  have hh := congrArg (a * ·) (hb t ht p hp)
  simp only [scale, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at hh
  exact hh.trans (by simp only [scale]; ac_rfl)

theorem hasVersal_scale (d : Region) (g : FastField) (r : ℕ) {a : ℝ} (ha : a ≠ 0) :
    HasVersal d (scale a g) r ↔ HasVersal d g r := by
  constructor
  · rintro ⟨F, hF⟩
    have hv := versal_scale d hF (inv_ne_zero ha)
    rw [scale_cancel ha] at hv
    exact ⟨_, hv⟩
  · rintro ⟨F, hF⟩
    exact ⟨_, versal_scale d hF ha⟩

theorem codimensionOne_scale (d : Region) (g : FastField) {a : ℝ} (ha : a ≠ 0) :
    CodimensionOne d (scale a g) ↔ CodimensionOne d g := by
  simp only [CodimensionOne, hasVersal_scale d g _ ha]

end
end Classification

namespace Classification
open Set
open scoped ContDiff
noncomputable section

def fastCircle (x : ℝ) : ℝ := x ^ 2 - 16
def slowCircle (y : Plane) : ℝ := y.1 ^ 2 + y.2 ^ 2 - 1

theorem fastCircle_deriv (x : ℝ) : deriv fastCircle x = 2*x := by
  have h := (hasDerivAt_pow 2 x).sub_const 16
  change deriv (fun t : ℝ => t^2 - 16) x = 2*x
  convert h.deriv using 1
  norm_num

def cylinder : Region where
  fastDef := fastCircle
  slowDef := slowCircle
  smoothFast := by unfold fastCircle; fun_prop
  smoothSlow := by unfold slowCircle; fun_prop
  compactFast := by
    have equality : {x | fastCircle x ≤ 0} = Icc (-4 : ℝ) 4 := by
      ext x
      simp only [mem_ofPred_eq, fastCircle, mem_Icc]
      constructor
      · intro h
        constructor <;> nlinarith [sq_nonneg (x + 4), sq_nonneg (x - 4)]
      · rintro ⟨hl, hu⟩
        nlinarith only [mul_nonneg (by linarith : 0 ≤ x + 4) (by linarith : 0 ≤ 4 - x)]
    rw [equality]
    exact isCompact_Icc
  compactSlow := by
    have h : Continuous slowCircle := by unfold slowCircle; fun_prop
    apply IsCompact.of_isClosed_subset
      ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
       (isCompact_Icc (α := ℝ) (a := -1) (b := 1))) (isClosed_le h continuous_const)
    rintro ⟨u,v⟩ hq
    change u ^ 2 + v ^ 2 - 1 ≤ 0 at hq
    change (-1 ≤ u ∧ u ≤ 1) ∧ -1 ≤ v ∧ v ≤ 1
    constructor <;> constructor <;>
      nlinarith [sq_nonneg (u-1), sq_nonneg (u+1), sq_nonneg (v-1), sq_nonneg (v+1),
        sq_nonneg u, sq_nonneg v]
  hasFastInterior := ⟨0, by norm_num [fastCircle]⟩
  hasSlowInterior := ⟨0, by norm_num [slowCircle]⟩
  regularFast := by
    intro x hx
    rw [fastCircle_deriv]
    change x ^ 2 - 16 = 0 at hx
    intro he
    have : x = 0 := by linarith
    simp_all
  regularSlow := by
    rintro ⟨u,v⟩ h
    change u ^ 2 + v ^ 2 - 1 = 0 at h
    have h₁ := ((hasDerivAt_pow 2 u).add_const (v ^ 2)).sub_const 1
    have h₂ := ((hasDerivAt_pow 2 v).const_add (u ^ 2)).sub_const 1
    intro hp
    have hp₁ := congrArg Prod.fst hp
    have hp₂ := congrArg Prod.snd hp
    change deriv (fun t : ℝ => t ^ 2 + v ^ 2 - 1) u = 0 at hp₁
    change deriv (fun t : ℝ => u ^ 2 + t ^ 2 - 1) v = 0 at hp₂
    rw [h₁.deriv] at hp₁
    rw [h₂.deriv] at hp₂
    have hu : u = 0 := by simpa using (mul_eq_zero.mp (by simpa using hp₁ : 2 * u = 0)).resolve_left (by norm_num)
    have hv : v = 0 := by simpa using (mul_eq_zero.mp (by simpa using hp₂ : 2 * v = 0)).resolve_left (by norm_num)
    norm_num [hu,hv] at h

theorem origin_in_cylinder : (0 : State) ∈ cylinder.carrier := by
  change fastCircle 0 ≤ 0 ∧ slowCircle 0 ≤ 0
  norm_num [fastCircle, slowCircle]

end
end Classification

namespace Classification

open Set Jets
noncomputable section

theorem detection_of_conjecture (h : PublishedConjecture) : ExactDetection :=
  fun d g hg => (h d g hg).1

end
end Classification

namespace Classification
open Set Jets
open scoped ContDiff
noncomputable section

theorem admissible_G {s t : ℝ} (hs : 0 < s) (ht : -(1/4 : ℝ) ≤ t) :
    Admissible cylinder (G s t) := by
  refine ⟨G_smooth s t ∞, ?_, ?_⟩
  · intro x hx y hy
    change x ^ 2 - 16 = 0 at hx
    change y.1 ^ 2 + y.2 ^ 2 - 1 ≤ 0 at hy
    change G s t (x,y) * deriv fastCircle x < 0
    rw [fastCircle_deriv]
    have hh := fastBoundary_G hs ht y (by linarith)
    have hf : (x - 4) * (x + 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with he | he
    · have : x = 4 := by linarith
      rw [this]
      linarith [hh.2]
    · have : x = -4 := by linarith
      rw [this]
      linarith [hh.1]
  · intro x _ y hy hg
    change y.1 ^ 2 + y.2 ^ 2 - 1 = 0 at hy
    exact slowBoundary_G hs ht (x,y) (by dsimp; linarith) hg

private theorem singular_origin {s : ℝ} (hs : 0 < s) {p : State} {y : Plane}
    (h : p ∈ cofold cylinder (G s 0) y) : p = 0 ∧ y = 0 := by
  have hp := (fold_zero_iff hs p).mp h.2.2
  exact ⟨hp, h.2.1.symm.trans (congrArg Prod.snd hp)⟩

private theorem cofold_origin {s : ℝ} (hs : 0 < s) :
    cofold cylinder (G s 0) 0 = {0} := by
  ext p
  constructor
  · exact fun h => Set.mem_singleton_iff.mpr (singular_origin hs h).1
  · rintro (rfl : p = 0)
    exact ⟨origin_in_cylinder, rfl, (origin_jet hs).1⟩

private theorem only_degenerate {s : ℝ} (hs : 0 < s) (y : Plane) :
    degenerateFiber cylinder (G s 0) y ↔ y = 0 := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact (singular_origin hs hp).2
  · rintro rfl
    have j := origin_jet hs
    exact ⟨0, ⟨origin_in_cylinder, rfl, j.1⟩, Or.inr (Or.inl ⟨j.2.1,j.2.2.2.2⟩)⟩

private theorem singleton_singular {s : ℝ} (hs : 0 < s) {p : State} {y : Plane}
    (h : cofold cylinder (G s 0) y = {p}) : p = 0 ∧ y = 0 :=
  singular_origin hs (h.symm ▸ Set.mem_singleton p)

private theorem no_two {s : ℝ} (hs : 0 < s) {p q : State} {y : Plane}
    (h : twoFolds cylinder (G s 0) y p q) : False := by
  have h₁ : p ∈ cofold cylinder (G s 0) y := by rw [h.2]; simp
  have h₂ : q ∈ cofold cylinder (G s 0) y := by rw [h.2]; simp
  exact h.1 ((singular_origin hs h₁).1.trans (singular_origin hs h₂).1.symm)

private theorem no_three {s : ℝ} (hs : 0 < s) {p q r : State} {y : Plane}
    (h : threeFolds cylinder (G s 0) y p q r) : False := by
  have h₁ : p ∈ cofold cylinder (G s 0) y := by rw [h.2.2.2]; simp
  have h₂ : q ∈ cofold cylinder (G s 0) y := by rw [h.2.2.2]; simp
  exact h.1 ((singular_origin hs h₁).1.trans (singular_origin hs h₂).1.symm)

/-- The six cases are eliminated by their physical tests: a nonzero slow
gradient rules out fold tangency, a nonzero third fast derivative rules out
swallowtail, and the unique fold rules out every multiple-fiber row. -/
theorem listed_G_cases {s : ℝ} (hs : 0 < s) {y : Plane} {k : Label}
    (hk : sourceRow cylinder (G s 0) y k) :
    ∃ c : CuspCase, k = .cuspTangency c ∧ y = 0 ∧
      publishedW (G s 0) 0 ≠ 0 ∧ cuspSigns (G s 0) 0 c := by
  cases k with
  | foldTangency i =>
      obtain ⟨p, _, hgrad, _⟩ := hk
      exact False.elim (gradY_G_ne_zero hs 0 p hgrad)
  | cuspTangency c =>
      obtain ⟨p, hp, _, _, hw, hc⟩ := hk
      obtain ⟨rfl, hy⟩ := singleton_singular hs hp
      exact ⟨c, rfl, hy, hw, hc⟩
  | swallowtail =>
      obtain ⟨p, _, _, hz, _⟩ := hk
      rw [dxxx_G] at hz
      linarith
  | foldFold i =>
      obtain ⟨_, _, ht, _⟩ := hk
      exact False.elim (no_two hs ht)
  | cuspFold i =>
      obtain ⟨_, _, ht, _⟩ := hk
      exact False.elim (no_two hs ht)
  | tripleFold i =>
      obtain ⟨_, _, _, ht, _⟩ := hk
      exact False.elim (no_three hs ht)

theorem unscaled_listed : ExactlyOneListed cylinder (G 1 0) := by
  have hs : (0 : ℝ) < 1 := zero_lt_one
  have jet := origin_jet hs
  have hw := publishedW_three_scales.1
  constructor
  · refine ⟨(0,.cuspTangency .stableLips), ?_, ?_⟩
    · refine ⟨0, cofold_origin hs, jet.2.1, jet.2.2.2.2, ?_, ?_, jet.2.2.1⟩ <;> linarith
    · rintro ⟨y,k⟩ hk
      obtain ⟨c,hk',hy,_,hc⟩ := listed_G_cases hs hk
      change y = 0 at hy
      change k = Label.cuspTangency c at hk'
      subst y
      subst k
      have hc' : c = .stableLips := by
        cases c with
        | stableLips => rfl
        | unstableLips =>
            exact (lt_asymm (jet.2.2.1) hc.2).elim
        | stableBeaks =>
            change publishedW (G 1 0) 0 < 0 ∧ _ at hc
            linarith [hc.1]
        | unstableBeaks =>
            change publishedW (G 1 0) 0 < 0 ∧ _ at hc
            linarith [hc.1]
      rw [hc']
  · refine ⟨0, (only_degenerate hs 0).mpr rfl, ?_⟩
    exact fun z hz => (only_degenerate hs z).mp hz

theorem quarter_has_no_listed_row (y : Plane) (k : Label) :
    ¬ sourceRow cylinder (G (1/4) 0) y k := by
  intro h
  obtain ⟨_, _, _, hw, _⟩ := listed_G_cases (by norm_num : (0 : ℝ) < 1/4) h
  exact hw publishedW_three_scales.2.1

theorem quarter_unlisted : ¬ ExactlyOneListed cylinder (G (1/4) 0) := by
  rintro ⟨⟨⟨y,k⟩, hk, _⟩,_⟩
  exact quarter_has_no_listed_row y k hk

theorem same_codimension :
    CodimensionOne cylinder (G (1/4) 0) ↔ CodimensionOne cylinder (G 1 0) := by
  have h : G (1/4) 0 = scale (1/4) (G 1 0) := funext (G_scale _ _)
  rw [h]
  exact codimensionOne_scale cylinder _ (by norm_num)

theorem detection_impossible : ¬ ExactDetection := by
  intro h
  have hbase := h cylinder (G 1 0) (admissible_G (by norm_num) (by norm_num))
  have hscaled := h cylinder (G (1/4) 0) (admissible_G (by norm_num) (by norm_num))
  exact quarter_unlisted (hscaled.mp (same_codimension.mpr (hbase.mpr unscaled_listed)))

end
end Classification

end OMA.S_arxiv_1902_09203

open OMA.S_arxiv_1902_09203.Classification in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1902_09203.main) :=
  fun h => detection_impossible (detection_of_conjecture h)
