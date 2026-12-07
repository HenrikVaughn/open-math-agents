import OMAStatements.S_mo_383141
import Mathlib

/-!
Proof of `F(a,2;c;z) = (a-1)(c-1)/(a-c+1)` for `z = (c-2)/(a-1)`, `|z| < 1`.

Write `t n = (a)_n / (c)_n z^n`. Since `(2)_n = (n+1)!`, the `n`-th term of `F(a,2;c;z)` is
`(n+1) t n`. With `G = ∑ t n` and `N = ∑ n t n`, the recurrence `(c+n) t (n+1) = (a+n) z t n`
summed over `n` gives `(c-1)(G-1) + N = a z G + z N`, and `z (a-1) = c - 2` turns this into
`(G + N)(1 - z) = c - 1`.
-/

private lemma P2 (n : ℕ) : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_383141.main := by
  intro a c hc ha hac hz
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  set z := (c - 2) / (a - 1) with hzdef
  have hPc : ∀ n, (ascPochhammer ℝ n).eval c ≠ 0 := fun n h => by
    obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n c).1 h
    exact hc k (by rw [hk]; ring)
  have hcn : ∀ n : ℕ, c + n ≠ 0 := fun n h => hc n (by linarith)
  set t : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval c * z ^ n
    with htdef
  have hs : ∀ n : ℕ, ((n.factorial⁻¹ : ℝ) * (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval 2 * ((ascPochhammer ℝ n).eval c)⁻¹) • z ^ n = (n + 1) * t n := by
    intro n
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [P2, smul_eq_mul, Nat.factorial_succ, htdef]
    push_cast
    field_simp
  have hrad : (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℝ a 2 c).radius := by
    by_cases hneg : ∃ k : ℕ, (k : ℝ) = -a
    · obtain ⟨k, hk⟩ := hneg
      have : a = -(k : ℝ) := by linarith
      rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    · push_neg at hneg
      rw [ordinaryHypergeometricSeries_radius_eq_one]
      intro kn
      refine ⟨hneg kn, ?_, fun h => hc kn (by linarith)⟩
      have : (0 : ℝ) ≤ kn := kn.cast_nonneg
      intro h
      linarith
  have hx : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a 2 c).radius := by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ hrad
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.2 hz
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * t n := by
    have := (ordinaryHypergeometricSeries ℝ a 2 c).summable_norm_apply hx
    refine Summable.of_norm (this.congr fun n => ?_)
    rw [ordinaryHypergeometricSeries_apply_eq, hs]
  have ht : Summable t := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg (t n)) (fun n => ?_)
      hsum.norm)
    have : (1 : ℝ) ≤ ‖(n : ℝ) + 1‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact (le_mul_of_one_le_left (norm_nonneg (t n)) this).trans_eq (norm_mul _ _).symm
  have hnt : Summable fun n : ℕ => (n : ℝ) * t n :=
    (hsum.sub ht).congr fun n => by ring
  set G := ∑' n : ℕ, t n
  set N := ∑' n : ℕ, (n : ℝ) * t n
  have hG : HasSum t G := ht.hasSum
  have hN : HasSum (fun n : ℕ => (n : ℝ) * t n) N := hnt.hasSum
  have t0 : t 0 = 1 := by simp [htdef]
  have hrec : ∀ n : ℕ, (c + n) * t (n + 1) = (a + n) * z * t n := by
    intro n
    have h1 := hPc n
    have h2 := hcn n
    simp only [htdef, ascPochhammer_succ_eval]
    field_simp
    ring
  have h1 : HasSum (fun n : ℕ => (c + n) * t (n + 1)) ((c - 1) * (G - 1) + N) := by
    have hA : HasSum (fun n : ℕ => t (n + 1)) (G - 1) := by
      have := (hasSum_nat_add_iff' 1).2 hG
      simpa [t0] using this
    have hB : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * t (n + 1)) N := by
      have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n : ℝ) * t n)).2 hN
      simpa using this
    rw [show (fun n : ℕ => (c + n) * t (n + 1)) =
      fun n : ℕ => (c - 1) * t (n + 1) + ((n + 1 : ℕ) : ℝ) * t (n + 1)
      from funext fun n => by push_cast; ring]
    exact (hA.mul_left (c - 1)).add hB
  have h2 : HasSum (fun n : ℕ => (c + n) * t (n + 1)) (a * z * G + z * N) := by
    rw [show (fun n : ℕ => (c + n) * t (n + 1)) = fun n : ℕ => (a * z) * t n + z * ((n : ℝ) * t n)
      from funext fun n => by rw [hrec]; ring]
    exact (hG.mul_left (a * z)).add (hN.mul_left z)
  have key := h1.unique h2
  have hS : HasSum (fun n : ℕ => ((n : ℝ) + 1) * t n) (N + G) := by
    rw [show (fun n : ℕ => ((n : ℝ) + 1) * t n) = fun n : ℕ => (n : ℝ) * t n + t n
      from funext fun n => by ring]
    exact hN.add hG
  have hz' : z * (a - 1) = c - 2 := by
    rw [hzdef]
    field_simp
  rw [ordinaryHypergeometric_eq_tsum]
  simp only
  rw [tsum_congr hs, hS.tsum_eq, eq_div_iff hac]
  linear_combination (a - 1) * key + ((a - 1) * G + N + G) * hz'
