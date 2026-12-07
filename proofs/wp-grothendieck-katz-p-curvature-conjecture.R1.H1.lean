import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1

/-!
# Rank-1 Grothendieck-Katz p-Curvature Theorem (`wp-grothendieck-katz-p-curvature-conjecture.R1.H1`)

Proves the Honda-Katz (1972) rank-1 case of the Grothendieck-Katz `p`-curvature conjecture:
for any number field `K` and nonzero rational function `a = P / Q ∈ RatFunc K` whose scalar
connection `∇(y) = y' - a * y` has vanishing `p`-curvature modulo all but finitely many primes
`v` of `𝓞 K`, the differential equation `y' = a * y` admits a nonzero algebraic solution in a
finite algebraic differential extension `L / RatFunc K`.

Proof architecture:
1. **Characteristic-`p` scalar `p`-curvature invariants (`connSeq`)**:
   Iterating `u_0 = 1`, `u_{k+1} = u_k' - a * u_k` over any field `F` of prime characteristic `p`:
   - If `a = f / g` with `g.natDegree ≤ f.natDegree` (`f, g ≠ 0`), then `u_k ≠ 0` for all `k`.
   - If `a = f / g` has a pole of order `≥ 2` at `α ∈ F`, then `u_k ≠ 0` for all `k`.
   - If `a = P / ((X - C α) * g)` with `g.eval α ≠ 0` and `u_p = 0`, then
     `∏_{j < p} (P(α)/g(α) + j) = 0`, forcing the residue `P(α)/g(α)` into the prime subfield `𝔽_p`.
2. **Splitting-field reduction and partial fractions**:
   Over the splitting field `E` of `Q_K`, reducing modulo good primes `w` of `𝓞 E` lying over good
   primes `v` of `𝓞 K` forces `deg P₀ < deg Q₀` and squarefreeness of the reduced denominator `Q₀`.
   Lagrange interpolation gives `a_E = ∑_{α ∈ R} c_α / (X - α)`, with each residue `c_α ∈ E`
   reducing into `𝔽_p` modulo all but finitely many primes `w` of `𝓞 E`.
3. **Rationality of residues via ideal counting (`mem_rat_of_cofinite_mod_eq_nat`)**:
   If `L = ℚ(c_α)` had degree `d ≥ 2` over `ℚ`, then every rational prime `p` outside a finite bad
   set `S_bad` would split into `d ≥ 2` distinct prime ideals of `𝓞 L` of norm `p` (via
   `NumberField.not_dvd_discr_iff_isUnramifiedIn` and `Ideal.sum_ramification_inertia_eq_finrank`).
   Multiplying pairs of products of two chosen primes above each good `p` produces
   `Ω((X / B^2) * ∑_{k=1}^K 1/k)` distinct integral ideals of `𝓞 L` of norm `≤ X`, contradicting
   the linear asymptotic `NumberField.Ideal.tendsto_norm_le_div_atTop L`. Hence `c_α ∈ ℚ`.
4. **Explicit radical differential extension**:
   Writing `c_α = m_α / N` (`N > 0`, `m_α ∈ ℤ`) yields `N * a_E = g_E' / g_E` for
   `g_E = ∏_{α ∈ R} (X - α)^{m_α} ∈ (RatFunc E)ˣ`. Taking an irreducible factor `q` of
   `Y^N - g_E` in `(RatFunc E)[Y]`, the twisted derivation `D_poly` satisfies `q ∣ D_poly q` (by
   separability in characteristic `0`) and descends to `L = AdjoinRoot q`, a finite algebraic
   extension of `RatFunc K` with fundamental solution `Y = !![AdjoinRoot.root q]`.
-/

namespace GKRank1

open Filter NumberField IsDedekindDomain
open OMA.S_wp_grothendieck_katz_p_curvature_conjecture
open scoped BigOperators Polynomial

/- ### Part 1: Rational Derivative Rules and Characteristic-`p` Connection Sequence -/

private lemma rationalDerivative_div_algebraMap {F : Type*} [Field F]
    (p q : F[X]) (hq : q ≠ 0) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  change rationalDerivative f = _
  have hden0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hdiv_eq : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    RatFunc.num_div_denom f
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp hdiv_eq
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congr_arg Polynomial.derivative hpoly
    simpa [Polynomial.derivative_mul] using hd
  have hcross : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    have hsub1 : (f.num.derivative * q + f.num * q.derivative) -
        (p.derivative * f.denom + p * f.denom.derivative) = 0 := sub_eq_zero.mpr hderiv
    have hsub2 : f.num * q - p * f.denom = 0 := sub_eq_zero.mpr hpoly
    calc (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2
        = (p.derivative * q - p * q.derivative) * f.denom ^ 2 +
            (f.denom * q) * ((f.num.derivative * q + f.num * q.derivative) -
              (p.derivative * f.denom + p * f.denom.derivative)) -
            (f.denom.derivative * q + q.derivative * f.denom) * (f.num * q - p * f.denom) := by
          ring
      _ = (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
          rw [hsub1, hsub2, mul_zero, mul_zero, add_zero, sub_zero]
  unfold rationalDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hden0) (pow_ne_zero 2 hq0)]
  have hmap := congr_arg (algebraMap F[X] (RatFunc F)) hcross
  simpa [map_mul, map_pow] using hmap

private lemma rationalDerivative_algebraMap_poly {F : Type*} [Field F] (p : F[X]) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) p.derivative := by
  have hp : algebraMap F[X] (RatFunc F) p =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) 1 := by simp
  rw [hp, rationalDerivative_div_algebraMap p 1 one_ne_zero]
  simp

private lemma rationalDerivative_add {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f + g) = rationalDerivative f + rationalDerivative g := by
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd_ne : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd_ne
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd_ne
  have hsum_eq : f + g =
      algebraMap F[X] (RatFunc F) (f.num * g.denom + f.denom * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hfd0 hgd0, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [hsum_eq, rationalDerivative_div_algebraMap _ _ (mul_ne_zero hfd_ne hgd_ne)]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

private lemma rationalDerivative_mul {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f * g) = f * rationalDerivative g + g * rationalDerivative f := by
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd_ne : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd_ne
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd_ne
  have hprod_eq : f * g =
      algebraMap F[X] (RatFunc F) (f.num * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hrhs : f * rationalDerivative g + g * rationalDerivative f =
      (algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom) *
        rationalDerivative g +
      (algebraMap F[X] (RatFunc F) g.num / algebraMap F[X] (RatFunc F) g.denom) *
        rationalDerivative f := by
    rw [RatFunc.num_div_denom f, RatFunc.num_div_denom g]
  rw [hprod_eq, rationalDerivative_div_algebraMap _ _ (mul_ne_zero hfd_ne hgd_ne), hrhs]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

private lemma rationalDerivative_zero {F : Type*} [Field F] :
    rationalDerivative (0 : RatFunc F) = 0 := by
  simpa using rationalDerivative_algebraMap_poly (F := F) 0

private lemma rationalDerivative_one {F : Type*} [Field F] :
    rationalDerivative (1 : RatFunc F) = 0 := by
  simpa using rationalDerivative_algebraMap_poly (F := F) 1

private lemma rationalDerivative_pow {F : Type*} [Field F] (f : RatFunc F) :
    ∀ n : ℕ, rationalDerivative (f ^ n) = (n : RatFunc F) * f ^ (n - 1) * rationalDerivative f := by
  intro n
  induction n with
  | zero => simp [rationalDerivative_one]
  | succ n ih =>
    rw [pow_succ, rationalDerivative_mul, ih]
    cases n with
    | zero => simp [rationalDerivative_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

private lemma rationalDerivative_inv {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0) :
    rationalDerivative f⁻¹ = -rationalDerivative f / f ^ 2 := by
  have h0 : rationalDerivative (f * f⁻¹) = 0 := by rw [mul_inv_cancel₀ hf, rationalDerivative_one]
  rw [rationalDerivative_mul] at h0
  have h1 := congrArg (fun x => f * x) h0
  simp only [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ hf, one_mul] at h1
  rw [eq_div_iff (pow_ne_zero 2 hf)]
  linear_combination h1

private lemma rationalDerivative_zpow {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0)
    (m : ℤ) : rationalDerivative (f ^ m) = (m : RatFunc F) * f ^ m * (rationalDerivative f / f) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, Int.cast_natCast, rationalDerivative_pow]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp [hf]
  · rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast,
      rationalDerivative_inv (pow_ne_zero k hf), rationalDerivative_pow]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp [hf]
      ring

private lemma rationalDerivative_prod_div {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc F) (hf : ∀ i ∈ s, f i ≠ 0) :
    rationalDerivative (∏ i ∈ s, f i) / (∏ i ∈ s, f i) =
      ∑ i ∈ s, rationalDerivative (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rationalDerivative_one]
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rationalDerivative_mul, ← ih hfs]
    field_simp [hfa, hprod_ne]
    ring

private noncomputable def mapRatFunc {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) :
    RatFunc F₁ →+* RatFunc F₂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ) (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    exact (Polynomial.map_ne_zero_iff φ.injective).mpr hp)

private lemma mapRatFunc_algebraMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (p : F₁[X]) :
    mapRatFunc φ (algebraMap F₁[X] (RatFunc F₁) p) =
      algebraMap F₂[X] (RatFunc F₂) (p.map φ) := by
  unfold mapRatFunc
  rw [RatFunc.coe_mapRingHom_eq_coe_map, ← RatFunc.ofFractionRing_algebraMap,
    ← Localization.mk_one_eq_algebraMap, RatFunc.map_apply_ofFractionRing_mk,
    ← RatFunc.ofFractionRing_algebraMap, ← Localization.mk_one_eq_algebraMap]
  congr 1
  rw [Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp

private lemma mapRatFunc_rationalDerivative {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (f : RatFunc F₁) :
    mapRatFunc φ (rationalDerivative f) = rationalDerivative (mapRatFunc φ f) := by
  have hden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hden_map : f.denom.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hden
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, mapRatFunc_algebraMap, mapRatFunc_algebraMap,
    rationalDerivative_div_algebraMap _ _ hden_map]
  conv_lhs => unfold rationalDerivative
  rw [map_div₀, map_pow, mapRatFunc_algebraMap, mapRatFunc_algebraMap]
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

private noncomputable def connSeq {F : Type*} [Field F] (a : RatFunc F) : ℕ → RatFunc F
  | 0 => 1
  | k + 1 => rationalDerivative (connSeq a k) - a * connSeq a k

private lemma connSeq_eq_iterate_connection {F : Type*} [Field F] (a : RatFunc F) :
    ∀ k : ℕ, connSeq a k =
      Nat.iterate (connection (Matrix.of fun (_ _ : Fin 1) => a)) k (fun _ => 1) 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [connSeq, connection, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ih]

private lemma mapRatFunc_connSeq {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (a : RatFunc F₁) :
    ∀ k : ℕ, mapRatFunc φ (connSeq a k) = connSeq (mapRatFunc φ a) k := by
  intro k
  induction k with
  | zero => simp [connSeq]
  | succ k ih =>
    simp only [connSeq, map_sub, map_mul, mapRatFunc_rationalDerivative, ih]

private lemma deriv_cross_natDegree_lt {F : Type*} [Field F] {A B : F[X]}
    (hN : A.derivative * B - A * B.derivative ≠ 0) :
    (A.derivative * B - A * B.derivative).natDegree < A.natDegree + B.natDegree := by
  have h1 : A.derivative * B = 0 ∨ (A.derivative * B).natDegree < A.natDegree + B.natDegree := by
    by_cases hA' : A.derivative = 0
    · left; simp [hA']
    · by_cases hB : B = 0
      · left; simp [hB]
      · right
        have hApos : 1 ≤ A.natDegree := by
          by_contra h0
          have hAz : A.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hAz, Polynomial.derivative_C] at hA'
          exact hA' rfl
        have hlt : A.derivative.natDegree < A.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_derivative_le A) (by omega)
        rw [Polynomial.natDegree_mul hA' hB]
        omega
  have h2 : A * B.derivative = 0 ∨ (A * B.derivative).natDegree < A.natDegree + B.natDegree := by
    by_cases hB' : B.derivative = 0
    · left; simp [hB']
    · by_cases hA : A = 0
      · left; simp [hA]
      · right
        have hBpos : 1 ≤ B.natDegree := by
          by_contra h0
          have hBz : B.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hBz, Polynomial.derivative_C] at hB'
          exact hB' rfl
        have hlt : B.derivative.natDegree < B.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_derivative_le B) (by omega)
        rw [Polynomial.natDegree_mul hA hB']
        omega
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
  rw [max_lt_iff]
  constructor
  · rcases h1 with h | h
    · rw [h, Polynomial.natDegree_zero]
      by_contra hnot
      have h0 : A.natDegree = 0 ∧ B.natDegree = 0 := by omega
      have hA' : A.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0.1, Polynomial.derivative_C]
      have hB' : B.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0.2, Polynomial.derivative_C]
      exact hN (by simp [hA', hB'])
    · exact h
  · rcases h2 with h | h
    · rw [h, Polynomial.natDegree_zero]
      by_contra hnot
      have h0 : A.natDegree = 0 ∧ B.natDegree = 0 := by omega
      have hA' : A.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0.1, Polynomial.derivative_C]
      have hB' : B.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0.2, Polynomial.derivative_C]
      exact hN (by simp [hA', hB'])
    · exact h

/-- Lemma B1: if `deg g ≤ deg f` (`f, g ≠ 0`), then `connSeq (f / g) k ≠ 0` for all `k : ℕ`. -/
private lemma connSeq_ne_zero_of_deg_ge {F : Type*} [Field F] {f g : F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : g.natDegree ≤ f.natDegree) :
    ∀ k : ℕ, connSeq (algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g) k ≠ 0 := by
  let a : RatFunc F := algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g
  have hinv : ∀ k : ℕ, ∃ A B : F[X], A ≠ 0 ∧ B ≠ 0 ∧
      B.natDegree + k * (f.natDegree - g.natDegree) = A.natDegree ∧
      connSeq a k = algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp [connSeq]⟩
    | succ k ih =>
      obtain ⟨A, B, hA, hB, hABdeg, hseq⟩ := ih
      let N : F[X] := A.derivative * B - A * B.derivative
      let A' : F[X] := N * g - f * A * B
      let B' : F[X] := g * B ^ 2
      have hB' : B' ≠ 0 := mul_ne_zero hg (pow_ne_zero 2 hB)
      have hmain_ne : f * A * B ≠ 0 := mul_ne_zero (mul_ne_zero hf hA) hB
      have hmain_deg : (f * A * B).natDegree = f.natDegree + A.natDegree + B.natDegree := by
        rw [Polynomial.natDegree_mul (mul_ne_zero hf hA) hB, Polynomial.natDegree_mul hf hA]
      have hNg_lt : N * g = 0 ∨ (N * g).natDegree < (f * A * B).natDegree := by
        by_cases hN0 : N = 0
        · left; simp [hN0]
        · right
          rw [Polynomial.natDegree_mul hN0 hg, hmain_deg]
          have hNlt : N.natDegree < A.natDegree + B.natDegree := deriv_cross_natDegree_lt hN0
          omega
      have hA'_ne : A' ≠ 0 := by
        intro h0
        have heq : N * g = f * A * B := sub_eq_zero.mp h0
        rcases hNg_lt with h | h
        · exact hmain_ne (heq.symm.trans h)
        · rw [heq] at h; exact lt_irrefl _ h
      have hA'_deg : A'.natDegree = f.natDegree + A.natDegree + B.natDegree := by
        rcases hNg_lt with h | h
        · dsimp only [A']; rw [h, zero_sub, Polynomial.natDegree_neg, hmain_deg]
        · rw [show A' = -(f * A * B - N * g) by dsimp only [A']; ring, Polynomial.natDegree_neg,
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt h, hmain_deg]
      have hB'_deg : B'.natDegree = g.natDegree + 2 * B.natDegree := by
        dsimp only [B']; rw [Polynomial.natDegree_mul hg (pow_ne_zero 2 hB), Polynomial.natDegree_pow]
      refine ⟨A', B', hA'_ne, hB', ?_, ?_⟩
      · have hmul : (k + 1) * (f.natDegree - g.natDegree) =
            k * (f.natDegree - g.natDegree) + (f.natDegree - g.natDegree) := Nat.succ_mul _ _
        rw [hB'_deg, hA'_deg, hmul]; omega
      · change rationalDerivative (connSeq a k) - a * connSeq a k = _
        rw [hseq, rationalDerivative_div_algebraMap A B hB]
        have hB0 : algebraMap F[X] (RatFunc F) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
        have hg0 : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        dsimp only [a, A', B', N]
        simp only [map_sub, map_mul, map_pow]
        field_simp [hB0, hg0]
  intro k
  obtain ⟨A, B, hA, hB, _, hseq⟩ := hinv k
  rw [hseq]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hB)

private lemma rootMultiplicity_deriv_add_one {F : Type*} [Field F] (α : F) (p : F[X])
    (hp' : p.derivative ≠ 0) :
    p.rootMultiplicity α ≤ p.derivative.rootMultiplicity α + 1 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rcases hm : p.rootMultiplicity α with _ | m
    · omega
    · have hdvd : (Polynomial.X - Polynomial.C α) ^ (m + 1) ∣ p :=
        hm ▸ Polynomial.pow_rootMultiplicity_dvd p α
      rcases hdvd with ⟨q, hq⟩
      have hder : (Polynomial.X - Polynomial.C α) ^ m ∣ p.derivative := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
          mul_one]
        refine dvd_add ?_ ?_
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) q
        · rw [pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hle := (Polynomial.le_rootMultiplicity_iff hp').mpr hder
      omega

private lemma rootMultiplicity_sub_eq_right {F : Type*} [Field F] {α : F} {p q : F[X]}
    (hq : q ≠ 0) (hlt : p = 0 ∨ q.rootMultiplicity α < p.rootMultiplicity α) :
    p - q ≠ 0 ∧ (p - q).rootMultiplicity α = q.rootMultiplicity α := by
  rcases hlt with rfl | hlt
  · rw [zero_sub]
    refine ⟨neg_ne_zero.mpr hq, le_antisymm ?_ ?_⟩
    · refine (Polynomial.le_rootMultiplicity_iff hq).mpr ?_
      exact dvd_neg.mp (Polynomial.pow_rootMultiplicity_dvd (-q) α)
    · refine (Polynomial.le_rootMultiplicity_iff (neg_ne_zero.mpr hq)).mpr ?_
      exact dvd_neg.mpr (Polynomial.pow_rootMultiplicity_dvd q α)
  · have hne : p - q ≠ 0 := by
      intro h0
      have heq := sub_eq_zero.mp h0
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · by_contra hgt
      have hle : q.rootMultiplicity α + 1 ≤ (p - q).rootMultiplicity α := by omega
      have h1 : (Polynomial.X - Polynomial.C α) ^ (q.rootMultiplicity α + 1) ∣ p - q :=
        (Polynomial.le_rootMultiplicity_iff hne).mp hle
      have h2 : (Polynomial.X - Polynomial.C α) ^ (q.rootMultiplicity α + 1) ∣ p :=
        dvd_trans (pow_dvd_pow _ (by omega)) (Polynomial.pow_rootMultiplicity_dvd p α)
      have h3 : (Polynomial.X - Polynomial.C α) ^ (q.rootMultiplicity α + 1) ∣ q := by
        have hsub := dvd_sub h2 h1
        simpa using hsub
      have := (Polynomial.le_rootMultiplicity_iff hq).mpr h3
      omega
    · refine (Polynomial.le_rootMultiplicity_iff hne).mpr (dvd_sub ?_ (Polynomial.pow_rootMultiplicity_dvd q α))
      exact dvd_trans (pow_dvd_pow _ (le_of_lt hlt)) (Polynomial.pow_rootMultiplicity_dvd p α)

/-- Lemma B2: if `f / g` has a pole of order `≥ 2` at `α`, then `connSeq (f / g) k ≠ 0` for all `k`. -/
private lemma connSeq_ne_zero_of_pole_ge_two {F : Type*} [Field F] {f g : F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (α : F) (hpole : f.rootMultiplicity α + 2 ≤ g.rootMultiplicity α) :
    ∀ k : ℕ, connSeq (algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g) k ≠ 0 := by
  let a : RatFunc F := algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g
  let m : ℕ := g.rootMultiplicity α - f.rootMultiplicity α
  have hm : 2 ≤ m := by dsimp only [m]; omega
  have hinv : ∀ k : ℕ, ∃ A B : F[X], A ≠ 0 ∧ B ≠ 0 ∧
      A.rootMultiplicity α + k * m ≤ B.rootMultiplicity α ∧
      connSeq a k = algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp [connSeq]⟩
    | succ k ih =>
      obtain ⟨A, B, hA, hB, hval, hseq⟩ := ih
      let N : F[X] := A.derivative * B - A * B.derivative
      let A' : F[X] := N * g - f * A * B
      let B' : F[X] := g * B ^ 2
      have hB' : B' ≠ 0 := mul_ne_zero hg (pow_ne_zero 2 hB)
      have hmain_ne : f * A * B ≠ 0 := mul_ne_zero (mul_ne_zero hf hA) hB
      have hmain_val : (f * A * B).rootMultiplicity α =
          f.rootMultiplicity α + A.rootMultiplicity α + B.rootMultiplicity α := by
        rw [Polynomial.rootMultiplicity_mul hmain_ne, Polynomial.rootMultiplicity_mul (mul_ne_zero hf hA)]
      have hNg_gt : N * g = 0 ∨ (f * A * B).rootMultiplicity α < (N * g).rootMultiplicity α := by
        by_cases hN0 : N = 0
        · left; simp [hN0]
        · right
          have hN_ge : A.rootMultiplicity α + B.rootMultiplicity α ≤ N.rootMultiplicity α + 1 := by
            have hd1 : (Polynomial.X - Polynomial.C α) ^ (A.rootMultiplicity α + B.rootMultiplicity α - 1) ∣
                A.derivative * B := by
              by_cases hA' : A.derivative = 0
              · rw [hA', zero_mul]; exact dvd_zero _
              · have h1 := rootMultiplicity_deriv_add_one α A hA'
                have h2 : (A.derivative * B).rootMultiplicity α =
                    A.derivative.rootMultiplicity α + B.rootMultiplicity α :=
                  Polynomial.rootMultiplicity_mul (mul_ne_zero hA' hB)
                exact dvd_trans (pow_dvd_pow _ (by omega))
                  (Polynomial.pow_rootMultiplicity_dvd (A.derivative * B) α)
            have hd2 : (Polynomial.X - Polynomial.C α) ^ (A.rootMultiplicity α + B.rootMultiplicity α - 1) ∣
                A * B.derivative := by
              by_cases hB' : B.derivative = 0
              · rw [hB', mul_zero]; exact dvd_zero _
              · have h1 := rootMultiplicity_deriv_add_one α B hB'
                have h2 : (A * B.derivative).rootMultiplicity α =
                    A.rootMultiplicity α + B.derivative.rootMultiplicity α :=
                  Polynomial.rootMultiplicity_mul (mul_ne_zero hA hB')
                exact dvd_trans (pow_dvd_pow _ (by omega))
                  (Polynomial.pow_rootMultiplicity_dvd (A * B.derivative) α)
            have hle := (Polynomial.le_rootMultiplicity_iff hN0).mpr (dvd_sub hd1 hd2)
            omega
          rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hN0 hg), hmain_val]
          omega
      obtain ⟨hA'_ne, hA'_val⟩ := rootMultiplicity_sub_eq_right hmain_ne hNg_gt
      have hB'_val : B'.rootMultiplicity α = g.rootMultiplicity α + 2 * B.rootMultiplicity α := by
        dsimp only [B']
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hg (pow_ne_zero 2 hB)),
          sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hB hB)]
        ring
      refine ⟨A', B', hA'_ne, hB', ?_, ?_⟩
      · have hmul : (k + 1) * m = k * m + m := Nat.succ_mul _ _
        have hmf : f.rootMultiplicity α + m = g.rootMultiplicity α := by dsimp only [m]; omega
        rw [hA'_val, hmain_val, hB'_val, hmul]
        omega
      · change rationalDerivative (connSeq a k) - a * connSeq a k = _
        rw [hseq, rationalDerivative_div_algebraMap A B hB]
        have hB0 : algebraMap F[X] (RatFunc F) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
        have hg0 : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        dsimp only [a, A', B', N]
        simp only [map_sub, map_mul, map_pow]
        field_simp [hB0, hg0]
  intro k
  obtain ⟨A, B, hA, hB, _, hseq⟩ := hinv k
  rw [hseq]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hB)

/-- Lemma B3: for a simple pole `P / ((X - C α) * g)` (`g(α) ≠ 0`) with `connSeq a p = 0` in
prime characteristic `p`, the residue `P(α) / g(α)` lies in the image of `ℕ → F`. -/
private lemma residue_mem_natCast_of_connSeq_zero {F : Type*} [Field F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {P g : F[X]} {α : F} (hgα : g.eval α ≠ 0)
    (hzero : connSeq (algebraMap F[X] (RatFunc F) P /
      algebraMap F[X] (RatFunc F) ((Polynomial.X - Polynomial.C α) * g)) p = 0) :
    ∃ j : ℕ, P.eval α / g.eval α = (j : F) := by
  let L : F[X] := Polynomial.X - Polynomial.C α
  let a : RatFunc F := algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) (L * g)
  let c : F := P.eval α / g.eval α
  have hLne : L ≠ 0 := Polynomial.X_sub_C_ne_zero α
  have hgne : g ≠ 0 := fun h => hgα (by simp [h])
  have hinv : ∀ k : ℕ, ∃ A B : F[X], B.eval α ≠ 0 ∧
      A.eval α / B.eval α = (-1 : F) ^ k * ∏ j ∈ Finset.range k, (c + (j : F)) ∧
      connSeq a k = algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) (L ^ k * B) := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, 1, by simp, by simp, by simp [connSeq]⟩
    | succ k ih =>
      obtain ⟨A, B, hBα, hres, hseq⟩ := ih
      have hBne : B ≠ 0 := fun h => hBα (by simp [h])
      let A' : F[X] :=
        L * g * (A.derivative * B - A * B.derivative) - (k : F[X]) * g * A * B - P * A * B
      let B' : F[X] := g * B ^ 2
      have hB'α : B'.eval α ≠ 0 := by
        dsimp only [B']
        rw [Polynomial.eval_mul, Polynomial.eval_pow]
        exact mul_ne_zero hgα (pow_ne_zero 2 hBα)
      refine ⟨A', B', hB'α, ?_, ?_⟩
      · have hLα : L.eval α = 0 := by simp [L]
        have hA'α : A'.eval α = -((k : F) * g.eval α + P.eval α) * A.eval α * B.eval α := by
          dsimp only [A']
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast, hLα,
            zero_mul]
          ring
        have hB'eq : B'.eval α = g.eval α * (B.eval α) ^ 2 := by
          simp [B']
        rw [hA'α, hB'eq, Finset.prod_range_succ, show (-1 : F) ^ (k + 1) = (-1 : F) ^ k * (-1) from pow_succ _ k]
        have hstep : -((k : F) * g.eval α + P.eval α) * A.eval α * B.eval α /
            (g.eval α * (B.eval α) ^ 2) =
            -(c + (k : F)) * (A.eval α / B.eval α) := by
          dsimp only [c]
          field_simp [hgα, hBα]
          ring
        rw [hstep, hres]
        ring
      · change rationalDerivative (connSeq a k) - a * connSeq a k = _
        rw [hseq, rationalDerivative_div_algebraMap A (L ^ k * B) (mul_ne_zero (pow_ne_zero k hLne) hBne)]
        have hL0 : algebraMap F[X] (RatFunc F) L ≠ 0 := RatFunc.algebraMap_ne_zero hLne
        have hB0 : algebraMap F[X] (RatFunc F) B ≠ 0 := RatFunc.algebraMap_ne_zero hBne
        have hg0 : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hgne
        have hderLB : L * (L ^ k * B).derivative =
            (k : F[X]) * L ^ k * B + L ^ (k + 1) * B.derivative := by
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
            mul_one, Polynomial.C_eq_natCast]
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [show L ^ (m + 1) = L ^ m * L from pow_succ L m,
              show L ^ (m + 1 + 1) = L ^ m * L * L from by rw [pow_succ, pow_succ]]
            ring
        have hnum_id :
            L * ((A.derivative * (L ^ k * B) - A * (L ^ k * B).derivative) * g) -
              P * A * (L ^ k * B) =
            L ^ k * A' := by
          have h1 : L * ((A.derivative * (L ^ k * B) - A * (L ^ k * B).derivative) * g) =
              A.derivative * (L ^ (k + 1) * B) * g - A * (L * (L ^ k * B).derivative) * g := by
            rw [pow_succ]; ring
          rw [h1, hderLB]
          dsimp only [A']
          rw [pow_succ]
          ring
        have hnum_rf := congrArg (algebraMap F[X] (RatFunc F)) hnum_id
        simp only [map_sub, map_mul, map_pow] at hnum_rf
        dsimp only [a, B']
        simp only [map_mul, map_pow]
        have hpow_ne : (algebraMap F[X] (RatFunc F) L) ^ k ≠ 0 := pow_ne_zero k hL0
        have hden1 : (algebraMap F[X] (RatFunc F) L ^ k * algebraMap F[X] (RatFunc F) B) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (mul_ne_zero hpow_ne hB0)
        have hden2 : algebraMap F[X] (RatFunc F) L * algebraMap F[X] (RatFunc F) g ≠ 0 :=
          mul_ne_zero hL0 hg0
        have hden3 : algebraMap F[X] (RatFunc F) L ^ k * algebraMap F[X] (RatFunc F) B ≠ 0 :=
          mul_ne_zero hpow_ne hB0
        have hden4 : algebraMap F[X] (RatFunc F) L ^ (k + 1) *
            (algebraMap F[X] (RatFunc F) g * algebraMap F[X] (RatFunc F) B ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero (k + 1) hL0) (mul_ne_zero hg0 (pow_ne_zero 2 hB0))
        rw [div_mul_div_comm, div_sub_div _ _ hden1 (mul_ne_zero hden2 hden3),
          div_eq_div_iff (mul_ne_zero hden1 (mul_ne_zero hden2 hden3)) hden4, pow_succ]
        simp only [map_sub, map_mul, map_pow]
        linear_combination (algebraMap F[X] (RatFunc F) L ^ k * algebraMap F[X] (RatFunc F) B) *
          (algebraMap F[X] (RatFunc F) L ^ k * algebraMap F[X] (RatFunc F) L *
            (algebraMap F[X] (RatFunc F) g * algebraMap F[X] (RatFunc F) B ^ 2)) *
          hnum_rf
  obtain ⟨A, B, hBα, hres, hseq⟩ := hinv p
  rw [hzero] at hseq
  have hL0 : algebraMap F[X] (RatFunc F) L ≠ 0 := RatFunc.algebraMap_ne_zero hLne
  have hB0 : algebraMap F[X] (RatFunc F) B ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hBα (by simp [h]))
  have hA0_rf : algebraMap F[X] (RatFunc F) A = 0 := by
    have := div_eq_zero_iff.mp hseq.symm
    rw [map_mul, map_pow] at this
    exact this.resolve_right (mul_ne_zero (pow_ne_zero p hL0) hB0)
  have hA0 : A = 0 := RatFunc.algebraMap_injective F (by simpa using hA0_rf)
  rw [hA0, Polynomial.eval_zero, zero_div] at hres
  have hprod0 : ∏ j ∈ Finset.range p, (c + (j : F)) = 0 :=
    (mul_eq_zero.mp hres.symm).resolve_left (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨j, hj, hcj⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hjlt : j < p := Finset.mem_range.mp hj
  refine ⟨p - j, ?_⟩
  have hp0 : (p : F) = 0 := CharP.cast_eq_zero F p
  have hsum : ((p - j : ℕ) : F) + (j : F) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hjlt), hp0]
  linear_combination hcj - hsum

/- ### Part 2: Rationality of Algebraic Numbers Reducing into `𝔽_p` Almost Everywhere -/

private lemma harmonic_dyadic (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hle : ∀ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        have hk1 : 0 < k := by
          have := (Finset.mem_Icc.mp hk).1
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
        have hk2 : k ≤ 2 ^ (m + 1) := (Finset.mem_Icc.mp hk).2
        exact one_div_le_one_div_of_le (by exact_mod_cast hk1) (by exact_mod_cast hk2)
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (m + 1) + 1 - (2 ^ m + 1) = 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      rw [hcard] at hsum
      have heq : (2 ^ m : ℕ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]
      linarith
    push_cast
    linarith

private lemma finrank_eq_one_of_cofinite_two_norm_p_primes
    (L : Type*) [Field L] [NumberField L]
    (hsplit : ∀ᶠ p : ℕ in cofinite, p.Prime →
      ∃ q₁ q₂ : Ideal (𝓞 L), q₁ ≠ q₂ ∧ q₁.IsPrime ∧ q₂.IsPrime ∧
        q₁ ≠ ⊥ ∧ q₂ ≠ ⊥ ∧ Ideal.absNorm q₁ = p ∧ Ideal.absNorm q₂ = p) : False := by
  classical
  -- Extract a finite bad set `S_bad` of primes and set `B = ∏ p ∈ S_bad, p` (`B ≥ 1`)
  rw [Filter.eventually_cofinite] at hsplit
  let S_bad : Finset ℕ := hsplit.toFinset.filter Nat.Prime
  let B : ℕ := ∏ p ∈ S_bad, p
  have hBpos : 0 < B := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ B →
      ∃ q₁ q₂ : Ideal (𝓞 L), q₁ ≠ q₂ ∧ q₁.IsPrime ∧ q₂.IsPrime ∧
        q₁ ≠ ⊥ ∧ q₂ ≠ ⊥ ∧ Ideal.absNorm q₁ = p ∧ Ideal.absNorm q₂ = p := by
    intro p hp hndvd
    by_contra hno
    have hmem : p ∈ S_bad := Finset.mem_filter.mpr ⟨hsplit.mem_toFinset.mpr (by simpa [hp] using hno), hp⟩
    exact hndvd (Finset.dvd_prod_of_mem _ hmem)
  -- Choose two distinct prime ideals `q₀ p ≠ q₁ p` of norm `p` for every good prime `p`
  let q₀ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ B then (hgood p h.1 h.2).choose else ⊤
  let q₁ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ B then (hgood p h.1 h.2).choose_spec.choose else ⊤
  have hq_spec : ∀ p : ℕ, p.Prime → ¬ p ∣ B →
      q₀ p ≠ q₁ p ∧ (q₀ p).IsPrime ∧ (q₁ p).IsPrime ∧ q₀ p ≠ ⊥ ∧ q₁ p ≠ ⊥ ∧
        Ideal.absNorm (q₀ p) = p ∧ Ideal.absNorm (q₁ p) = p := by
    intro p hp hnd
    have h : p.Prime ∧ ¬ p ∣ B := ⟨hp, hnd⟩
    dsimp only [q₀, q₁]
    rw [dif_pos h, dif_pos h]
    exact (hgood p hp hnd).choose_spec.choose_spec
  -- Build ideal `mkIdeal a b = (∏ p ∈ a.primeFactors, q₀ p ^ v_p(a)) * (∏ p ∈ b.primeFactors, q₁ p ^ v_p(b))`
  let mkIdeal : ℕ → ℕ → Ideal (𝓞 L) := fun a b =>
    (∏ p ∈ a.primeFactors, q₀ p ^ a.factorization p) *
      (∏ p ∈ b.primeFactors, q₁ p ^ b.factorization p)
  have hmk_norm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a B → Nat.Coprime b B →
      Ideal.absNorm (mkIdeal a b) = a * b := by
    intro a b ha hb haB hbB
    dsimp only [mkIdeal]
    rw [map_mul, map_prod, map_prod]
    have hfa : (∏ p ∈ a.primeFactors, Ideal.absNorm (q₀ p ^ a.factorization p)) = a := by
      have hcongr : (∏ p ∈ a.primeFactors, Ideal.absNorm (q₀ p ^ a.factorization p)) =
          ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
        have hpB : ¬ p ∣ B := fun h => hpp.not_dvd_one (haB ▸ Nat.dvd_gcd hpa h)
        rw [map_pow, (hq_spec p hpp hpB).2.2.2.2.2.1]
      rw [hcongr]
      exact Nat.factorization_prod_pow_eq_self ha.ne'
    have hfb : (∏ p ∈ b.primeFactors, Ideal.absNorm (q₁ p ^ b.factorization p)) = b := by
      have hcongr : (∏ p ∈ b.primeFactors, Ideal.absNorm (q₁ p ^ b.factorization p)) =
          ∏ p ∈ b.primeFactors, p ^ b.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
        have hpB : ¬ p ∣ B := fun h => hpp.not_dvd_one (hbB ▸ Nat.dvd_gcd hpb h)
        rw [map_pow, (hq_spec p hpp hpB).2.2.2.2.2.2]
      rw [hcongr]
      exact Nat.factorization_prod_pow_eq_self hb.ne'
    rw [hfa, hfb]
  -- Injectivity of `mkIdeal` on pairs coprime to `B` via unique factorization in `Ideal (𝓞 L)`
  have hmk_inj : ∀ a₁ b₁ a₂ b₂ : ℕ, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      Nat.Coprime a₁ B → Nat.Coprime b₁ B → Nat.Coprime a₂ B → Nat.Coprime b₂ B →
      mkIdeal a₁ b₁ = mkIdeal a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ha₁B hb₁B ha₂B hb₂B heq
    -- Recover `a.factorization p` as the multiplicity of `q₀ p` in `mkIdeal a b`!
    have hcount : ∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a B → Nat.Coprime b B →
        ∀ (p : ℕ), p.Prime → ¬ p ∣ B →
          (UniqueFactorizationMonoid.normalizedFactors (mkIdeal a b)).count (q₀ p) = a.factorization p ∧
          (UniqueFactorizationMonoid.normalizedFactors (mkIdeal a b)).count (q₁ p) = b.factorization p := by
      intro a b ha hb haB hbB p hp hpB
      -- Express `mkIdeal a b` as the product of a multiset of prime ideals
      let m₀ : Multiset (Ideal (𝓞 L)) :=
        a.primeFactors.val.bind fun r => Multiset.replicate (a.factorization r) (q₀ r)
      let m₁ : Multiset (Ideal (𝓞 L)) :=
        b.primeFactors.val.bind fun r => Multiset.replicate (b.factorization r) (q₁ r)
      have hprod_eq : (m₀ + m₁).prod = mkIdeal a b := by
        rw [Multiset.prod_add]
        dsimp only [mkIdeal, m₀, m₁]
        congr 1
        · rw [Multiset.prod_bind]
          simp only [Multiset.prod_replicate]
          exact (Finset.prod_eq_multiset_prod _ _).symm
        · rw [Multiset.prod_bind]
          simp only [Multiset.prod_replicate]
          exact (Finset.prod_eq_multiset_prod _ _).symm
      have hprime_m : ∀ I ∈ m₀ + m₁, Prime I := by
        intro I hI
        rcases Multiset.mem_add.mp hI with hI | hI
        · rcases Multiset.mem_bind.mp hI with ⟨r, hr, hIr⟩
          have hr' : r ∈ a.primeFactors := hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (haB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') h)
          rw [Multiset.eq_of_mem_replicate hIr]
          exact Ideal.prime_of_isPrime (hq_spec r hrp hrB).2.2.2.1 (hq_spec r hrp hrB).2.1
        · rcases Multiset.mem_bind.mp hI with ⟨r, hr, hIr⟩
          have hr' : r ∈ b.primeFactors := hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (hbB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') h)
          rw [Multiset.eq_of_mem_replicate hIr]
          exact Ideal.prime_of_isPrime (hq_spec r hrp hrB).2.2.2.2.1 (hq_spec r hrp hrB).2.2.1
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (mkIdeal a b) = m₀ + m₁ := by
        rw [← hprod_eq]
        have hsub : Subsingleton (Ideal (𝓞 L))ˣ := ⟨fun u v => Units.ext (by
          rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.isUnit_iff.mp v.isUnit])⟩
        exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime_m
      have hq₀_ne_q₁ : ∀ r₁ r₂ : ℕ, r₁.Prime → ¬ r₁ ∣ B → r₂.Prime → ¬ r₂ ∣ B → q₀ r₁ ≠ q₁ r₂ := by
        intro r₁ r₂ hr₁ hr₁B hr₂ hr₂B hEq
        by_cases hrr : r₁ = r₂
        · subst hrr; exact (hq_spec r₁ hr₁ hr₁B).1 hEq
        · have hn := congrArg Ideal.absNorm hEq
          rw [(hq_spec r₁ hr₁ hr₁B).2.2.2.2.2.1, (hq_spec r₂ hr₂ hr₂B).2.2.2.2.2.2] at hn
          exact hrr hn
      have hq₀_inj : ∀ r₁ r₂ : ℕ, r₁.Prime → ¬ r₁ ∣ B → r₂.Prime → ¬ r₂ ∣ B → q₀ r₁ = q₀ r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₁B hr₂ hr₂B hEq
        have hn := congrArg Ideal.absNorm hEq
        rwa [(hq_spec r₁ hr₁ hr₁B).2.2.2.2.2.1, (hq_spec r₂ hr₂ hr₂B).2.2.2.2.2.1] at hn
      have hq₁_inj : ∀ r₁ r₂ : ℕ, r₁.Prime → ¬ r₁ ∣ B → r₂.Prime → ¬ r₂ ∣ B → q₁ r₁ = q₁ r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₁B hr₂ hr₂B hEq
        have hn := congrArg Ideal.absNorm hEq
        rwa [(hq_spec r₁ hr₁ hr₁B).2.2.2.2.2.2, (hq_spec r₂ hr₂ hr₂B).2.2.2.2.2.2] at hn
      rw [hnf_eq, Multiset.count_add, Multiset.count_add]
      constructor
      · have h1 : Multiset.count (q₀ p) m₁ = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases Multiset.mem_bind.mp hmem with ⟨r, hr, hIr⟩
          have hr' : r ∈ b.primeFactors := hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (hbB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') h)
          exact hq₀_ne_q₁ p r hp hpB hrp hrB (Multiset.eq_of_mem_replicate hIr)
        have h0 : Multiset.count (q₀ p) m₀ = a.factorization p := by
          dsimp only [m₀]
          rw [Multiset.count_bind]
          change ∑ r ∈ a.primeFactors, Multiset.count (q₀ p) (Multiset.replicate (a.factorization r) (q₀ r)) = _
          by_cases hpa : p ∈ a.primeFactors
          · rw [Finset.sum_eq_single p]
            · simp
            · intro r hr hrne
              have hrp := Nat.prime_of_mem_primeFactors hr
              have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (haB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) h)
              rw [Multiset.count_replicate, if_neg (fun h => hrne (hq₀_inj r p hrp hrB hp hpB h))]
            · intro h; exact absurd hpa h
          · have hz : a.factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]; right; left
              intro h; exact hpa (Nat.mem_primeFactors.mpr ⟨hp, h, ha.ne'⟩)
            rw [hz]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrp := Nat.prime_of_mem_primeFactors hr
            have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (haB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) h)
            rw [Multiset.count_replicate, if_neg (fun h => hpa (hq₀_inj r p hrp hrB hp hpB h ▸ hr))]
        omega
      · have h0 : Multiset.count (q₁ p) m₀ = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases Multiset.mem_bind.mp hmem with ⟨r, hr, hIr⟩
          have hr' : r ∈ a.primeFactors := hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (haB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') h)
          exact hq₀_ne_q₁ r p hrp hrB hp hpB (Multiset.eq_of_mem_replicate hIr).symm
        have h1 : Multiset.count (q₁ p) m₁ = b.factorization p := by
          dsimp only [m₁]
          rw [Multiset.count_bind]
          change ∑ r ∈ b.primeFactors, Multiset.count (q₁ p) (Multiset.replicate (b.factorization r) (q₁ r)) = _
          by_cases hpb : p ∈ b.primeFactors
          · rw [Finset.sum_eq_single p]
            · simp
            · intro r hr hrne
              have hrp := Nat.prime_of_mem_primeFactors hr
              have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (hbB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) h)
              rw [Multiset.count_replicate, if_neg (fun h => hrne (hq₁_inj r p hrp hrB hp hpB h))]
            · intro h; exact absurd hpb h
          · have hz : b.factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]; right; left
              intro h; exact hpb (Nat.mem_primeFactors.mpr ⟨hp, h, hb.ne'⟩)
            rw [hz]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrp := Nat.prime_of_mem_primeFactors hr
            have hrB : ¬ r ∣ B := fun h => hrp.not_dvd_one (hbB ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) h)
            rw [Multiset.count_replicate, if_neg (fun h => hpb (hq₁_inj r p hrp hrB hp hpB h ▸ hr))]
        omega
    have hfac_eq : a₁.factorization = a₂.factorization ∧ b₁.factorization = b₂.factorization := by
      constructor <;> ext p
      · by_cases hp : p.Prime
        · by_cases hpB : p ∣ B
          · have h1 : ¬ p ∣ a₁ := fun h => hp.not_dvd_one (ha₁B ▸ Nat.dvd_gcd h hpB)
            have h2 : ¬ p ∣ a₂ := fun h => hp.not_dvd_one (ha₂B ▸ Nat.dvd_gcd h hpB)
            rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
          · have hc1 := (hcount a₁ b₁ ha₁ hb₁ ha₁B hb₁B p hp hpB).1
            have hc2 := (hcount a₂ b₂ ha₂ hb₂ ha₂B hb₂B p hp hpB).1
            rw [heq] at hc1; omega
        · rw [Nat.factorization_eq_zero_of_not_prime a₁ hp, Nat.factorization_eq_zero_of_not_prime a₂ hp]
      · by_cases hp : p.Prime
        · by_cases hpB : p ∣ B
          · have h1 : ¬ p ∣ b₁ := fun h => hp.not_dvd_one (hb₁B ▸ Nat.dvd_gcd h hpB)
            have h2 : ¬ p ∣ b₂ := fun h => hp.not_dvd_one (hb₂B ▸ Nat.dvd_gcd h hpB)
            rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
          · have hc1 := (hcount a₁ b₁ ha₁ hb₁ ha₁B hb₁B p hp hpB).2
            have hc2 := (hcount a₂ b₂ ha₂ hb₂ ha₂B hb₂B p hp hpB).2
            rw [heq] at hc1; omega
        · rw [Nat.factorization_eq_zero_of_not_prime b₁ hp, Nat.factorization_eq_zero_of_not_prime b₂ hp]
    exact ⟨Nat.eq_of_factorization_eq ha₁.ne' ha₂.ne' (fun p => congrFun (congrArg DFunLike.coe hfac_eq.1) p),
      Nat.eq_of_factorization_eq hb₁.ne' hb₂.ne' (fun p => congrFun (congrArg DFunLike.coe hfac_eq.2) p)⟩
  -- Compare ideal count `≤ X` against `NumberField.Ideal.tendsto_norm_le_div_atTop L`!
  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop L
  set res : ℝ := (2 ^ NumberField.InfinitePlace.nrRealPlaces L *
    (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces L *
    NumberField.Units.regulator L * classNumber L) /
    (NumberField.Units.torsionOrder L * Real.sqrt |discr L|)
  -- Choose `m` so `m / (2 * B^2) > res + 2`
  obtain ⟨m, hm⟩ := exists_nat_gt ((res + 2) * (2 * (B : ℝ) ^ 2))
  let K : ℕ := 2 ^ m
  have hharm : (res + 2) * (B : ℝ) ^ 2 < ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
    have h1 := harmonic_dyadic m
    have hB2 : 0 < (B : ℝ) ^ 2 := by positivity
    nlinarith
  have hlim_lt : ∀ᶠ s : ℝ in atTop,
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s < res + 1 :=
    htend.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hlim_lt
  obtain ⟨s₀, hs₀⟩ := hlim_lt
  obtain ⟨X, hX⟩ := exists_nat_gt (max (max s₀ 1) ((K : ℝ) + 1))
  have hXs₀ : s₀ ≤ (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hX)
  have hXpos : 0 < (X : ℝ) := lt_of_lt_of_le (by norm_num)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt hX))
  have hXK : (K : ℝ) < (X : ℝ) := lt_of_lt_of_le (by linarith)
    (le_trans (le_max_right _ _) (le_of_lt hX))
  -- Build injection from `Finset.sigma (Finset.Icc 1 K) (fun k => Finset.range (X / (B ^ 2 * k)))`
  let dom : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 K).sigma fun k => Finset.range (X / (B ^ 2 * k))
  let φ : (Σ _ : ℕ, ℕ) → Ideal (𝓞 L) := fun p => mkIdeal (B * (p.1 - 1) + 1) (B * p.2 + 1)
  have hcop : ∀ n : ℕ, Nat.Coprime (B * n + 1) B := fun n => by
    rw [Nat.coprime_mul_left_add_left]; exact Nat.coprime_one_left B
  have hφ_norm : ∀ p ∈ dom, Ideal.absNorm (φ p) ≤ X := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
    have hk1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hk).1
    have hjlt : p.2 < X / (B ^ 2 * p.1) := Finset.mem_range.mp hj
    rw [hmk_norm _ _ (by omega) (by omega) (hcop _) (hcop _)]
    have h1 : B * (p.1 - 1) + 1 ≤ B * p.1 := by
      have : B * (p.1 - 1) + B = B * p.1 := by
        calc B * (p.1 - 1) + B = B * (p.1 - 1 + 1) := by ring
          _ = B * p.1 := by rw [Nat.sub_add_cancel hk1]
      omega
    have h2 : B * p.2 + 1 ≤ B * (p.2 + 1) := by
      have : B * p.2 + B = B * (p.2 + 1) := by rw [← Nat.mul_succ]
      omega
    calc (B * (p.1 - 1) + 1) * (B * p.2 + 1)
        ≤ (B * p.1) * (B * (p.2 + 1)) := Nat.mul_le_mul h1 h2
      _ = (B ^ 2 * p.1) * (p.2 + 1) := by ring
      _ ≤ (B ^ 2 * p.1) * (X / (B ^ 2 * p.1)) := Nat.mul_le_mul_left _ hjlt
      _ ≤ X := Nat.mul_div_le X _
  have hφ_inj : Set.InjOn φ (dom : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hk₁ : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1).1
    have hk₂ : 1 ≤ p₂.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1).1
    obtain ⟨ha, hb⟩ := hmk_inj _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (hcop _) (hcop _) (hcop _) (hcop _) hEq
    have h1 : p₁.1 = p₂.1 := by
      have : B * (p₁.1 - 1) = B * (p₂.1 - 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hBpos this
      omega
    have h2 : p₁.2 = p₂.2 := by
      have : B * p₁.2 = B * p₂.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hBpos this
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at *; exact ⟨h1, heq_of_eq h2⟩
  have hfin_tgt : Finite {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} := by
    have hsub : {I : Ideal (𝓞 L) | (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} ⊆
        ⋃ n ∈ (Finset.range (X + 1) : Set ℕ), {I : Ideal (𝓞 L) | Ideal.absNorm I = n} := by
      intro I hI
      have hle : Ideal.absNorm I ≤ X := by exact_mod_cast hI
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) rfl
    exact Set.Finite.to_subtype
      (((Finset.range (X + 1)).finite_toSet.biUnion fun n _ =>
        Ideal.finite_setOfPred_absNorm_eq n).subset hsub)
  have hcard_le : dom.card ≤ Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} := by
    let f : ↥dom → {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} :=
      fun p => ⟨φ p.1, by exact_mod_cast hφ_norm p.1 p.2⟩
    have hf_inj : Function.Injective f := fun p₁ p₂ h =>
      Subtype.ext (hφ_inj p₁.2 p₂.2 (congrArg Subtype.val h))
    have := Nat.card_le_card_of_injective f hf_inj
    simpa [Nat.card_eq_fintype_card] using this
  have hdom_card : (dom.card : ℝ) = ∑ k ∈ Finset.Icc 1 K, ((X / (B ^ 2 * k) : ℕ) : ℝ) := by
    rw [Finset.card_sigma]; simp
  have hlower : (X : ℝ) / (B : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) - (K : ℝ) ≤
      (dom.card : ℝ) := by
    rw [hdom_card]
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        (X : ℝ) / ((B : ℝ) ^ 2 * (k : ℝ)) - 1 ≤ ((X / (B ^ 2 * k) : ℕ) : ℝ) := by
      intro k hk
      have hkpos : 0 < B ^ 2 * k := mul_pos (pow_pos hBpos 2) (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hdiv : X < (X / (B ^ 2 * k) + 1) * (B ^ 2 * k) := by
        have := Nat.div_add_mod X (B ^ 2 * k)
        have hmod := Nat.mod_lt X hkpos
        nlinarith
      have hdivR : (X : ℝ) < (((X / (B ^ 2 * k) : ℕ) : ℝ) + 1) * ((B : ℝ) ^ 2 * (k : ℝ)) := by
        exact_mod_cast hdiv
      have hden : 0 < (B : ℝ) ^ 2 * (k : ℝ) := by exact_mod_cast hkpos
      rw [sub_le_iff_le_add, div_le_iff₀ hden]
      exact le_of_lt hdivR
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one] at hsum
    have hfac : ∑ k ∈ Finset.Icc 1 K, (X : ℝ) / ((B : ℝ) ^ 2 * (k : ℝ)) =
        (X : ℝ) / (B : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hupper := hs₀ (X : ℝ) hXs₀
  have hcardR : (dom.card : ℝ) ≤ (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} : ℝ) := by
    exact_mod_cast hcard_le
  have hdiv_ge : (1 / (B : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) - (K : ℝ) / (X : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} : ℝ) / (X : ℝ) := by
    have h1 : ((X : ℝ) / (B : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) - (K : ℝ)) / (X : ℝ) ≤
        (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (X : ℝ)} : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right (le_trans hlower hcardR) (le_of_lt hXpos)
    have heq : ((X : ℝ) / (B : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) - (K : ℝ)) / (X : ℝ) =
        (1 / (B : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) - (K : ℝ) / (X : ℝ) := by
      field_simp [ne_of_gt hXpos]
    linarith
  have hKX : (K : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr hXK
  have hgt : res + 2 < (1 / (B : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) := by
    have hB2 : 0 < (B : ℝ) ^ 2 := by positivity
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hB2]
    exact hharm
  linarith

private lemma mem_rat_of_cofinite_mod_eq_nat (E : Type*) [Field E] [NumberField E]
    (c : E) (hmod : ∃ num den : 𝓞 E, den ≠ 0 ∧ (den : E) * c = (num : E) ∧
      ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
        Ideal.Quotient.mk w.asIdeal den ≠ 0 ∧
          ∃ j : ℕ, Ideal.Quotient.mk w.asIdeal num =
            (j : 𝓞 E ⧸ w.asIdeal) * Ideal.Quotient.mk w.asIdeal den) :
    ∃ q : ℚ, (q : E) = c := by
  classical
  obtain ⟨num, den, hden0, hden_eq, hmod_ev⟩ := hmod
  let L : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({c} : Set E)
  haveI : NumberField L := {
    to_charZero := inferInstance
    to_finiteDimensional := Module.Finite.of_injective L.val.toLinearMap L.val.injective }
  -- Show `Module.finrank ℚ L = 1`
  have hfin1 : Module.finrank ℚ L = 1 := by
    by_contra hne1
    have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
    have hge2 : 2 ≤ Module.finrank ℚ L := by omega
    -- Clear denominator of `c` in `L` to get an integer `α = Nnat * cL ∈ 𝓞 L` generating `L` over `ℚ`
    let cL : L := ⟨c, IntermediateField.subset_adjoin ℚ {c} (Set.mem_singleton c)⟩
    have hcL_val : (cL : E) = c := rfl
    have hex_int : ∃ Nnat : ℕ, 0 < Nnat ∧ IsIntegral ℤ ((Nnat : L) * cL) := by
      have halg : IsIntegral ℚ cL := Algebra.IsIntegral.isIntegral cL
      let mp := minpoly ℚ cL
      let D : ℕ := ∏ i ∈ mp.support, (mp.coeff i).den
      have hDpos : 0 < D := Finset.prod_pos fun i _ => (mp.coeff i).den_pos
      let p : Polynomial ℤ :=
        Polynomial.X ^ mp.natDegree +
          ∑ i ∈ Finset.range mp.natDegree,
            Polynomial.monomial i (((D : ℚ) ^ (mp.natDegree - i) * mp.coeff i).num)
      have hD_int : ∀ i < mp.natDegree, (((D : ℚ) ^ (mp.natDegree - i) * mp.coeff i).num : ℚ) =
          (D : ℚ) ^ (mp.natDegree - i) * mp.coeff i := by
        intro i hi
        by_cases hmem : i ∈ mp.support
        · have hdvd : (mp.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hmem
          have hpow : (D : ℚ) ^ (mp.natDegree - i) = (D : ℚ) * (D : ℚ) ^ (mp.natDegree - i - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have h1 : (D : ℚ) * mp.coeff i = ((D / (mp.coeff i).den : ℕ) * (mp.coeff i).num : ℤ) := by
            push_cast
            have hdiv : ((D / (mp.coeff i).den : ℕ) : ℚ) * ((mp.coeff i).den : ℚ) = (D : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hrat := Rat.mul_den_eq_num (mp.coeff i)
            have hne : ((mp.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mp.coeff i).den_pos.ne'
            apply mul_right_cancel₀ hne
            calc (D : ℚ) * mp.coeff i * ((mp.coeff i).den : ℚ)
                = (D : ℚ) * (mp.coeff i * ((mp.coeff i).den : ℚ)) := by ring
              _ = (D : ℚ) * ((mp.coeff i).num : ℚ) := by rw [hrat]
              _ = (((D / (mp.coeff i).den : ℕ) : ℚ) * ((mp.coeff i).den : ℚ)) * ((mp.coeff i).num : ℚ) := by rw [hdiv]
              _ = ((D / (mp.coeff i).den : ℕ) : ℚ) * ((mp.coeff i).num : ℚ) * ((mp.coeff i).den : ℚ) := by ring
          have h2 : (D : ℚ) ^ (mp.natDegree - i) * mp.coeff i =
              (((D : ℤ) ^ (mp.natDegree - i - 1) * ((D / (mp.coeff i).den : ℕ) * (mp.coeff i).num) : ℤ) : ℚ) := by
            rw [hpow, mul_assoc, mul_comm ((D : ℚ) ^ _), ← mul_assoc, h1]
            simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            ring
          rw [h2, Rat.num_intCast]
        · have h0 : mp.coeff i = 0 := Polynomial.notMem_support_iff.mp hmem
          simp [h0]
      refine ⟨D, hDpos, p, ?_, ?_⟩
      · dsimp only [p]
        refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) ?_
        by_cases h0 : mp.natDegree = 0
        · simp [h0]
        · rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro i hi
          refine lt_of_le_of_lt (Polynomial.degree_monomial_le i _) ?_
          exact_mod_cast Finset.mem_range.mp hi
      · have hev : Polynomial.eval₂ (algebraMap ℤ L) ((D : L) * cL) p =
            (D : L) ^ mp.natDegree * Polynomial.aeval cL mp := by
          dsimp only [p]
          rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum]
          have hmp_split : Polynomial.aeval cL mp =
              cL ^ mp.natDegree + ∑ i ∈ Finset.range mp.natDegree, (mp.coeff i : L) * cL ^ i := by
            rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
            have hmon : mp.coeff mp.natDegree = 1 := minpoly.monic halg
            simp [Algebra.smul_def, hmon]
          rw [hmp_split, mul_add, mul_pow, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < mp.natDegree := Finset.mem_range.mp hi
          rw [Polynomial.eval₂_monomial, mul_pow]
          have hq : (((D : ℚ) ^ (mp.natDegree - i) * mp.coeff i).num : L) =
              (D : L) ^ (mp.natDegree - i) * (mp.coeff i : L) := by
            have := congrArg (algebraMap ℚ L) (hD_int i hilt)
            simpa using this
          change (((D : ℚ) ^ (mp.natDegree - i) * mp.coeff i).num : L) * ((D : L) ^ i * cL ^ i) = _
          rw [hq]
          have hpow : (D : L) ^ (mp.natDegree - i) * (D : L) ^ i = (D : L) ^ mp.natDegree := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hilt)]
          calc (D : L) ^ (mp.natDegree - i) * (mp.coeff i : L) * ((D : L) ^ i * cL ^ i)
              = ((D : L) ^ (mp.natDegree - i) * (D : L) ^ i) * ((mp.coeff i : L) * cL ^ i) := by ring
            _ = (D : L) ^ mp.natDegree * ((mp.coeff i : L) * cL ^ i) := by rw [hpow]
        rw [hev, minpoly.aeval, mul_zero]
    obtain ⟨Nnat, hN_pos, hα_int⟩ := hex_int
    have hNnat_ne : (Nnat : L) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    let α : 𝓞 L := ⟨(Nnat : L) * cL, hα_int⟩
    -- Since `L = ℚ(cL) = ℚ(α)` and `𝓞 L` is finite over `ℤ`, `∃ M : ℕ, 0 < M ∧ ∀ x : 𝓞 L, M * x ∈ Algebra.adjoin ℤ {α}`
    have hspan_L : ∀ x : L, ∃ (M : ℕ) (p : Polynomial ℤ), 0 < M ∧
        (M : L) * x = Polynomial.aeval (α : L) p := by
      intro x
      have hx_mem : x ∈ IntermediateField.adjoin ℚ ({(α : L)} : Set L) := by
        have hc_in : cL ∈ IntermediateField.adjoin ℚ ({(α : L)} : Set L) := by
          have h1 : (α : L) ∈ IntermediateField.adjoin ℚ ({(α : L)} : Set L) :=
            IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
          have h2 : algebraMap ℚ L (Nnat : ℚ)⁻¹ ∈ IntermediateField.adjoin ℚ ({(α : L)} : Set L) :=
            IntermediateField.algebraMap_mem _ _
          have hmul := (IntermediateField.adjoin ℚ ({(α : L)} : Set L)).mul_mem h2 h1
          have heq : algebraMap ℚ L (Nnat : ℚ)⁻¹ * (α : L) = cL := by
            rw [map_inv₀, map_natCast]
            change (Nnat : L)⁻¹ * ((Nnat : L) * cL) = cL
            rw [inv_mul_cancel_left₀ hNnat_ne]
          rwa [heq] at hmul
        have htop : IntermediateField.adjoin ℚ ({(α : L)} : Set L) = ⊤ := by
          rw [eq_top_iff]
          intro y _
          have hy_ad : y.1 ∈ IntermediateField.adjoin ℚ ({c} : Set E) := y.2
          have hle : L ≤ (IntermediateField.adjoin ℚ ({(α : L)} : Set L)).map L.val := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ rfl
            exact ⟨cL, hc_in, rfl⟩
          obtain ⟨z, hz, hzy⟩ := hle hy_ad
          rwa [← Subtype.ext hzy]
        rw [htop]; trivial
      -- Since `α` is integral over `ℤ` hence algebraic over `ℚ`, `IntermediateField.adjoin ℚ {α}` equals `Algebra.adjoin ℚ {α}`!
      have halg : IsAlgebraic ℚ (α : L) := (hα_int.tower_top (A := ℚ)).isAlgebraic
      have hx_sub : x ∈ (IntermediateField.adjoin ℚ ({(α : L)} : Set L)).toSubalgebra := hx_mem
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx_sub
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_sub
      rcases hx_sub with ⟨q, hq⟩
      -- Clear rational denominators of `q : Polynomial ℚ`
      let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
      have hDpos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).den_pos
      let p : Polynomial ℤ := ∑ i ∈ q.support, Polynomial.monomial i
        ((q.coeff i).num * (D / (q.coeff i).den : ℕ))
      refine ⟨D, p, hDpos, ?_⟩
      rw [← hq]
      have hq_eq : (D : ℚ) • q = p.map (Int.castRingHom ℚ) := by
        ext i
        simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map, Int.coe_castRingHom]
        dsimp only [p]
        rw [Polynomial.finset_sum_coeff]
        by_cases hi : i ∈ q.support
        · rw [Finset.sum_eq_single i]
          · simp only [Polynomial.coeff_monomial_same, Int.cast_mul, Int.cast_natCast]
            have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
            have hmul : ((D / (q.coeff i).den : ℕ) : ℚ) * ((q.coeff i).den : ℚ) = (D : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hrat := Rat.mul_den_eq_num (q.coeff i)
            have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).den_pos.ne'
            apply mul_right_cancel₀ hden_ne
            linear_combination (D : ℚ) * hrat - (q.coeff i).num * hmul
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro h; exact absurd hi h
        · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
          rw [h0, mul_zero, eq_comm, Int.cast_eq_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [Polynomial.coeff_monomial, hji]
      have hmap := congrArg (Polynomial.aeval (α : L)) hq_eq
      have hmap_eq : p.map (Int.castRingHom ℚ) = p.map (algebraMap ℤ ℚ) := rfl
      rw [hmap_eq] at hmap
      simp only [map_smul, Polynomial.aeval_map_algebraMap] at hmap
      simpa [Algebra.smul_def] using hmap
    -- Using a finite `ℤ`-basis of `𝓞 L`, get a single `M : ℕ` (`0 < M`) working for ALL `x : 𝓞 L`!
    let b := NumberField.RingOfIntegers.basis L
    have hbasis_mul : ∀ i, ∃ (M : ℕ) (p : Polynomial ℤ), 0 < M ∧
        (M : 𝓞 L) * b i = Polynomial.aeval α p := by
      intro i
      obtain ⟨M, p, hM, hMp⟩ := hspan_L (b i : L)
      refine ⟨M, p, hM, Subtype.ext ?_⟩
      change (M : L) * (b i : L) = (IsScalarTower.toAlgHom ℤ (𝓞 L) L) (Polynomial.aeval α p)
      rw [← Polynomial.aeval_algHom_apply]
      exact hMp
    choose Mi pi hMi hpi using hbasis_mul
    let M : ℕ := ∏ i, Mi i
    have hMpos : 0 < M := Finset.prod_pos fun i _ => hMi i
    have hM_all : ∀ x : 𝓞 L, ∃ p : Polynomial ℤ, (M : 𝓞 L) * x = Polynomial.aeval α p := by
      intro x
      have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      refine ⟨∑ i, Polynomial.C (b.repr x i * (M / Mi i : ℕ)) * pi i, ?_⟩
      rw [map_sum]
      conv_lhs => rw [hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_C, ← hpi i]
      have hdvd : Mi i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hMeq : (M / Mi i : ℕ) * Mi i = M := Nat.div_mul_cancel hdvd
      have hMeqO : ((M / Mi i : ℕ) : 𝓞 L) * (Mi i : 𝓞 L) = (M : 𝓞 L) := by exact_mod_cast hMeq
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, eq_intCast]
      rw [← hMeqO]
      ring
    -- Collect the finite set of rational primes lying under bad `w : HeightOneSpectrum (𝓞 E)`
    have hbad_w_fin : {w : HeightOneSpectrum (𝓞 E) |
        ¬ (Ideal.Quotient.mk w.asIdeal den ≠ 0 ∧
           ∃ j : ℕ, Ideal.Quotient.mk w.asIdeal num =
             (j : 𝓞 E ⧸ w.asIdeal) * Ideal.Quotient.mk w.asIdeal den)}.Finite :=
      Filter.eventually_cofinite.mp hmod_ev
    let badPrimes : Set ℕ :=
      (fun w : HeightOneSpectrum (𝓞 E) => ringChar (𝓞 E ⧸ w.asIdeal)) ''
        {w : HeightOneSpectrum (𝓞 E) |
          ¬ (Ideal.Quotient.mk w.asIdeal den ≠ 0 ∧
             ∃ j : ℕ, Ideal.Quotient.mk w.asIdeal num =
               (j : 𝓞 E ⧸ w.asIdeal) * Ideal.Quotient.mk w.asIdeal den)}
    have hbad_fin : badPrimes.Finite := hbad_w_fin.image _
    -- Also exclude primes dividing `M * Nnat * (discr L).natAbs`
    let badAll : Set ℕ := badPrimes ∪ {p : ℕ | p ∣ M * Nnat * (discr L).natAbs}
    have hbadAll_fin : badAll.Finite := by
      refine hbad_fin.union ?_
      have hnz : M * Nnat * (discr L).natAbs ≠ 0 :=
        mul_ne_zero (mul_ne_zero hMpos.ne' hN_pos.ne') (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))
      exact (Nat.divisors (M * Nnat * (discr L).natAbs)).finite_toSet.subset
        fun p hp => Nat.mem_divisors.mpr ⟨hp, hnz⟩
    -- Now apply `finrank_eq_one_of_cofinite_two_norm_p_primes`!
    apply finrank_eq_one_of_cofinite_two_norm_p_primes L
    rw [Filter.eventually_cofinite]
    refine hbadAll_fin.subset fun p hp => ?_
    by_contra hnot_bad
    have hnot_badP : p ∉ badPrimes := fun h => hnot_bad (Or.inl h)
    have hndvd_all : ¬ p ∣ M * Nnat * (discr L).natAbs := fun h => hnot_bad (Or.inr h)
    have hp_prime : p.Prime := by
      by_contra hnp
      exact hp (fun h => absurd h hnp)
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hndvd_M : ¬ p ∣ M := fun h => hndvd_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hndvd_N : ¬ p ∣ Nnat := fun h => hndvd_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hndvd_discr : ¬ (p : ℤ) ∣ discr L := fun h =>
      hndvd_all (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _)
    -- Every prime `q` of `𝓞 L` lying over `Ideal.span {(p : ℤ)}` has `ramificationIdx = 1` AND `inertiaDeg = 1` AND `absNorm = p`!
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    haveI : pI.IsPrime := (Ideal.span_singleton_prime hp_int_prime.ne_zero).mpr hp_int_prime
    haveI : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_int_prime.irreducible
    have hunram : Algebra.IsUnramifiedIn (𝓞 L) pI :=
      (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hp_int_prime).mp hndvd_discr
    have hq_props : ∀ q : pI.primesOver (𝓞 L),
        q.1.ramificationIdx ℤ = 1 ∧ q.1.inertiaDeg ℤ = 1 ∧ Ideal.absNorm q.1 = p := by
      intro q
      haveI : q.1.IsPrime := q.2.1
      haveI : q.1.LiesOver pI := q.2.2
      have hq_ne_bot : q.1 ≠ ⊥ := by
        intro hbot
        have hmem : ((p : ℤ) : 𝓞 L) ∈ q.1 := by
          have hover := (Ideal.liesOver_iff q.1 pI).mp q.2.2
          have hp_in : (p : ℤ) ∈ q.1.under ℤ := by
            rw [← hover]
            exact Ideal.mem_span_singleton_self (p : ℤ)
          exact Ideal.mem_comap.mp hp_in
        rw [hbot, Ideal.mem_bot] at hmem
        exact hp_int_prime.ne_zero (Int.cast_eq_zero.mp hmem)
      haveI : q.1.IsMaximal := q.2.1.isMaximal hq_ne_bot
      have hram1 : q.1.ramificationIdx ℤ = 1 := hunram.ramificationIdx_eq_one q.2.2
      -- Lift `q.1` to a prime `w` of `𝓞 E` via `Ideal.exists_ideal_over_prime_of_isIntegral`!
      let inclO : 𝓞 L →+* 𝓞 E :=
        { toFun := fun x => ⟨L.val (x : L), x.2.map L.val⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      letI : Algebra (𝓞 L) (𝓞 E) := inclO.toAlgebra
      haveI : Algebra.IsIntegral (𝓞 L) (𝓞 E) := ⟨fun x =>
        (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
      have hcom_bot : Ideal.comap (algebraMap (𝓞 L) (𝓞 E)) (⊥ : Ideal (𝓞 E)) ≤ q.1 := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot] at hx
        have hxE : ((x : L) : E) = 0 := congrArg (algebraMap (𝓞 E) E) (show inclO x = 0 from hx)
        have hx0 : x = 0 := Subtype.ext (Subtype.ext hxE)
        rw [hx0]; exact q.1.zero_mem
      obtain ⟨W, _, hWprime, hWover⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral q.1 (⊥ : Ideal (𝓞 E)) hcom_bot
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have : q.1 = ⊥ := by
          rw [← hWover, hbot]
          ext x
          simp only [Ideal.mem_comap, Ideal.mem_bot]
          exact ⟨fun hx => Subtype.ext (Subtype.ext (congrArg (algebraMap (𝓞 E) E) (show inclO x = 0 from hx))),
            fun hx => by rw [hx, map_zero]⟩
        exact hq_ne_bot this
      let w : HeightOneSpectrum (𝓞 E) := ⟨W, hWprime, hW_ne_bot⟩
      haveI : w.asIdeal.IsMaximal := w.isMaximal
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      letI : Field (𝓞 L ⧸ q.1) := Ideal.Quotient.field q.1
      -- Show `ringChar (𝓞 E ⧸ w.asIdeal) = p`!
      have hp_in_W : (p : 𝓞 E) ∈ w.asIdeal := by
        have hp_in_q : (p : 𝓞 L) ∈ q.1 := by
          have hover := (Ideal.liesOver_iff q.1 pI).mp q.2.2
          have h1 : (p : ℤ) ∈ pI := Ideal.mem_span_singleton_self (p : ℤ)
          rw [hover] at h1
          simpa using h1
        rw [← hWover] at hp_in_q
        exact hp_in_q
      have hcharW : ringChar (𝓞 E ⧸ w.asIdeal) = p := by
        have h0 : (p : 𝓞 E ⧸ w.asIdeal) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
          exact hp_in_W
        have hdvd := (CharP.cast_eq_zero_iff (𝓞 E ⧸ w.asIdeal) (ringChar (𝓞 E ⧸ w.asIdeal)) p).mp h0
        have hne1 : ringChar (𝓞 E ⧸ w.asIdeal) ≠ 1 := by
          intro h1
          have hch : CharP (𝓞 E ⧸ w.asIdeal) 1 := h1 ▸ ringChar.charP _
          have h10 : ((1 : ℕ) : 𝓞 E ⧸ w.asIdeal) = 0 := (hch.cast_eq_zero_iff 1).mpr (dvd_refl 1)
          rw [Nat.cast_one] at h10
          exact one_ne_zero h10
        rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp'
        · exact absurd h1 hne1
        · exact hp'
      -- Therefore `w` is NOT bad!
      have hw_good : Ideal.Quotient.mk w.asIdeal den ≠ 0 ∧
          ∃ j : ℕ, Ideal.Quotient.mk w.asIdeal num =
            (j : 𝓞 E ⧸ w.asIdeal) * Ideal.Quotient.mk w.asIdeal den := by
        by_contra hbad_w
        exact hnot_badP ⟨w, hbad_w, hcharW⟩
      obtain ⟨hden_w, j, hj_w⟩ := hw_good
      -- Deduce `Ideal.Quotient.mk q.1 α = (Nnat * j : 𝓞 L ⧸ q.1)` via the injective map `𝓞 L ⧸ q.1 →+* 𝓞 E ⧸ w.asIdeal`!
      let emb : (𝓞 L ⧸ q.1) →+* (𝓞 E ⧸ w.asIdeal) :=
        Ideal.Quotient.lift q.1 ((Ideal.Quotient.mk w.asIdeal).comp inclO) (fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          rw [← hWover] at hx
          exact hx)
      have hα_rel : den * inclO α = (Nnat : 𝓞 E) * num := by
        apply Subtype.ext
        change (den : E) * ((Nnat : E) * c) = (Nnat : E) * (num : E)
        linear_combination (Nnat : E) * hden_eq
      have hα_emb : emb (Ideal.Quotient.mk q.1 α) = ((Nnat * j : ℕ) : 𝓞 E ⧸ w.asIdeal) := by
        have h1 := congrArg (Ideal.Quotient.mk w.asIdeal) hα_rel
        simp only [map_mul, map_natCast] at h1
        rw [hj_w] at h1
        have h3 : Ideal.Quotient.mk w.asIdeal den * Ideal.Quotient.mk w.asIdeal (inclO α) =
            Ideal.Quotient.mk w.asIdeal den * ((Nnat * j : ℕ) : 𝓞 E ⧸ w.asIdeal) := by
          push_cast; linear_combination h1
        exact mul_left_cancel₀ hden_w h3
      have hα_q : Ideal.Quotient.mk q.1 α = ((Nnat * j : ℕ) : 𝓞 L ⧸ q.1) := by
        apply emb.injective
        rw [hα_emb, map_natCast]
      -- Hence the canonical map `ℤ ⧸ pI →+* 𝓞 L ⧸ q.1` is SURJECTIVE!
      have hsurj : Function.Surjective (Ideal.Quotient.mk q.1 ∘ (algebraMap ℤ (𝓞 L))) := by
        intro y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨P_x, hPx⟩ := hM_all x
        have h1 := congrArg (Ideal.Quotient.mk q.1) hPx
        rw [map_mul, map_natCast, Polynomial.aeval_def, Polynomial.hom_eval₂, hα_q] at h1
        -- `P_x.eval (Nnat * j : ℤ)` maps to `(M : 𝓞 L / q.1) * mk x`!
        let m_val : ℤ := P_x.eval ((Nnat * j : ℕ) : ℤ)
        have hval_eq : (M : 𝓞 L ⧸ q.1) * Ideal.Quotient.mk q.1 x = (m_val : 𝓞 L ⧸ q.1) := by
          rw [h1]
          dsimp only [m_val]
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          simp [map_sum, map_mul, map_pow]
        have hM_cop : Nat.Coprime M p := (hp_prime.coprime_iff_not_dvd.mpr hndvd_M).symm
        have huv := Nat.gcd_eq_gcd_ab M p
        let u : ℤ := Nat.gcdA M p
        let v : ℤ := Nat.gcdB M p
        rw [hM_cop] at huv
        refine ⟨u * m_val, ?_⟩
        simp only [Function.comp_apply, eq_intCast, map_intCast, Int.cast_mul]
        have hM_q : (u : 𝓞 L ⧸ q.1) * (M : 𝓞 L ⧸ q.1) = 1 := by
          have hp_q : (p : 𝓞 L ⧸ q.1) = 0 := by
            apply emb.injective
            rw [map_natCast, map_zero, ← hcharW, CharP.cast_eq_zero]
          have huv' : (1 : 𝓞 L ⧸ q.1) = (M : 𝓞 L ⧸ q.1) * (u : 𝓞 L ⧸ q.1) +
              (p : 𝓞 L ⧸ q.1) * (v : 𝓞 L ⧸ q.1) := by
            have hcast := congrArg (Int.cast (R := 𝓞 L ⧸ q.1)) huv
            simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one] using hcast
          rw [hp_q, zero_mul, add_zero] at huv'
          linear_combination -huv'
        calc (u : 𝓞 L ⧸ q.1) * (m_val : 𝓞 L ⧸ q.1)
            = (u : 𝓞 L ⧸ q.1) * ((M : 𝓞 L ⧸ q.1) * Ideal.Quotient.mk q.1 x) := by rw [hval_eq]
          _ = ((u : 𝓞 L ⧸ q.1) * (M : 𝓞 L ⧸ q.1)) * Ideal.Quotient.mk q.1 x := by ring
          _ = Ideal.Quotient.mk q.1 x := by rw [hM_q, one_mul]
      -- From surjectivity of `ℤ → 𝓞 L ⧸ q.1`, get `ℤ ⧸ pI ≃+* 𝓞 L ⧸ q.1`, hence `inertiaDeg = 1` and `absNorm = p`!
      letI : Field (ℤ ⧸ pI) := Ideal.Quotient.field pI
      let eQ : (ℤ ⧸ pI) ≃+* (𝓞 L ⧸ q.1) := RingEquiv.ofBijective
        (Ideal.Quotient.lift pI ((Ideal.Quotient.mk q.1).comp (algebraMap ℤ (𝓞 L))) (fun z hz => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          have := (Ideal.liesOver_iff q.1 pI).mp q.2.2
          rwa [this] at hz))
        ⟨RingHom.injective _, fun y => by
          obtain ⟨z, hz⟩ := hsurj y
          exact ⟨Ideal.Quotient.mk pI z, hz⟩⟩
      have hinert : q.1.inertiaDeg ℤ = 1 := by
        rw [Ideal.inertiaDeg_eq_of_isMaximal pI q.1]
        have hlin : (ℤ ⧸ pI) ≃ₗ[ℤ ⧸ pI] (𝓞 L ⧸ q.1) :=
          { toFun := eQ
            invFun := eQ.symm
            left_inv := eQ.left_inv
            right_inv := eQ.right_inv
            map_add' := map_add eQ
            map_smul' := fun r x => by
              obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
              obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
              rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]
              congr 1 }
        rw [← hlin.finrank_eq, Module.finrank_self]
      have habs : Ideal.absNorm q.1 = p := by
        rw [← Ideal.pow_inertiaDeg p q.1, hinert, pow_one]
      exact ⟨hram1, hinert, habs⟩
    -- Sum `ramificationIdx * inertiaDeg` over `pI.primesOver (𝓞 L)` to get `card = finrank ℚ L ≥ 2`!
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (p := pI) (R := ℤ) (S := 𝓞 L)
    have hones : (∑ q : pI.primesOver (𝓞 L), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) =
        Fintype.card (pI.primesOver (𝓞 L)) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hq_props q).1, (hq_props q).2.1, mul_one]
    have hrank : Module.finrank ℤ (𝓞 L) = Module.finrank ℚ L :=
      NumberField.RingOfIntegers.rank L
    rw [hones, hrank] at hsum
    have hcard_ge2 : 2 ≤ Fintype.card (pI.primesOver (𝓞 L)) := by omega
    obtain ⟨q₁, q₂, hqne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (pI.primesOver (𝓞 L)))
    have hq1_ne_bot : q₁.1 ≠ ⊥ := by
      intro hbot
      have := (hq_props q₁).2.2
      rw [hbot, Ideal.absNorm_bot] at this
      exact hp_prime.ne_zero this.symm
    have hq2_ne_bot : q₂.1 ≠ ⊥ := by
      intro hbot
      have := (hq_props q₂).2.2
      rw [hbot, Ideal.absNorm_bot] at this
      exact hp_prime.ne_zero this.symm
    exact hp fun _ => ⟨q₁.1, q₂.1, fun h => hqne (Subtype.ext h), q₁.2.1, q₂.2.1,
      hq1_ne_bot, hq2_ne_bot, (hq_props q₁).2.2, (hq_props q₂).2.2⟩
  -- Since `finrank ℚ L = 1`, `L = ⊥`, so `c ∈ range (algebraMap ℚ E)`!
  have hbot : L = ⊥ := by
    have hle : (⊥ : IntermediateField ℚ E).toSubmodule ≤ L.toSubmodule :=
      fun x hx => (bot_le : (⊥ : IntermediateField ℚ E) ≤ L) hx
    have hsub : (⊥ : IntermediateField ℚ E).toSubmodule = L.toSubmodule := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ E) = 1 :=
        IntermediateField.finrank_bot
      exact h1.trans hfin1.symm
    ext x
    exact SetLike.ext_iff.mp hsub.symm x
  have hc_mem : c ∈ (⊥ : IntermediateField ℚ E) := hbot ▸ IntermediateField.subset_adjoin ℚ {c} (Set.mem_singleton c)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hc_mem
  exact ⟨q, hq⟩

/- ### Part 3: Explicit Radical Algebraic Differential Extension -/

private lemma finiteDimensional_ratFunc_of_finite (K E : Type) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] :
    letI : Algebra (RatFunc K) (RatFunc E) := (mapRatFunc (algebraMap K E)).toAlgebra
    FiniteDimensional (RatFunc K) (RatFunc E) := by
  classical
  letI : Algebra (RatFunc K) (RatFunc E) := (mapRatFunc (algebraMap K E)).toAlgebra
  let b := Module.finBasis K E
  have hspan_poly : ∀ p : E[X],
      algebraMap E[X] (RatFunc E) p ∈
        Submodule.span (RatFunc K) (Set.range fun i => algebraMap E (RatFunc E) (b i)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | monomial n c =>
      have hc : c = ∑ i, b.repr c i • b i := (b.sum_repr c).symm
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC_eq : algebraMap E[X] (RatFunc E) (Polynomial.C c) =
          ∑ i, (algebraMap K (RatFunc K) (b.repr c i)) • algebraMap E (RatFunc E) (b i) := by
        conv_lhs => rw [hc, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Polynomial.C_mul, map_mul]
        change (algebraMap E[X] (RatFunc E) (Polynomial.C (algebraMap K E (b.repr c i)))) *
          algebraMap E (RatFunc E) (b i) =
          mapRatFunc (algebraMap K E) (algebraMap K (RatFunc K) (b.repr c i)) *
            algebraMap E (RatFunc E) (b i)
        congr 1
        rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq,
          mapRatFunc_algebraMap, Polynomial.map_C]
      rw [hC_eq, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hX : algebraMap E[X] (RatFunc E) Polynomial.X ^ n =
          mapRatFunc (algebraMap K E) (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) := by
        rw [mapRatFunc_algebraMap, Polynomial.map_pow, Polynomial.map_X, map_pow]
      rw [hX, Algebra.smul_def]
      have hcomm : mapRatFunc (algebraMap K E) (algebraMap K (RatFunc K) (b.repr c i)) *
          algebraMap E (RatFunc E) (b i) *
          mapRatFunc (algebraMap K E) (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) =
          (algebraMap K (RatFunc K) (b.repr c i) * algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) •
            algebraMap E (RatFunc E) (b i) := by
        change _ = mapRatFunc (algebraMap K E) (_ * _) * _
        rw [map_mul]; ring
      change mapRatFunc (algebraMap K E) (algebraMap K (RatFunc K) (b.repr c i)) *
        algebraMap E (RatFunc E) (b i) *
        mapRatFunc (algebraMap K E) (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) ∈ _
      rw [hcomm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Since `S := span (RatFunc K) (range b)` is a finite-dimensional `RatFunc K`-subspace containing `E[X]`,
  -- every nonzero `q ∈ E[X]` has `q⁻¹ ∈ S` (by linear dependence of powers `1, q, ..., q^d` over `RatFunc K`!)
  let S : Submodule (RatFunc K) (RatFunc E) :=
    Submodule.span (RatFunc K) (Set.range fun i => algebraMap E (RatFunc E) (b i))
  have hS_fin : FiniteDimensional (RatFunc K) S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hS_mul : ∀ x ∈ S, ∀ p : E[X], x * algebraMap E[X] (RatFunc E) p ∈ S := by
    intro x hx p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, mul_add]; exact S.add_mem h₁ h₂
    | monomial n c =>
      have hc : c = ∑ i, b.repr c i • b i := (b.sum_repr c).symm
      -- Show `S` is closed under multiplication by `algebraMap E (RatFunc E) (b i)` and by `X^n`!
      have hX_mul : ∀ y ∈ S, y * algebraMap E[X] (RatFunc E) (Polynomial.X ^ n) ∈ S := by
        intro y hy
        have hX : algebraMap E[X] (RatFunc E) (Polynomial.X ^ n) =
            mapRatFunc (algebraMap K E) (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) := by
          rw [mapRatFunc_algebraMap, Polynomial.map_pow, Polynomial.map_X]
        rw [hX]
        have : y * mapRatFunc (algebraMap K E) (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) =
            (algebraMap K[X] (RatFunc K) (Polynomial.X ^ n)) • y := by
          change _ = mapRatFunc (algebraMap K E) _ * y; ring
        rw [this]; exact S.smul_mem _ hy
      have hC_mul : ∀ y ∈ S, y * algebraMap E[X] (RatFunc E) (Polynomial.C c) ∈ S := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          have hprod : algebraMap E (RatFunc E) (b j) * algebraMap E[X] (RatFunc E) (Polynomial.C c) =
              algebraMap E[X] (RatFunc E) (Polynomial.C (b j * c)) := by
            rw [Polynomial.C_mul, map_mul]; rfl
          rw [hprod]
          exact hspan_poly (Polynomial.C (b j * c))
        · simp [S.zero_mem]
        · intro u v _ _ hu hv; rw [add_mul]; exact S.add_mem hu hv
        · intro r u _ hu; rw [smul_mul_assoc]; exact S.smul_mem r hu
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ← mul_assoc]
      exact hX_mul _ (hC_mul x hx)
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [← RatFunc.num_div_denom f, div_eq_mul_inv]
    have hq_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
    have hq_rf : algebraMap E[X] (RatFunc E) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne
    -- Prove `(algebraMap E[X] (RatFunc E) f.denom)⁻¹ ∈ S` via linear dependence in finite-dimensional `S`!
    have hinv_mem : (algebraMap E[X] (RatFunc E) f.denom)⁻¹ ∈ S := by
      let qE : RatFunc E := algebraMap E[X] (RatFunc E) f.denom
      have hpow_mem : ∀ k : ℕ, qE ^ k ∈ S := fun k => by
        rw [← map_pow]; exact hspan_poly (f.denom ^ k)
      let d := Module.finrank (RatFunc K) S
      have hdep : ¬ LinearIndependent (RatFunc K) (fun k : Fin (d + 1) => (⟨qE ^ k.1, hpow_mem k.1⟩ : S)) := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨g, hsum, k₀, hk₀⟩ := hdep
      -- Take minimal `m` with `g m ≠ 0`
      have hex : ∃ m : ℕ, ∃ hm : m < d + 1, g ⟨m, hm⟩ ≠ 0 := ⟨k₀.1, k₀.2, hk₀⟩
      let m := Nat.find hex
      have hm_spec : ∃ hm : m < d + 1, g ⟨m, hm⟩ ≠ 0 := Nat.find_spec hex
      obtain ⟨hm_lt, hgm⟩ := hm_spec
      have hsum_val : ∑ k : Fin (d + 1), g k • qE ^ k.1 = 0 := by
        have := congrArg Subtype.val hsum
        simpa [AddSubmonoidClass.coe_finsetSum] using this
      have hsplit : g ⟨m, hm_lt⟩ • qE ^ m +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ k.1 = 0 := by
        rw [← hsum_val]
        symm
        have hfilt : (Finset.univ : Finset (Fin (d + 1))) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter fun k : Fin (d + 1) => m < k.1) ∪
            (Finset.univ.filter fun k : Fin (d + 1) => k.1 < m) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
            true_and, true_iff, Fin.ext_iff]
          omega
        have hdisj : Disjoint
            (insert (⟨m, hm_lt⟩ : Fin (d + 1)) (Finset.univ.filter fun k : Fin (d + 1) => m < k.1))
            (Finset.univ.filter fun k : Fin (d + 1) => k.1 < m) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have hlt := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact lt_irrefl _ hlt
          · have := (Finset.mem_filter.mp h1').2; omega
        have hnot_in : (⟨m, hm_lt⟩ : Fin (d + 1)) ∉ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1) := by
          simp
        conv_lhs => rw [hfilt]
        rw [Finset.sum_union hdisj, Finset.sum_insert hnot_in]
        have hzero_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k.1 < m), g k • qE ^ k.1 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hlt : k.1 < Nat.find hex := (Finset.mem_filter.mp hk).2
          have hg0 : g k = 0 := by
            by_contra hne
            exact Nat.find_min hex hlt ⟨k.2, hne⟩
          rw [hg0, zero_smul]
        rw [hzero_lt, add_zero]
      -- Divide by `g ⟨m, hm_lt⟩ * qE ^ (m + 1)`!
      have hinv_eq : qE⁻¹ = -(g ⟨m, hm_lt⟩)⁻¹ •
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ (k.1 - m - 1) := by
        have hmul_sum : qE ^ (m + 1) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ (k.1 - m - 1)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ k.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : m < k.1 := (Finset.mem_filter.mp hk).2
          rw [mul_smul_comm, ← pow_add, show m + 1 + (k.1 - m - 1) = k.1 by omega]
        have h1 : g ⟨m, hm_lt⟩ • qE ^ m + qE ^ (m + 1) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ (k.1 - m - 1)) = 0 := by
          rwa [hmul_sum]
        have hgm_E : mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) ≠ 0 :=
          (map_ne_zero_iff _ (RingHom.injective _)).mpr hgm
        have hqm_ne : qE ^ m ≠ 0 := pow_ne_zero m hq_rf
        rw [pow_succ] at h1
        change qE⁻¹ = mapRatFunc (algebraMap K E) (-(g ⟨m, hm_lt⟩)⁻¹) * _
        rw [map_neg, map_inv₀]
        change mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) * qE ^ m + _ = 0 at h1
        rw [eq_comm, neg_mul, neg_eq_iff_add_eq_zero]
        apply mul_left_cancel₀ hgm_E
        apply mul_left_cancel₀ hq_rf
        apply mul_left_cancel₀ hqm_ne
        rw [mul_zero, mul_zero, mul_zero, mul_add, mul_add, mul_add]
        have hterm1 : qE ^ m * (qE * (mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) *
            ((mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩))⁻¹ *
              ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ (k.1 - m - 1)))) =
            qE ^ m * qE *
              ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m < k.1), g k • qE ^ (k.1 - m - 1) := by
          rw [← mul_assoc (mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩)),
            mul_inv_cancel₀ hgm_E, one_mul]; ring
        have hterm2 : qE ^ m * (qE * (mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) * qE⁻¹)) =
            mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) * qE ^ m := by
          have : qE * (mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) * qE⁻¹) =
              mapRatFunc (algebraMap K E) (g ⟨m, hm_lt⟩) * (qE * qE⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hq_rf, mul_one]; ring
        rw [hterm1, hterm2, add_comm]
        exact h1
      rw [hinv_eq]
      exact S.smul_mem _ (S.sum_mem fun k _ => S.smul_mem _ (hpow_mem _))
    rw [mul_comm]
    exact hS_mul _ hinv_mem f.num
  exact Module.Finite.equiv ((LinearEquiv.ofEq S ⊤ htop).trans Submodule.topEquiv)

private lemma algebraicSolutions_of_log_deriv (K E : Type) [Field K] [Field E] [NumberField K]
    [Algebra K E] [FiniteDimensional K E]
    (a : RatFunc K) (g : RatFunc E) (hg : g ≠ 0) (N : ℕ) (hN : 0 < N)
    (hlog : rationalDerivative g = (N : RatFunc E) * mapRatFunc (algebraMap K E) a * g) :
    algebraicSolutions (Matrix.of fun (_ _ : Fin 1) => a) := by
  classical
  letI : Algebra (RatFunc K) (RatFunc E) := (mapRatFunc (algebraMap K E)).toAlgebra
  haveI : IsScalarTower K (RatFunc K) (RatFunc E) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap E (RatFunc E) (algebraMap K E c) =
        mapRatFunc (algebraMap K E) (algebraMap K (RatFunc K) c)
      rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
        IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
        Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, mapRatFunc_algebraMap, Polynomial.map_C]
  haveI : FiniteDimensional (RatFunc K) (RatFunc E) := finiteDimensional_ratFunc_of_finite K E
  let aE : RatFunc E := mapRatFunc (algebraMap K E) a
  -- Pick an irreducible factor `q` of `F = X^N - C g` in `(RatFunc E)[X]`
  let Fpoly : (RatFunc E)[X] := Polynomial.X ^ N - Polynomial.C g
  have hF_deg : Fpoly.natDegree = N := by
    dsimp only [Fpoly]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hF_not_unit : ¬ IsUnit Fpoly := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hF_ne0 : Fpoly ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hF_deg; omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF_not_unit hF_ne0
  haveI : Fact (Irreducible q) := ⟨hq_irr⟩
  rcases hq_dvd with ⟨r, hqr⟩
  haveI : CharZero E :=
    charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : CharZero (RatFunc E) :=
    charZero_of_injective_algebraMap (algebraMap E (RatFunc E)).injective
  -- Separability of `Fpoly = X^N - C g` in char 0 implies `IsCoprime q r`
  have hcop_qr : IsCoprime q r := by
    have hF_der : Fpoly.derivative = Polynomial.C (N : RatFunc E) * Polynomial.X ^ (N - 1) := by
      dsimp only [Fpoly]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
        Polynomial.C_eq_natCast]
    have hN_ne : (N : RatFunc E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hcop_F : IsCoprime Fpoly Fpoly.derivative := by
      refine ⟨-Polynomial.C g⁻¹, Polynomial.C ((N : RatFunc E)⁻¹ * g⁻¹) * Polynomial.X, ?_⟩
      rw [hF_der]
      dsimp only [Fpoly]
      have hXpow : (Polynomial.X : (RatFunc E)[X]) * Polynomial.X ^ (N - 1) = Polynomial.X ^ N := by
        rw [← pow_succ', Nat.sub_add_cancel hN]
      calc (-Polynomial.C g⁻¹) * (Polynomial.X ^ N - Polynomial.C g) +
            (Polynomial.C ((N : RatFunc E)⁻¹ * g⁻¹) * Polynomial.X) *
              (Polynomial.C (N : RatFunc E) * Polynomial.X ^ (N - 1))
          = -Polynomial.C g⁻¹ * Polynomial.X ^ N + Polynomial.C (g⁻¹ * g) +
            Polynomial.C (((N : RatFunc E)⁻¹ * (N : RatFunc E)) * g⁻¹) * (Polynomial.X * Polynomial.X ^ (N - 1)) := by
            simp only [map_mul]; ring
        _ = 1 := by
            rw [hXpow, inv_mul_cancel₀ hg, inv_mul_cancel₀ hN_ne, one_mul, map_one]; ring
    have hcop_qr' := hcop_F
    rw [hqr, Polynomial.derivative_mul] at hcop_qr'
    rcases hcop_qr' with ⟨u, v, huv⟩
    refine ⟨u * r + v * r.derivative, v * q.derivative, ?_⟩
    linear_combination huv
  -- Define the twisted derivation `Dpoly` on `(RatFunc E)[X]` with `Dpoly (C c) = C (c')` and `Dpoly X = C aE * X`
  let Dpoly_fun : (RatFunc E)[X] → (RatFunc E)[X] := fun p =>
    p.sum (fun k c => Polynomial.monomial k (rationalDerivative c + (k : RatFunc E) * aE * c))
  have hDpoly_add : ∀ p₁ p₂, Dpoly_fun (p₁ + p₂) = Dpoly_fun p₁ + Dpoly_fun p₂ := by
    intro p₁ p₂
    dsimp only [Dpoly_fun]
    rw [Polynomial.sum_add_index]
    · intro k; simp [rationalDerivative_zero]
    · intro k c₁ c₂
      rw [← map_add (Polynomial.monomial k), rationalDerivative_add]
      congr 1; ring
  have hDpoly_monomial : ∀ k c,
      Dpoly_fun (Polynomial.monomial k c) =
        Polynomial.monomial k (rationalDerivative c + (k : RatFunc E) * aE * c) := by
    intro k c
    dsimp only [Dpoly_fun]
    rw [Polynomial.sum_monomial_index]
    simp [rationalDerivative_zero]
  have hDpoly_mul : ∀ p₁ p₂, Dpoly_fun (p₁ * p₂) = p₁ * Dpoly_fun p₂ + p₂ * Dpoly_fun p₁ := by
    intro p₁
    induction p₁ using Polynomial.induction_on' with
    | add u v hu hv =>
      intro p₂
      rw [add_mul, hDpoly_add, hu, hv, hDpoly_add]; ring
    | monomial i c =>
      intro p₂
      induction p₂ using Polynomial.induction_on' with
      | add u v hu hv =>
        rw [mul_add, hDpoly_add, hu, hv, hDpoly_add]; ring
      | monomial j d =>
        rw [Polynomial.monomial_mul_monomial, hDpoly_monomial, hDpoly_monomial, hDpoly_monomial,
          Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, add_comm j i,
          ← map_add (Polynomial.monomial (i + j)), rationalDerivative_mul]
        congr 1
        push_cast
        ring
  have hDpoly_C : ∀ c : RatFunc E, Dpoly_fun (Polynomial.C c) = Polynomial.C (rationalDerivative c) := by
    intro c
    rw [← Polynomial.monomial_zero_left, hDpoly_monomial]
    simp
  have hDpoly_X : Dpoly_fun Polynomial.X = Polynomial.C aE * Polynomial.X := by
    have hX : (Polynomial.X : (RatFunc E)[X]) = Polynomial.monomial 1 1 := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
    rw [hX, hDpoly_monomial, rationalDerivative_one, zero_add, Nat.cast_one, one_mul, mul_one,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, ← hX]
  have hDpoly_K : ∀ c : K, Dpoly_fun (Polynomial.C (algebraMap K (RatFunc E) c)) = 0 := by
    intro c
    rw [hDpoly_C]
    have h0 : rationalDerivative (algebraMap K (RatFunc E) c) = 0 := by
      rw [IsScalarTower.algebraMap_apply K E (RatFunc E),
        IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
        Polynomial.algebraMap_eq, rationalDerivative_algebraMap_poly, Polynomial.derivative_C, map_zero]
    rw [h0, map_zero]
  have hDpoly_F : Dpoly_fun Fpoly = Polynomial.C ((N : RatFunc E) * aE) * Fpoly := by
    dsimp only [Fpoly]
    have hsub : Dpoly_fun (Polynomial.X ^ N - Polynomial.C g) =
        Dpoly_fun (Polynomial.X ^ N) - Dpoly_fun (Polynomial.C g) := by
      have := hDpoly_add (Polynomial.X ^ N - Polynomial.C g) (Polynomial.C g)
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    rw [hsub, hDpoly_C, hlog]
    have hXN : Dpoly_fun (Polynomial.X ^ N) = Polynomial.C ((N : RatFunc E) * aE) * Polynomial.X ^ N := by
      rw [← Polynomial.monomial_one_right_eq_X_pow, hDpoly_monomial, rationalDerivative_one,
        zero_add, mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_one_right_eq_X_pow]
    rw [hXN]
    simp only [map_mul]
    ring
  -- Deduce `q ∣ Dpoly_fun q` from `hqr` and `hcop_qr`!
  have hq_dvd_Dq : q ∣ Dpoly_fun q := by
    have h1 : Dpoly_fun Fpoly = q * Dpoly_fun r + r * Dpoly_fun q := by rw [hqr, hDpoly_mul]
    rw [hDpoly_F, hqr] at h1
    have hdvd : q ∣ r * Dpoly_fun q := by
      refine ⟨Polynomial.C ((N : RatFunc E) * aE) * r - Dpoly_fun r, ?_⟩
      linear_combination -h1
    exact hcop_qr.dvd_of_dvd_mul_left hdvd
  -- Descend `Dpoly_fun` to `L := AdjoinRoot q` (which ALREADY inherits `Field`, `Algebra K`, `Algebra (RatFunc K)`, `IsScalarTower`!)
  let L : Type := AdjoinRoot q
  haveI : FiniteDimensional (RatFunc E) L := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  haveI : FiniteDimensional (RatFunc K) L := Module.Finite.trans (RatFunc E) L
  -- Lift `AdjoinRoot.mk q ∘ Dpoly_fun` to `L → L`
  have hD_ker : ∀ p₁ p₂ : (RatFunc E)[X], AdjoinRoot.mk q p₁ = AdjoinRoot.mk q p₂ →
      AdjoinRoot.mk q (Dpoly_fun p₁) = AdjoinRoot.mk q (Dpoly_fun p₂) := by
    intro p₁ p₂ heq
    have hdvd : q ∣ p₁ - p₂ := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, sub_eq_zero]; exact heq)
    rcases hdvd with ⟨s, hs⟩
    have hdiff : p₁ = p₂ + q * s := eq_add_of_sub_eq' hs
    rw [hdiff, hDpoly_add, hDpoly_mul, map_add, map_add, map_mul, map_mul,
      AdjoinRoot.mk_self, zero_mul, zero_add]
    rcases hq_dvd_Dq with ⟨t, ht⟩
    rw [ht, map_mul, AdjoinRoot.mk_self, zero_mul, mul_zero, add_zero]
  let DL_fun : L → L := Quotient.lift (fun p => AdjoinRoot.mk q (Dpoly_fun p)) fun p₁ p₂ hrel => by
    apply hD_ker
    exact Quotient.sound hrel
  have hDL_mk : ∀ p : (RatFunc E)[X], DL_fun (AdjoinRoot.mk q p) = AdjoinRoot.mk q (Dpoly_fun p) :=
    fun _ => rfl
  let DL : Derivation K L L :=
    { toFun := DL_fun
      map_add' := fun x y => by
        obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective x
        obtain ⟨p₂, rfl⟩ := AdjoinRoot.mk_surjective y
        rw [← map_add, hDL_mk, hDpoly_add, map_add, hDL_mk, hDL_mk]
      map_smul' := fun c x => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        have halg_c : algebraMap K L c = AdjoinRoot.mk q (Polynomial.C (algebraMap K (RatFunc E) c)) := by
          rw [IsScalarTower.algebraMap_apply K (RatFunc E) L]
          rfl
        rw [halg_c, ← map_mul, hDL_mk, hDpoly_mul, hDpoly_K, mul_zero, add_zero, map_mul, hDL_mk]
      map_one_eq_zero' := by
        change DL_fun (AdjoinRoot.mk q 1) = 0
        rw [hDL_mk, ← Polynomial.C_1, hDpoly_C, rationalDerivative_one, map_zero, map_zero]
      leibniz' := fun x y => by
        obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective x
        obtain ⟨p₂, rfl⟩ := AdjoinRoot.mk_surjective y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        rw [← map_mul, hDL_mk, hDpoly_mul, map_add, map_mul, map_mul, hDL_mk, hDL_mk] }
  let y : L := AdjoinRoot.root q
  have hy_pow : y ^ N = AdjoinRoot.of q g := by
    have hF0 : AdjoinRoot.mk q Fpoly = 0 := by
      rw [hqr, map_mul, AdjoinRoot.mk_self, zero_mul]
    dsimp only [Fpoly] at hF0
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hF0
    exact sub_eq_zero.mp hF0
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at hy_pow
    exact hg ((map_eq_zero_iff (AdjoinRoot.of q) (RingHom.injective _)).mp hy_pow.symm)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, DL, ?_,
    Matrix.of fun (_ _ : Fin 1) => y, ?_, ?_⟩
  · intro f
    change DL_fun (AdjoinRoot.of q (mapRatFunc (algebraMap K E) f)) =
      AdjoinRoot.of q (mapRatFunc (algebraMap K E) (rationalDerivative f))
    rw [← AdjoinRoot.mk_C, hDL_mk, hDpoly_C, AdjoinRoot.mk_C, mapRatFunc_rationalDerivative]
  · simp [Matrix.det_fin_one, hy_ne]
  · intro i j
    fin_cases i; fin_cases j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    change DL_fun (AdjoinRoot.mk q Polynomial.X) = AdjoinRoot.of q aE * AdjoinRoot.mk q Polynomial.X
    rw [hDL_mk, hDpoly_X, map_mul, AdjoinRoot.mk_C]

private lemma exists_den_poly_ringOfIntegers (E : Type*) [Field E] [NumberField E] (f : E[X]) :
    ∃ (D : 𝓞 E) (f_int : (𝓞 E)[X]), D ≠ 0 ∧
      f_int.map (algebraMap (𝓞 E) E) = Polynomial.C (D : E) * f := by
  classical
  have hcoeff : ∀ k : ℕ, ∃ (d : 𝓞 E) (a : 𝓞 E), d ≠ 0 ∧ (d : E) * f.coeff k = (a : E) := by
    intro k
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) (f.coeff k)
    exact ⟨d.1, a, nonZeroDivisors.ne_zero d.2, by simpa [mul_comm] using hd⟩
  choose dk ak hdk hak using hcoeff
  let D : 𝓞 E := ∏ k ∈ f.support, dk k
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hdk k
  let f_int : (𝓞 E)[X] := ∑ k ∈ f.support, Polynomial.monomial k
    (ak k * ∏ j ∈ f.support.erase k, dk j)
  refine ⟨D, f_int, hD0, ?_⟩
  ext k
  simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, f_int, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial_same, map_mul, map_prod]
      have hDsplit : (D : E) = (dk k : E) * ∏ j ∈ f.support.erase k, (dk j : E) := by
        have h1 : D = dk k * ∏ j ∈ f.support.erase k, dk j := (Finset.mul_prod_erase _ _ hk).symm
        have h2 := congrArg (algebraMap (𝓞 E) E) h1
        simpa [map_mul, map_prod] using h2
      rw [hDsplit]
      have := hak k
      linear_combination (∏ j ∈ f.support.erase k, (dk j : E)) * this.symm
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact absurd hk h
  · have h0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, mul_zero]
    have : ∑ j ∈ f.support, (Polynomial.monomial j (ak j * ∏ x ∈ f.support.erase j, dk x)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [Polynomial.coeff_monomial, hjk]
    rw [this, map_zero]

private lemma finite_heightOneSpectrum_mem (E : Type*) [Field E] [NumberField E]
    {x : 𝓞 E} (hx : x ≠ 0) :
    {w : HeightOneSpectrum (𝓞 E) | x ∈ w.asIdeal}.Finite := by
  classical
  have hne : Ideal.span ({x} : Set (𝓞 E)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  have hsub : {w : HeightOneSpectrum (𝓞 E) | x ∈ w.asIdeal} ⊆
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span ({x} : Set (𝓞 E)))).toFinset} := by
    intro w hw
    have hdvd : w.asIdeal ∣ Ideal.span ({x} : Set (𝓞 E)) :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne hprime.irreducible hdvd
    exact Multiset.mem_toFinset.mpr ((associated_iff_eq.mp hq_assoc.symm) ▸ hq_mem)
  exact ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 E)))).toFinset.finite_toSet.preimage
    (fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h)).subset hsub

private lemma infinite_heightOneSpectrum (E : Type*) [Field E] [NumberField E] :
    (Set.univ : Set (HeightOneSpectrum (𝓞 E))).Infinite := by
  classical
  intro hfin
  let S : Finset ℕ := hfin.toFinset.image fun w => ringChar (𝓞 E ⧸ w.asIdeal)
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI : pI.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  have hcom_bot_p : Ideal.comap (algebraMap ℤ (𝓞 E)) (⊥ : Ideal (𝓞 E)) ≤ pI := fun z hz => by
    rw [Ideal.mem_comap, Ideal.mem_bot] at hz
    have hz0 : z = 0 := (map_eq_zero_iff (algebraMap ℤ (𝓞 E))
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 E))).mp hz
    rw [hz0]; exact pI.zero_mem
  obtain ⟨W, _, hWprime, hWover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral pI (⊥ : Ideal (𝓞 E)) hcom_bot_p
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have : (p : ℤ) ∈ pI := Ideal.mem_span_singleton_self (p : ℤ)
    rw [← hWover, hbot] at this
    exact hp_int.ne_zero (Int.cast_eq_zero.mp (Ideal.mem_bot.mp this))
  let w : HeightOneSpectrum (𝓞 E) := ⟨W, hWprime, hW_ne_bot⟩
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hp_in_W : (p : 𝓞 E) ∈ w.asIdeal := by
    have h1 : (p : ℤ) ∈ pI := Ideal.mem_span_singleton_self (p : ℤ)
    rw [← hWover] at h1; simpa using h1
  have hcharW : ringChar (𝓞 E ⧸ w.asIdeal) = p := by
    have h0 : (p : 𝓞 E ⧸ w.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_in_W
    have hdvd := (CharP.cast_eq_zero_iff (𝓞 E ⧸ w.asIdeal) (ringChar (𝓞 E ⧸ w.asIdeal)) p).mp h0
    have hne1 : ringChar (𝓞 E ⧸ w.asIdeal) ≠ 1 := by
      intro h1
      have hch : CharP (𝓞 E ⧸ w.asIdeal) 1 := h1 ▸ ringChar.charP _
      have h10 : ((1 : ℕ) : 𝓞 E ⧸ w.asIdeal) = 0 := (hch.cast_eq_zero_iff 1).mpr (dvd_refl 1)
      rw [Nat.cast_one] at h10
      exact one_ne_zero h10
    rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp'
    · exact absurd h1 hne1
    · exact hp'
  have hw_in : p ∈ S := Finset.mem_image.mpr ⟨w, hfin.mem_toFinset.mpr (Set.mem_univ w), hcharW⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hw_in
  omega

private lemma field_residue_eq_of_cross {F : Type*} [Field F]
    {ac dc DP DQ au du Pev prod_diff da_p da_r prod_dα : F}
    (hdc : dc ≠ 0) (hDP : DP ≠ 0) (hDQ : DQ ≠ 0) (hau : au ≠ 0) (hdu : du ≠ 0)
    (hdiff : prod_diff ≠ 0) (h1 : da_p ≠ 0) (h2 : da_r ≠ 0) (h3 : prod_dα ≠ 0)
    (hcross : DP * ac * au * da_p * (da_r * prod_dα * prod_diff) =
      dc * du * da_r * prod_dα * (Pev * da_p)) :
    ac / dc = DQ * Pev / (DP * DQ * (au / du) * prod_diff) := by
  field_simp [hdc, hDP, hDQ, hau, hdu, hdiff]
  apply mul_left_cancel₀ h1
  apply mul_left_cancel₀ h2
  apply mul_left_cancel₀ h3
  linear_combination hcross

private lemma comap_ne_bot_of_heightOneSpectrum (K E : Type) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [FiniteDimensional K E]
    (w : HeightOneSpectrum (𝓞 E)) :
    let inclKE : 𝓞 K →+* 𝓞 E :=
      { toFun := fun x => ⟨algebraMap K E (x : K), x.2.map (IsScalarTower.toAlgHom ℤ K E)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    w.asIdeal.comap inclKE ≠ ⊥ := by
  classical
  intro inclKE hbot
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have halg : IsIntegral K (x : E) := Algebra.IsIntegral.isIntegral (x : E)
  let mp := minpoly K (x : E)
  have hmp0 : mp.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ mp := Polynomial.X_dvd_iff.mpr h0
    rcases hX with ⟨s, hs⟩
    have hroot : Polynomial.aeval (x : E) mp = 0 := minpoly.aeval K (x : E)
    rw [hs, map_mul, Polynomial.aeval_X] at hroot
    have hxE : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hs0 : Polynomial.aeval (x : E) s = 0 := (mul_eq_zero.mp hroot).resolve_left hxE
    have hmp_ne : mp ≠ 0 := minpoly.ne_zero halg
    have hmp_mon : mp.Monic := minpoly.monic halg
    have hdeg : s.natDegree < mp.natDegree := by
      have hsne : s ≠ 0 := fun h => hmp_ne (by rw [hs, h, mul_zero])
      rw [hs, Polynomial.natDegree_X_mul hsne]; omega
    have hlt : mp.natDegree ≤ s.natDegree := by
      have hdeg_le := minpoly.min K (x : E) (by
        rw [hs] at hmp_mon
        simpa [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X] using hmp_mon) hs0
      exact Polynomial.natDegree_le_natDegree hdeg_le
    omega
  obtain ⟨DK, mp_int, hDK0, heq_p⟩ := exists_den_poly_ringOfIntegers K mp
  have hmp_int_eval : Polynomial.aeval x (mp_int.map inclKE) = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 E) E) (Polynomial.aeval x (mp_int.map inclKE)) = 0
    have hring : ((algebraMap (𝓞 E) E).comp (algebraMap (𝓞 E) (𝓞 E))).comp inclKE =
        (algebraMap K E).comp (algebraMap (𝓞 K) K) := rfl
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, hring,
      ← Polynomial.eval₂_map, heq_p, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change algebraMap K E (DK : K) * Polynomial.aeval (x : E) mp = 0
    rw [minpoly.aeval K (x : E), mul_zero]
  have h0_mem : inclKE (mp_int.coeff 0) ∈ w.asIdeal := by
    have hsplit : mp_int.map inclKE = Polynomial.C (inclKE (mp_int.coeff 0)) +
        Polynomial.X * (mp_int.map inclKE).divX := by
      have := Polynomial.X_mul_divX_add (mp_int.map inclKE)
      rw [Polynomial.coeff_map] at this
      linear_combination -this
    have hev := hmp_int_eval
    rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have hneg : inclKE (mp_int.coeff 0) = -(x * Polynomial.aeval x (mp_int.map inclKE).divX) :=
      eq_neg_of_add_eq_zero_left hev
    rw [hneg]
    exact w.asIdeal.neg_mem (w.asIdeal.mul_mem_right _ hxW)
  have hmp_int0_ne : mp_int.coeff 0 ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p => p.coeff 0) heq_p
    rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at hc0
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap (𝓞 K) K)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hDK0) hmp0 hc0.symm
  have hmem_bot : mp_int.coeff 0 ∈ (⊥ : Ideal (𝓞 K)) := hbot ▸ h0_mem
  exact hmp_int0_ne (Ideal.mem_bot.mp hmem_bot)

private lemma algebraicSolutions_of_rat_partial_fraction (K E : Type) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [FiniteDimensional K E]
    (a : RatFunc K) (R : Finset E) (c : E → E)
    (haE_pf : mapRatFunc (algebraMap K E) a =
      ∑ α ∈ R, algebraMap E[X] (RatFunc E) (Polynomial.C (c α)) /
        algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α))
    (hc_rat : ∀ α ∈ R, ∃ q : ℚ, (q : E) = c α) :
    algebraicSolutions (Matrix.of fun (_ _ : Fin 1) => a) := by
  classical
  choose q_rat hq_rat using fun α : R => hc_rat α.1 α.2
  let N : ℕ := ∏ α : R, (q_rat α).den
  have hNpos : 0 < N := Finset.prod_pos fun α _ => (q_rat α).den_pos
  let m : E → ℤ := fun α =>
    if h : α ∈ R then (q_rat ⟨α, h⟩).num * (N / (q_rat ⟨α, h⟩).den : ℕ) else 0
  have hcm : ∀ α ∈ R, (N : E) * c α = (m α : E) := by
    intro α hα
    dsimp only [m]
    rw [dif_pos hα, ← hq_rat ⟨α, hα⟩]
    have hdvd : (q_rat ⟨α, hα⟩).den ∣ N :=
      Finset.dvd_prod_of_mem (fun x : R => (q_rat x).den) (Finset.mem_univ (⟨α, hα⟩ : R))
    have hmul : ((N / (q_rat ⟨α, hα⟩).den : ℕ) : ℚ) * ((q_rat ⟨α, hα⟩).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat := Rat.mul_den_eq_num (q_rat ⟨α, hα⟩)
    have hq_eq : (N : ℚ) * q_rat ⟨α, hα⟩ = ((q_rat ⟨α, hα⟩).num * (N / (q_rat ⟨α, hα⟩).den : ℕ) : ℤ) := by
      push_cast
      have hden_ne : ((q_rat ⟨α, hα⟩).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_rat ⟨α, hα⟩).den_pos.ne'
      apply mul_right_cancel₀ hden_ne
      calc (N : ℚ) * q_rat ⟨α, hα⟩ * ((q_rat ⟨α, hα⟩).den : ℚ)
          = (N : ℚ) * (q_rat ⟨α, hα⟩ * ((q_rat ⟨α, hα⟩).den : ℚ)) := by ring
        _ = (N : ℚ) * ((q_rat ⟨α, hα⟩).num : ℚ) := by rw [hrat]
        _ = (((N / (q_rat ⟨α, hα⟩).den : ℕ) : ℚ) * ((q_rat ⟨α, hα⟩).den : ℚ)) * ((q_rat ⟨α, hα⟩).num : ℚ) := by rw [hmul]
        _ = ((q_rat ⟨α, hα⟩).num : ℚ) * ((N / (q_rat ⟨α, hα⟩).den : ℕ) : ℚ) * ((q_rat ⟨α, hα⟩).den : ℚ) := by ring
    have hq_eqE := congrArg (Rat.cast (K := E)) hq_eq
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Int.cast_mul, Int.cast_natCast] using hq_eqE
  let g_E : RatFunc E := ∏ α ∈ R, (algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α)) ^ (m α)
  have hg_E_ne : g_E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ =>
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero α))
  have hlog : rationalDerivative g_E = (N : RatFunc E) * mapRatFunc (algebraMap K E) a * g_E := by
    have hdiv := rationalDerivative_prod_div R
      (fun α => (algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α)) ^ (m α))
      (fun α _ => zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero α)))
    have hsum_eq : (∑ α ∈ R,
        rationalDerivative ((algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α)) ^ (m α)) /
          (algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α)) ^ (m α)) =
        (N : RatFunc E) * mapRatFunc (algebraMap K E) a := by
      rw [haE_pf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hlin_ne : algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero α)
      rw [rationalDerivative_zpow hlin_ne (m α),
        rationalDerivative_algebraMap_poly, Polynomial.derivative_X_sub_C, map_one]
      have hpow_ne := zpow_ne_zero (m α) hlin_ne
      have hmc : algebraMap E[X] (RatFunc E) (Polynomial.C ((N : E) * c α)) = (m α : RatFunc E) := by
        rw [hcm α hα, Polynomial.C_eq_intCast, map_intCast]
      have hNC : (N : RatFunc E) * algebraMap E[X] (RatFunc E) (Polynomial.C (c α)) = (m α : RatFunc E) := by
        rw [← hmc, Polynomial.C_mul, map_mul, Polynomial.C_eq_natCast, map_natCast]
      field_simp [hpow_ne, hlin_ne]
      linear_combination -hNC
    rw [hsum_eq] at hdiv
    exact (div_eq_iff hg_E_ne).mp hdiv
  exact algebraicSolutions_of_log_deriv K E a g_E hg_E_ne N hNpos hlog

end GKRank1

open Filter NumberField IsDedekindDomain OMA.S_wp_grothendieck_katz_p_curvature_conjecture in
open scoped BigOperators Polynomial in
theorem OMA.solution : OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H1 := by
  intro K _ _ _ _ num den hnum hden hsys hgood
  classical
  let P : Polynomial (𝓞 K) := num 0 0
  let Q : Polynomial (𝓞 K) := den
  let P_K : K[X] := P.map (algebraMap (𝓞 K) K)
  let Q_K : K[X] := Q.map (algebraMap (𝓞 K) K)
  have hQ_K0 : Q_K ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hden
  have hP_K0 : P_K ≠ 0 := by
    intro h0
    apply hsys
    ext i j
    fin_cases i; fin_cases j
    change algebraMap K[X] (RatFunc K) P_K / algebraMap K[X] (RatFunc K) Q_K = 0
    rw [h0, map_zero, zero_div]
  let a : RatFunc K := algebraMap K[X] (RatFunc K) P_K / algebraMap K[X] (RatFunc K) Q_K
  have hsys_eq : systemMatrix (algebraMap (𝓞 K) K) num den = Matrix.of fun (_ _ : Fin 1) => a := by
    ext i j; fin_cases i; fin_cases j; rfl
  -- Move to the splitting field `E = Q_K.SplittingField` (a finite Galois extension of `K`, hence a `NumberField`)
  let E : Type := Q_K.SplittingField
  haveI : NumberField E := {
    to_charZero := charZero_of_injective_algebraMap (algebraMap K E).injective
    to_finiteDimensional := Module.Finite.trans K E }
  let P_E : E[X] := P_K.map (algebraMap K E)
  let Q_E : E[X] := Q_K.map (algebraMap K E)
  have hP_E0 : P_E ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hP_K0
  have hQ_E0 : Q_E ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hQ_K0
  -- Reduced fraction `P₀ / Q₀` in `E[X]`
  set G : E[X] := EuclideanDomain.gcd P_E Q_E with hG_def
  have hG0 : G ≠ 0 := fun h => hQ_E0 (by
    have h1 : G ∣ Q_E := EuclideanDomain.gcd_dvd_right P_E Q_E
    rw [h] at h1; exact zero_dvd_iff.mp h1)
  obtain ⟨P₀, hP₀_eq⟩ := show G ∣ P_E from EuclideanDomain.gcd_dvd_left P_E Q_E
  obtain ⟨Q₀, hQ₀_eq⟩ := show G ∣ Q_E from EuclideanDomain.gcd_dvd_right P_E Q_E
  have hP₀_ne : P₀ ≠ 0 := fun h => hP_E0 (by rw [hP₀_eq, h, mul_zero])
  have hQ₀_ne : Q₀ ≠ 0 := fun h => hQ_E0 (by rw [hQ₀_eq, h, mul_zero])
  have hcop₀ : IsCoprime P₀ Q₀ := by
    have hbez : G = P_E * EuclideanDomain.gcdA P_E Q_E + Q_E * EuclideanDomain.gcdB P_E Q_E :=
      EuclideanDomain.gcd_eq_gcd_ab P_E Q_E
    refine ⟨EuclideanDomain.gcdA P_E Q_E, EuclideanDomain.gcdB P_E Q_E, ?_⟩
    apply mul_left_cancel₀ hG0
    rw [mul_one, mul_add]
    calc G * (EuclideanDomain.gcdA P_E Q_E * P₀) + G * (EuclideanDomain.gcdB P_E Q_E * Q₀)
        = (G * P₀) * EuclideanDomain.gcdA P_E Q_E + (G * Q₀) * EuclideanDomain.gcdB P_E Q_E := by ring
      _ = P_E * EuclideanDomain.gcdA P_E Q_E + Q_E * EuclideanDomain.gcdB P_E Q_E := by rw [← hP₀_eq, ← hQ₀_eq]
      _ = G := hbez.symm
  have haE_eq : GKRank1.mapRatFunc (algebraMap K E) a =
      algebraMap E[X] (RatFunc E) P₀ / algebraMap E[X] (RatFunc E) Q₀ := by
    dsimp only [a]
    rw [map_div₀, GKRank1.mapRatFunc_algebraMap, GKRank1.mapRatFunc_algebraMap]
    change algebraMap E[X] (RatFunc E) P_E / algebraMap E[X] (RatFunc E) Q_E = _
    have hPE' : algebraMap E[X] (RatFunc E) P_E =
        algebraMap E[X] (RatFunc E) G * algebraMap E[X] (RatFunc E) P₀ := by
      rw [← map_mul, ← hP₀_eq]
    have hQE' : algebraMap E[X] (RatFunc E) Q_E =
        algebraMap E[X] (RatFunc E) G * algebraMap E[X] (RatFunc E) Q₀ := by
      rw [← map_mul, ← hQ₀_eq]
    rw [hPE', hQE', mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG0)]
  -- `Q₀` splits over `E` because `Q₀ ∣ Q_E` and `Q_E` splits over `E`
  have hQ₀_splits : Q₀.Splits :=
    Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits Q_K) hQ_E0
      ⟨G, by rw [mul_comm]; exact hQ₀_eq⟩
  let R : Finset E := Q₀.roots.toFinset
  let u : E := Q₀.leadingCoeff
  have hu0 : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne
  have hQ₀_fact : Q₀ = Polynomial.C u * ∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ (Q₀.rootMultiplicity α) := by
    have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots hQ₀_splits).symm
    conv_lhs => rw [← h1]
    congr 1
    rw [Finset.prod_multiset_map_count Q₀.roots (fun α => Polynomial.X - Polynomial.C α)]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [Polynomial.count_roots]
  -- Clear denominators into `𝓞 E` for `P₀, Q₀, G, u`, and all `α ∈ R`!
  obtain ⟨DP, P_int, hDP0, hP_int⟩ := GKRank1.exists_den_poly_ringOfIntegers E P₀
  obtain ⟨DQ, Q_int, hDQ0, hQ_int⟩ := GKRank1.exists_den_poly_ringOfIntegers E Q₀
  obtain ⟨DG, G_int, hDG0, hG_int⟩ := GKRank1.exists_den_poly_ringOfIntegers E G
  have hα_den : ∀ α : E, ∃ (d a : 𝓞 E), d ≠ 0 ∧ (d : E) * α = (a : E) := by
    intro α
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) α
    exact ⟨d.1, a, nonZeroDivisors.ne_zero d.2, by simpa [mul_comm] using hd⟩
  choose dα aα hdα haα using hα_den
  let du : 𝓞 E := dα u
  let au : 𝓞 E := aα u
  have hdu0 : du ≠ 0 := hdα u
  have hau : (du : E) * u = (au : E) := haα u
  have hau0 : au ≠ 0 := fun h => hu0 (by
    have h1 : algebraMap (𝓞 E) E du * u = algebraMap (𝓞 E) E au := hau
    rw [h, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left ((map_ne_zero_iff (algebraMap (𝓞 E) E)
      (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hdu0))
  -- Also express `P₀.eval α ≠ 0` for each `α ∈ R` as nonzero elements of `𝓞 E`
  have hP₀_eval_ne : ∀ α ∈ R, P₀.eval α ≠ 0 := by
    intro α hα hev
    have hQev : Q₀.eval α = 0 := (Polynomial.mem_roots hQ₀_ne).mp (Multiset.mem_toFinset.mp hα)
    rcases hcop₀ with ⟨s, t, hst⟩
    have h1 := congrArg (Polynomial.eval α) hst
    simp [hev, hQev] at h1
  let dPα : E → 𝓞 E := fun α => dα (P₀.eval α)
  let aPα : E → 𝓞 E := fun α => aα (P₀.eval α)
  have hdPα : ∀ α, dPα α ≠ 0 := fun α => hdα (P₀.eval α)
  have haPα : ∀ α, (dPα α : E) * P₀.eval α = (aPα α : E) := fun α => haα (P₀.eval α)
  -- Define a single nonzero `D_all : 𝓞 E` whose non-vanishing mod `w` makes EVERYTHING reduce cleanly!
  let D_all : 𝓞 E :=
    DP * DQ * DG * du * au *
    (∏ α ∈ R, dα α * dPα α * aPα α) *
    (∏ α ∈ R, ∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β))
  have hD_all0 : D_all ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hDP0 hDQ0) hDG0) hdu0) hau0) ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun α hα => mul_ne_zero (mul_ne_zero (hdα α) (hdPα α)) ?_
      intro h0
      have h1 : algebraMap (𝓞 E) E (dPα α) * P₀.eval α = algebraMap (𝓞 E) E (aPα α) := haPα α
      rw [h0, map_zero] at h1
      exact hP₀_eval_ne α hα ((mul_eq_zero.mp h1).resolve_left
        ((map_ne_zero_iff (algebraMap (𝓞 E) E) (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr (hdPα α)))
    · refine Finset.prod_ne_zero_iff.mpr fun α hα => Finset.prod_ne_zero_iff.mpr fun β hβ => ?_
      intro h0
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      have hE := congrArg (algebraMap (𝓞 E) E) h0
      simp only [map_sub, map_mul, map_zero, ← haα α, ← haα β] at hE
      have hfac : ((dα α : E) * (dα β : E)) * (α - β) = 0 := by linear_combination hE
      have hdne : (dα α : E) * (dα β : E) ≠ 0 := mul_ne_zero
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr (hdα α))
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr (hdα β))
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdne)).symm
  -- Cofinite set of good primes `w : HeightOneSpectrum (𝓞 E)`:
  -- 1. `w` lies over a good `v : HeightOneSpectrum (𝓞 K)`
  -- 2. `D_all ∉ w.asIdeal`
  -- 3. `P_int.leadingCoeff ∉ w.asIdeal` and `Q_int.leadingCoeff ∉ w.asIdeal`
  let inclKE : 𝓞 K →+* 𝓞 E :=
    { toFun := fun x => ⟨algebraMap K E (x : K), x.2.map (IsScalarTower.toAlgHom ℤ K E)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hP_int_ne : P_int ≠ 0 := fun h => hP₀_ne (by
    have := hP_int; rw [h, Polynomial.map_zero] at this
    have hDP_E : (DP : E) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hDP0
    exact (mul_eq_zero.mp this.symm).resolve_left (Polynomial.C_ne_zero.mpr hDP_E))
  have hQ_int_ne : Q_int ≠ 0 := fun h => hQ₀_ne (by
    have := hQ_int; rw [h, Polynomial.map_zero] at this
    have hDQ_E : (DQ : E) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hDQ0
    exact (mul_eq_zero.mp this.symm).resolve_left (Polynomial.C_ne_zero.mpr hDQ_E))
  let D_full : 𝓞 E := D_all * P_int.leadingCoeff * Q_int.leadingCoeff
  have hD_full0 : D_full ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD_all0 (Polynomial.leadingCoeff_ne_zero.mpr hP_int_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr hQ_int_ne)
  -- Only finitely many `w : HeightOneSpectrum (𝓞 E)` contain `D_full` or lie over a bad `v` of `𝓞 K`
  have hgood_w : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      D_full ∉ w.asIdeal ∧
      (letI : w.asIdeal.IsMaximal := w.isMaximal
       letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
       let red_w := Ideal.Quotient.mk w.asIdeal
       let a_w : RatFunc (𝓞 E ⧸ w.asIdeal) :=
         algebraMap _ _ (Polynomial.C (red_w DQ) * P_int.map red_w) /
         algebraMap _ _ (Polynomial.C (red_w DP) * Q_int.map red_w)
       GKRank1.connSeq a_w (ringChar (𝓞 E ⧸ w.asIdeal)) = 0) := by
    have hfin_D : {w : HeightOneSpectrum (𝓞 E) | D_full ∈ w.asIdeal}.Finite :=
      GKRank1.finite_heightOneSpectrum_mem E hD_full0
    have hbad_v_fin : {v : HeightOneSpectrum (𝓞 K) | ¬ goodAt num den v}.Finite :=
      Filter.eventually_cofinite.mp hgood
    have hfin_over : {w : HeightOneSpectrum (𝓞 E) |
        ∃ v : HeightOneSpectrum (𝓞 K), ¬ goodAt num den v ∧ w.asIdeal.comap inclKE = v.asIdeal}.Finite := by
      have hbi : {w : HeightOneSpectrum (𝓞 E) |
          ∃ v : HeightOneSpectrum (𝓞 K), ¬ goodAt num den v ∧ w.asIdeal.comap inclKE = v.asIdeal} ⊆
          ⋃ v ∈ {v : HeightOneSpectrum (𝓞 K) | ¬ goodAt num den v},
            {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap inclKE = v.asIdeal} := by
        intro w ⟨v, hv, hcom⟩; exact Set.mem_biUnion hv hcom
      refine (hbad_v_fin.biUnion fun v _ => ?_).subset hbi
      have hne : v.asIdeal.map inclKE ≠ ⊥ := by
        intro hbot
        have hle : v.asIdeal ≤ RingHom.ker inclKE := by
          intro x hx
          rw [RingHom.mem_ker]
          have : inclKE x ∈ v.asIdeal.map inclKE := Ideal.mem_map_of_mem inclKE hx
          rwa [hbot, Ideal.mem_bot] at this
        have hker : RingHom.ker inclKE = ⊥ :=
          (RingHom.injective_iff_ker_eq_bot inclKE).mp fun x y h =>
            Subtype.ext ((algebraMap K E).injective (congrArg Subtype.val h))
        exact v.ne_bot (le_bot_iff.mp (hker ▸ hle))
      have hsub : {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap inclKE = v.asIdeal} ⊆
          {w : HeightOneSpectrum (𝓞 E) | w.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors
            (v.asIdeal.map inclKE)).toFinset} := by
        intro w hw
        have hdvd : w.asIdeal ∣ v.asIdeal.map inclKE :=
          Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (le_of_eq hw.symm))
        have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
        obtain ⟨q, hq_mem, hq_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne hprime.irreducible hdvd
        have hq_eq : q = w.asIdeal := associated_iff_eq.mp hq_assoc.symm
        exact Multiset.mem_toFinset.mpr (hq_eq ▸ hq_mem)
      exact ((UniqueFactorizationMonoid.normalizedFactors (v.asIdeal.map inclKE)).toFinset.finite_toSet.preimage
        (fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h)).subset hsub
    rw [Filter.eventually_cofinite]
    refine (hfin_D.union hfin_over).subset fun w hw => ?_
    by_contra hnot
    have hD_not : D_full ∉ w.asIdeal := fun h => hnot (Or.inl h)
    have hcom_ne_bot : w.asIdeal.comap inclKE ≠ ⊥ :=
      GKRank1.comap_ne_bot_of_heightOneSpectrum K E w
    let v : HeightOneSpectrum (𝓞 K) := ⟨w.asIdeal.comap inclKE, w.isPrime.comap inclKE, hcom_ne_bot⟩
    have hv_good : goodAt num den v := by
      by_contra hbad
      exact hnot (Or.inr ⟨v, hbad, rfl⟩)
    -- Push `goodAt num den v` forward along `emb : 𝓞 K ⧸ v.asIdeal →+* 𝓞 E ⧸ w.asIdeal`!
    letI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    letI : w.asIdeal.IsMaximal := w.isMaximal
    letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let emb : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 E ⧸ w.asIdeal) :=
      Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk w.asIdeal).comp inclKE) (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hx)
    have hchar_eq : ringChar (𝓞 E ⧸ w.asIdeal) = ringChar (𝓞 K ⧸ v.asIdeal) :=
      (RingHom.charP_iff_charP emb _).mp (ringChar.charP _) |> fun h =>
        (CharP.eq (𝓞 E ⧸ w.asIdeal) (ringChar.charP _) h)
    have hconn_v := hv_good.2 (fun _ => 1)
    have hseq_v : GKRank1.connSeq (systemMatrix (Ideal.Quotient.mk v.asIdeal) num den 0 0)
        (ringChar (𝓞 K ⧸ v.asIdeal)) = 0 := by
      have hmat : systemMatrix (Ideal.Quotient.mk v.asIdeal) num den =
          Matrix.of fun (_ _ : Fin 1) => systemMatrix (Ideal.Quotient.mk v.asIdeal) num den 0 0 := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [GKRank1.connSeq_eq_iterate_connection, ← hmat, hconn_v]; rfl
    have hseq_w := congrArg (GKRank1.mapRatFunc emb) hseq_v
    rw [GKRank1.mapRatFunc_connSeq, map_zero, ← hchar_eq] at hseq_w
    -- Show `mapRatFunc emb (systemMatrix red_v num den 0 0)` equals `a_w`!
    have hP_rel : Polynomial.C (DP * DG) * P.map inclKE = G_int * P_int := by
      apply Polynomial.map_injective (algebraMap (𝓞 E) E) (FaithfulSMul.algebraMap_injective (𝓞 E) E)
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hG_int, hP_int, Polynomial.map_map]
      have hcomp : P.map ((algebraMap (𝓞 E) E).comp inclKE) = P_E := by
        dsimp only [P_E, P_K]; rw [Polynomial.map_map]; rfl
      rw [hcomp, hP₀_eq, map_mul, Polynomial.C_mul]; ring
    have hQ_rel : Polynomial.C (DQ * DG) * Q.map inclKE = G_int * Q_int := by
      apply Polynomial.map_injective (algebraMap (𝓞 E) E) (FaithfulSMul.algebraMap_injective (𝓞 E) E)
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hG_int, hQ_int, Polynomial.map_map]
      have hcomp : Q.map ((algebraMap (𝓞 E) E).comp inclKE) = Q_E := by
        dsimp only [Q_E, Q_K]; rw [Polynomial.map_map]; rfl
      rw [hcomp, hQ₀_eq, map_mul, Polynomial.C_mul]; ring
    have hDP_w : Ideal.Quotient.mk w.asIdeal DP ≠ 0 := fun h => hD_not (by
      have hmem : DP ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h
      dsimp only [D_full, D_all]
      exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
        (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
          (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
            (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ hmem))))))))
    have hDQ_w : Ideal.Quotient.mk w.asIdeal DQ ≠ 0 := fun h => hD_not (by
      have hmem : DQ ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h
      dsimp only [D_full, D_all]
      exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
        (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
          (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
            (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_left _ hmem))))))))
    have hDG_w : Ideal.Quotient.mk w.asIdeal DG ≠ 0 := fun h => hD_not (by
      have hmem : DG ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h
      dsimp only [D_full, D_all]
      exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
        (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
          (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _
            (w.asIdeal.mul_mem_left _ hmem)))))))
    have hQint_w : Q_int.map (Ideal.Quotient.mk w.asIdeal) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff Q_int.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← Polynomial.leadingCoeff,
        Ideal.Quotient.eq_zero_iff_mem] at hc
      exact hD_not (w.asIdeal.mul_mem_left _ hc)
    have hQ_w_ne : (Q.map inclKE).map (Ideal.Quotient.mk w.asIdeal) ≠ 0 := by
      have hcomp : (Q.map inclKE).map (Ideal.Quotient.mk w.asIdeal) =
          (Q.map (Ideal.Quotient.mk v.asIdeal)).map emb := by
        rw [Polynomial.map_map, Polynomial.map_map]; rfl
      rw [hcomp]
      exact (Polynomial.map_ne_zero_iff emb.injective).mpr hv_good.1
    have hGint_w : G_int.map (Ideal.Quotient.mk w.asIdeal) ≠ 0 := by
      intro h0
      have hm := congrArg (Polynomial.map (Ideal.Quotient.mk w.asIdeal)) hQ_rel
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, h0, zero_mul, map_mul] at hm
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hDQ_w hDG_w)) hQ_w_ne hm
    have haw_eq : GKRank1.mapRatFunc emb (systemMatrix (Ideal.Quotient.mk v.asIdeal) num den 0 0) =
        algebraMap _ _ (Polynomial.C (Ideal.Quotient.mk w.asIdeal DQ) * P_int.map (Ideal.Quotient.mk w.asIdeal)) /
        algebraMap _ _ (Polynomial.C (Ideal.Quotient.mk w.asIdeal DP) * Q_int.map (Ideal.Quotient.mk w.asIdeal)) := by
      unfold systemMatrix
      rw [map_div₀, GKRank1.mapRatFunc_algebraMap, GKRank1.mapRatFunc_algebraMap]
      have hcP : (P.map (Ideal.Quotient.mk v.asIdeal)).map emb =
          (P.map inclKE).map (Ideal.Quotient.mk w.asIdeal) := by
        rw [Polynomial.map_map, Polynomial.map_map]; rfl
      have hcQ : (Q.map (Ideal.Quotient.mk v.asIdeal)).map emb =
          (Q.map inclKE).map (Ideal.Quotient.mk w.asIdeal) := by
        rw [Polynomial.map_map, Polynomial.map_map]; rfl
      rw [hcP, hcQ]
      have h1 := congrArg (Polynomial.map (Ideal.Quotient.mk w.asIdeal)) hP_rel
      have h2 := congrArg (Polynomial.map (Ideal.Quotient.mk w.asIdeal)) hQ_rel
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul] at h1 h2
      have hcross : (P.map inclKE).map (Ideal.Quotient.mk w.asIdeal) *
            (Polynomial.C (Ideal.Quotient.mk w.asIdeal DP) * Q_int.map (Ideal.Quotient.mk w.asIdeal)) =
          (Polynomial.C (Ideal.Quotient.mk w.asIdeal DQ) * P_int.map (Ideal.Quotient.mk w.asIdeal)) *
            (Q.map inclKE).map (Ideal.Quotient.mk w.asIdeal) := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hDG_w)
        apply mul_left_cancel₀ hGint_w
        linear_combination (G_int.map (Ideal.Quotient.mk w.asIdeal) * Q_int.map (Ideal.Quotient.mk w.asIdeal)) * h1 -
          (G_int.map (Ideal.Quotient.mk w.asIdeal) * P_int.map (Ideal.Quotient.mk w.asIdeal)) * h2
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ_w_ne)
        (RatFunc.algebraMap_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hDP_w) hQint_w)),
        ← map_mul, ← map_mul, hcross]
    rw [haw_eq] at hseq_w
    exact hw ⟨hD_not, hseq_w⟩
  -- Note `HeightOneSpectrum (𝓞 E)` is infinite (each rational prime `p` has a prime of `𝓞 E` lying over it)
  have hinf_w : (Set.univ : Set (HeightOneSpectrum (𝓞 E))).Infinite :=
    GKRank1.infinite_heightOneSpectrum E
  -- Pick one good prime `w₀` to deduce `P₀.natDegree < Q₀.natDegree` and `Q₀.rootMultiplicity α = 1`!
  have hex_good_w : ∃ w : HeightOneSpectrum (𝓞 E),
      D_full ∉ w.asIdeal ∧
      (letI : w.asIdeal.IsMaximal := w.isMaximal
       letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
       let red_w := Ideal.Quotient.mk w.asIdeal
       let a_w : RatFunc (𝓞 E ⧸ w.asIdeal) :=
         algebraMap _ _ (Polynomial.C (red_w DQ) * P_int.map red_w) /
         algebraMap _ _ (Polynomial.C (red_w DP) * Q_int.map red_w)
       GKRank1.connSeq a_w (ringChar (𝓞 E ⧸ w.asIdeal)) = 0) := by
    have hbad_fin := Filter.eventually_cofinite.mp hgood_w
    obtain ⟨w, _, hw⟩ := hinf_w.exists_notMem_finite hbad_fin
    exact ⟨w, by simpa using hw⟩
  -- Helper: factorization of `Q_int.map red_w` for any `w` with `D_full ∉ w.asIdeal`
  have hgood_factor : ∀ w : HeightOneSpectrum (𝓞 E), D_full ∉ w.asIdeal →
      letI : w.asIdeal.IsMaximal := w.isMaximal
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      let red_w := Ideal.Quotient.mk w.asIdeal
      red_w DP ≠ 0 ∧ red_w DQ ≠ 0 ∧ red_w du ≠ 0 ∧ red_w au ≠ 0 ∧
      (P_int.map red_w).natDegree = P₀.natDegree ∧
      (Q_int.map red_w).natDegree = Q₀.natDegree ∧
      P_int.map red_w ≠ 0 ∧ Q_int.map red_w ≠ 0 ∧
      (∀ α ∈ R, red_w (dα α) ≠ 0 ∧
        (P_int.map red_w).eval (red_w (aα α) / red_w (dα α)) ≠ 0) ∧
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β →
        red_w (aα α) / red_w (dα α) ≠ red_w (aα β) / red_w (dα β)) ∧
      Q_int.map red_w =
        Polynomial.C (red_w DQ * (red_w au / red_w du)) *
          ∏ α ∈ R, (Polynomial.X - Polynomial.C (red_w (aα α) / red_w (dα α))) ^ (Q₀.rootMultiplicity α) := by
    intro w hD_not
    letI : w.asIdeal.IsMaximal := w.isMaximal
    letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let red_w := Ideal.Quotient.mk w.asIdeal
    have hnot_mem : ∀ x : 𝓞 E, x ∣ D_full → red_w x ≠ 0 := by
      intro x ⟨y, hy⟩ h0
      exact hD_not (hy ▸ w.asIdeal.mul_mem_right y (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hDP_w : red_w DP ≠ 0 := hnot_mem DP ⟨DQ * DG * du * au * (∏ α ∈ R, dα α * dPα α * aPα α) *
        (∏ α ∈ R, ∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β)) * P_int.leadingCoeff * Q_int.leadingCoeff, by
        dsimp only [D_full, D_all]; ring⟩
    have hDQ_w : red_w DQ ≠ 0 := hnot_mem DQ ⟨DP * DG * du * au * (∏ α ∈ R, dα α * dPα α * aPα α) *
        (∏ α ∈ R, ∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β)) * P_int.leadingCoeff * Q_int.leadingCoeff, by
        dsimp only [D_full, D_all]; ring⟩
    have hdu_w : red_w du ≠ 0 := hnot_mem du ⟨DP * DQ * DG * au * (∏ α ∈ R, dα α * dPα α * aPα α) *
        (∏ α ∈ R, ∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β)) * P_int.leadingCoeff * Q_int.leadingCoeff, by
        dsimp only [D_full, D_all]; ring⟩
    have hau_w : red_w au ≠ 0 := hnot_mem au ⟨DP * DQ * DG * du * (∏ α ∈ R, dα α * dPα α * aPα α) *
        (∏ α ∈ R, ∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β)) * P_int.leadingCoeff * Q_int.leadingCoeff, by
        dsimp only [D_full, D_all]; ring⟩
    have hPl_w : red_w P_int.leadingCoeff ≠ 0 := hnot_mem P_int.leadingCoeff
      ⟨D_all * Q_int.leadingCoeff, by dsimp only [D_full]; ring⟩
    have hQl_w : red_w Q_int.leadingCoeff ≠ 0 := hnot_mem Q_int.leadingCoeff
      ⟨D_all * P_int.leadingCoeff, by dsimp only [D_full]; ring⟩
    have hPdeg_int : P_int.natDegree = P₀.natDegree := by
      have h1 := congrArg Polynomial.natDegree hP_int
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E),
        Polynomial.natDegree_C_mul ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hDP0)] at h1
      exact h1
    have hQdeg_int : Q_int.natDegree = Q₀.natDegree := by
      have h1 := congrArg Polynomial.natDegree hQ_int
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E),
        Polynomial.natDegree_C_mul ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hDQ0)] at h1
      exact h1
    have hPdeg_w : (P_int.map red_w).natDegree = P₀.natDegree := by
      rw [← hPdeg_int]
      exact le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hPl_w))
    have hQdeg_w : (Q_int.map red_w).natDegree = Q₀.natDegree := by
      rw [← hQdeg_int]
      exact le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hQl_w))
    have hPne_w : P_int.map red_w ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff P_int.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← Polynomial.leadingCoeff] at this
      exact hPl_w this
    have hQne_w : Q_int.map red_w ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff Q_int.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← Polynomial.leadingCoeff] at this
      exact hQl_w this
    have hdα_w : ∀ α ∈ R, red_w (dα α) ≠ 0 := fun α hα => by
      have hd1 : dα α ∣ ∏ γ ∈ R, dα γ * dPα γ * aPα γ :=
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (Finset.dvd_prod_of_mem _ hα)
      have hd2 : (∏ γ ∈ R, dα γ * dPα γ * aPα γ) ∣ D_full := by
        dsimp only [D_full, D_all]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
      exact hnot_mem (dα α) (dvd_trans hd1 hd2)
    have hdPα_w : ∀ α ∈ R, red_w (dPα α) ≠ 0 := fun α hα => by
      have hd1 : dPα α ∣ ∏ γ ∈ R, dα γ * dPα γ * aPα γ :=
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (Finset.dvd_prod_of_mem _ hα)
      have hd2 : (∏ γ ∈ R, dα γ * dPα γ * aPα γ) ∣ D_full := by
        dsimp only [D_full, D_all]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
      exact hnot_mem (dPα α) (dvd_trans hd1 hd2)
    have haPα_w : ∀ α ∈ R, red_w (aPα α) ≠ 0 := fun α hα => by
      have hd1 : aPα α ∣ ∏ γ ∈ R, dα γ * dPα γ * aPα γ :=
        dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hα)
      have hd2 : (∏ γ ∈ R, dα γ * dPα γ * aPα γ) ∣ D_full := by
        dsimp only [D_full, D_all]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
      exact hnot_mem (aPα α) (dvd_trans hd1 hd2)
    have hP_eval_w : ∀ α ∈ R, (P_int.map red_w).eval (red_w (aα α) / red_w (dα α)) ≠ 0 := by
      intro α hα
      -- Evaluate `dPα α * (dα α)^deg * P_int(aα α / dα α)` in `𝓞 E`!
      have hrel : dPα α * (∑ k ∈ Finset.range (P_int.natDegree + 1),
          P_int.coeff k * (aα α) ^ k * (dα α) ^ (P_int.natDegree - k)) =
          DP * aPα α * (dα α) ^ P_int.natDegree := by
        apply FaithfulSMul.algebraMap_injective (𝓞 E) E
        simp only [map_mul, map_sum, map_pow]
        have hsum_E : (∑ k ∈ Finset.range (P_int.natDegree + 1),
            (P_int.coeff k : E) * (aα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k)) =
            (DP : E) * P₀.eval α * (dα α : E) ^ P_int.natDegree := by
          have h1 : ∀ k ∈ Finset.range (P_int.natDegree + 1),
              (P_int.coeff k : E) * (aα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k) =
              ((DP : E) * P₀.coeff k * α ^ k) * (dα α : E) ^ P_int.natDegree := by
            intro k hk
            have hk_le : k ≤ P_int.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hc_eq : (P_int.coeff k : E) = (DP : E) * P₀.coeff k := by
              have := congrArg (fun p => p.coeff k) hP_int
              simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
            rw [hc_eq, ← haα α, mul_pow]
            have hpow : (dα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k) = (dα α : E) ^ P_int.natDegree := by
              rw [← pow_add, Nat.add_sub_cancel' hk_le]
            calc (DP : E) * P₀.coeff k * ((dα α : E) ^ k * α ^ k) * (dα α : E) ^ (P_int.natDegree - k)
                = (DP : E) * P₀.coeff k * α ^ k * ((dα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k)) := by ring
              _ = ((DP : E) * P₀.coeff k * α ^ k) * (dα α : E) ^ P_int.natDegree := by rw [hpow]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
          congr 1
          rw [hPdeg_int]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range]
        rw [hsum_E]
        have := haPα α
        linear_combination (DP : E) * (dα α : E) ^ P_int.natDegree * this
      have hrel_w := congrArg red_w hrel
      simp only [map_mul, map_sum, map_pow] at hrel_w
      have hev_eq : (P_int.map red_w).eval (red_w (aα α) / red_w (dα α)) * (red_w (dα α)) ^ P_int.natDegree =
          ∑ k ∈ Finset.range (P_int.natDegree + 1),
            red_w (P_int.coeff k) * (red_w (aα α)) ^ k * (red_w (dα α)) ^ (P_int.natDegree - k) := by
        rw [Polynomial.eval_eq_sum_range' (n := P_int.natDegree + 1) (by rw [hPdeg_w, hPdeg_int]; omega),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ P_int.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_map, div_pow]
        have hd_ne : red_w (dα α) ≠ 0 := hdα_w α hα
        have hpow : (red_w (dα α)) ^ k * (red_w (dα α)) ^ (P_int.natDegree - k) =
            (red_w (dα α)) ^ P_int.natDegree := by
          rw [← pow_add, Nat.add_sub_cancel' hk_le]
        field_simp [hd_ne]
        rw [← hpow]; ring
      rw [← hev_eq] at hrel_w
      intro h0
      rw [h0, zero_mul, mul_zero] at hrel_w
      exact mul_ne_zero (mul_ne_zero hDP_w (haPα_w α hα)) (pow_ne_zero _ (hdα_w α hα)) hrel_w.symm
    have hdist_w : ∀ α ∈ R, ∀ β ∈ R, α ≠ β →
        red_w (aα α) / red_w (dα α) ≠ red_w (aα β) / red_w (dα β) := by
      intro α hα β hβ hne heq
      have hdiff_ne : red_w (dα β * aα α - dα α * aα β) ≠ 0 := by
        have hd1 : dα β * aα α - dα α * aα β ∣ ∏ γ ∈ R, ∏ δ ∈ R.erase γ, (dα δ * aα γ - dα γ * aα δ) :=
          dvd_trans (Finset.dvd_prod_of_mem (fun δ => dα δ * aα α - dα α * aα δ) (Finset.mem_erase.mpr ⟨hne.symm, hβ⟩))
            (Finset.dvd_prod_of_mem (fun γ => ∏ δ ∈ R.erase γ, (dα δ * aα γ - dα γ * aα δ)) hα)
        have hd2 : (∏ γ ∈ R, ∏ δ ∈ R.erase γ, (dα δ * aα γ - dα γ * aα δ)) ∣ D_full := by
          dsimp only [D_full, D_all]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        exact hnot_mem _ (dvd_trans hd1 hd2)
      apply hdiff_ne
      rw [map_sub, map_mul, map_mul]
      have h1 := (div_eq_div_iff (hdα_w α hα) (hdα_w β hβ)).mp heq
      linear_combination h1
    have hQfact_w : Q_int.map red_w =
        Polynomial.C (red_w DQ * (red_w au / red_w du)) *
          ∏ α ∈ R, (Polynomial.X - Polynomial.C (red_w (aα α) / red_w (dα α))) ^ (Q₀.rootMultiplicity α) := by
      have hrel : Polynomial.C (du * ∏ α ∈ R, (dα α) ^ (Q₀.rootMultiplicity α)) * Q_int =
          Polynomial.C (DQ * au) * ∏ α ∈ R, (Polynomial.C (dα α) * Polynomial.X - Polynomial.C (aα α)) ^ (Q₀.rootMultiplicity α) := by
        apply Polynomial.map_injective (algebraMap (𝓞 E) E) (FaithfulSMul.algebraMap_injective (𝓞 E) E)
        have hQ_int' : Q_int.map (algebraMap (𝓞 E) E) =
            Polynomial.C (DQ : E) * (Polynomial.C u * ∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ (Q₀.rootMultiplicity α)) := by
          rw [hQ_int]; congr 1
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hQ_int']
        simp only [Polynomial.map_prod, Polynomial.map_pow,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
        have hprod_eq : (∏ α ∈ R, (Polynomial.C (algebraMap (𝓞 E) E (dα α)) * Polynomial.X -
              Polynomial.C (algebraMap (𝓞 E) E (aα α))) ^ (Q₀.rootMultiplicity α)) =
            Polynomial.C (∏ α ∈ R, (algebraMap (𝓞 E) E (dα α)) ^ (Q₀.rootMultiplicity α)) *
              ∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ (Q₀.rootMultiplicity α) := by
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun α _ => ?_
          rw [map_pow, ← mul_pow, mul_sub, ← map_mul,
            show algebraMap (𝓞 E) E (dα α) * α = algebraMap (𝓞 E) E (aα α) from haα α]
        rw [hprod_eq]
        have hau_C : Polynomial.C (algebraMap (𝓞 E) E au) =
            Polynomial.C (algebraMap (𝓞 E) E du) * Polynomial.C u := by
          rw [← map_mul]; exact congrArg Polynomial.C hau.symm
        simp only [map_mul, map_prod, map_pow, Polynomial.C_mul, hau_C]
        ring
      have hrel_w := congrArg (Polynomial.map red_w) hrel
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X] at hrel_w
      have hprod_w : (∏ α ∈ R, (Polynomial.C (red_w (dα α)) * Polynomial.X - Polynomial.C (red_w (aα α))) ^ (Q₀.rootMultiplicity α)) =
          Polynomial.C (∏ α ∈ R, (red_w (dα α)) ^ (Q₀.rootMultiplicity α)) *
            ∏ α ∈ R, (Polynomial.X - Polynomial.C (red_w (aα α) / red_w (dα α))) ^ (Q₀.rootMultiplicity α) := by
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun α hα => ?_
        rw [map_pow, ← mul_pow, mul_sub, ← map_mul, mul_div_cancel₀ _ (hdα_w α hα)]
      rw [hprod_w] at hrel_w
      have hC_ne : Polynomial.C (red_w (du * ∏ α ∈ R, (dα α) ^ (Q₀.rootMultiplicity α))) ≠ 0 := by
        rw [map_mul, map_prod]
        exact Polynomial.C_ne_zero.mpr (mul_ne_zero hdu_w (Finset.prod_ne_zero_iff.mpr fun α hα => by
          rw [map_pow]; exact pow_ne_zero _ (hdα_w α hα)))
      apply mul_left_cancel₀ hC_ne
      rw [hrel_w]
      have hscalar : red_w (du * ∏ α ∈ R, (dα α) ^ (Q₀.rootMultiplicity α)) *
            (red_w DQ * (red_w au / red_w du)) =
          red_w (DQ * au) * ∏ α ∈ R, (red_w (dα α)) ^ (Q₀.rootMultiplicity α) := by
        simp only [map_mul, map_prod, map_pow]
        field_simp [hdu_w]
      rw [← mul_assoc, ← map_mul, ← hscalar, map_mul, mul_assoc]
    exact ⟨hDP_w, hDQ_w, hdu_w, hau_w, hPdeg_w, hQdeg_w, hPne_w, hQne_w,
      fun α hα => ⟨hdα_w α hα, hP_eval_w α hα⟩, hdist_w, hQfact_w⟩
  -- Deduce `P₀.natDegree < Q₀.natDegree` and `∀ α ∈ R, Q₀.rootMultiplicity α = 1` using `w₀`!
  obtain ⟨w₀, hD₀, hconn₀⟩ := hex_good_w
  have hP₀_deg_lt : P₀.natDegree < Q₀.natDegree := by
    letI : w₀.asIdeal.IsMaximal := w₀.isMaximal
    letI : Field (𝓞 E ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
    obtain ⟨hDP_w, hDQ_w, _, _, hPdeg_w, hQdeg_w, hPne_w, hQne_w, _, _, _⟩ := hgood_factor w₀ hD₀
    by_contra hge
    have hle : (Polynomial.C (Ideal.Quotient.mk w₀.asIdeal DP) * Q_int.map (Ideal.Quotient.mk w₀.asIdeal)).natDegree ≤
        (Polynomial.C (Ideal.Quotient.mk w₀.asIdeal DQ) * P_int.map (Ideal.Quotient.mk w₀.asIdeal)).natDegree := by
      rw [Polynomial.natDegree_C_mul hDP_w, Polynomial.natDegree_C_mul hDQ_w, hPdeg_w, hQdeg_w]
      omega
    exact GKRank1.connSeq_ne_zero_of_deg_ge
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hDQ_w) hPne_w)
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hDP_w) hQne_w) hle (ringChar (𝓞 E ⧸ w₀.asIdeal)) hconn₀
  have hQ₀_mult_one : ∀ α ∈ R, Q₀.rootMultiplicity α = 1 := by
    intro α hα
    have hpos : 1 ≤ Q₀.rootMultiplicity α :=
      Polynomial.rootMultiplicity_pos hQ₀_ne |>.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hα))
    by_contra hne1
    have hge2 : 2 ≤ Q₀.rootMultiplicity α := by omega
    letI : w₀.asIdeal.IsMaximal := w₀.isMaximal
    letI : Field (𝓞 E ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
    let red_w := Ideal.Quotient.mk w₀.asIdeal
    obtain ⟨hDP_w, hDQ_w, _, _, _, _, hPne_w, hQne_w, hPev_w, _, hQfact_w⟩ := hgood_factor w₀ hD₀
    let αw : 𝓞 E ⧸ w₀.asIdeal := red_w (aα α) / red_w (dα α)
    have hrmP : (Polynomial.C (red_w DQ) * P_int.map red_w).rootMultiplicity αw = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by
        rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C]
        exact mul_ne_zero hDQ_w (hPev_w α hα).2)
    have hrmQ : 2 ≤ (Polynomial.C (red_w DP) * Q_int.map red_w).rootMultiplicity αw := by
      have hdvd : (Polynomial.X - Polynomial.C αw) ^ (Q₀.rootMultiplicity α) ∣
          Polynomial.C (red_w DP) * Q_int.map red_w := by
        rw [hQfact_w]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun γ => (Polynomial.X - Polynomial.C (red_w (aα γ) / red_w (dα γ))) ^ Q₀.rootMultiplicity γ) hα) _) _
      have hle := (Polynomial.le_rootMultiplicity_iff
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hDP_w) hQne_w)).mpr hdvd
      exact le_trans hge2 hle
    exact GKRank1.connSeq_ne_zero_of_pole_ge_two
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hDQ_w) hPne_w)
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hDP_w) hQne_w) αw
      (by rw [hrmP, zero_add]; exact hrmQ)
      (ringChar (𝓞 E ⧸ w₀.asIdeal)) hconn₀
  -- Now `Q₀ = C u * ∏ α ∈ R, (X - C α)` and by Lagrange interpolation `a_E = ∑ α ∈ R, C (c α) / (X - C α)`!
  have hQ₀_sqf : Q₀ = Polynomial.C u * ∏ α ∈ R, (Polynomial.X - Polynomial.C α) := by
    rw [hQ₀_fact]
    congr 1
    refine Finset.prod_congr rfl fun α hα => by rw [hQ₀_mult_one α hα, pow_one]
  let c : E → E := fun α => P₀.eval α / (u * ∏ β ∈ R.erase α, (α - β))
  have hdenom_ne : ∀ α ∈ R, u * ∏ β ∈ R.erase α, (α - β) ≠ 0 := fun α _ =>
    mul_ne_zero hu0 (Finset.prod_ne_zero_iff.mpr fun β hβ => sub_ne_zero.mpr (Finset.mem_erase.mp hβ).1.symm)
  have hlagrange : P₀ = ∑ α ∈ R, Polynomial.C (c α * u) * ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β) := by
    let LHS := P₀ - ∑ α ∈ R, Polynomial.C (c α * u) * ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β)
    have hdegQ : Q₀.natDegree = R.card := by
      rw [hQ₀_sqf, Polynomial.natDegree_C_mul hu0, Polynomial.natDegree_prod_of_monic _ _
        (fun α _ => Polynomial.monic_X_sub_C α)]
      simp [Polynomial.natDegree_X_sub_C]
    have hdeg_rhs : (∑ α ∈ R, Polynomial.C (c α * u) * ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β)).natDegree < R.card := by
      have hRpos : 0 < R.card := by omega
      have hle : (∑ α ∈ R, Polynomial.C (c α * u) * ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β)).natDegree ≤ R.card - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le R _ (n := R.card - 1) fun α hα => ?_
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hα]
        rfl
      omega
    have hdeg_lhs : LHS.natDegree < R.card := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      rw [max_lt_iff]
      exact ⟨by omega, hdeg_rhs⟩
    have hroots : ∀ α ∈ R, LHS.eval α = 0 := by
      intro α hα
      dsimp only [LHS]
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_eq_single α]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, c]
        have hdn := hdenom_ne α hα
        calc P₀.eval α - P₀.eval α / (u * ∏ β ∈ R.erase α, (α - β)) * u * ∏ β ∈ R.erase α, (α - β)
            = P₀.eval α - P₀.eval α / (u * ∏ β ∈ R.erase α, (α - β)) * (u * ∏ β ∈ R.erase α, (α - β)) := by ring
          _ = 0 := by rw [div_mul_cancel₀ _ hdn, sub_self]
      · intro β hβ hβα
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hβα.symm, hα⟩) (by simp),
          mul_zero]
      · intro h; exact absurd hα h
    have hLHS0 : LHS = 0 := by
      by_contra hne
      have hsub : R ⊆ LHS.roots.toFinset := fun α hα =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots α hα))
      have hle := le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' LHS))
      omega
    exact sub_eq_zero.mp hLHS0
  have haE_pf : GKRank1.mapRatFunc (algebraMap K E) a =
      ∑ α ∈ R, algebraMap E[X] (RatFunc E) (Polynomial.C (c α)) /
        algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α) := by
    rw [haE_eq, hlagrange, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hQsp : Q₀ = Polynomial.C u * (Polynomial.X - Polynomial.C α) *
        ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β) := by
      rw [hQ₀_sqf, mul_assoc]
      congr 1
      exact (Finset.mul_prod_erase R (fun β => Polynomial.X - Polynomial.C β) hα).symm
    rw [hQsp, Polynomial.C_mul, map_mul, map_mul, map_mul, map_mul]
    have hu_rf : algebraMap E[X] (RatFunc E) (Polynomial.C u) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hu0)
    have hprod_rf : algebraMap E[X] (RatFunc E) (∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C β)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun β _ => Polynomial.X_sub_C_ne_zero β)
    have hlin_rf : algebraMap E[X] (RatFunc E) (Polynomial.X - Polynomial.C α) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero α)
    field_simp [hu_rf, hprod_rf, hlin_rf]
  -- Prove every residue `c α` is rational (`∃ q : ℚ, (q : E) = c α`) using Lemma B3 + `mem_rat_of_cofinite_mod_eq_nat`!
  have hc_rat : ∀ α ∈ R, ∃ q : ℚ, (q : E) = c α := by
    intro α hα
    let dc : 𝓞 E := dα (c α)
    let ac : 𝓞 E := aα (c α)
    have hdc0 : dc ≠ 0 := hdα (c α)
    have hac : (dc : E) * c α = (ac : E) := haα (c α)
    apply GKRank1.mem_rat_of_cofinite_mod_eq_nat E (c α)
    refine ⟨ac, dc, hdc0, hac, ?_⟩
    -- Exclude finitely many `w` with `dc ∈ w.asIdeal` in addition to bad `w`
    have hfin_dc : {w : HeightOneSpectrum (𝓞 E) | dc ∈ w.asIdeal}.Finite :=
      GKRank1.finite_heightOneSpectrum_mem E hdc0
    filter_upwards [hgood_w, Filter.eventually_cofinite.mpr
      (show {w : HeightOneSpectrum (𝓞 E) | ¬ dc ∉ w.asIdeal}.Finite by simpa using hfin_dc)]
      with w ⟨hD_not, hconn_w⟩ hdc_not
    letI : w.asIdeal.IsMaximal := w.isMaximal
    letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let red_w := Ideal.Quotient.mk w.asIdeal
    have hdc_w : red_w dc ≠ 0 := fun h => hdc_not (Ideal.Quotient.eq_zero_iff_mem.mp h)
    refine ⟨hdc_w, ?_⟩
    obtain ⟨hDP_w, hDQ_w, hdu_w, hau_w, hPdeg_w, _, _, _, hPev_w, hdist_w, hQfact_w⟩ :=
      hgood_factor w hD_not
    let αw : 𝓞 E ⧸ w.asIdeal := red_w (aα α) / red_w (dα α)
    let g_w : (𝓞 E ⧸ w.asIdeal)[X] :=
      Polynomial.C (red_w DP * red_w DQ * (red_w au / red_w du)) *
        ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C (red_w (aα β) / red_w (dα β)))
    have hQsplit_w : Polynomial.C (red_w DP) * Q_int.map red_w = (Polynomial.X - Polynomial.C αw) * g_w := by
      rw [hQfact_w]
      have hprod_eq : (∏ β ∈ R, (Polynomial.X - Polynomial.C (red_w (aα β) / red_w (dα β))) ^ (Q₀.rootMultiplicity β)) =
          (Polynomial.X - Polynomial.C αw) *
            ∏ β ∈ R.erase α, (Polynomial.X - Polynomial.C (red_w (aα β) / red_w (dα β))) := by
        have h1 : (∏ β ∈ R, (Polynomial.X - Polynomial.C (red_w (aα β) / red_w (dα β))) ^ (Q₀.rootMultiplicity β)) =
            ∏ β ∈ R, (Polynomial.X - Polynomial.C (red_w (aα β) / red_w (dα β))) :=
          Finset.prod_congr rfl fun β hβ => by rw [hQ₀_mult_one β hβ, pow_one]
        rw [h1, ← Finset.mul_prod_erase R _ hα]
      rw [hprod_eq]
      dsimp only [g_w]
      simp only [map_mul]
      ring
    have hgw_ev : g_w.eval αw ≠ 0 := by
      dsimp only [g_w]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hDP_w hDQ_w) (div_ne_zero hau_w hdu_w)) ?_
      refine Finset.prod_ne_zero_iff.mpr fun β hβ => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hdist_w α hα β (Finset.mem_of_mem_erase hβ) (Finset.mem_erase.mp hβ).1.symm)
    -- `ringChar (𝓞 E ⧸ w.asIdeal)` is prime because `𝓞 E ⧸ w.asIdeal` is a finite field!
    have hchar_pos : 0 < ringChar (𝓞 E ⧸ w.asIdeal) := by
      haveI : Finite (𝓞 E ⧸ w.asIdeal) := by
        have hne : Ideal.absNorm w.asIdeal ≠ 0 :=
          (Ideal.absNorm_eq_zero_iff.not).mpr w.ne_bot
        rw [Ideal.absNorm_apply, Submodule.cardQuot] at hne
        exact Nat.finite_of_card_ne_zero hne
      exact CharP.char_ne_zero_of_finite (𝓞 E ⧸ w.asIdeal) (ringChar (𝓞 E ⧸ w.asIdeal)) |>.bot_lt
    haveI : NeZero (ringChar (𝓞 E ⧸ w.asIdeal)) := ⟨hchar_pos.ne'⟩
    have hp_prime : (ringChar (𝓞 E ⧸ w.asIdeal)).Prime :=
      (CharP.char_is_prime_of_pos (𝓞 E ⧸ w.asIdeal) (ringChar (𝓞 E ⧸ w.asIdeal))).out
    dsimp only at hconn_w
    rw [hQsplit_w] at hconn_w
    obtain ⟨j, hj⟩ := GKRank1.residue_mem_natCast_of_connSeq_zero hp_prime hgw_ev hconn_w
    -- Show `red_w ac / red_w dc = (Polynomial.C (red_w DQ) * P_int.map red_w).eval αw / g_w.eval αw`!
    refine ⟨j, (div_eq_iff hdc_w).mp ?_⟩
    rw [← hj]
    -- Lift the identity `c α * (u * ∏ β ≠ α, (α - β)) = P₀.eval α` to `𝓞 E` and reduce mod `w`!
    have hPdeg_int : P_int.natDegree = P₀.natDegree := by
      have h1 := congrArg Polynomial.natDegree hP_int
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E),
        Polynomial.natDegree_C_mul ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr hDP0)] at h1
      exact h1
    have hres_int : DP * ac * au * (dα α) ^ P_int.natDegree *
          (∏ β ∈ R.erase α, (dα β * aα α - dα α * aα β)) =
        dc * du * (dα α) ^ (R.erase α).card * (∏ β ∈ R.erase α, dα β) *
          (∑ k ∈ Finset.range (P_int.natDegree + 1),
            P_int.coeff k * (aα α) ^ k * (dα α) ^ (P_int.natDegree - k)) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 E) E
      simp only [map_mul, map_sum, map_pow, map_prod, map_sub]
      have hsum_E : (∑ k ∈ Finset.range (P_int.natDegree + 1),
          (P_int.coeff k : E) * (aα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k)) =
          (DP : E) * P₀.eval α * (dα α : E) ^ P_int.natDegree := by
        have h1 : ∀ k ∈ Finset.range (P_int.natDegree + 1),
            (P_int.coeff k : E) * (aα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k) =
            ((DP : E) * P₀.coeff k * α ^ k) * (dα α : E) ^ P_int.natDegree := by
          intro k hk
          have hk_le : k ≤ P_int.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hc_eq : (P_int.coeff k : E) = (DP : E) * P₀.coeff k := by
            have := congrArg (fun p => p.coeff k) hP_int
            simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
          rw [hc_eq, ← haα α, mul_pow]
          have hpow : (dα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k) = (dα α : E) ^ P_int.natDegree := by
            rw [← pow_add, Nat.add_sub_cancel' hk_le]
          calc (DP : E) * P₀.coeff k * ((dα α : E) ^ k * α ^ k) * (dα α : E) ^ (P_int.natDegree - k)
              = (DP : E) * P₀.coeff k * α ^ k * ((dα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k)) := by ring
            _ = ((DP : E) * P₀.coeff k * α ^ k) * (dα α : E) ^ P_int.natDegree := by rw [hpow]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        congr 1
        rw [hPdeg_int]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range]
      have hprod_E : (∏ β ∈ R.erase α, ((dα β : E) * (aα α : E) - (dα α : E) * (aα β : E))) =
          (dα α : E) ^ (R.erase α).card * (∏ β ∈ R.erase α, (dα β : E)) * ∏ β ∈ R.erase α, (α - β) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← haα α, ← haα β]; ring
      change (DP : E) * (ac : E) * (au : E) * (dα α : E) ^ P_int.natDegree *
          (∏ β ∈ R.erase α, ((dα β : E) * (aα α : E) - (dα α : E) * (aα β : E))) =
        (dc : E) * (du : E) * (dα α : E) ^ (R.erase α).card * (∏ β ∈ R.erase α, (dα β : E)) *
          (∑ k ∈ Finset.range (P_int.natDegree + 1),
            (P_int.coeff k : E) * (aα α : E) ^ k * (dα α : E) ^ (P_int.natDegree - k))
      rw [hsum_E, hprod_E, ← hac, ← hau]
      have hc_mul : c α * (u * ∏ β ∈ R.erase α, (α - β)) = P₀.eval α :=
        div_mul_cancel₀ _ (hdenom_ne α hα)
      linear_combination (DP : E) * (dc : E) * (du : E) * (dα α : E) ^ P_int.natDegree *
        (dα α : E) ^ (R.erase α).card * (∏ β ∈ R.erase α, (dα β : E)) * hc_mul
    have hres_w := congrArg red_w hres_int
    simp only [map_mul, map_sum, map_pow, map_prod, map_sub] at hres_w
    have hdα_w_all : ∀ β ∈ R, red_w (dα β) ≠ 0 := fun β hβ => (hPev_w β hβ).1
    have hev_P_w : (P_int.map red_w).eval αw * (red_w (dα α)) ^ P_int.natDegree =
        ∑ k ∈ Finset.range (P_int.natDegree + 1),
          red_w (P_int.coeff k) * (red_w (aα α)) ^ k * (red_w (dα α)) ^ (P_int.natDegree - k) := by
      rw [Polynomial.eval_eq_sum_range' (n := P_int.natDegree + 1) (by rw [hPdeg_w, hPdeg_int]; omega),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ P_int.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_map, div_pow]
      have hpow : (red_w (dα α)) ^ k * (red_w (dα α)) ^ (P_int.natDegree - k) =
          (red_w (dα α)) ^ P_int.natDegree := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      field_simp [hdα_w_all α hα]
      rw [← hpow]; ring
    have hprod_w : (∏ β ∈ R.erase α, (red_w (dα β) * red_w (aα α) - red_w (dα α) * red_w (aα β))) =
        (red_w (dα α)) ^ (R.erase α).card * (∏ β ∈ R.erase α, red_w (dα β)) *
          ∏ β ∈ R.erase α, (αw - red_w (aα β) / red_w (dα β)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun β hβ => ?_
      have hβR : β ∈ R := Finset.mem_of_mem_erase hβ
      dsimp only [αw]
      field_simp [hdα_w_all α hα, hdα_w_all β hβR]
    rw [← hev_P_w, hprod_w] at hres_w
    have hprod_dα_ne : ∏ β ∈ R.erase α, red_w (dα β) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β hβ => hdα_w_all β (Finset.mem_of_mem_erase hβ)
    have hgw_val : g_w.eval αw =
        red_w DP * red_w DQ * (red_w au / red_w du) *
          ∏ β ∈ R.erase α, (αw - red_w (aα β) / red_w (dα β)) := by
      dsimp only [g_w]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hgw_val]
    have hprod_diff_ne : ∏ β ∈ R.erase α, (αw - red_w (aα β) / red_w (dα β)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β hβ =>
        sub_ne_zero.mpr (hdist_w α hα β (Finset.mem_of_mem_erase hβ) (Finset.mem_erase.mp hβ).1.symm)
    have hda_ne : red_w (dα α) ≠ 0 := hdα_w_all α hα
    exact GKRank1.field_residue_eq_of_cross hdc_w hDP_w hDQ_w hau_w hdu_w hprod_diff_ne
      (pow_ne_zero P_int.natDegree hda_ne) (pow_ne_zero (R.erase α).card hda_ne) hprod_dα_ne hres_w
  rw [hsys_eq]
  exact GKRank1.algebraicSolutions_of_rat_partial_fraction K E a R c haE_pf hc_rat
