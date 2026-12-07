import OMAReductions.R_itp_shannon_capacity_c7_R2_H2_R1
import Mathlib

namespace OMA.R_itp_shannon_capacity_c7_R2_H2_R1_H1_Proof

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators ComplexConjugate

private noncomputable def ch (N : ℕ) (a : Fin N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ))

private lemma ch_eq_exp_nat (N : ℕ) (hN : 0 < N) (t : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t % N : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (N : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdiv : (t : ℂ) = ((t % N : ℕ) : ℂ) + ((t / N : ℕ) : ℂ) * (N : ℂ) := by
    have h : t = t % N + t / N * N := by rw [Nat.mul_comm, Nat.mod_add_div]
    exact_mod_cast h
  rw [hdiv]
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      (((t % N : ℕ) : ℂ) + ((t / N : ℕ) : ℂ) * (N : ℂ)) / (N : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((t % N : ℕ) : ℂ) / (N : ℂ) +
      ((t / N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hNc]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma ch_zero (N : ℕ) [NeZero N] : ch N 0 = 1 := by
  simp [ch]

private lemma ch_add (N : ℕ) [NeZero N] (a b : Fin N) : ch N (a + b) = ch N a * ch N b := by
  have hN : 0 < N := NeZero.pos N
  unfold ch
  rw [Fin.val_add, ch_eq_exp_nat N hN, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ch_neg (N : ℕ) [NeZero N] (a : Fin N) : ch N (-a) = conj (ch N a) := by
  have hN : 0 < N := NeZero.pos N
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod : ch N a * ch N (-a) = 1 := by
    rw [← ch_add, add_neg_cancel, ch_zero]
  have hnorm : ch N a * conj (ch N a) = 1 := by
    unfold ch
    rw [← Complex.exp_conj]
    have hconj :
        conj (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ)) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div]
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : ch N a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hprod.trans hnorm.symm)

private lemma ch_sub (N : ℕ) [NeZero N] (a b : Fin N) : ch N (a - b) = ch N a * conj (ch N b) := by
  rw [sub_eq_add_neg, ch_add, ch_neg]

private lemma ch_mul_comm (N : ℕ) [NeZero N] (a b : Fin N) : ch N (a * b) = ch N (b * a) := by
  rw [mul_comm]

private lemma ch_re (N : ℕ) (a : Fin N) :
    (ch N a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (N : ℝ)) := by
  unfold ch
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma ch_add_conj (N : ℕ) [NeZero N] (a : Fin N) :
    ch N a + ch N (-a) = ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  rw [ch_neg, Complex.add_conj, ch_re]

private lemma ch_orthog (N : ℕ) [NeZero N] (d : Fin N) :
    ∑ s : Fin N, ch N (s * d) = if d = 0 then (N : ℂ) else 0 := by
  have hN : 0 < N := NeZero.pos N
  split_ifs with hd
  · subst hd
    simp [ch_zero]
  · have hmul : ch N d * ∑ s : Fin N, ch N (s * d) = ∑ s : Fin N, ch N (s * d) := by
      rw [Finset.mul_sum]
      have hterm : ∀ s : Fin N, ch N d * ch N (s * d) = ch N ((s + 1) * d) := by
        intro s
        rw [add_mul, one_mul, add_comm, ch_add]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun _ => rfl)
    have hne : ch N d ≠ 1 := by
      intro h1
      have hre : (ch N d).re = 1 := by rw [h1]; simp
      rw [ch_re] at hre
      have hdpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd (Fin.ext h))
      have hdlt : d.val < N := d.isLt
      have h1_lt : (0 : ℝ) < 2 * Real.pi * (d.val : ℝ) / (N : ℝ) := by
        positivity
      have h2_lt : 2 * Real.pi * (d.val : ℝ) / (N : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)]
        have : (d.val : ℝ) < (N : ℝ) := by exact_mod_cast hdlt
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (2 * Real.pi * (d.val : ℝ) / (N : ℝ)) < 1 := by
        by_cases hle : 2 * Real.pi * (d.val : ℝ) / (N : ℝ) ≤ Real.pi
        · rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h1_lt.le, hle⟩ h1_lt
        · have hsub : 2 * Real.pi - 2 * Real.pi * (d.val : ℝ) / (N : ℝ) ∈ Set.Ioo 0 Real.pi := by
            constructor <;> linarith
          rw [← Real.cos_two_pi_sub, ← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
            ⟨hsub.1.le, hsub.2.le⟩ hsub.1
      linarith
    have hsub : (ch N d - 1) * ∑ s : Fin N, ch N (s * d) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Elementary lower bound `1 - x^2 / 2 ≤ cos x` for all `x ≥ 0`. -/
private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t + t) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hp
      have heq : (0 - (2 : ℕ) * t ^ (2 - 1) / 2 : ℝ) = -t := by norm_num
      rwa [heq] at hsub
    have h12 := (Real.hasDerivAt_cos t).sub h2
    have heq : (-Real.sin t - -t : ℝ) = -Real.sin t + t := by ring
    rwa [heq] at h12
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t).deriv]
      linarith [Real.sin_le ht0]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
  linarith

/-- Fourier inversion for an even function `f : Fin N → ℝ` (i.e. `f (-d) = f d`). -/
private lemma fourier_inv_even (N : ℕ) [NeZero N] (f : Fin N → ℝ)
    (heven : ∀ d, f (-d) = f d) (x y : Fin N) :
    (f (x - y) : ℂ) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ s : Fin N,
          ((∑ d : Fin N, f d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (ch N (s * x) * conj (ch N (s * y))) := by
  have hN : 0 < N := NeZero.pos N
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hhat_real : ∀ s : Fin N,
      ((∑ d : Fin N, f d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
      ∑ d : Fin N, (f d : ℂ) * ch N (s * d) := by
    intro s
    have hsym : ∑ d : Fin N, (f d : ℂ) * ch N (s * (-d)) =
        ∑ d : Fin N, (f d : ℂ) * ch N (s * d) := by
      refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun d => ?_
      simp only [Equiv.neg_apply, heven d]
    have h2 : 2 * ∑ d : Fin N, (f d : ℂ) * ch N (s * d) =
        ∑ d : Fin N, (f d : ℂ) * (ch N (s * d) + ch N (-(s * d))) := by
      calc
        2 * ∑ d : Fin N, (f d : ℂ) * ch N (s * d)
          = (∑ d : Fin N, (f d : ℂ) * ch N (s * d)) + (∑ d : Fin N, (f d : ℂ) * ch N (s * (-d))) := by
              rw [two_mul, hsym]
        _ = ∑ d : Fin N, ((f d : ℂ) * ch N (s * d) + (f d : ℂ) * ch N (s * (-d))) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ d : Fin N, (f d : ℂ) * (ch N (s * d) + ch N (-(s * d))) :=
              Finset.sum_congr rfl fun d _ => by rw [mul_neg, mul_add]
    have h2' : ∑ d : Fin N, (f d : ℂ) * (ch N (s * d) + ch N (-(s * d))) =
        2 * ((∑ d : Fin N, f d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [ch_add_conj]
      push_cast
      ring
    have h2eq : 2 * ∑ d : Fin N, (f d : ℂ) * ch N (s * d) =
        2 * ((∑ d : Fin N, f d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) :=
      h2.trans h2'
    exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq).symm
  simp_rw [hhat_real]
  have hswap :
      ∑ s : Fin N, (∑ d : Fin N, (f d : ℂ) * ch N (s * d)) * (ch N (s * x) * conj (ch N (s * y))) =
      ∑ d : Fin N, (f d : ℂ) * ∑ s : Fin N, ch N (s * (d + x - y)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, ← ch_sub, ← ch_add]
    congr 2
    rw [mul_sub, mul_add]
    abel
  rw [hswap]
  simp_rw [ch_orthog]
  have hpick :
      ∑ d : Fin N, (f d : ℂ) * (if d + x - y = 0 then (N : ℂ) else 0) =
      (f (y - x) : ℂ) * (N : ℂ) := by
    have hcond : ∀ d : Fin N, (d + x - y = 0) ↔ (d = y - x) := by
      intro d
      constructor
      · intro h; rw [sub_eq_zero] at h; exact eq_sub_of_add_eq h
      · intro h; subst h; abel
    have hite : ∀ d : Fin N,
        (f d : ℂ) * (if d + x - y = 0 then (N : ℂ) else 0) =
        if d = y - x then (f d : ℂ) * (N : ℂ) else 0 := by
      intro d
      by_cases hd : d = y - x
      · rw [if_pos hd, if_pos ((hcond d).mpr hd)]
      · rw [if_neg hd, if_neg (mt (hcond d).mp hd), mul_zero]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hpick, show y - x = -(x - y) by abel, heven (x - y)]
  push_cast
  field_simp [hNc]

/-- General tensorized PSD packing bound from a `2 × 2` block-circulant kernel
on `Fin (2*k + 1) × Bool`. -/
private lemma block_circulant_packing
    {k : ℕ} (hk : 4 ≤ k)
    (M00 M11 M01 : Fin (2 * k + 1) → ℝ)
    (heven00 : ∀ d, M00 (-d) = M00 d)
    (heven11 : ∀ d, M11 (-d) = M11 d)
    (heven01 : ∀ d, M01 (-d) = M01 d)
    (hdiag00 : M00 0 = 1) (hdiag11 : M11 0 = 1)
    (hbd00 : ∀ d, 0 ≤ M00 d ∧ M00 d ≤ 1)
    (hbd11 : ∀ d, 0 ≤ M11 d ∧ M11 d ≤ 1)
    (hbd01 : ∀ d, 0 ≤ M01 d ∧ M01 d ≤ 1)
    (η : ℝ) (hη_pos : 0 < η)
    (htail00 : ∀ d, d ≠ 0 → d ≠ 1 → d ≠ -1 → M00 d ≤ η)
    (htail11 : ∀ d, d ≠ 0 → d ≠ 1 → d ≠ -1 → M11 d ≤ η)
    (htail01 : ∀ d, d ≠ 0 → d ≠ 1 → d ≠ -1 → M01 d = 0)
    (hzero00 : ∀ d, d ≠ 0 → d ≠ 1 → d ≠ -1 → d ≠ 2 → d ≠ -2 → M00 d = 0)
    (hzero11 : M11 2 = 0 ∧ M11 (-2) = 0)
    (hG0_eq : (∑ d : Fin (2 * k + 1), M00 d) = ∑ d : Fin (2 * k + 1), M11 d)
    (hG0_diff : ∑ d : Fin (2 * k + 1), M01 d ≤ ∑ d : Fin (2 * k + 1), M00 d)
    (hG_pos : ∀ s : Fin (2 * k + 1), s ≠ 0 →
      0 < ∑ d : Fin (2 * k + 1), M00 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (2 * k + 1 : ℝ)))
    (hG_det : ∀ s : Fin (2 * k + 1), s ≠ 0 →
      (∑ d : Fin (2 * k + 1), M01 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (2 * k + 1 : ℝ))) ^ 2 ≤
      (∑ d : Fin (2 * k + 1), M00 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (2 * k + 1 : ℝ))) *
      (∑ d : Fin (2 * k + 1), M11 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (2 * k + 1 : ℝ))))
    (hlam_gt : 1 / lovaszThetaOddCycle (2 * k + 1) <
      ((∑ d : Fin (2 * k + 1), M00 d) + (∑ d : Fin (2 * k + 1), M01 d)) / (2 * (2 * k + 1 : ℝ)))
    (hη_small : η ≤
      (((∑ d : Fin (2 * k + 1), M00 d) + (∑ d : Fin (2 * k + 1), M01 d)) / (2 * (2 * k + 1 : ℝ))) ^ 3 / 2) :
    ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2 * k + 1) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ B : Finset (Fin (3 * m) → Fin (2 * k + 1)),
        ∀ t : (Fin (3 * m) → Fin (2 * k + 1)) → Fin (3 * m) → Fin (k - 1),
        (let ok := fun (x y : Fin (3 * m) → Fin (2 * k + 1)) =>
           ∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t x i).val + 2)
                x i - y i ≠ f ∧ x i - y i ≠ -f
         ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(ok x y ∧ ok y x ∧
           (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card ≤ m)) →
        (B.card : ℝ) ≤ 2 * a ^ (3 * m) := by
  let N := 2 * k + 1
  have _ : NeZero N := ⟨by dsimp [N]; omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hNcast : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
  let G00 (s : Fin N) : ℝ := ∑ d : Fin N, M00 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ))
  let G11 (s : Fin N) : ℝ := ∑ d : Fin N, M11 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ))
  let G01 (s : Fin N) : ℝ := ∑ d : Fin N, M01 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ))
  have hG00_0 : G00 0 = ∑ d : Fin N, M00 d := by simp [G00]
  have hG11_0 : G11 0 = ∑ d : Fin N, M11 d := by simp [G11]
  have hG01_0 : G01 0 = ∑ d : Fin N, M01 d := by simp [G01]
  let lam : ℝ := (G00 0 + G01 0) / (2 * (N : ℝ))
  have htheta_pos : 0 < lovaszThetaOddCycle N := by
    unfold lovaszThetaOddCycle
    have hcos : 0 < Real.cos (Real.pi / (N : ℝ)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [div_pos Real.pi_pos hNpos, Real.pi_pos]
      · rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) < (N : ℝ) := by dsimp [N]; exact_mod_cast (show 2 < 2 * k + 1 by omega)
        nlinarith [Real.pi_pos]
    exact div_pos (mul_pos hNpos hcos) (by linarith)
  have hlam_gt' : 1 / lovaszThetaOddCycle N < lam := by
    dsimp only [lam]
    rw [hG00_0, hG01_0, hNcast]
    exact hlam_gt
  have hlam_pos : 0 < lam := (div_pos one_pos htheta_pos).trans hlam_gt'
  have ha_lt : 1 / lam < lovaszThetaOddCycle N := by
    rw [div_lt_iff₀ hlam_pos, ← div_lt_iff₀' htheta_pos]
    exact hlam_gt'
  refine ⟨1 / lam, div_pos one_pos hlam_pos, ha_lt, ?_⟩
  intro m hm B t hpack
  let n := 3 * m
  -- Define the 2x2 block-circulant kernel `M` on `Fin N × Bool`
  let M (u v : Fin N × Bool) : ℝ :=
    match u.2, v.2 with
    | false, false => M00 (u.1 - v.1)
    | true, true => M11 (u.1 - v.1)
    | false, true => M01 (u.1 - v.1)
    | true, false => M01 (u.1 - v.1)
  -- Spectral weights `wt` and features `φ` on `Fin N × Bool`
  let wt (p : Fin N × Bool) : ℝ :=
    if p.1 = 0 then
      if p.2 then (G00 0 - G01 0) / (2 * (N : ℝ)) else lam
    else
      if p.2 then (G00 p.1 * G11 p.1 - (G01 p.1) ^ 2) / ((N : ℝ) * G00 p.1)
      else 1 / ((N : ℝ) * G00 p.1)
  let φ (p : Fin N × Bool) (u : Fin N × Bool) : ℂ :=
    if p.1 = 0 then
      if p.2 then (if u.2 then -1 else 1) else 1
    else
      if p.2 then (if u.2 then 1 else 0) * ch N (p.1 * u.1)
      else (if u.2 then (G01 p.1 : ℂ) else (G00 p.1 : ℂ)) * ch N (p.1 * u.1)
  have hG_pos' : ∀ s : Fin N, s ≠ 0 → 0 < G00 s := by
    intro s hs; dsimp only [G00]; rw [hNcast]; exact hG_pos s hs
  have hG_det' : ∀ s : Fin N, s ≠ 0 → (G01 s) ^ 2 ≤ G00 s * G11 s := by
    intro s hs; dsimp only [G00, G11, G01]; rw [hNcast]; exact hG_det s hs
  have hwt_nn : ∀ p : Fin N × Bool, 0 ≤ wt p := by
    rintro ⟨s, b⟩
    dsimp only [wt]
    split_ifs with hs hb
    · rw [hG00_0, hG01_0]; exact div_nonneg (sub_nonneg.mpr hG0_diff) (by positivity)
    · exact hlam_pos.le
    · have hgp := hG_pos' s hs
      have hdt := hG_det' s hs
      exact div_nonneg (sub_nonneg.mpr hdt) (mul_nonneg hNpos.le hgp.le)
    · exact div_nonneg zero_le_one (mul_nonneg hNpos.le (hG_pos' s hs).le)
  have hM_spec : ∀ u v : Fin N × Bool,
      (M u v : ℂ) = ∑ p : Fin N × Bool, (wt p : ℂ) * φ p u * conj (φ p v) := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩
    rw [Fintype.sum_prod_type]
    have h0_term :
        ∑ b : Bool, (wt (0, b) : ℂ) * φ (0, b) (x, bx) * conj (φ (0, b) (y, by_)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          (match bx, by_ with
           | false, false => (G00 0 : ℂ)
           | true, true => (G11 0 : ℂ)
           | false, true => (G01 0 : ℂ)
           | true, false => (G01 0 : ℂ)) * (ch N (0 * x) * conj (ch N (0 * y))) := by
      simp only [Fintype.sum_bool, wt, φ, if_true, zero_mul, ch_zero, map_one, mul_one]
      have hG11_eq_00 : G11 0 = G00 0 := by rw [hG11_0, hG00_0, hG0_eq]
      cases bx <;> cases by_ <;>
        simp only [Bool.false_eq_true, if_true, if_false, map_neg, map_one, hG11_eq_00, lam] <;>
        push_cast <;> field_simp [hNpos.ne'] <;> ring
    have hs_term : ∀ s : Fin N, s ≠ 0 →
        ∑ b : Bool, (wt (s, b) : ℂ) * φ (s, b) (x, bx) * conj (φ (s, b) (y, by_)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          (match bx, by_ with
           | false, false => (G00 s : ℂ)
           | true, true => (G11 s : ℂ)
           | false, true => (G01 s : ℂ)
           | true, false => (G01 s : ℂ)) * (ch N (s * x) * conj (ch N (s * y))) := by
      intro s hs
      have hgp : (G00 s : ℂ) ≠ 0 := by exact_mod_cast (hG_pos' s hs).ne'
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      simp only [Fintype.sum_bool, wt, φ, hs, if_true, if_false]
      cases bx <;> cases by_
      · simp only [Bool.false_eq_true, if_false, zero_mul, mul_zero,
          map_zero, map_mul, Complex.conj_ofReal, zero_add]
        push_cast; field_simp [hgp, hNc]
      · simp only [Bool.false_eq_true, if_true, if_false, zero_mul, one_mul, mul_zero,
          map_mul, Complex.conj_ofReal, zero_add]
        push_cast; field_simp [hgp, hNc]
      · simp only [Bool.false_eq_true, if_true, if_false, zero_mul, one_mul, mul_zero,
          map_zero, map_mul, Complex.conj_ofReal, zero_add]
        push_cast; field_simp [hgp, hNc]
      · simp only [Bool.false_eq_true, if_true, if_false, one_mul,
          map_mul, Complex.conj_ofReal]
        push_cast; field_simp [hgp, hNc]; ring
    have hsum_eq :
        ∑ s : Fin N, ∑ b : Bool, (wt (s, b) : ℂ) * φ (s, b) (x, bx) * conj (φ (s, b) (y, by_)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ s : Fin N,
          (match bx, by_ with
           | false, false => (G00 s : ℂ)
           | true, true => (G11 s : ℂ)
           | false, true => (G01 s : ℂ)
           | true, false => (G01 s : ℂ)) * (ch N (s * x) * conj (ch N (s * y))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s = 0
      · subst hs; rw [h0_term]; cases bx <;> cases by_ <;> ring
      · rw [hs_term s hs]; cases bx <;> cases by_ <;> ring
    rw [hsum_eq]
    cases bx <;> cases by_
    · exact fourier_inv_even N M00 heven00 x y
    · exact fourier_inv_even N M01 heven01 x y
    · exact fourier_inv_even N M01 heven01 x y
    · exact fourier_inv_even N M11 heven11 x y
  -- Tag map `u x i = (x i, decide ((t x i).val = 0))`
  let u (x : Fin n → Fin N) (i : Fin n) : Fin N × Bool := (x i, decide ((t x i).val = 0))
  -- Lower bound via tensorized PSD expansion
  have hlower : lam ^ n * (B.card : ℝ) ^ 2 ≤
      ∑ x ∈ B, ∑ y ∈ B, ∏ i : Fin n, M (u x i) (u y i) := by
    have hC :
        ((∑ x ∈ B, ∑ y ∈ B, ∏ i : Fin n, M (u x i) (u y i) : ℝ) : ℂ) =
        ∑ f : Fin n → Fin N × Bool,
          ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
            ((Complex.normSq (∑ x ∈ B, ∏ i : Fin n, φ (f i) (u x i)) : ℝ) : ℂ) := by
      have h1 : ∀ x y : Fin n → Fin N,
          ((∏ i : Fin n, M (u x i) (u y i) : ℝ) : ℂ) =
          ∑ f : Fin n → Fin N × Bool,
            ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
              (∏ i : Fin n, φ (f i) (u x i)) * conj (∏ i : Fin n, φ (f i) (u y i)) := by
        intro x y
        push_cast
        simp_rw [hM_spec]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [Complex.ofReal_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hfactor :
          ∑ x ∈ B, ∑ y ∈ B,
            ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
              (∏ i : Fin n, φ (f i) (u x i)) * conj (∏ i : Fin n, φ (f i) (u y i)) =
          ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
            ((∑ x ∈ B, ∏ i : Fin n, φ (f i) (u x i)) *
              conj (∑ y ∈ B, ∏ i : Fin n, φ (f i) (u y i))) := by
        calc
          ∑ x ∈ B, ∑ y ∈ B,
              ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
                (∏ i : Fin n, φ (f i) (u x i)) * conj (∏ i : Fin n, φ (f i) (u y i))
            = ∑ x ∈ B, ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
                ((∏ i : Fin n, φ (f i) (u x i)) *
                  conj (∑ y ∈ B, ∏ i : Fin n, φ (f i) (u y i))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [map_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
          _ = ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
                ∑ x ∈ B, ((∏ i : Fin n, φ (f i) (u x i)) *
                  conj (∑ y ∈ B, ∏ i : Fin n, φ (f i) (u y i))) := (Finset.mul_sum _ _ _).symm
          _ = ((∏ i : Fin n, wt (f i) : ℝ) : ℂ) *
                ((∑ x ∈ B, ∏ i : Fin n, φ (f i) (u x i)) *
                  conj (∑ y ∈ B, ∏ i : Fin n, φ (f i) (u y i))) := by
              rw [Finset.sum_mul]
      rw [Finset.sum_comm, hfactor, Complex.mul_conj]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.re_sum, ← Complex.ofReal_mul] at hre
    rw [hre]
    let f0 : Fin n → Fin N × Bool := fun _ => (0, false)
    have hsingle := Finset.single_le_sum
      (f := fun f : Fin n → Fin N × Bool =>
        (∏ i : Fin n, wt (f i)) * Complex.normSq (∑ x ∈ B, ∏ i : Fin n, φ (f i) (u x i)))
      (fun f _ => mul_nonneg (Finset.prod_nonneg fun i _ => hwt_nn (f i)) (Complex.normSq_nonneg _))
      (Finset.mem_univ f0)
    have hf0 : (∏ i : Fin n, wt (f0 i)) * Complex.normSq (∑ x ∈ B, ∏ i : Fin n, φ (f0 i) (u x i)) =
        lam ^ n * (B.card : ℝ) ^ 2 := by
      have hwt0 : ∏ i : Fin n, wt (f0 i) = lam ^ n := by
        simp [f0, wt]
      have hφ0 : ∑ x ∈ B, ∏ i : Fin n, φ (f0 i) (u x i) = (B.card : ℂ) := by
        simp [f0, φ]
      rw [hwt0, hφ0, Complex.normSq_natCast, sq]
    linarith
  -- Upper bound on diagonal and off-diagonal terms
  have hM_nn : ∀ a b, 0 ≤ M a b := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩
    cases bx <;> cases by_
    · exact (hbd00 _).1
    · exact (hbd01 _).1
    · exact (hbd01 _).1
    · exact (hbd11 _).1
  have hM_le1 : ∀ a b, M a b ≤ 1 := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩
    cases bx <;> cases by_
    · exact (hbd00 _).2
    · exact (hbd01 _).2
    · exact (hbd01 _).2
    · exact (hbd11 _).2
  have hM_diag : ∀ a, M a a = 1 := by
    rintro ⟨x, bx⟩
    cases bx <;> simp [M, hdiag00, hdiag11]
  have hnonadj_diff : ∀ a b : Fin N, a ≠ b → ¬(cycleGraph N).Adj a b →
      (a - b ≠ 0 ∧ a - b ≠ 1 ∧ a - b ≠ -1) := by
    intro a b hne hnadj
    have hcycle : ∀ {m : ℕ} (x y : Fin (m + 3)), (x - y = 1 ∨ y - x = 1) → (cycleGraph (m + 3)).Adj x y := by
      intro m x y h
      rw [SimpleGraph.cycleGraph_adj]
      exact h
    obtain ⟨m0, hm0⟩ : ∃ m0, N = m0 + 3 := ⟨2 * k - 2, by dsimp [N]; omega⟩
    have hsub_cast : ∀ {n1 n2 : ℕ} (eq : n1 = n2) (x y : Fin n1),
        Fin.cast eq (x - y) = Fin.cast eq x - Fin.cast eq y := by
      intro n1 n2 eq x y; subst eq; rfl
    have h1_cast : ∀ {n1 n2 : ℕ} (eq : n1 = n2) [NeZero n1] [NeZero n2],
        Fin.cast eq (1 : Fin n1) = (1 : Fin n2) := by
      intro n1 n2 eq _ _; subst eq; rfl
    refine ⟨sub_ne_zero.mpr hne, ?_, ?_⟩
    · intro h1
      apply hnadj
      have hcast : ∀ {n1 n2 : ℕ} (eq : n1 = n2) (x y : Fin n1),
          (cycleGraph n2).Adj (Fin.cast eq x) (Fin.cast eq y) → (cycleGraph n1).Adj x y := by
        intro n1 n2 eq x y h; subst eq; exact h
      refine hcast hm0 a b (hcycle (Fin.cast hm0 a) (Fin.cast hm0 b) (Or.inl ?_))
      rw [← hsub_cast hm0 a b, h1, h1_cast hm0]
    · intro hm1
      apply hnadj
      have hba : b - a = 1 := by rw [← neg_sub, hm1, neg_neg]
      have hcast : ∀ {n1 n2 : ℕ} (eq : n1 = n2) (x y : Fin n1),
          (cycleGraph n2).Adj (Fin.cast eq x) (Fin.cast eq y) → (cycleGraph n1).Adj x y := by
        intro n1 n2 eq x y h; subst eq; exact h
      refine hcast hm0 a b (hcycle (Fin.cast hm0 a) (Fin.cast hm0 b) (Or.inr ?_))
      rw [← hsub_cast hm0 b a, hba, h1_cast hm0]
  have hM_tail : ∀ (a b : Fin N × Bool), a.1 ≠ b.1 → ¬(cycleGraph N).Adj a.1 b.1 → M a b ≤ η := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩ hne hnadj
    obtain ⟨h0, h1, hm1⟩ := hnonadj_diff x y hne hnadj
    cases bx <;> cases by_
    · exact htail00 (x - y) h0 h1 hm1
    · rw [show M (x, false) (y, true) = M01 (x - y) from rfl, htail01 (x - y) h0 h1 hm1]
      exact hη_pos.le
    · rw [show M (x, true) (y, false) = M01 (x - y) from rfl, htail01 (x - y) h0 h1 hm1]
      exact hη_pos.le
    · exact htail11 (x - y) h0 h1 hm1
  have hM_forb : ∀ (a b : Fin N) (ra rb : Fin (k - 1)),
      let fa : Fin N := Fin.ofNat N (ra.val + 2)
      let fb : Fin N := Fin.ofNat N (rb.val + 2)
      (a - b = fa ∨ a - b = -fa ∨ b - a = fb ∨ b - a = -fb) →
      M (a, decide (ra.val = 0)) (b, decide (rb.val = 0)) = 0 := by
    intro a b ra rb fa fb hhit
    have hval_ne : ∀ (r : Fin (k - 1)) (c : ℕ), c < N → r.val + 2 ≠ c →
        (r.val + 2) + c ≠ N →
        Fin.ofNat N (r.val + 2) ≠ Fin.ofNat N c ∧ Fin.ofNat N (r.val + 2) ≠ -Fin.ofNat N c := by
      intro r c hclt hne1 hne2
      have hrlt : r.val + 2 < N := by dsimp [N]; omega
      constructor
      · intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hclt] at hv
        exact hne1 hv
      · intro h
        have hsum : Fin.ofNat N (r.val + 2) + Fin.ofNat N c = 0 := by rw [h, neg_add_cancel]
        have hv := congrArg Fin.val hsum
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hrlt,
          Nat.mod_eq_of_lt hclt] at hv
        have hlt2 : r.val + 2 + c < 2 * N := by dsimp [N]; omega
        have hpos : 0 < r.val + 2 + c := by omega
        have hdvd : N ∣ r.val + 2 + c := Nat.dvd_of_mod_eq_zero hv
        obtain ⟨q, hq⟩ := hdvd
        have : q = 1 := by nlinarith
        subst this
        exact hne2 (by omega)
    have hnot01 : ∀ (r : Fin (k - 1)),
        let f : Fin N := Fin.ofNat N (r.val + 2)
        f ≠ 0 ∧ f ≠ 1 ∧ f ≠ -1 := by
      intro r
      have h0 := (hval_ne r 0 (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)).1
      have h1 := hval_ne r 1 (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)
      exact ⟨h0, h1.1, h1.2⟩
    have hnot2 : ∀ (r : Fin (k - 1)), r.val ≠ 0 →
        let f : Fin N := Fin.ofNat N (r.val + 2)
        f ≠ 2 ∧ f ≠ -2 := by
      intro r hr0
      have h2 := hval_ne r 2 (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)
      exact h2
    have hdiff_ne01 : a - b ≠ 0 ∧ a - b ≠ 1 ∧ a - b ≠ -1 := by
      rcases hhit with h | h | h | h
      · rw [h]; exact hnot01 ra
      · rw [h]; obtain ⟨h0, h1, hm1⟩ := hnot01 ra
        exact ⟨neg_ne_zero.mpr h0, fun e => hm1 (neg_eq_iff_eq_neg.mp e),
          fun e => h1 (neg_inj.mp e)⟩
      · have hab : a - b = -fb := by rw [← neg_sub, h]
        rw [hab]; obtain ⟨h0, h1, hm1⟩ := hnot01 rb
        exact ⟨neg_ne_zero.mpr h0, fun e => hm1 (neg_eq_iff_eq_neg.mp e),
          fun e => h1 (neg_inj.mp e)⟩
      · have hab : a - b = fb := by rw [← neg_sub, h, neg_neg]
        rw [hab]; exact hnot01 rb
    by_cases hra : ra.val = 0 <;> by_cases hrb : rb.val = 0
    · simp only [hra, hrb, decide_true]
      have hfa2 : fa = 2 := by dsimp [fa]; rw [hra]; rfl
      have hfb2 : fb = 2 := by dsimp [fb]; rw [hrb]; rfl
      have h2 : a - b = 2 ∨ a - b = -2 := by
        rcases hhit with h | h | h | h
        · left; rw [h, hfa2]
        · right; rw [h, hfa2]
        · right; rw [← neg_sub, h, hfb2]
        · left; rw [← neg_sub, h, neg_neg, hfb2]
      rcases h2 with h | h
      · change M11 (a - b) = 0; rw [h]; exact hzero11.1
      · change M11 (a - b) = 0; rw [h]; exact hzero11.2
    · simp only [hra, hrb, decide_true, decide_false]
      exact htail01 (a - b) hdiff_ne01.1 hdiff_ne01.2.1 hdiff_ne01.2.2
    · simp only [hra, hrb, decide_true, decide_false]
      exact htail01 (a - b) hdiff_ne01.1 hdiff_ne01.2.1 hdiff_ne01.2.2
    · simp only [hra, hrb, decide_false]
      have hne2 : a - b ≠ 2 ∧ a - b ≠ -2 := by
        rcases hhit with h | h | h | h
        · rw [h]; exact hnot2 ra hra
        · rw [h]; obtain ⟨h2, hm2⟩ := hnot2 ra hra
          exact ⟨fun e => hm2 (neg_eq_iff_eq_neg.mp e), fun e => h2 (neg_inj.mp e)⟩
        · have hab : a - b = -fb := by rw [← neg_sub, h]
          rw [hab]; obtain ⟨h2, hm2⟩ := hnot2 rb hrb
          exact ⟨fun e => hm2 (neg_eq_iff_eq_neg.mp e), fun e => h2 (neg_inj.mp e)⟩
        · have hab : a - b = fb := by rw [← neg_sub, h, neg_neg]
          rw [hab]; exact hnot2 rb hrb
      exact hzero00 (a - b) hdiff_ne01.1 hdiff_ne01.2.1 hdiff_ne01.2.2 hne2.1 hne2.2
  have hoff_diag : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ∏ i : Fin n, M (u x i) (u y i) ≤ η ^ m := by
    intro x hx y hy hne
    have hnot := hpack x hx y hy hne
    by_cases hok :
        (∀ i, let f : Fin N := Fin.ofNat N ((t x i).val + 2)
              x i - y i ≠ f ∧ x i - y i ≠ -f) ∧
        (∀ i, let f : Fin N := Fin.ofNat N ((t y i).val + 2)
              y i - x i ≠ f ∧ y i - x i ≠ -f)
    · have hdist : m < (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph N).Adj (x i) (y i))).card := by
        by_contra hle
        exact hnot ⟨hok.1, hok.2, le_of_not_gt hle⟩
      set S := univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph N).Adj (x i) (y i))
      have hsplit : ∏ i : Fin n, M (u x i) (u y i) =
          (∏ i ∈ S, M (u x i) (u y i)) * (∏ i ∈ Sᶜ, M (u x i) (u y i)) :=
        (Finset.prod_mul_prod_compl S (fun i => M (u x i) (u y i))).symm
      have hSc_le : ∏ i ∈ Sᶜ, M (u x i) (u y i) ≤ 1 :=
        Finset.prod_le_one (fun i _ => hM_nn _ _) (fun i _ => hM_le1 _ _)
      have hS_le : ∏ i ∈ S, M (u x i) (u y i) ≤ η ^ S.card := by
        calc
          ∏ i ∈ S, M (u x i) (u y i) ≤ ∏ _i ∈ S, η :=
            Finset.prod_le_prod (fun i _ => hM_nn _ _) fun i hi => by
              have hmem := (Finset.mem_filter.mp hi).2
              exact hM_tail (u x i) (u y i) hmem.1 hmem.2
          _ = η ^ S.card := by simp
      have hη_le1 : η ≤ 1 := by
        have hlam_le1 : lam ≤ 1 := by
          have h1 : G00 0 ≤ N := by
            rw [hG00_0]
            calc ∑ d : Fin N, M00 d ≤ ∑ _d : Fin N, (1 : ℝ) := Finset.sum_le_sum fun d _ => (hbd00 d).2
              _ = N := by simp
          have h2 : G01 0 ≤ N := by
            rw [hG01_0]
            calc ∑ d : Fin N, M01 d ≤ ∑ _d : Fin N, (1 : ℝ) := Finset.sum_le_sum fun d _ => (hbd01 d).2
              _ = N := by simp
          dsimp only [lam]
          rw [div_le_one (by positivity)]
          linarith
        have hlam3 : lam ^ 3 ≤ 1 := pow_le_one₀ hlam_pos.le hlam_le1
        have hη_le : η ≤ lam ^ 3 / 2 := by
          dsimp only [lam]; rw [hG00_0, hG01_0, hNcast]; exact hη_small
        linarith
      have hpow_le : η ^ S.card ≤ η ^ m :=
        pow_le_pow_of_le_one hη_pos.le hη_le1 hdist.le
      calc
        ∏ i : Fin n, M (u x i) (u y i)
          = (∏ i ∈ S, M (u x i) (u y i)) * (∏ i ∈ Sᶜ, M (u x i) (u y i)) := hsplit
        _ ≤ (∏ i ∈ S, M (u x i) (u y i)) * 1 :=
            mul_le_mul_of_nonneg_left hSc_le (Finset.prod_nonneg fun i _ => hM_nn _ _)
        _ = ∏ i ∈ S, M (u x i) (u y i) := mul_one _
        _ ≤ η ^ S.card := hS_le
        _ ≤ η ^ m := hpow_le
    · have hex : ∃ i : Fin n,
          x i - y i = Fin.ofNat N ((t x i).val + 2) ∨
          x i - y i = -Fin.ofNat N ((t x i).val + 2) ∨
          y i - x i = Fin.ofNat N ((t y i).val + 2) ∨
          y i - x i = -Fin.ofNat N ((t y i).val + 2) := by
        by_contra hall
        push Not at hall
        exact hok ⟨fun i => ⟨(hall i).1, (hall i).2.1⟩, fun i => ⟨(hall i).2.2.1, (hall i).2.2.2⟩⟩
      obtain ⟨i0, hi0⟩ := hex
      have h0 : M (u x i0) (u y i0) = 0 := hM_forb (x i0) (y i0) (t x i0) (t y i0) hi0
      have hprod0 : ∏ i : Fin n, M (u x i) (u y i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) h0
      rw [hprod0]
      exact pow_nonneg hη_pos.le m
  have hupper :
      ∑ x ∈ B, ∑ y ∈ B, ∏ i : Fin n, M (u x i) (u y i) ≤
      (B.card : ℝ) + η ^ m * (B.card : ℝ) ^ 2 := by
    have hsplit : ∀ x ∈ B,
        ∑ y ∈ B, ∏ i : Fin n, M (u x i) (u y i) ≤ 1 + η ^ m * (B.card : ℝ) := by
      intro x hx
      rw [← Finset.add_sum_erase B _ hx]
      have hdiag : ∏ i : Fin n, M (u x i) (u x i) = 1 := by
        simp [hM_diag]
      have her : ∑ y ∈ B.erase x, ∏ i : Fin n, M (u x i) (u y i) ≤ η ^ m * (B.card : ℝ) := by
        calc
          ∑ y ∈ B.erase x, ∏ i : Fin n, M (u x i) (u y i)
            ≤ ∑ _y ∈ B.erase x, η ^ m :=
              Finset.sum_le_sum fun y hy =>
                hoff_diag x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
          _ = ((B.erase x).card : ℝ) * η ^ m := by simp
          _ ≤ (B.card : ℝ) * η ^ m :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset x B)))
                (pow_nonneg hη_pos.le m)
          _ = η ^ m * (B.card : ℝ) := mul_comm _ _
      linarith
    calc
      ∑ x ∈ B, ∑ y ∈ B, ∏ i : Fin n, M (u x i) (u y i)
        ≤ ∑ _x ∈ B, (1 + η ^ m * (B.card : ℝ)) := Finset.sum_le_sum hsplit
      _ = (B.card : ℝ) + η ^ m * (B.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hη_pow : η ^ m ≤ lam ^ n / 2 := by
    have h1 : η ≤ lam ^ 3 / 2 := by
      dsimp only [lam]
      rw [hG00_0, hG01_0, hNcast]
      exact hη_small
    have h2 : η ^ m ≤ (lam ^ 3 / 2) ^ m := pow_le_pow_left₀ hη_pos.le h1 m
    have h3 : (lam ^ 3 / 2) ^ m = lam ^ n / (2 : ℝ) ^ m := by
      rw [div_pow, ← pow_mul]
    have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have h5 : lam ^ n / (2 : ℝ) ^ m ≤ lam ^ n / 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hlam_pos.le n) (by norm_num) h4
    linarith
  have hquad : lam ^ n / 2 * (B.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have h1 : η ^ m * (B.card : ℝ) ^ 2 ≤ lam ^ n / 2 * (B.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hη_pow (sq_nonneg _)
    linarith
  rcases eq_or_lt_of_le (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) with h0 | hpos
  · rw [← h0]; positivity
  · have hcancel : lam ^ n / 2 * (B.card : ℝ) ≤ 1 := by
      nlinarith
    have hpow_pos : 0 < lam ^ n := pow_pos hlam_pos n
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    linarith

private lemma fin_neg_val {N : ℕ} [NeZero N] {a : ℕ} (ha0 : 0 < a) (halt : a < N) :
    (-Fin.ofNat N a).val = N - a := by
  rw [Fin.val_neg]
  have hne : Fin.ofNat N a ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt halt] at hv
    omega
  rw [if_neg hne, Fin.val_ofNat, Nat.mod_eq_of_lt halt]

private lemma fin_small_ne {N : ℕ} [NeZero N] (_hN : 9 ≤ N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    (a ≠ b → Fin.ofNat N a ≠ Fin.ofNat N b) ∧
    (0 < b → a + b ≠ N → Fin.ofNat N a ≠ -Fin.ofNat N b) ∧
    (0 < a → a + b ≠ N → -Fin.ofNat N a ≠ Fin.ofNat N b) ∧
    (a ≠ b → -Fin.ofNat N a ≠ -Fin.ofNat N b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hab h
    have hv := congrArg Fin.val h
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hab hv
  · intro hb0 hab h
    have hv := congrArg Fin.val h
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ha, fin_neg_val hb0 hb] at hv
    omega
  · intro ha0 hab h
    have hv := congrArg Fin.val h
    rw [fin_neg_val ha0 ha, Fin.val_ofNat, Nat.mod_eq_of_lt hb] at hv
    omega
  · intro hab h
    have hv := congrArg Fin.val (neg_inj.mp h)
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hab hv

private lemma even_01r {N : ℕ} [NeZero N] (r : Fin N) (v0 v1 vr : ℝ) (d : Fin N) :
    (if -d = 0 then v0 else if -d = 1 ∨ -d = -1 then v1 else if -d = r ∨ -d = -r then vr else 0) =
    (if d = 0 then v0 else if d = 1 ∨ d = -1 then v1 else if d = r ∨ d = -r then vr else 0) := by
  have h0 : (-d = 0) ↔ (d = 0) := neg_eq_zero
  have h1 : (-d = 1 ∨ -d = -1) ↔ (d = 1 ∨ d = -1) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      · exact Or.inl (neg_inj.mp h)
    · rintro (h | h)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
  have hr : (-d = r ∨ -d = -r) ↔ (d = r ∨ d = -r) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      · exact Or.inl (neg_inj.mp h)
    · rintro (h | h)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
  simp only [h0, h1, hr]

private lemma even_01 {N : ℕ} [NeZero N] (v0 v1 : ℝ) (d : Fin N) :
    (if -d = 0 then v0 else if -d = 1 ∨ -d = -1 then v1 else 0) =
    (if d = 0 then v0 else if d = 1 ∨ d = -1 then v1 else 0) := by
  have h0 : (-d = 0) ↔ (d = 0) := neg_eq_zero
  have h1 : (-d = 1 ∨ -d = -1) ↔ (d = 1 ∨ d = -1) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      · exact Or.inl (neg_inj.mp h)
    · rintro (h | h)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
  simp only [h0, h1]

/-- Cosine sum for `M` supported on `{0, ±1, ±r}` (`r ∈ {2, 4}`). -/
private lemma cos_sum_01r {N : ℕ} [NeZero N] (hN : 9 ≤ N)
    (v0 v1 vr : ℝ) (r : ℕ) (hr : r = 2 ∨ r = 4)
    (M : Fin N → ℝ)
    (h0 : M 0 = v0) (h1 : M 1 = v1) (hm1 : M (-1) = v1)
    (hrp : M (Fin.ofNat N r) = vr) (hrm : M (-Fin.ofNat N r) = vr)
    (hother : ∀ d : Fin N, d ≠ 0 → d ≠ 1 → d ≠ -1 → d ≠ Fin.ofNat N r → d ≠ -Fin.ofNat N r → M d = 0)
    (s : Fin N) :
    ∑ d : Fin N, M d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      v0 + 2 * v1 * Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) +
        2 * vr * Real.cos (2 * Real.pi * (r : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hr_pos : 0 < r := by rcases hr with rfl | rfl <;> omega
  have hrlt : r < N := by rcases hr with rfl | rfl <;> omega
  have hr_ne1 : r ≠ 1 := by rcases hr with rfl | rfl <;> omega
  have hr_add1 : r + 1 ≠ N := by rcases hr with rfl | rfl <;> omega
  have hr_double : 2 * r ≠ N := by rcases hr with rfl | rfl <;> omega
  let fr : Fin N := Fin.ofNat N r
  have h01 : (0 : Fin N) ≠ 1 := (fin_small_ne hN (by omega : 0 < N) (by omega : 1 < N)).1 (by omega)
  have h0m1 : (0 : Fin N) ≠ -1 := (fin_small_ne hN (by omega : 0 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have h0r : (0 : Fin N) ≠ fr := (fin_small_ne hN (by omega : 0 < N) hrlt).1 (by omega)
  have h0mr : (0 : Fin N) ≠ -fr := (fin_small_ne hN (by omega : 0 < N) hrlt).2.1 hr_pos (by omega)
  have h1m1 : (1 : Fin N) ≠ -1 := (fin_small_ne hN (by omega : 1 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have h1r : (1 : Fin N) ≠ fr := (fin_small_ne hN (by omega : 1 < N) hrlt).1 hr_ne1.symm
  have h1mr : (1 : Fin N) ≠ -fr := (fin_small_ne hN (by omega : 1 < N) hrlt).2.1 hr_pos (by omega)
  have hm1r : (-1 : Fin N) ≠ fr := (fin_small_ne hN (by omega : 1 < N) hrlt).2.2.1 (by omega) (by omega)
  have hm1mr : (-1 : Fin N) ≠ -fr := (fin_small_ne hN (by omega : 1 < N) hrlt).2.2.2 hr_ne1.symm
  have hrmr : fr ≠ -fr := (fin_small_ne hN hrlt hrlt).2.1 hr_pos (by omega)
  have hcos_neg : ∀ a : Fin N,
      Real.cos (2 * Real.pi * ((-a).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / (N : ℝ)) := by
    intro a
    rw [← ch_re, ← ch_re, ch_neg, Complex.conj_re]
  have hcos_mul : ∀ t : ℕ,
      Real.cos (2 * Real.pi * ((s * Fin.ofNat N t).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (t : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
    intro t
    have h1 : ch N (s * Fin.ofNat N t) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.val * t : ℕ) : ℂ) / (N : ℂ)) := by
      unfold ch
      rw [Fin.val_mul, Fin.val_ofNat, Nat.mul_mod_mod, ch_eq_exp_nat N hNpos]
    have hre := congrArg Complex.re h1
    rw [ch_re] at hre
    rw [hre]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((s.val * t : ℕ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (t : ℝ) * (s.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  let S5 : Finset (Fin N) := {0, 1, -1, fr, -fr}
  have hsum_sub :
      ∑ d : Fin N, M d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      ∑ d ∈ S5, M d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) := by
    refine (Finset.sum_subset (Finset.subset_univ S5) fun d _ hd => ?_).symm
    have hne : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1 ∧ d ≠ fr ∧ d ≠ -fr := by
      simpa [S5] using hd
    rw [hother d hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2, zero_mul]
  rw [hsum_sub]
  have hn0 : (0 : Fin N) ∉ ({1, -1, fr, -fr} : Finset (Fin N)) := by
    simp [h01, h0m1, h0r, h0mr]
  have hn1 : (1 : Fin N) ∉ ({-1, fr, -fr} : Finset (Fin N)) := by
    simp [h1m1, h1r, h1mr]
  have hnm1 : (-1 : Fin N) ∉ ({fr, -fr} : Finset (Fin N)) := by
    simp [hm1r, hm1mr]
  have hnr : fr ∉ ({-fr} : Finset (Fin N)) := by
    simp [hrmr]
  simp only [S5, Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hnm1,
    Finset.sum_insert hnr, Finset.sum_singleton]
  dsimp only [fr]
  rw [h0, h1, hm1, hrp, hrm]
  simp only [mul_zero, Fin.val_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one,
    mul_neg, hcos_neg]
  have hcosr := hcos_mul r
  rw [hcosr]
  ring

end OMA.R_itp_shannon_capacity_c7_R2_H2_R1_H1_Proof

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open OMA.R_itp_shannon_capacity_c7_R2_H2_R1_H1_Proof
open scoped BigOperators

private lemma case_ge_five {k : ℕ} (hk5 : 5 ≤ k) :
    ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2 * k + 1) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ B : Finset (Fin (3 * m) → Fin (2 * k + 1)),
        ∀ t : (Fin (3 * m) → Fin (2 * k + 1)) → Fin (3 * m) → Fin (k - 1),
        (let ok := fun (x y : Fin (3 * m) → Fin (2 * k + 1)) =>
           ∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t x i).val + 2)
                x i - y i ≠ f ∧ x i - y i ≠ -f
         ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(ok x y ∧ ok y x ∧
           (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card ≤ m)) →
        (B.card : ℝ) ≤ 2 * a ^ (3 * m) := by
  have hk : 4 ≤ k := by omega
  let N := 2 * k + 1
  have _ : NeZero N := ⟨by dsimp [N]; omega⟩
  have hN9 : 9 ≤ N := by dsimp [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let c1 : ℝ := Real.cos (Real.pi / (N : ℝ))
  let c2 : ℝ := Real.cos (2 * Real.pi / (N : ℝ))
  let c4 : ℝ := Real.cos (4 * Real.pi / (N : ℝ))
  have hc2_eq : c2 = 2 * c1 ^ 2 - 1 := by
    dsimp only [c1, c2]
    rw [show 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) by ring, Real.cos_two_mul]
  have hc4_eq : c4 = 2 * c2 ^ 2 - 1 := by
    dsimp only [c2, c4]
    rw [show 4 * Real.pi / (N : ℝ) = 2 * (2 * Real.pi / (N : ℝ)) by ring, Real.cos_two_mul]
  have hc1_gt_half : (1 / 2 : ℝ) < c1 := by
    dsimp only [c1]
    rw [← Real.cos_pi_div_three]
    have hpiN_le : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
    refine Real.strictAntiOn_cos ⟨by positivity, hpiN_le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 3)]
    have : (3 : ℝ) < (N : ℝ) := by exact_mod_cast (show 3 < N by omega)
    nlinarith [Real.pi_pos]
  have hc1_le1 : c1 ≤ 1 := Real.cos_le_one _
  have hc1_pos : 0 < c1 := by linarith
  have htheta_eq : lovaszThetaOddCycle N = (N : ℝ) * c1 / (1 + c1) := rfl
  have hinv_theta : 1 / lovaszThetaOddCycle N = (1 + 1 / c1) / (N : ℝ) := by
    rw [htheta_eq]
    field_simp [hNpos.ne', hc1_pos.ne', (show (1 : ℝ) + c1 ≠ 0 by linarith)]
    ring
  -- Helper: `cos(2π s / N)` at `s = k` and `s = k + 1` equals `-c1`, and for `s ∉ {0, k, k+1}` is `≥ -cos(3π / N)`
  have hcs_k : ∀ s : Fin N, s.val = k ∨ s.val = k + 1 →
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = -c1 := by
    intro s hs
    rcases hs with h | h
    · have harg : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
        rw [h]
        have : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
        field_simp [hNpos.ne']
        linarith
      rw [harg, Real.cos_pi_sub]
    · have harg : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) = Real.pi / (N : ℝ) + Real.pi := by
        rw [h]
        have : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
        field_simp [hNpos.ne']
        push_cast; linarith
      rw [harg, Real.cos_add_pi]
  have hcs_other : ∀ s : Fin N, s ≠ 0 → s.val ≠ k → s.val ≠ k + 1 →
      -Real.cos (3 * Real.pi / (N : ℝ)) ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) := by
    intro s hs0 hsk hsk1
    have hspos : 1 ≤ s.val := Nat.pos_of_ne_zero (fun h => hs0 (Fin.ext h))
    have hslt : s.val < N := s.isLt
    by_cases hle : s.val ≤ k - 1
    · have hang : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) ≤ Real.pi - 3 * Real.pi / (N : ℝ) := by
        have hN2 : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
        have hsle : (s.val : ℝ) ≤ (k : ℝ) - 1 := by
          have : s.val + 1 ≤ k := by omega
          have h' : (s.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        rw [show Real.pi - 3 * Real.pi / (N : ℝ) = Real.pi * ((N : ℝ) - 3) / (N : ℝ) by
          field_simp [hNpos.ne']]
        rw [div_le_div_iff_of_pos_right hNpos]
        nlinarith [Real.pi_pos]
      rw [← Real.cos_pi_sub]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ hang
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      have : 0 ≤ 3 * Real.pi / (N : ℝ) := by positivity
      linarith
    · have hge : k + 2 ≤ s.val := by omega
      have hsym : Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * ((N - s.val : ℕ) : ℝ) / (N : ℝ)) := by
        have hcast : ((N - s.val : ℕ) : ℝ) = (N : ℝ) - (s.val : ℝ) := by
          rw [Nat.cast_sub hslt.le]
        rw [hcast, show 2 * Real.pi * ((N : ℝ) - (s.val : ℝ)) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (s.val : ℝ) / (N : ℝ) by field_simp [hNpos.ne'],
          Real.cos_two_pi_sub]
      rw [hsym, ← Real.cos_pi_sub]
      have hrem_le : (N - s.val : ℕ) ≤ k - 1 := by omega
      have hang : 2 * Real.pi * ((N - s.val : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi - 3 * Real.pi / (N : ℝ) := by
        have hN2 : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
        have hrle : ((N - s.val : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
          have : (N - s.val) + 1 ≤ k := by omega
          have h' : ((N - s.val : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        rw [show Real.pi - 3 * Real.pi / (N : ℝ) = Real.pi * ((N : ℝ) - 3) / (N : ℝ) by
          field_simp [hNpos.ne']]
        rw [div_le_div_iff_of_pos_right hNpos]
        nlinarith [Real.pi_pos]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ hang
      have : 0 ≤ 3 * Real.pi / (N : ℝ) := by positivity
      linarith
  -- Helper: Chebyshev identities for `cos(2θ)` and `cos(4θ)`
  have hcos2 : ∀ s : Fin N,
      Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) =
      2 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 2 - 1 := by
    intro s
    rw [show 2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ) =
      2 * (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) by ring, Real.cos_two_mul]
  have hcos4 : ∀ s : Fin N,
      Real.cos (2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ)) =
      8 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 4 -
      8 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 2 + 1 := by
    intro s
    rw [show 2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ) =
      2 * (2 * (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  -- Split into `k ≥ 5` (universal closed form) and `k = 4` (`N = 9`)
  let ε : ℝ := 23 / 20
  let ggap : ℝ := 1 - Real.cos (3 * Real.pi / (N : ℝ)) / c1
  have hggap_pos : 0 < ggap := by
    dsimp only [ggap]
    have hlt : Real.cos (3 * Real.pi / (N : ℝ)) < c1 := by
      dsimp only [c1]
      have h1 : Real.pi / (N : ℝ) ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
      have h3 : 3 * Real.pi / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hNpos]
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
        nlinarith [Real.pi_pos]
      refine Real.strictAntiOn_cos ⟨by positivity, h1⟩ ⟨by positivity, h3⟩ ?_
      rw [div_lt_div_iff_of_pos_right hNpos]
      linarith [Real.pi_pos]
    rw [sub_pos, div_lt_one hc1_pos]
    exact hlt
  let invTh : ℝ := (1 + 1 / c1) / (N : ℝ)
  have hinvTh_pos : 0 < invTh := div_pos (by positivity) hNpos
  let η : ℝ := min (invTh ^ 3 / 2) (min (1 / 10) (ggap / 200))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hη_le_invTh : η ≤ invTh ^ 3 / 2 := min_le_left _ _
  have hη_le_10 : η ≤ 1 / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_gap : η ≤ ggap / 200 := (min_le_right _ _).trans (min_le_right _ _)
  -- Key inequality `4 * c2 * c4 > 529 / 400 = ε^2` for all `N ≥ 11`
  have hc2_ge : (8359 / 10000 : ℝ) ≤ c2 := by
    have hN11 : (11 : ℝ) ≤ (N : ℝ) := by dsimp [N]; exact_mod_cast (show 11 ≤ 2 * k + 1 by omega)
    have hang_le : 2 * Real.pi / (N : ℝ) ≤ 63 / 110 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [div_le_iff₀ hNpos]
      nlinarith
    have hcos_ge := one_sub_sq_div_two_le_cos (show 0 ≤ 2 * Real.pi / (N : ℝ) by positivity)
    have hsq : (2 * Real.pi / (N : ℝ)) ^ 2 ≤ (63 / 110 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hang_le 2
    have hnum : (8359 / 10000 : ℝ) ≤ 1 - (63 / 110 : ℝ) ^ 2 / 2 := by norm_num
    dsimp only [c2]
    linarith
  have h4c2c4 : ε ^ 2 < 4 * c2 * c4 := by
    rw [hc4_eq]
    dsimp only [ε]
    nlinarith [sq_nonneg (c2 - 8359 / 10000)]
  let f2 : Fin N := Fin.ofNat N 2
  let f4 : Fin N := Fin.ofNat N 4
  let M00 (d : Fin N) : ℝ :=
    if d = 0 then 1
    else if d = 1 ∨ d = -1 then 1 / (2 * c1)
    else if d = f2 ∨ d = -f2 then η
    else 0
  let M11 (d : Fin N) : ℝ :=
    if d = 0 then 1
    else if d = 1 ∨ d = -1 then 1 / (2 * c1)
    else if d = f4 ∨ d = -f4 then η
    else 0
  let M01 (d : Fin N) : ℝ :=
    if d = 0 then 1 - ε * η
    else if d = 1 ∨ d = -1 then 1 / (2 * c1)
    else 0
  have h2c1_bd : 0 ≤ 1 / (2 * c1) ∧ 1 / (2 * c1) ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have hNcast : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have h10 : (1 : Fin N) ≠ 0 := (fin_small_ne hN9 (by omega : 1 < N) (by omega : 0 < N)).1 (by omega)
  have hm10 : (-1 : Fin N) ≠ 0 := (fin_small_ne hN9 (by omega : 1 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have h20 : f2 ≠ 0 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 0 < N)).1 (by omega)
  have h21 : f2 ≠ 1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).1 (by omega)
  have h2m1 : f2 ≠ -1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have hm20 : -f2 ≠ 0 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have hm21 : -f2 ≠ 1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.2.1 (by omega) (by omega)
  have hm2m1 : -f2 ≠ -1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.2.2 (by omega)
  have h40 : f4 ≠ 0 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 0 < N)).1 (by omega)
  have h41 : f4 ≠ 1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).1 (by omega)
  have h4m1 : f4 ≠ -1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have hm40 : -f4 ≠ 0 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have hm41 : -f4 ≠ 1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.2.1 (by omega) (by omega)
  have hm4m1 : -f4 ≠ -1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.2.2 (by omega)
  have h24 : f2 ≠ f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).1 (by omega)
  have h2m4 : f2 ≠ -f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.1 (by omega) (by omega)
  have hm24 : -f2 ≠ f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.2.1 (by omega) (by omega)
  have hm2m4 : -f2 ≠ -f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.2.2 (by omega)
  have hG00_eval : ∀ s : Fin N,
      ∑ d : Fin N, M00 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) +
        2 * η * Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
    intro s
    have h := cos_sum_01r hN9 1 (1 / (2 * c1)) η 2 (Or.inl rfl) M00
      (by simp [M00]) (by simp [M00, h10]) (by simp [M00, hm10])
      (by change M00 f2 = η; simp [M00, h20, h21, h2m1])
      (by change M00 (-f2) = η; simp [M00, hm20, hm21, hm2m1])
      (fun d h0 h1 hm1 h2 hm2 => by
        have h2' : d ≠ f2 := h2; have hm2' : d ≠ -f2 := hm2
        simp [M00, h0, h1, hm1, h2', hm2']) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hG11_eval : ∀ s : Fin N,
      ∑ d : Fin N, M11 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) +
        2 * η * Real.cos (2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
    intro s
    have h := cos_sum_01r hN9 1 (1 / (2 * c1)) η 4 (Or.inr rfl) M11
      (by simp [M11]) (by simp [M11, h10]) (by simp [M11, hm10])
      (by change M11 f4 = η; simp [M11, h40, h41, h4m1])
      (by change M11 (-f4) = η; simp [M11, hm40, hm41, hm4m1])
      (fun d h0 h1 hm1 h4 hm4 => by
        have h4' : d ≠ f4 := h4; have hm4' : d ≠ -f4 := hm4
        simp [M11, h0, h1, hm1, h4', hm4']) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hG01_eval : ∀ s : Fin N,
      ∑ d : Fin N, M01 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) - ε * η := by
    intro s
    have h := cos_sum_01r hN9 (1 - ε * η) (1 / (2 * c1)) 0 2 (Or.inl rfl) M01
      (by simp [M01]) (by simp [M01, h10]) (by simp [M01, hm10])
      (by change M01 f2 = 0; simp [M01, h20, h21, h2m1])
      (by change M01 (-f2) = 0; simp [M01, hm20, hm21, hm2m1])
      (fun d h0 h1 hm1 _ _ => by simp [M01, h0, h1, hm1]) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hsum00 : ∑ d : Fin N, M00 d = (1 + 1 / c1) + 2 * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG00_eval 0
  have hsum11 : ∑ d : Fin N, M11 d = (1 + 1 / c1) + 2 * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG11_eval 0
  have hsum01 : ∑ d : Fin N, M01 d = (1 + 1 / c1) - ε * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG01_eval 0
  refine block_circulant_packing hk M00 M11 M01 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ η hη_pos
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun d => even_01r f2 1 (1 / (2 * c1)) η d
  · exact fun d => even_01r f4 1 (1 / (2 * c1)) η d
  · exact fun d => even_01 (1 - ε * η) (1 / (2 * c1)) d
  · simp [M00]
  · simp [M11]
  · intro d; dsimp only [M00]; split_ifs
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact h2c1_bd
    · exact ⟨hη_pos.le, by linarith⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d; dsimp only [M11]; split_ifs
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact h2c1_bd
    · exact ⟨hη_pos.le, by linarith⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d; dsimp only [M01]; split_ifs
    · exact ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
    · exact h2c1_bd
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d h0 h1 hm1; dsimp only [M00]; simp only [h0, h1, hm1, or_self, if_false]
    split_ifs <;> linarith
  · intro d h0 h1 hm1; dsimp only [M11]; simp only [h0, h1, hm1, or_self, if_false]
    split_ifs <;> linarith
  · intro d h0 h1 hm1; simp [M01, h0, h1, hm1]
  · intro d h0 h1 hm1 h2 hm2
    have h2' : d ≠ f2 := h2
    have hm2' : d ≠ -f2 := hm2
    simp [M00, h0, h1, hm1, h2', hm2']
  · constructor
    · change M11 f2 = 0; simp [M11, h20, h21, h2m1, h24, h2m4]
    · change M11 (-f2) = 0; simp [M11, hm20, hm21, hm2m1, hm24, hm2m4]
  · rw [hsum00, hsum11]
  · rw [hsum00, hsum01]; dsimp [ε]; linarith
  · intro s hs
    rw [← hNcast, hG00_eval s]
    by_cases hsk : s.val = k ∨ s.val = k + 1
    · have hcs := hcs_k s hsk
      rw [hcos2 s, hcs]
      have : 1 + -c1 / c1 = 0 := by field_simp [hc1_pos.ne']; ring
      have h2c : 2 * (-c1) ^ 2 - 1 = c2 := by rw [hc2_eq]; ring
      rw [this, zero_add, h2c]
      have hc2_pos : 0 < c2 := by linarith
      exact mul_pos (mul_pos (by norm_num) hη_pos) hc2_pos
    · push Not at hsk
      have hcs := hcs_other s hs hsk.1 hsk.2
      have hg0 : ggap ≤ 1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1 := by
        dsimp only [ggap]
        have hdiv : -(Real.cos (3 * Real.pi / (N : ℝ)) / c1) ≤
            Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1 := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hcs hc1_pos.le
        linarith only [hdiv]
      have hc2s : -1 ≤ Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) :=
        Real.neg_one_le_cos _
      have hterm : -2 * η ≤ 2 * η * Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
        nlinarith only [hc2s, hη_pos]
      linarith only [hg0, hterm, hη_le_gap, hggap_pos]
  · intro s hs
    rw [← hNcast, hG00_eval s, hG11_eval s, hG01_eval s]
    set cs := Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))
    set g0 := 1 + cs / c1
    set c2s := Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ))
    set c4s := Real.cos (2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ))
    have hc2s_eq : c2s = 2 * cs ^ 2 - 1 := hcos2 s
    have hc4s_eq : c4s = 8 * cs ^ 4 - 8 * cs ^ 2 + 1 := hcos4 s
    by_cases hsk : s.val = k ∨ s.val = k + 1
    · have hcs : cs = -c1 := hcs_k s hsk
      have hg0_zero : g0 = 0 := by dsimp only [g0]; rw [hcs]; field_simp [hc1_pos.ne']; ring
      have hc2s_c2 : c2s = c2 := by rw [hc2s_eq, hcs, hc2_eq]; ring
      have hc4s_c4 : c4s = c4 := by rw [hc4s_eq, hcs, hc4_eq, hc2_eq]; ring
      rw [hg0_zero, hc2s_c2, hc4s_c4]
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη_pos
      nlinarith only [h4c2c4, hη2]
    · push Not at hsk
      have hcs := hcs_other s hs hsk.1 hsk.2
      have hg0_ge : ggap ≤ g0 := by
        dsimp only [ggap, g0]
        have hdiv : -(Real.cos (3 * Real.pi / (N : ℝ)) / c1) ≤ cs / c1 := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hcs hc1_pos.le
        linarith only [hdiv]
      have hD : (1 / 40 : ℝ) ≤ c2s + c4s + ε := by
        rw [hc2s_eq, hc4s_eq]
        dsimp only [ε]
        nlinarith only [sq_nonneg (cs ^ 2 - 3 / 8)]
      have hR : -(6 : ℝ) ≤ 4 * c2s * c4s - ε ^ 2 := by
        have h1 : |c2s| ≤ 1 := Real.abs_cos_le_one _
        have h2 : |c4s| ≤ 1 := Real.abs_cos_le_one _
        have hprod : -1 ≤ c2s * c4s := by
          have := abs_mul c2s c4s
          have hle : |c2s * c4s| ≤ 1 := by rw [this]; nlinarith only [h1, h2, abs_nonneg c2s, abs_nonneg c4s]
          exact (abs_le.mp hle).1
        dsimp only [ε]
        linarith only [hprod]
      have hident :
          (g0 + 2 * η * c2s) * (g0 + 2 * η * c4s) - (g0 - ε * η) ^ 2 =
          2 * η * g0 * (c2s + c4s + ε) + η ^ 2 * (4 * c2s * c4s - ε ^ 2) := by ring
      have hpos_det : 0 ≤ 2 * η * g0 * (c2s + c4s + ε) + η ^ 2 * (4 * c2s * c4s - ε ^ 2) := by
        have hg0_pos : 0 < g0 := lt_of_lt_of_le hggap_pos hg0_ge
        have h1 : 2 * η * g0 * (1 / 40) ≤ 2 * η * g0 * (c2s + c4s + ε) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        have h2 : η ^ 2 * (-6) ≤ η ^ 2 * (4 * c2s * c4s - ε ^ 2) :=
          mul_le_mul_of_nonneg_left hR (sq_nonneg η)
        have h3 : 6 * η ≤ g0 / 20 := by linarith only [hη_le_gap, hg0_ge, hggap_pos]
        have h4 : 0 ≤ η * (g0 / 20 - 6 * η) := mul_nonneg hη_pos.le (by linarith only [h3])
        have h4eq : η * (g0 / 20 - 6 * η) = 2 * η * g0 * (1 / 40) + η ^ 2 * (-6) := by ring
        rw [h4eq] at h4
        exact le_trans h4 (add_le_add h1 h2)
      change (g0 - ε * η) ^ 2 ≤ (g0 + 2 * η * c2s) * (g0 + 2 * η * c4s)
      linarith only [hident, hpos_det]
  · rw [hsum00, hsum01, hinv_theta, ← hNcast]
    dsimp only [ε]
    rw [show (1 + 1 / c1 + 2 * η + (1 + 1 / c1 - 23 / 20 * η)) / (2 * (N : ℝ)) =
        (1 + 1 / c1 + 17 / 40 * η) / (N : ℝ) by ring]
    rw [div_lt_div_iff_of_pos_right hNpos]
    linarith only [hη_pos]
  · rw [hsum00, hsum01, ← hNcast]
    have hlam_ge : invTh ≤ ((1 + 1 / c1 + 2 * η) + (1 + 1 / c1 - ε * η)) / (2 * (N : ℝ)) := by
      dsimp only [invTh, ε]
      rw [show (1 + 1 / c1 + 2 * η + (1 + 1 / c1 - 23 / 20 * η)) / (2 * (N : ℝ)) =
          (1 + 1 / c1 + 17 / 40 * η) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hη_pos]) hNpos.le
    have hpow : invTh ^ 3 / 2 ≤
        (((1 + 1 / c1 + 2 * η) + (1 + 1 / c1 - ε * η)) / (2 * (N : ℝ))) ^ 3 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hinvTh_pos.le hlam_ge 3) (by norm_num)
    exact hη_le_invTh.trans hpow

private lemma case_four_det {c1 c2 c4 cs : ℝ}
    (hc1_pos : 0 < c1)
    (hc1_bounds : (9396 / 10000 : ℝ) < c1 ∧ c1 < (9397 / 10000 : ℝ))
    (hc2_eq : c2 = 2 * c1 ^ 2 - 1)
    (hc4_eq : c4 = 2 * c2 ^ 2 - 1)
    (hc8_eq : 8 * c2 ^ 4 - 8 * c2 ^ 2 + 1 = -c1)
    (hc16_eq : 8 * c4 ^ 4 - 8 * c4 ^ 2 + 1 = c2)
    (h2c4_eq : 2 * c4 ^ 2 - 1 = -c1)
    (hcs : cs = c2 ∨ cs = c4 ∨ cs = -(1 / 2) ∨ cs = -c1) :
    ((1 - (132 / 100 : ℝ) * (1 / 100000)) * (1 + cs / c1) +
        2 * (385 / 1000) * (1 / 100000) * cs) ^ 2 ≤
      (1 + cs / c1 + 2 * (1 / 100000) * (2 * cs ^ 2 - 1)) *
      (1 + cs / c1 + 2 * (1 / 100000) * (8 * cs ^ 4 - 8 * cs ^ 2 + 1)) := by
  let ε : ℝ := 132 / 100
  let α : ℝ := 385 / 1000
  let η : ℝ := 1 / 100000
  have hinv_bd : (10641 / 10000 : ℝ) < 1 / c1 ∧ 1 / c1 < (10643 / 10000 : ℝ) := by
    constructor
    · rw [lt_div_iff₀ hc1_pos]; linarith only [hc1_bounds.2]
    · rw [div_lt_iff₀ hc1_pos]; linarith only [hc1_bounds.1]
  have hc2_bd : (7656 / 10000 : ℝ) < c2 ∧ c2 < (7662 / 10000 : ℝ) := by
    rw [hc2_eq]; constructor <;> nlinarith only [hc1_bounds.1, hc1_bounds.2]
  have hc4_bd : (1722 / 10000 : ℝ) < c4 ∧ c4 < (1742 / 10000 : ℝ) := by
    rw [hc4_eq]; constructor <;> nlinarith only [hc2_bd.1, hc2_bd.2]
  have hdet_id : ∀ (g0 x c2s c4s : ℝ),
      (g0 + 2 * η * c2s) * (g0 + 2 * η * c4s) - ((1 - ε * η) * g0 + 2 * α * η * x) ^ 2 =
      2 * η * g0 * (ε * g0 + c2s + c4s - 2 * α * x) +
        η ^ 2 * (4 * c2s * c4s - (2 * α * x - ε * g0) ^ 2) := by
    intro g0 x c2s c4s; ring
  have hdet_pos : ∀ {g0 x c2s c4s L R : ℝ}, 0 < g0 → L ≤ ε * g0 + c2s + c4s - 2 * α * x →
      R ≤ 4 * c2s * c4s - (2 * α * x - ε * g0) ^ 2 → 0 ≤ 2 * η * g0 * L + η ^ 2 * R →
      ((1 - ε * η) * g0 + 2 * α * η * x) ^ 2 ≤ (g0 + 2 * η * c2s) * (g0 + 2 * η * c4s) := by
    intro g0 x c2s c4s L R hg0 hL hR hLR
    have h1 : 2 * η * g0 * L ≤ 2 * η * g0 * (ε * g0 + c2s + c4s - 2 * α * x) :=
      mul_le_mul_of_nonneg_left hL (by dsimp [η]; positivity)
    have h2 : η ^ 2 * R ≤ η ^ 2 * (4 * c2s * c4s - (2 * α * x - ε * g0) ^ 2) :=
      mul_le_mul_of_nonneg_left hR (sq_nonneg η)
    linarith only [hdet_id g0 x c2s c4s, h1, h2, hLR]
  rcases hcs with h | h | h | h
  · rw [h]
    have hrat : c2 / c1 = 2 * c1 - 1 / c1 := by rw [hc2_eq]; field_simp [hc1_pos.ne']
    rw [hrat, ← hc4_eq, hc8_eq]
    set g0 := 1 + (2 * c1 - 1 / c1)
    have hg0_bd : (181 / 100 : ℝ) < g0 ∧ g0 < (182 / 100 : ℝ) := by
      dsimp only [g0]; constructor <;> linarith only [hc1_bounds.1, hc1_bounds.2, hinv_bd.1, hinv_bd.2]
    have hlin : (1 : ℝ) ≤ ε * g0 + c4 + -c1 - 2 * α * c2 := by
      dsimp only [ε, α]; linarith only [hg0_bd.1, hc4_bd.1, hc1_bounds.2, hc2_bd.2]
    have hrem : -(8 : ℝ) ≤ 4 * c4 * (-c1) - (2 * α * c2 - ε * g0) ^ 2 := by
      have h1 : -(2 : ℝ) < 2 * α * c2 - ε * g0 ∧ 2 * α * c2 - ε * g0 < 0 := by
        dsimp only [ε, α]; constructor <;> linarith only [hg0_bd.1, hg0_bd.2, hc2_bd.1, hc2_bd.2]
      nlinarith only [h1.1, h1.2, hc4_bd.1, hc4_bd.2, hc1_bounds.1, hc1_bounds.2]
    exact hdet_pos (by linarith only [hg0_bd.1]) hlin hrem (by dsimp [η]; linarith only [hg0_bd.1])
  · rw [h]
    have hrat : c4 / c1 = 2 * c2 * (2 * c1 - 1 / c1) - 1 / c1 := by
      rw [hc4_eq, hc2_eq]; field_simp [hc1_pos.ne']
    rw [hrat, h2c4_eq, hc16_eq]
    set g0 := 1 + (2 * c2 * (2 * c1 - 1 / c1) - 1 / c1)
    have hg0_bd : (117 / 100 : ℝ) < g0 ∧ g0 < (120 / 100 : ℝ) := by
      dsimp only [g0]
      have h1 : (814 / 1000 : ℝ) < 2 * c1 - 1 / c1 ∧ 2 * c1 - 1 / c1 < (816 / 1000 : ℝ) := by
        constructor <;> linarith only [hc1_bounds.1, hc1_bounds.2, hinv_bd.1, hinv_bd.2]
      constructor <;> nlinarith only [h1.1, h1.2, hc2_bd.1, hc2_bd.2, hinv_bd.1, hinv_bd.2]
    have hlin : (1 : ℝ) ≤ ε * g0 + -c1 + c2 - 2 * α * c4 := by
      dsimp only [ε, α]; linarith only [hg0_bd.1, hc1_bounds.2, hc2_bd.1, hc4_bd.2]
    have hrem : -(8 : ℝ) ≤ 4 * (-c1) * c2 - (2 * α * c4 - ε * g0) ^ 2 := by
      have h1 : -(2 : ℝ) < 2 * α * c4 - ε * g0 ∧ 2 * α * c4 - ε * g0 < 0 := by
        dsimp only [ε, α]; constructor <;> linarith only [hg0_bd.1, hg0_bd.2, hc4_bd.1, hc4_bd.2]
      nlinarith only [h1.1, h1.2, hc1_bounds.1, hc1_bounds.2, hc2_bd.1, hc2_bd.2]
    exact hdet_pos (by linarith only [hg0_bd.1]) hlin hrem (by dsimp [η]; linarith only [hg0_bd.1])
  · rw [h]
    have hdiv : -(1 / 2 : ℝ) / c1 = -(1 / 2) * (1 / c1) := by ring
    rw [hdiv]
    set g0 := 1 + -(1 / 2) * (1 / c1)
    have hg0_bd : (4678 / 10000 : ℝ) < g0 ∧ g0 < (4680 / 10000 : ℝ) := by
      dsimp only [g0]; constructor <;> linarith only [hinv_bd.1, hinv_bd.2]
    have hlin : (2 / 1000 : ℝ) ≤ ε * g0 + (2 * (-(1 / 2 : ℝ)) ^ 2 - 1) +
        (8 * (-(1 / 2 : ℝ)) ^ 4 - 8 * (-(1 / 2 : ℝ)) ^ 2 + 1) - 2 * α * (-(1 / 2 : ℝ)) := by
      dsimp only [ε, α]; linarith only [hg0_bd.1]
    have hrem : -(1 : ℝ) ≤ 4 * (2 * (-(1 / 2 : ℝ)) ^ 2 - 1) *
        (8 * (-(1 / 2 : ℝ)) ^ 4 - 8 * (-(1 / 2 : ℝ)) ^ 2 + 1) -
        (2 * α * (-(1 / 2 : ℝ)) - ε * g0) ^ 2 := by
      have h1 : -(11 / 10 : ℝ) < 2 * α * (-(1 / 2 : ℝ)) - ε * g0 ∧
          2 * α * (-(1 / 2 : ℝ)) - ε * g0 < 0 := by
        dsimp only [ε, α]; constructor <;> linarith only [hg0_bd.1, hg0_bd.2]
      nlinarith only [h1.1, h1.2]
    exact hdet_pos (by linarith only [hg0_bd.1]) hlin hrem (by dsimp [η]; linarith only [hg0_bd.1])
  · rw [h]
    have h0 : 1 + -c1 / c1 = 0 := by field_simp [hc1_pos.ne']; ring
    have hc2' : 2 * (-c1) ^ 2 - 1 = c2 := by rw [hc2_eq]; ring
    have hc4' : 8 * (-c1) ^ 4 - 8 * (-c1) ^ 2 + 1 = c4 := by rw [hc4_eq, hc2_eq]; ring
    rw [h0, hc2', hc4']
    have hprod : (5273 / 10000 : ℝ) < 4 * c2 * c4 := by
      nlinarith only [hc2_bd.1, hc4_bd.1]
    have hsq : (2 * α * (-c1)) ^ 2 < (5237 / 10000 : ℝ) := by
      dsimp only [α]; nlinarith only [hc1_bounds.1, hc1_bounds.2]
    have hfinal : ((1 - ε * η) * 0 + 2 * α * η * -c1) ^ 2 = η ^ 2 * (2 * α * (-c1)) ^ 2 := by ring
    have hfinal2 : (0 + 2 * η * c2) * (0 + 2 * η * c4) = η ^ 2 * (4 * c2 * c4) := by ring
    change ((1 - ε * η) * 0 + 2 * α * η * -c1) ^ 2 ≤ (0 + 2 * η * c2) * (0 + 2 * η * c4)
    rw [hfinal, hfinal2]
    exact mul_le_mul_of_nonneg_left (by dsimp only [α]; linarith only [hprod, hsq]) (sq_nonneg η)

private lemma case_four :
    ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2 * 4 + 1) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ B : Finset (Fin (3 * m) → Fin (2 * 4 + 1)),
        ∀ t : (Fin (3 * m) → Fin (2 * 4 + 1)) → Fin (3 * m) → Fin (4 - 1),
        (let ok := fun (x y : Fin (3 * m) → Fin (2 * 4 + 1)) =>
           ∀ i, let f : Fin (2 * 4 + 1) := Fin.ofNat (2 * 4 + 1) ((t x i).val + 2)
                x i - y i ≠ f ∧ x i - y i ≠ -f
         ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(ok x y ∧ ok y x ∧
           (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * 4 + 1)).Adj (x i) (y i))).card ≤ m)) →
        (B.card : ℝ) ≤ 2 * a ^ (3 * m) := by
  have hk : 4 ≤ 4 := le_refl 4
  let N := 2 * 4 + 1
  have _ : NeZero N := ⟨by dsimp [N]; omega⟩
  have hN9 : 9 ≤ N := by dsimp [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let c1 : ℝ := Real.cos (Real.pi / (N : ℝ))
  let c2 : ℝ := Real.cos (2 * Real.pi / (N : ℝ))
  let c4 : ℝ := Real.cos (4 * Real.pi / (N : ℝ))
  have hc2_eq : c2 = 2 * c1 ^ 2 - 1 := by
    dsimp only [c1, c2]
    rw [show 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) by ring, Real.cos_two_mul]
  have hc4_eq : c4 = 2 * c2 ^ 2 - 1 := by
    dsimp only [c2, c4]
    rw [show 4 * Real.pi / (N : ℝ) = 2 * (2 * Real.pi / (N : ℝ)) by ring, Real.cos_two_mul]
  have hc1_gt_half : (1 / 2 : ℝ) < c1 := by
    dsimp only [c1]
    rw [← Real.cos_pi_div_three]
    have hpiN_le : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
    refine Real.strictAntiOn_cos ⟨by positivity, hpiN_le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 3)]
    have : (3 : ℝ) < (N : ℝ) := by exact_mod_cast (show 3 < N by omega)
    nlinarith [Real.pi_pos]
  have hc1_le1 : c1 ≤ 1 := Real.cos_le_one _
  have hc1_pos : 0 < c1 := by linarith
  have htheta_eq : lovaszThetaOddCycle N = (N : ℝ) * c1 / (1 + c1) := rfl
  have hinv_theta : 1 / lovaszThetaOddCycle N = (1 + 1 / c1) / (N : ℝ) := by
    rw [htheta_eq]
    field_simp [hNpos.ne', hc1_pos.ne', (show (1 : ℝ) + c1 ≠ 0 by linarith)]
    ring
  -- Helper: `cos(2π s / N)` at `s = k` and `s = 4 + 1` equals `-c1`, and for `s ∉ {0, k, k+1}` is `≥ -cos(3π / N)`
  have hcs_k : ∀ s : Fin N, s.val = 4 ∨ s.val = 4 + 1 →
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = -c1 := by
    intro s hs
    rcases hs with h | h
    · have harg : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
        rw [h]
        have : (N : ℝ) = 2 * (4 : ℝ) + 1 := by dsimp [N]; norm_num
        field_simp [hNpos.ne']
        push_cast; linarith
      rw [harg, Real.cos_pi_sub]
    · have harg : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) = Real.pi / (N : ℝ) + Real.pi := by
        rw [h]
        have : (N : ℝ) = 2 * (4 : ℝ) + 1 := by dsimp [N]; norm_num
        field_simp [hNpos.ne']
        push_cast; linarith
      rw [harg, Real.cos_add_pi]
  have hcs_other : ∀ s : Fin N, s ≠ 0 → s.val ≠ 4 → s.val ≠ 4 + 1 →
      -Real.cos (3 * Real.pi / (N : ℝ)) ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) := by
    intro s hs0 hsk hsk1
    have hspos : 1 ≤ s.val := Nat.pos_of_ne_zero (fun h => hs0 (Fin.ext h))
    have hslt : s.val < N := s.isLt
    by_cases hle : s.val ≤ 4 - 1
    · have hang : 2 * Real.pi * (s.val : ℝ) / (N : ℝ) ≤ Real.pi - 3 * Real.pi / (N : ℝ) := by
        have hN2 : (N : ℝ) = 2 * (4 : ℝ) + 1 := by dsimp [N]; norm_num
        have hsle : (s.val : ℝ) ≤ (4 : ℝ) - 1 := by
          have : s.val + 1 ≤ 4 := by omega
          have h' : (s.val : ℝ) + 1 ≤ (4 : ℝ) := by exact_mod_cast this
          linarith
        rw [show Real.pi - 3 * Real.pi / (N : ℝ) = Real.pi * ((N : ℝ) - 3) / (N : ℝ) by
          field_simp [hNpos.ne']]
        rw [div_le_div_iff_of_pos_right hNpos]
        nlinarith [Real.pi_pos]
      rw [← Real.cos_pi_sub]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ hang
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      have : 0 ≤ 3 * Real.pi / (N : ℝ) := by positivity
      linarith
    · have hge : 4 + 2 ≤ s.val := by omega
      have hsym : Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * ((N - s.val : ℕ) : ℝ) / (N : ℝ)) := by
        have hcast : ((N - s.val : ℕ) : ℝ) = (N : ℝ) - (s.val : ℝ) := by
          rw [Nat.cast_sub hslt.le]
        rw [hcast, show 2 * Real.pi * ((N : ℝ) - (s.val : ℝ)) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (s.val : ℝ) / (N : ℝ) by field_simp [hNpos.ne'],
          Real.cos_two_pi_sub]
      rw [hsym, ← Real.cos_pi_sub]
      have hrem_le : (N - s.val : ℕ) ≤ 4 - 1 := by omega
      have hang : 2 * Real.pi * ((N - s.val : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi - 3 * Real.pi / (N : ℝ) := by
        have hN2 : (N : ℝ) = 2 * (4 : ℝ) + 1 := by dsimp [N]; norm_num
        have hrle : ((N - s.val : ℕ) : ℝ) ≤ (4 : ℝ) - 1 := by
          have : (N - s.val) + 1 ≤ 4 := by omega
          have h' : ((N - s.val : ℕ) : ℝ) + 1 ≤ (4 : ℝ) := by exact_mod_cast this
          linarith
        rw [show Real.pi - 3 * Real.pi / (N : ℝ) = Real.pi * ((N : ℝ) - 3) / (N : ℝ) by
          field_simp [hNpos.ne']]
        rw [div_le_div_iff_of_pos_right hNpos]
        nlinarith [Real.pi_pos]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ hang
      have : 0 ≤ 3 * Real.pi / (N : ℝ) := by positivity
      linarith
  -- Helper: Chebyshev identities for `cos(2θ)` and `cos(4θ)`
  have hcos2 : ∀ s : Fin N,
      Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) =
      2 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 2 - 1 := by
    intro s
    rw [show 2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ) =
      2 * (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) by ring, Real.cos_two_mul]
  have hcos4 : ∀ s : Fin N,
      Real.cos (2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ)) =
      8 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 4 -
      8 * (Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) ^ 2 + 1 := by
    intro s
    rw [show 2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ) =
      2 * (2 * (2 * Real.pi * (s.val : ℝ) / (N : ℝ))) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  -- Split into `k ≥ 5` (universal closed form) and `k = 4` (`N = 9`)
  have hN9_eq : N = 9 := rfl
  -- Exact cubic `8 * c1^3 - 6 * c1 = 1` from `cos(3 * π/9) = cos(π/3) = 1/2`
  have hcubic : 8 * c1 ^ 3 - 6 * c1 = 1 := by
    have h3 : Real.cos (3 * (Real.pi / 9)) = 1 / 2 := by
      rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [Real.cos_three_mul] at h3
    change 4 * c1 ^ 3 - 3 * c1 = 1 / 2 at h3
    linarith
  have hc1_bounds : (9396 / 10000 : ℝ) < c1 ∧ c1 < (9397 / 10000 : ℝ) := by
    constructor
    · by_contra hle
      push Not at hle
      have : 8 * c1 ^ 3 - 6 * c1 ≤ 8 * (9396 / 10000 : ℝ) ^ 3 - 6 * (9396 / 10000 : ℝ) := by
        nlinarith only [hc1_gt_half, hle, sq_nonneg (c1 - 1 / 2), sq_nonneg (c1 - 9396 / 10000)]
      norm_num at this
      linarith only [hcubic, this]
    · by_contra hge
      push Not at hge
      have : 8 * (9397 / 10000 : ℝ) ^ 3 - 6 * (9397 / 10000 : ℝ) ≤ 8 * c1 ^ 3 - 6 * c1 := by
        nlinarith only [hge, sq_nonneg (c1 - 9397 / 10000)]
      norm_num at this
      linarith only [hcubic, this]
  let ε : ℝ := 132 / 100
  let α : ℝ := 385 / 1000
  let η : ℝ := 1 / 100000
  let f2 : Fin N := Fin.ofNat N 2
  let f4 : Fin N := Fin.ofNat N 4
  let M00 (d : Fin N) : ℝ :=
    if d = 0 then 1
    else if d = 1 ∨ d = -1 then 1 / (2 * c1)
    else if d = f2 ∨ d = -f2 then η
    else 0
  let M11 (d : Fin N) : ℝ :=
    if d = 0 then 1
    else if d = 1 ∨ d = -1 then 1 / (2 * c1)
    else if d = f4 ∨ d = -f4 then η
    else 0
  let M01 (d : Fin N) : ℝ :=
    if d = 0 then 1 - ε * η
    else if d = 1 ∨ d = -1 then (1 - ε * η) / (2 * c1) + α * η
    else 0
  have h2c1_bd : 0 ≤ 1 / (2 * c1) ∧ 1 / (2 * c1) ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have hM01_1_bd : 0 ≤ (1 - ε * η) / (2 * c1) + α * η ∧ (1 - ε * η) / (2 * c1) + α * η ≤ 1 := by
    dsimp only [ε, α, η]
    have h1 : 0 ≤ (1 - 132 / 100 * (1 / 100000)) / (2 * c1) :=
      div_nonneg (by norm_num) (by linarith)
    have h2 : (1 - 132 / 100 * (1 / 100000)) / (2 * c1) ≤ 6 / 10 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc1_bounds.1]
    constructor <;> linarith
  have hNcast : (N : ℝ) = 2 * ((4 : ℕ) : ℝ) + 1 := by dsimp [N]; norm_num
  have h10 : (1 : Fin N) ≠ 0 := (fin_small_ne hN9 (by omega : 1 < N) (by omega : 0 < N)).1 (by omega)
  have hm10 : (-1 : Fin N) ≠ 0 := (fin_small_ne hN9 (by omega : 1 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have h20 : f2 ≠ 0 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 0 < N)).1 (by omega)
  have h21 : f2 ≠ 1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).1 (by omega)
  have h2m1 : f2 ≠ -1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have hm20 : -f2 ≠ 0 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have hm21 : -f2 ≠ 1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.2.1 (by omega) (by omega)
  have hm2m1 : -f2 ≠ -1 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 1 < N)).2.2.2 (by omega)
  have h40 : f4 ≠ 0 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 0 < N)).1 (by omega)
  have h41 : f4 ≠ 1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).1 (by omega)
  have h4m1 : f4 ≠ -1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.1 (by omega) (by omega)
  have hm40 : -f4 ≠ 0 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 0 < N)).2.2.1 (by omega) (by omega)
  have hm41 : -f4 ≠ 1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.2.1 (by omega) (by omega)
  have hm4m1 : -f4 ≠ -1 := (fin_small_ne hN9 (by omega : 4 < N) (by omega : 1 < N)).2.2.2 (by omega)
  have h24 : f2 ≠ f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).1 (by omega)
  have h2m4 : f2 ≠ -f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.1 (by omega) (by omega)
  have hm24 : -f2 ≠ f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.2.1 (by omega) (by omega)
  have hm2m4 : -f2 ≠ -f4 := (fin_small_ne hN9 (by omega : 2 < N) (by omega : 4 < N)).2.2.2 (by omega)
  have hG00_eval : ∀ s : Fin N,
      ∑ d : Fin N, M00 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) +
        2 * η * Real.cos (2 * Real.pi * (2 : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
    intro s
    have h := cos_sum_01r hN9 1 (1 / (2 * c1)) η 2 (Or.inl rfl) M00
      (by simp [M00]) (by simp [M00, h10]) (by simp [M00, hm10])
      (by change M00 f2 = η; simp [M00, h20, h21, h2m1])
      (by change M00 (-f2) = η; simp [M00, hm20, hm21, hm2m1])
      (fun d h0 h1 hm1 h2 hm2 => by
        have h2' : d ≠ f2 := h2; have hm2' : d ≠ -f2 := hm2
        simp [M00, h0, h1, hm1, h2', hm2']) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hG11_eval : ∀ s : Fin N,
      ∑ d : Fin N, M11 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) +
        2 * η * Real.cos (2 * Real.pi * (4 : ℝ) * (s.val : ℝ) / (N : ℝ)) := by
    intro s
    have h := cos_sum_01r hN9 1 (1 / (2 * c1)) η 4 (Or.inr rfl) M11
      (by simp [M11]) (by simp [M11, h10]) (by simp [M11, hm10])
      (by change M11 f4 = η; simp [M11, h40, h41, h4m1])
      (by change M11 (-f4) = η; simp [M11, hm40, hm41, hm4m1])
      (fun d h0 h1 hm1 h4 hm4 => by
        have h4' : d ≠ f4 := h4; have hm4' : d ≠ -f4 := hm4
        simp [M11, h0, h1, hm1, h4', hm4']) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hG01_eval : ∀ s : Fin N,
      ∑ d : Fin N, M01 d * Real.cos (2 * Real.pi * ((s * d).val : ℝ) / (N : ℝ)) =
      (1 - ε * η) * (1 + Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / c1) +
        2 * α * η * Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) := by
    intro s
    have h := cos_sum_01r hN9 (1 - ε * η) ((1 - ε * η) / (2 * c1) + α * η) 0 2 (Or.inl rfl) M01
      (by simp [M01]) (by simp [M01, h10]) (by simp [M01, hm10])
      (by change M01 f2 = 0; simp [M01, h20, h21, h2m1])
      (by change M01 (-f2) = 0; simp [M01, hm20, hm21, hm2m1])
      (fun d h0 h1 hm1 _ _ => by simp [M01, h0, h1, hm1]) s
    rw [h]; field_simp [hc1_pos.ne']; ring
  have hsum00 : ∑ d : Fin N, M00 d = (1 + 1 / c1) + 2 * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG00_eval 0
  have hsum11 : ∑ d : Fin N, M11 d = (1 + 1 / c1) + 2 * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG11_eval 0
  have hsum01 : ∑ d : Fin N, M01 d = (1 - ε * η) * (1 + 1 / c1) + 2 * α * η := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero,
      mul_one] using hG01_eval 0
  -- Explicit `cos(2π s / 9)` values for `s : Fin 9` in terms of `c1, c2, c4`
  have hcs9 : ∀ s : Fin N, s ≠ 0 →
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = c2 ∨
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = c4 ∨
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = -(1 / 2 : ℝ) ∨
      Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) = -c1 := by
    intro s hs
    have hvals : s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4 ∨
        s.val = 5 ∨ s.val = 6 ∨ s.val = 7 ∨ s.val = 8 := by
      have := s.isLt; have h0 : s.val ≠ 0 := fun e => hs (Fin.ext e); omega
    rcases hvals with h | h | h | h | h | h | h | h
    · left; rw [h]; dsimp only [c2, N]; congr 1; push_cast; ring
    · right; left; rw [h]; dsimp only [c4, N]; congr 1; push_cast; ring
    · right; right; left; rw [h]; push_cast
      rw [show 2 * Real.pi * (3 : ℝ) / (N : ℝ) = Real.pi - Real.pi / 3 by dsimp [N]; norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    · right; right; right; exact hcs_k s (Or.inl h)
    · right; right; right; exact hcs_k s (Or.inr h)
    · right; right; left; rw [h]; push_cast
      rw [show 2 * Real.pi * (6 : ℝ) / (N : ℝ) = Real.pi / 3 + Real.pi by dsimp [N]; norm_num; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    · right; left; rw [h]; push_cast
      rw [show 2 * Real.pi * (7 : ℝ) / (N : ℝ) = 2 * Real.pi - 4 * Real.pi / (N : ℝ) by dsimp [N]; norm_num; ring,
        Real.cos_two_pi_sub]
    · left; rw [h]; push_cast
      rw [show 2 * Real.pi * (8 : ℝ) / (N : ℝ) = 2 * Real.pi - 2 * Real.pi / (N : ℝ) by dsimp [N]; norm_num; ring,
        Real.cos_two_pi_sub]
  refine block_circulant_packing (le_refl 4) M00 M11 M01 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ η (by dsimp [η]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun d => even_01r f2 1 (1 / (2 * c1)) η d
  · exact fun d => even_01r f4 1 (1 / (2 * c1)) η d
  · exact fun d => even_01 (1 - ε * η) ((1 - ε * η) / (2 * c1) + α * η) d
  · simp [M00]
  · simp [M11]
  · intro d; dsimp only [M00]; split_ifs
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact h2c1_bd
    · dsimp [η]; norm_num
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d; dsimp only [M11]; split_ifs
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact h2c1_bd
    · dsimp [η]; norm_num
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d; dsimp only [M01]; split_ifs
    · dsimp [ε, η]; norm_num
    · exact hM01_1_bd
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro d h0 h1 hm1; dsimp only [M00]; simp only [h0, h1, hm1, or_self, if_false]
    split_ifs <;> dsimp [η] <;> norm_num
  · intro d h0 h1 hm1; dsimp only [M11]; simp only [h0, h1, hm1, or_self, if_false]
    split_ifs <;> dsimp [η] <;> norm_num
  · intro d h0 h1 hm1; simp [M01, h0, h1, hm1]
  · intro d h0 h1 hm1 h2 hm2
    have h2' : d ≠ f2 := h2; have hm2' : d ≠ -f2 := hm2
    simp [M00, h0, h1, hm1, h2', hm2']
  · constructor
    · change M11 f2 = 0; simp [M11, h20, h21, h2m1, h24, h2m4]
    · change M11 (-f2) = 0; simp [M11, hm20, hm21, hm2m1, hm24, hm2m4]
  · rw [hsum00, hsum11]
  · rw [hsum00, hsum01]; dsimp only [ε, α, η]
    have hinv_ge : (1 : ℝ) ≤ 1 / c1 := (one_le_div hc1_pos).mpr hc1_le1
    linarith only [hinv_ge]
  · intro s hs
    rw [← hNcast, hG00_eval s, hcos2 s]
    rcases hcs9 s hs with h | h | h | h
    · rw [h]
      have hpos : 0 ≤ c2 / c1 := div_nonneg (by rw [hc2_eq]; nlinarith only [hc1_bounds.1]) hc1_pos.le
      have hsq : -1 ≤ 2 * c2 ^ 2 - 1 := by nlinarith only [sq_nonneg c2]
      dsimp only [η]; linarith only [hpos, hsq]
    · rw [h]
      have hc2_ge : (76 / 100 : ℝ) < c2 := by rw [hc2_eq]; nlinarith only [hc1_bounds.1]
      have hpos : 0 ≤ c4 / c1 := div_nonneg (by rw [hc4_eq]; nlinarith only [hc2_ge]) hc1_pos.le
      have hsq : -1 ≤ 2 * c4 ^ 2 - 1 := by nlinarith only [sq_nonneg c4]
      dsimp only [η]; linarith only [hpos, hsq]
    · rw [h]
      have hdiv : -(6 / 10 : ℝ) < -(1 / 2 : ℝ) / c1 := by
        rw [lt_div_iff₀ hc1_pos]; linarith only [hc1_bounds.1]
      dsimp only [η]; linarith only [hdiv]
    · rw [h]
      have h0 : 1 + -c1 / c1 = 0 := by field_simp [hc1_pos.ne']; ring
      rw [h0, zero_add]
      dsimp only [η]; nlinarith only [hc1_bounds.1]
  · intro s hs
    rw [← hNcast, hG00_eval s, hG11_eval s, hG01_eval s, hcos2 s, hcos4 s]
    have hc8_eq : 8 * c2 ^ 4 - 8 * c2 ^ 2 + 1 = -c1 := by
      have h8 : Real.cos (8 * Real.pi / 9) = -c1 := by
        rw [show 8 * Real.pi / 9 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
        rfl
      have h8' : Real.cos (8 * Real.pi / 9) = 8 * c2 ^ 4 - 8 * c2 ^ 2 + 1 := by
        rw [show 8 * Real.pi / 9 = 2 * (2 * (2 * Real.pi / 9)) by ring, Real.cos_two_mul, Real.cos_two_mul]
        dsimp only [c2, N]; norm_num; ring
      linarith only [h8, h8']
    have hc16_eq : 8 * c4 ^ 4 - 8 * c4 ^ 2 + 1 = c2 := by
      have h16 : Real.cos (16 * Real.pi / 9) = c2 := by
        rw [show 16 * Real.pi / 9 = 2 * Real.pi - 2 * Real.pi / 9 by ring, Real.cos_two_pi_sub]
        rfl
      have h16' : Real.cos (16 * Real.pi / 9) = 8 * c4 ^ 4 - 8 * c4 ^ 2 + 1 := by
        rw [show 16 * Real.pi / 9 = 2 * (2 * (4 * Real.pi / 9)) by ring, Real.cos_two_mul, Real.cos_two_mul]
        dsimp only [c4, N]; norm_num; ring
      linarith only [h16, h16']
    have h2c4_eq : 2 * c4 ^ 2 - 1 = -c1 := by
      have h8 : Real.cos (8 * Real.pi / 9) = -c1 := by
        rw [show 8 * Real.pi / 9 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
        rfl
      have h8' : Real.cos (8 * Real.pi / 9) = 2 * c4 ^ 2 - 1 := by
        rw [show 8 * Real.pi / 9 = 2 * (4 * Real.pi / 9) by ring, Real.cos_two_mul]
        rfl
      linarith only [h8, h8']
    exact case_four_det hc1_pos hc1_bounds hc2_eq hc4_eq hc8_eq hc16_eq h2c4_eq (hcs9 s hs)
  · rw [hsum00, hsum01, hinv_theta, ← hNcast]
    have hinv_bd : 1 / c1 < (10650 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hc1_pos]; linarith only [hc1_bounds.1]
    have hnum : (1 + 1 / c1 : ℝ) <
        ((1 + 1 / c1 + 2 * η) + ((1 - ε * η) * (1 + 1 / c1) + 2 * α * η)) / 2 := by
      dsimp only [ε, α, η]; linarith only [hinv_bd]
    have hdiv := div_lt_div_of_pos_right hnum hNpos
    simpa only [div_div, mul_comm (2 : ℝ) (N : ℝ)] using hdiv
  · rw [hsum00, hsum01, ← hNcast]
    dsimp only [ε, α, η]
    have hN9_R : (N : ℝ) = 9 := by exact_mod_cast hN9_eq
    rw [hN9_R]
    have h1 : (22 / 100 : ℝ) ≤ ((1 + 1 / c1 + 2 * (1 / 100000)) +
        ((1 - 132 / 100 * (1 / 100000)) * (1 + 1 / c1) + 2 * (385 / 1000) * (1 / 100000))) /
        (2 * 9) := by
      have hinv_ge : (1 : ℝ) ≤ 1 / c1 := (one_le_div hc1_pos).mpr hc1_le1
      linarith only [hinv_ge]
    have h2 : ((22 / 100 : ℝ) ^ 3) / 2 ≤
        (((1 + 1 / c1 + 2 * (1 / 100000)) +
          ((1 - 132 / 100 * (1 / 100000)) * (1 + 1 / c1) + 2 * (385 / 1000) * (1 / 100000))) /
          (2 * 9)) ^ 3 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 3) (by norm_num)
    linarith only [h2]

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H2_R1.H1 := by
  intro k hk
  by_cases hk5 : 5 ≤ k
  · exact case_ge_five hk5
  · have hk4 : k = 4 := by omega
    subst hk4
    exact case_four
