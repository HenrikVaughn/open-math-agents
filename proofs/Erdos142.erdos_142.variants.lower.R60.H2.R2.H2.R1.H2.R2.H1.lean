import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2
import Mathlib

open Finset

namespace SharedCover

-- Greedy translate covering step: given U ⊆ Icc 1 N and A ⊆ Icc 1 N nonempty,
-- there exists a shift t < 2 * N leaving U' := U \ {x | x + N ∈ A + t} with
-- (2 * N) * U'.card ≤ (2 * N - A.card) * U.card!
lemma greedy_step (N : ℕ) (hN : 0 < N) (A U : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, (2 * N : ℝ) * ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t)).card : ℝ) ≤
      ((2 * N : ℝ) - (A.card : ℝ)) * (U.card : ℝ) := by
  let S := Finset.range (2 * N)
  let cov : ℕ → Finset ℕ := fun t => U.filter (fun x => ∃ y ∈ A, x + N = y + t)
  have hsum : ∑ t ∈ S, (cov t).card = A.card * U.card := by
    have h1 : ∀ t ∈ S, (cov t).card = ∑ x ∈ U, if (∃ y ∈ A, x + N = y + t) then 1 else 0 := by
      intro t _; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x ∈ U, ∑ t ∈ S, (if (∃ y ∈ A, x + N = y + t) then 1 else 0) = A.card := by
      intro x hx
      have hx1 := (Finset.mem_Icc.mp (hU hx)).1
      have hxN := (Finset.mem_Icc.mp (hU hx)).2
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun t ht => x + N - t) ?_ ?_ ?_
      · intro t ht
        obtain ⟨y, hyA, heq⟩ := (Finset.mem_filter.mp ht).2
        have : x + N - t = y := by omega
        rw [this]; exact hyA
      · intro t1 ht1 t2 ht2 heq
        obtain ⟨y1, hy1, he1⟩ := (Finset.mem_filter.mp ht1).2
        obtain ⟨y2, hy2, he2⟩ := (Finset.mem_filter.mp ht2).2
        omega
      · intro y hyA
        have hy1 := (Finset.mem_Icc.mp (hA hyA)).1
        have hyN := (Finset.mem_Icc.mp (hA hyA)).2
        refine ⟨x + N - y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨y, hyA, by omega⟩⟩, by omega⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hSne : S.Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image S (fun t => (cov t).card) hSne
  have hge : A.card * U.card ≤ (2 * N) * (cov t0).card := by
    calc A.card * U.card = ∑ t ∈ S, (cov t).card := hsum.symm
      _ ≤ ∑ _t ∈ S, (cov t0).card := Finset.sum_le_sum (fun t ht => hmax t ht)
      _ = (2 * N) * (cov t0).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpart : (U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t0)).card + (cov t0).card = U.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => ∃ y ∈ A, x + N = y + t0)
  have hgeR : (A.card : ℝ) * (U.card : ℝ) ≤ (2 * (N : ℝ)) * ((cov t0).card : ℝ) := by exact_mod_cast hge
  have hpartR : ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t0)).card : ℝ) + ((cov t0).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hpart
  exact ⟨t0, by nlinarith⟩

-- Iterated greedy covering: after q steps, uncovered count ≤ N * (1 - |A| / (2 * N)) ^ q!
lemma greedy_iter (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∃ t : Fin q → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ) ≤
        (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q := by
  intro q
  induction q with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [Nat.card_Icc]
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    let U := (Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)
    obtain ⟨tnew, htnew⟩ := greedy_step N hN A U hA (Finset.filter_subset _ _)
    let t' : Fin (q + 1) → ℕ := Fin.snoc t tnew
    have hEq : (Finset.Icc 1 N).filter (fun x => ∀ j : Fin (q + 1), ¬ ∃ y ∈ A, x + N = y + t' j) =
        U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew) := by
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hall⟩
        exact ⟨⟨hx, fun j => by simpa [t', Fin.snoc_castSucc] using hall j.castSucc⟩,
          by simpa [t', Fin.snoc_last] using hall (Fin.last q)⟩
      · rintro ⟨⟨hx, hq⟩, hlast⟩
        refine ⟨hx, fun j => Fin.lastCases ?_ ?_ j⟩
        · simpa [t', Fin.snoc_last] using hlast
        · intro i; simpa [t', Fin.snoc_castSucc] using hq i
    refine ⟨t', ?_⟩
    rw [hEq]
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hstep : ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew)).card : ℝ) ≤
        (1 - (A.card : ℝ) / (2 * (N : ℝ))) * (U.card : ℝ) := by
      have hdiv : 1 - (A.card : ℝ) / (2 * (N : ℝ)) = ((2 * (N : ℝ)) - (A.card : ℝ)) / (2 * (N : ℝ)) := by
        field_simp [ne_of_gt h2Npos]
      rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ h2Npos]
      linarith
    have hfac_nn : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      have hAleN : (A.card : ℝ) ≤ (N : ℝ) := by
        have := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc] : (Finset.Icc 1 N).card ≤ N)
        exact_mod_cast this
      rw [sub_nonneg, div_le_one h2Npos]; linarith
    calc ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / (2 * (N : ℝ))) * (U.card : ℝ) := hstep
      _ ≤ (1 - (A.card : ℝ) / (2 * (N : ℝ))) * ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q) :=
          mul_le_mul_of_nonneg_left ht hfac_nn
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (q + 1) := by rw [pow_succ]; ring

-- Full greedy translate covering for N ≥ 10 (where log N ≥ 2)!
lemma greedy_cover_of_ge (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty) :
    ∃ q : ℕ, (q : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q, ∃ y ∈ A, x + N = y + t j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hAleN : (A.card : ℝ) ≤ (N : ℝ) := by
    have := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc] : (Finset.Icc 1 N).card ≤ N)
    exact_mod_cast this
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq := Real.exp_one_lt_d9.le
      rw [show (1 / 2 : ℝ) = 1 / 2 by norm_num]
      have h : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul (1 / 2 : ℝ) 2]
        congr 1
        norm_num
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith [Real.exp_pos 1]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set q : ℕ := Nat.floor (2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ)) + 1
  have hq_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) < (q : ℝ) := by
    have := Nat.lt_floor_add_one (2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ))
    push_cast [q]; linarith
  have hq_le : (q : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) by positivity)
    push_cast [q]; linarith
  have hqA_le : (q : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hq_le hApos.le
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hApos), one_mul] at h1
    nlinarith
  obtain ⟨t, ht⟩ := greedy_iter N (by omega) A hA q
  -- Show uncovered count < 1, hence = 0!
  have hlt1 : (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ) < 1 := by
    have hbase : 1 - (A.card : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) := by
      have := Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))
      linarith
    have hbase_nn : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hpow_le : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q ≤
        Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) := by
      calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q
          ≤ (Real.exp (-((A.card : ℝ) / (2 * (N : ℝ))))) ^ q := pow_le_pow_left₀ hbase_nn hbase q
        _ = Real.exp ((q : ℝ) * (-((A.card : ℝ) / (2 * (N : ℝ))))) := (Real.exp_nat_mul _ q).symm
        _ = Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) := by ring_nf
    have hexp_lt : Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) < Real.exp (-Real.log (N : ℝ)) := by
      apply Real.exp_lt_exp.mpr
      have hmul : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (A.card : ℝ) :=
        (div_lt_iff₀ hApos).mp hq_gt
      have hdiv : Real.log (N : ℝ) < (q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
        rw [← mul_div_assoc, lt_div_iff₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)]
        linarith
      linarith
    have hNexp : (N : ℝ) * Real.exp (-Real.log (N : ℝ)) = 1 := by
      rw [Real.exp_neg, Real.exp_log hNpos]; field_simp [ne_of_gt hNpos]
    calc (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ)
        ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q := ht
      _ ≤ (N : ℝ) * Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpow_le hNpos.le
      _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left hexp_lt hNpos
      _ = 1 := hNexp
  have hzero : ((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card = 0 := by
    have : (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℕ) < 1 := by
      exact_mod_cast hlt1
    omega
  refine ⟨q, hqA_le, t, fun x hx => ?_⟩
  by_contra hno
  have hmem : x ∈ (Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j) :=
    Finset.mem_filter.mpr ⟨hx, not_exists.mp hno⟩
  have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

end SharedCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2.H1 := by
  classical
  intro N q A hN hA hdense
  have hqpos : 0 < q := by
    by_contra hq
    have hq0 : q = 0 := by omega
    rw [hq0] at hdense
    omega
  have hApos0 : 0 < A.card := by
    by_contra hz
    have hz0 : A.card = 0 := by omega
    rw [hz0] at hdense
    omega
  rcases Nat.lt_or_ge N 2 with hs | h2
  · have hN1 : N = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hApos0
    have ha1 : a = 1 := by
      have hb := Finset.mem_Icc.mp (hA ha)
      omega
    subst hN1
    refine ⟨1, ?_, fun _ => 1, ?_⟩
    · have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
      simp [Real.log_one]
      nlinarith
    · intro x hx
      have hx1 : x = 1 := by
        have hb := Finset.mem_Icc.mp hx
        omega
      rw [ha1] at ha
      subst hx1
      refine ⟨⟨0, by omega⟩, 1, ha, rfl⟩
  · obtain ⟨m, hmA, t, ht⟩ :=
      SharedCover.greedy_cover_of_ge N h2 A hA (Finset.card_pos.mp hApos0)
    have hAposR : (0 : ℝ) < A.card := by exact_mod_cast hApos0
    have hNqR : (N : ℝ) ≤ q * A.card := by exact_mod_cast hdense
    have hlognn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hqAnn : 0 ≤ (q : ℝ) * A.card := by positivity
    have hlogle : Real.log (N : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hprod := mul_le_mul hNqR hlogle hlognn hqAnn
    have hmul : (m : ℝ) * A.card ≤ (4 * q * (1 + Real.log (N : ℝ))) * A.card := by
      calc (m : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) := hmA
        _ ≤ (4 * q * (1 + Real.log (N : ℝ))) * A.card := by
          nlinarith
    have hm : (m : ℝ) ≤ 4 * q * (1 + Real.log (N : ℝ)) :=
      le_of_mul_le_mul_right hmul hAposR
    refine ⟨m, hm, t, fun x hx => ?_⟩
    obtain ⟨j, y, hy, hyx⟩ := ht x hx
    exact ⟨j, y, hy, hyx.symm⟩
