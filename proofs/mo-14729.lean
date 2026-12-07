import OMAStatements.S_mo_14729
import Mathlib

open OMA.S_mo_14729 Matrix

namespace MO14729

lemma exp_idem {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (s : ℝ) :
    NormedSpace.exp (s • P) = 1 + (Real.exp s - 1) • P := by
  have hPp : ∀ m : ℕ, P ^ (m + 1) = P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hP]
  have hpow : ∀ m : ℕ, (s • P) ^ m = (0 : ℝ) ^ m • (1 - P) + s ^ m • P := by
    intro m
    cases m with
    | zero => simp
    | succ m => rw [smul_pow, hPp]; simp
  have hs : Summable fun m : ℕ => ((m.factorial : ℝ)⁻¹ * s ^ m) :=
    (Real.summable_pow_div_factorial s).congr fun m => by rw [div_eq_inv_mul]
  have h0 : Summable fun m : ℕ => ((m.factorial : ℝ)⁻¹ * (0 : ℝ) ^ m) :=
    (Real.summable_pow_div_factorial 0).congr fun m => by rw [div_eq_inv_mul]
  have e0 : ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * (0 : ℝ) ^ m) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [zero_pow hm]
  have es : ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * s ^ m) = Real.exp s := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp [smul_eq_mul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp only [hpow, smul_add, smul_smul]
  rw [(h0.smul_const _).tsum_add (hs.smul_const _), h0.tsum_smul_const, hs.tsum_smul_const,
    e0, es, one_smul, sub_smul, one_smul]
  abel

end MO14729

open MO14729

theorem OMA.solution : type_of% @OMA.S_mo_14729.main := by
  intro n π j k hπ hj hk hl C
  set u : Fin (n + 1) → ℝ := Pi.single j 1 - (π j / π (Fin.last n)) • Pi.single (Fin.last n) 1
  set v : Fin (n + 1) → ℝ := Pi.single k 1 - Pi.single (Fin.last n) 1
  have hE : E π j k = vecMulVec u v := by
    ext a b
    simp only [E, vecMulVec_apply, u, v, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_one]
  have hvu : v ⬝ᵥ u = lam π j k := by
    simp only [u, v, lam, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      single_dotProduct, one_mul, Pi.single_apply, smul_eq_mul]
    have h1 : (Fin.last n = j) = False := propext ⟨fun h => hj h.symm, False.elim⟩
    have h2 : (k = Fin.last n) = False := propext ⟨hk, False.elim⟩
    simp only [h1, h2, if_false, if_true, eq_comm (a := k) (b := j)]
    ring
  have hEE : E π j k * E π j k = lam π j k • E π j k := by
    rw [hE, vecMulVec_mul_vecMulVec, hvu]
    ext a b
    simp [vecMulVec_apply]
    ring
  set P := (lam π j k)⁻¹ • E π j k with hPdef
  have hP : P * P = P := by
    rw [hPdef, smul_mul_smul_comm, hEE, smul_smul]
    congr 1
    field_simp
  have hCE : C • E π j k = (C * lam π j k) • P := by
    rw [hPdef, smul_smul, mul_assoc, mul_inv_cancel₀ hl, mul_one]
  rw [hCE, exp_idem P hP, hPdef, smul_smul, div_eq_mul_inv]
