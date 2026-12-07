import OMAStatements.S_mo_232216
import Mathlib

namespace OMA.P_mo_232216

open OMA.S_mo_232216 Matrix Finset
open scoped Kronecker

/-- Anticommuting Hermitian involutions: `m` of them in some dimension `n`. -/
lemma cliff (m : ℕ) : ∃ n, 0 < n ∧ ∃ g : ℕ → Matrix (Fin n) (Fin n) ℂ,
    (∀ j < m, (g j).IsHermitian ∧ g j * g j = 1) ∧
    ∀ i < m, ∀ j < m, i ≠ j → g i * g j = -(g j * g i) := by
  induction m with
  | zero =>
    exact ⟨1, one_pos, fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨n, hn, g, hg, ha⟩ := ih
    let r : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ → Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
      fun B => B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have rmul : ∀ B C, r B * r C = r (B * C) := fun B C =>
      Matrix.submatrix_mul_equiv B C _ _ _
    have rone : r 1 = 1 := Matrix.submatrix_one_equiv _
    have rneg : ∀ B, r (-B) = -r B := fun B => rfl
    let F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fun x => Matrix.fromBlocks x 0 0 (-x)
    let X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 1 0
    have FF : ∀ x y, F x * F y = Matrix.fromBlocks (x * y) 0 0 (x * y) := by
      intro x y
      simp [F, Matrix.fromBlocks_multiply]
    have FX : ∀ x, F x * X = -(X * F x) := by
      intro x
      simp [F, X, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    have XX : X * X = 1 := by
      simp [X, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have Fh : ∀ x : Matrix (Fin n) (Fin n) ℂ, x.IsHermitian → (F x).IsHermitian := fun x hx =>
      Matrix.IsHermitian.fromBlocks hx (by simp) (by simpa using hx.neg)
    have Xh : X.IsHermitian :=
      Matrix.IsHermitian.fromBlocks (by simp [Matrix.IsHermitian]) (by simp)
        (by simp [Matrix.IsHermitian])
    refine ⟨n + n, by omega, fun j => if j < m then r (F (g j)) else r X, ?_, ?_⟩
    · intro j hj
      by_cases h : j < m
      · simp only [h, if_true]
        exact ⟨(Fh _ (hg j h).1).submatrix _,
          by rw [rmul, FF, (hg j h).2, Matrix.fromBlocks_one, rone]⟩
      · simp only [h, if_false]
        exact ⟨Xh.submatrix _, by rw [rmul, XX, rone]⟩
    · intro i hi j hj hij
      by_cases h1 : i < m <;> by_cases h2 : j < m
      · simp only [h1, h2, if_true]
        rw [rmul, rmul, ← rneg, FF, FF, ha i h1 j h2 hij]
        congr 1
        simp [Matrix.fromBlocks_neg]
      · simp only [h1, h2, if_true, if_false]
        rw [rmul, rmul, ← rneg, FX]
      · simp only [h1, h2, if_true, if_false]
        rw [rmul, rmul, ← rneg, FX, neg_neg]
      · exfalso; omega

/-- A signed sum of anticommuting involutions squares to their number. -/
lemma L2 {N : ℕ} (g : ℕ → Matrix (Fin N) (Fin N) ℂ) (ε : ℕ → ℂ) (hε : ∀ j, ε j * ε j = 1)
    (m : ℕ) (hsq : ∀ j < m, g j * g j = 1)
    (hanti : ∀ i < m, ∀ j < m, i ≠ j → g i * g j = -(g j * g i)) :
    (∑ j ∈ range m, ε j • g j) * (∑ j ∈ range m, ε j • g j) = (m : ℂ) • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun j hj => hsq j (by omega))
      (fun i hi j hj hij => hanti i (by omega) j (by omega) hij)
    have hx : (ε m • g m) * (ε m • g m) = 1 := by
      rw [smul_mul_smul_comm, hε, hsq m (by omega), one_smul]
    have hc : (∑ j ∈ range m, ε j • g j) * (ε m • g m) +
        (ε m • g m) * (∑ j ∈ range m, ε j • g j) = 0 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [smul_mul_smul_comm, smul_mul_smul_comm,
        hanti j (by omega) m (by omega) (by omega), mul_comm (ε m) (ε j), smul_neg,
        neg_add_cancel]
    have hc' := eq_neg_of_add_eq_zero_left hc
    rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih', hx, hc']
    push_cast
    rw [add_smul, one_smul]
    abel

lemma L2' {N : ℕ} (g : ℕ → Matrix (Fin N) (Fin N) ℂ) (ε : ℕ → ℂ) (m : ℕ)
    (h : Matrix (Fin N) (Fin N) ℂ) (hh : ∀ j < m, h * g j = -(g j * h)) :
    h * (∑ j ∈ range m, ε j • g j) = -((∑ j ∈ range m, ε j • g j) * h) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, hh j (Finset.mem_range.1 hj), smul_neg, smul_mul_assoc]

/-- The algebra behind the kernel. -/
lemma L3 {N : ℕ} (O E W : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (hO : O * O = c • 1) (hE : E * E = c • 1) (hOE : O * E = E * O)
    (hWO : W * O = O * W) (hWE : W * E = -(E * W)) (hWW : W * W = 1) :
    (O + E) * (c • 1 - O * E) = 0 ∧ W * (c • 1 - O * E) * W = c • 1 + O * E := by
  have h1 : O * (O * E) = c • E := by rw [← mul_assoc, hO, smul_mul_assoc, one_mul]
  have h2 : E * (O * E) = c • O := by
    rw [hOE, ← mul_assoc, hE, smul_mul_assoc, one_mul]
  have h3 : W * (O * E) * W = -(O * E) := by
    calc W * (O * E) * W = (W * O) * (E * W) := by simp only [mul_assoc]
      _ = (O * W) * (E * W) := by rw [hWO]
      _ = O * ((W * E) * W) := by simp only [mul_assoc]
      _ = O * (-(E * W) * W) := by rw [hWE]
      _ = -(O * E) := by rw [neg_mul, mul_neg, mul_assoc, hWW, mul_one]
  constructor
  · rw [add_mul, mul_sub, mul_sub, h1, h2, mul_smul_comm, mul_smul_comm, mul_one, mul_one]
    abel
  · rw [mul_sub, sub_mul, h3, mul_smul_comm, mul_one, smul_mul_assoc, hWW, sub_neg_eq_add]

/-- Rank count: the kernel of `S` has at least half the dimension. -/
lemma L1 {N : ℕ} (S D D' W : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h1 : S * D = 0) (h2 : D + D' = c • 1) (h3 : W * D * W = D') :
    N ≤ 2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' S)) := by
  have hd : LinearMap.range (Matrix.toLin' D) ≤ LinearMap.ker (Matrix.toLin' S) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, h1]
    simp
  have hd' : Module.finrank ℂ (LinearMap.range (Matrix.toLin' D')) ≤
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' D)) := by
    have e : Matrix.toLin' D' =
        (Matrix.toLin' W).comp ((Matrix.toLin' D).comp (Matrix.toLin' W)) := by
      rw [← h3, Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_assoc]
    rw [e, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  have htop : (⊤ : Submodule ℂ (Fin N → ℂ)) ≤
      LinearMap.range (Matrix.toLin' D) ⊔ LinearMap.range (Matrix.toLin' D') := by
    intro v _
    have e : Matrix.toLin' D (c⁻¹ • v) + Matrix.toLin' D' (c⁻¹ • v) = v := by
      rw [← LinearMap.add_apply, ← map_add, h2]
      simp [smul_smul, hc]
    rw [← e]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have a1 := Submodule.finrank_mono htop
  have a2 := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (Matrix.toLin' D)) (LinearMap.range (Matrix.toLin' D'))
  have a3 := Submodule.finrank_mono hd
  rw [finrank_top, Module.finrank_fin_fun] at a1
  omega

lemma spec {N : ℕ} (hN : 0 < N) (B : Matrix (Fin N) (Fin N) ℂ) (h : B * B = 1) (z : ℂ)
    (hz : z ∈ spectrum ℂ B) : ‖z‖ = 1 := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h2 := spectrum.pow_mem_pow B 2 hz
  rw [pow_two B, h, spectrum.one_eq] at h2
  have h3 : z ^ 2 = 1 := h2
  have h4 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h3, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h4

/-- left tensor factor, reindexed to `Fin (n * n)` -/
noncomputable def RL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

/-- right tensor factor, reindexed to `Fin (n * n)` -/
noncomputable def RR {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ X)

lemma RL_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : RL X * RL Y = RL (X * Y) := by
  unfold RL
  rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one]

lemma RR_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : RR X * RR Y = RR (X * Y) := by
  unfold RR
  rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one]

lemma RL_one {n : ℕ} : RL (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold RL
  rw [Matrix.one_kronecker_one, map_one]

lemma RR_one {n : ℕ} : RR (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold RR
  rw [Matrix.one_kronecker_one, map_one]

lemma RL_neg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : RL (-X) = -RL X := by
  unfold RL
  rw [← map_neg]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

lemma RR_neg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : RR (-X) = -RR X := by
  unfold RR
  rw [← map_neg]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

lemma RL_RR {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : RL X * RR Y = RR Y * RL X := by
  unfold RL RR
  rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, mul_one, one_mul]

lemma RL_herm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (RL X).IsHermitian := by
  have h : (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_kronecker, hX.eq, Matrix.conjTranspose_one]
  unfold RL
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  exact h.submatrix _

lemma RR_herm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (RR X).IsHermitian := by
  have h : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ X).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_kronecker, hX.eq, Matrix.conjTranspose_one]
  unfold RR
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  exact h.submatrix _

lemma absKey {N m : ℕ} (hm : 0 < m) (P Q : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ a < m, P a * P a = 1)
    (hPP : ∀ a < m, ∀ b < m, a ≠ b → P a * P b = -(P b * P a))
    (hQ : ∀ a < m, Q a * Q a = 1)
    (hQQ : ∀ a < m, ∀ b < m, a ≠ b → Q a * Q b = -(Q b * Q a))
    (hPQ : ∀ a b, P a * Q b = Q b * P a)
    (hWP : ∀ a, W * P a = P a * W)
    (hWQ : ∀ b < m, W * Q b = -(Q b * W))
    (hWW : W * W = 1) (ε : ℕ → ℂ) (hε : ∀ j, ε j * ε j = 1) (c : ℂ) :
    N ≤ 2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
      (c • (∑ a ∈ range m, ε a • P a + ∑ b ∈ range m, ε (m + b) • Q b)))) := by
  set O := ∑ a ∈ range m, ε a • P a with hOdef
  set E := ∑ b ∈ range m, ε (m + b) • Q b with hEdef
  have hO : O * O = (m : ℂ) • 1 := L2 P ε hε m hP hPP
  have hE : E * E = (m : ℂ) • 1 := L2 Q (fun b => ε (m + b)) (fun b => hε _) m hQ hQQ
  have hOE : Commute O E :=
    Commute.sum_right _ _ _ fun b _ => Commute.sum_left _ _ _ fun a _ =>
      ((show Commute (P a) (Q b) from hPQ a b).smul_left _).smul_right _
  have hWO : Commute W O :=
    Commute.sum_right _ _ _ fun a _ => (show Commute W (P a) from hWP a).smul_right _
  have hWE : W * E = -(E * W) := L2' Q (fun b => ε (m + b)) m W hWQ
  obtain ⟨k1, k2⟩ := L3 O E W (m : ℂ) hO hE hOE.eq hWO.eq hWE hWW
  have hm' : ((m : ℂ) + (m : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    intro h
    have h' : ((m : ℝ) + (m : ℝ) : ℂ) = 0 := by exact_mod_cast h
    have : (m : ℝ) + (m : ℝ) = 0 := by exact_mod_cast h'
    linarith
  refine L1 _ ((m : ℂ) • 1 - O * E) ((m : ℂ) • 1 + O * E) W ((m : ℂ) + (m : ℂ)) hm' ?_ ?_ k2
  · rw [smul_mul_assoc, k1, smul_zero]
  · rw [add_smul]
    abel

lemma key (m : ℕ) (hm : 0 < m) : ∃ N, 0 < N ∧ ∃ M : Fin (m + m) → Matrix (Fin N) (Fin N) ℂ,
    (∀ i, (M i).IsHermitian) ∧ (∀ i, M i * M i = 1) ∧
    ∀ s : Fin (m + m) → Bool,
      N ≤ 2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (signedSum M s))) := by
  obtain ⟨n, hn, g, hg, ha⟩ := cliff (m + 1)
  let A : ℕ → Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
    fun j => if j < m then RL (g j) else RR (g (j - m))
  refine ⟨n * n, Nat.mul_pos hn hn, fun i => A i.val, ?_, ?_, ?_⟩
  · intro i
    show (A i.val).IsHermitian
    by_cases h : i.val < m
    · simp only [A, h, if_true]
      exact RL_herm _ (hg _ (by omega)).1
    · simp only [A, h, if_false]
      exact RR_herm _ (hg _ (by omega)).1
  · intro i
    show A i.val * A i.val = 1
    by_cases h : i.val < m
    · simp only [A, h, if_true]
      rw [RL_mul, (hg _ (by omega)).2, RL_one]
    · simp only [A, h, if_false]
      rw [RR_mul, (hg _ (by omega)).2, RR_one]
  · intro s
    let ε : ℕ → ℂ := fun j => if h : j < m + m then (if s ⟨j, h⟩ = true then 1 else -1) else 1
    have hε : ∀ j, ε j * ε j = 1 := by
      intro j
      simp only [ε]
      split_ifs <;> norm_num
    have hterm : ∀ i : Fin (m + m),
        (if s i = true then A i.val else -A i.val) = (fun j => ε j • A j) i.val := by
      intro i
      simp only [ε, i.isLt, dif_pos, Fin.eta]
      split_ifs <;> simp
    have hsum : signedSum (fun i : Fin (m + m) => A i.val) s =
        (Real.sqrt ((m + m : ℕ) : ℝ) : ℂ)⁻¹ •
          (∑ a ∈ range m, ε a • RL (g a) + ∑ b ∈ range m, ε (m + b) • RR (g b)) := by
      unfold signedSum
      congr 1
      rw [Finset.sum_congr rfl (fun i _ => hterm i),
        Fin.sum_univ_eq_sum_range (fun j => ε j • A j) (m + m), Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun a ha' => ?_
        have := Finset.mem_range.1 ha'
        simp only [A, this, if_true]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [A, Nat.not_lt.2 (Nat.le_add_right m b), if_false, Nat.add_sub_cancel_left]
    rw [hsum]
    refine absKey hm (fun a => RL (g a)) (fun b => RR (g b)) (RR (g m)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ε hε _
    · intro a h
      show RL (g a) * RL (g a) = 1
      rw [RL_mul, (hg a (by omega)).2, RL_one]
    · intro a h b h' hab
      show RL (g a) * RL (g b) = -(RL (g b) * RL (g a))
      rw [RL_mul, RL_mul, ha a (by omega) b (by omega) hab, RL_neg]
    · intro a h
      show RR (g a) * RR (g a) = 1
      rw [RR_mul, (hg a (by omega)).2, RR_one]
    · intro a h b h' hab
      show RR (g a) * RR (g b) = -(RR (g b) * RR (g a))
      rw [RR_mul, RR_mul, ha a (by omega) b (by omega) hab, RR_neg]
    · intro a b
      exact RL_RR _ _
    · intro a
      exact (RL_RR _ _).symm
    · intro b h
      show RR (g m) * RR (g b) = -(RR (g b) * RR (g m))
      rw [RR_mul, RR_mul, ha m (by omega) b (by omega) (by omega), RR_neg]
    · rw [RR_mul, (hg m (by omega)).2, RR_one]

lemma small_ge {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (hr : 0 < r) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' S)) ≤ smallCount S r := by
  unfold smallCount
  refine Submodule.finrank_mono ?_
  have h0 : ‖(0 : ℂ)‖ < r := by simpa using hr
  have := le_iSup (fun z : {w : ℂ // ‖w‖ < r} =>
    Module.End.eigenspace (Matrix.toLin' S) z.val) ⟨0, h0⟩
  rwa [Module.End.eigenspace_zero] at this

end OMA.P_mo_232216

open OMA.S_mo_232216 OMA.P_mo_232216 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := by
  intro H
  obtain ⟨δ', hδ', k₀, hk⟩ := H 1 one_pos (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N, hN, M, hH, hsq, hker⟩ := key (k₀ + 1) (Nat.succ_pos _)
  have hspec : ∀ i, ∀ z ∈ spectrum ℂ (M i), (1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
    intro i z hz
    have := spec hN (M i) (hsq i) z hz
    rw [this]
    exact ⟨le_rfl, le_rfl⟩
  have key2 := hk (k₀ + 1 + (k₀ + 1)) (by omega) (by omega) N hN M hH hspec
  have hempty : ({s : Fin (k₀ + 1 + (k₀ + 1)) → Bool |
      (smallCount (signedSum M s) δ' : ℝ) ≤ 1 / 4 * (N : ℝ)} :
        Set (Fin (k₀ + 1 + (k₀ + 1)) → Bool)) = ∅ := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 := hker s
    have h2 := small_ge (signedSum M s) δ' hδ'
    have h3 : (N : ℝ) ≤ 2 * (smallCount (signedSum M s) δ' : ℝ) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
    have h4 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [hempty, Set.ncard_empty] at key2
  have h5 : (0 : ℝ) < (2 : ℝ) ^ (k₀ + 1 + (k₀ + 1)) := by positivity
  norm_num at key2
  linarith
