import OMAStatements.S_mo_190705
import Mathlib

/-!
# Proof of MO 190705: Approximating split torus-by-finite extensions by nested finite subgroups

For any `d : ℕ`, finite group `F`, and action `φ : F →* MulAut (Torus d)` on the abelian group
`Torus d = Multiplicative (Fin d → AddCircle (1 : ℝ))`, we take the `n`-th subgroup
`H n := {g : SemidirectProduct (Torus d) F φ | g.left ^ (2 ^ n) = 1}`.

Because the `2^n`-torsion subgroup `T_n = {t : Torus d | t ^ (2^n) = 1}` is characteristic in
the abelian group `Torus d`, it is preserved by every (not necessarily continuous) group
automorphism `φ f`, so `H n` is indeed a subgroup isomorphic to `T_n ⋊ F`.
- `H` is monotone since `2^m ∣ 2^n` for `m ≤ n`.
- `H n` is finite since each coordinate of `T_n` consists of the `2^n` rational points
  `k / 2^n (mod 1)` for `k : Fin (2^n)`.
- For every `ε > 0`, picking `N` with `1 / 2^N < ε` and rounding each coordinate `r_i ∈ ℝ` of
  `g.left` to `⌊2^n r_i⌋ / 2^n` yields `h ∈ H n` with `h.right = g.right` and
  `dist (toAdd h.left) (toAdd g.left) < 1 / 2^n ≤ 1 / 2^N < ε` in the product (`sup`) metric.
-/

open OMA.S_mo_190705

namespace Mo190705Proof

/-- A `2^n`-torsion element of `AddCircle (1 : ℝ)` is represented by `k / 2^n` for some `k < 2^n`. -/
private lemma addCircle_two_pow_torsion_mem_range (n : ℕ) (t : AddCircle (1 : ℝ))
    (ht : (2 ^ n) • t = 0) :
    ∃ k : Fin (2 ^ n), ((k.1 : ℝ) / (2 ^ n : ℝ) : AddCircle (1 : ℝ)) = t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    set K : ℕ := 2 ^ n
    have hpow_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hpow_int_pos : (0 : ℤ) < (K : ℤ) := by positivity
    have hmk : (((K • x : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [K, ← QuotientAddGroup.mk_nsmul] using ht
    rw [AddCircle.coe_eq_zero_iff] at hmk
    obtain ⟨m, hm⟩ := hmk
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    let q : ℤ := m / (K : ℤ)
    let r : ℤ := m % (K : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg m hpow_int_pos.ne'
    have hr_lt : r < (K : ℤ) := Int.emod_lt_of_pos m hpow_int_pos
    have hdiv : (K : ℤ) * q + r = m := Int.mul_ediv_add_emod m (K : ℤ)
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-q, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hr_nn
    have hdivR : (K : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) := by
      exact_mod_cast hdiv
    have hK_eq : ((2 ^ n : ℝ)) = (K : ℝ) := by simp [K]
    rw [hr_cast, hK_eq]
    field_simp [hpow_pos.ne']
    linarith

/-- The `2^n`-torsion subgroup of `AddCircle (1 : ℝ)` is finite. -/
private lemma finite_addCircle_torsion (n : ℕ) :
    Finite {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0} := by
  let S : Set (AddCircle (1 : ℝ)) :=
    Set.range (fun k : Fin (2 ^ n) => ((k.1 : ℝ) / (2 ^ n : ℝ) : AddCircle (1 : ℝ)))
  have hS : S.Finite := Set.finite_range _
  have hsub : {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0} ⊆ S :=
    fun t ht => addCircle_two_pow_torsion_mem_range n t ht
  exact (hS.subset hsub).to_subtype

/-- The nested finite subgroup `H n = {g | g.left ^ (2^n) = 1}` of `Torus d ⋊[φ] F`. -/
private def torsionSubgroup (d : ℕ) (F : Type) [Group F] (φ : F →* MulAut (Torus d))
    (n : ℕ) : Subgroup (SemidirectProduct (Torus d) F φ) where
  carrier := {g | g.left ^ (2 ^ n) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a.left * φ a.right b.left) ^ (2 ^ n) = 1
    rw [mul_pow, ha, one_mul, ← map_pow, hb, map_one]
  inv_mem' := by
    intro a ha
    change (φ a.right⁻¹ a.left⁻¹) ^ (2 ^ n) = 1
    rw [← map_pow, inv_pow, ha, inv_one, map_one]

end Mo190705Proof

theorem OMA.solution : type_of% @OMA.S_mo_190705.main := by
  intro d F _ _ φ
  refine ⟨Mo190705Proof.torsionSubgroup d F φ, ?_, ?_, ?_⟩
  · -- Monotonicity: if m ≤ n then 2^m ∣ 2^n.
    intro m n hmn g hg
    change g.left ^ (2 ^ n) = 1
    have hhg : g.left ^ (2 ^ m) = 1 := hg
    have hexp : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [hexp, pow_mul, hhg, one_pow]
  · -- Finiteness of H n.
    intro n
    have : Finite {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0} :=
      Mo190705Proof.finite_addCircle_torsion n
    let enc : Mo190705Proof.torsionSubgroup d F φ n →
        (Fin d → {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0}) × F :=
      fun h =>
        (fun i => ⟨Multiplicative.toAdd h.1.left i, by
          have hl : h.1.left ^ (2 ^ n) = 1 := h.2
          have hadd : (2 ^ n) • Multiplicative.toAdd h.1.left = 0 := by
            simpa [toAdd_pow] using congr_arg Multiplicative.toAdd hl
          exact congr_fun hadd i⟩,
         h.1.right)
    refine Finite.of_injective enc ?_
    intro h₁ h₂ heq
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext i
      exact congr_arg Subtype.val (congr_fun (congr_arg Prod.fst heq) i)
    · exact congr_arg Prod.snd heq
  · -- Density in the product metric with exact matching finite coordinate.
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn g => ?_⟩
    have hpow_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    let r : Fin d → ℝ := fun i => Quotient.out (Multiplicative.toAdd g.left i)
    have hr_mk : ∀ i, (r i : AddCircle (1 : ℝ)) = Multiplicative.toAdd g.left i :=
      fun i => Quotient.out_eq (Multiplicative.toAdd g.left i)
    let a : Fin d → AddCircle (1 : ℝ) :=
      fun i => (((⌊(2 ^ n : ℝ) * r i⌋ : ℤ) : ℝ) / (2 ^ n : ℝ) : AddCircle (1 : ℝ))
    let hval : SemidirectProduct (Torus d) F φ :=
      SemidirectProduct.mk (Multiplicative.ofAdd a) g.right
    have hh_mem : hval ∈ Mo190705Proof.torsionSubgroup d F φ n := by
      change (Multiplicative.ofAdd a) ^ (2 ^ n) = 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
      ext i
      simp only [Pi.smul_apply, Pi.zero_apply, a, ← QuotientAddGroup.mk_nsmul,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ hpow_pos.ne', AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(2 ^ n : ℝ) * r i⌋, by simp⟩
    refine ⟨⟨hval, hh_mem⟩, rfl, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    change dist (a i) (Multiplicative.toAdd g.left i) < ε
    rw [← hr_mk i]
    have h1 : (⌊(2 ^ n : ℝ) * r i⌋ : ℝ) ≤ (2 ^ n : ℝ) * r i := Int.floor_le _
    have h2 : (2 ^ n : ℝ) * r i < (⌊(2 ^ n : ℝ) * r i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |((⌊(2 ^ n : ℝ) * r i⌋ : ℝ) / (2 ^ n : ℝ)) - r i| < 1 / (2 ^ n : ℝ) := by
      rw [abs_lt]
      constructor
      · rw [neg_lt, lt_div_iff₀ hpow_pos]; field_simp [hpow_pos.ne']; linarith
      · rw [lt_div_iff₀ hpow_pos]; field_simp [hpow_pos.ne']; linarith
    have hpow_le : ((N : ℝ) + 1) ≤ (2 ^ n : ℝ) := by
      have hnat : N + 1 ≤ 2 ^ n := by
        calc N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast hnat
    have hdiv_le : 1 / (2 ^ n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow_le
    calc dist (a i) (r i : AddCircle (1 : ℝ))
        ≤ |((⌊(2 ^ n : ℝ) * r i⌋ : ℝ) / (2 ^ n : ℝ)) - r i| := by
          change dist (QuotientAddGroup.mk _) (QuotientAddGroup.mk _) ≤ _
          rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← Real.norm_eq_abs]
          exact QuotientAddGroup.norm_mk_le_norm
      _ < 1 / (2 ^ n : ℝ) := habs
      _ ≤ 1 / ((N : ℝ) + 1) := hdiv_le
      _ < ε := hN
