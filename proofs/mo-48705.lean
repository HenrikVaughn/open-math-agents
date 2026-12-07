import OMAStatements.S_mo_48705
import Mathlib

namespace OMA.S_mo_48705

open Polynomial

private lemma irreducible_X6_add_2 :
    Irreducible ((X ^ 6 + C (0 : ZMod 7) * X + C (2 : ZMod 7)) : (ZMod 7)[X]) := by
  have h52 : (2 : ZMod 7) + 5 = 0 := by decide
  have h50 : (5 : ZMod 7) ≠ 0 := by decide
  have h51 : (5 : ZMod 7) ≠ 1 := by decide
  have h58 : (5 : ZMod 7) ^ 8 ≠ 1 := by decide
  have h557 : (5 : ZMod 7) ^ 57 ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hf_eq : (X ^ 6 + C (0 : ZMod 7) * X + C (2 : ZMod 7) : (ZMod 7)[X]) = X ^ 6 + C 2 := by
    simp
  rw [hf_eq]
  set f : (ZMod 7)[X] := X ^ 6 + C 2
  have hdeg : f.natDegree = 6 := by
    dsimp only [f]
    compute_degree!
  have hf_ne0 : f ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hf_not_unit : ¬ IsUnit f := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf_ne0, hdeg]
    decide
  rw [irreducible_iff]
  refine ⟨hf_not_unit, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hf_ne0 hab
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hf_ne0 hab
  have hdeg_add : a.natDegree + b.natDegree = 6 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra h
    have h0 : a.natDegree = 0 := by omega
    apply hboth.1
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, h0]
    rfl
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra h
    have h0 : b.natDegree = 0 := by omega
    apply hboth.2
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, h0]
    rfl
  have hex : ∃ g : (ZMod 7)[X], g ∣ f ∧ 1 ≤ g.natDegree ∧ g.natDegree ≤ 3 := by
    by_cases ha3 : a.natDegree ≤ 3
    · exact ⟨a, ⟨b, hab⟩, ha_pos, ha3⟩
    · exact ⟨b, ⟨a, by rw [mul_comm]; exact hab⟩, hb_pos, by omega⟩
  rcases hex with ⟨g, hgf, hg1, hg3⟩
  have hg0 : g ≠ 0 := by intro h; rw [h] at hg1; simp at hg1
  have hg_nu : ¬ IsUnit g := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0]
    intro h; have : g.natDegree = 0 := by exact_mod_cast h
    omega
  obtain ⟨h, hhirr, hhg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg0
  have hhf : h ∣ f := dvd_trans hhg hgf
  have hh0 : h ≠ 0 := hhirr.ne_zero
  have hh1 : 1 ≤ h.natDegree := by
    by_contra hlt
    have h0 : h.natDegree = 0 := by omega
    apply hhirr.not_isUnit
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hh0, h0]
    rfl
  have hh3 : h.natDegree ≤ 3 := le_trans (Polynomial.natDegree_le_of_dvd hhg hg0) hg3
  have : Fact (Irreducible h) := ⟨hhirr⟩
  let K := AdjoinRoot h
  let α : K := AdjoinRoot.root h
  have hα_root : Polynomial.aeval α f = 0 := by
    rcases hhf with ⟨q, hq⟩
    rw [hq, map_mul]
    have h0 : Polynomial.aeval (AdjoinRoot.root h) h = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [show α = AdjoinRoot.root h from rfl, h0, zero_mul]
  have hα6 : α ^ 6 = algebraMap (ZMod 7) K 5 := by
    dsimp only [f] at hα_root
    simp only [map_add, map_pow, aeval_X, aeval_C] at hα_root
    have hmap : algebraMap (ZMod 7) K 2 + algebraMap (ZMod 7) K 5 = 0 := by
      rw [← map_add, h52, map_zero]
    linear_combination hα_root - hmap
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hα6
    exact h50 ((algebraMap (ZMod 7) K).injective (by rw [map_zero]; exact hα6.symm))
  have : Module.Finite (ZMod 7) K := (AdjoinRoot.powerBasis hh0).finite
  have hfinrank : Module.finrank (ZMod 7) K = h.natDegree := by
    rw [(AdjoinRoot.powerBasis hh0).finrank, AdjoinRoot.powerBasis_dim]
  have : Finite K := Module.finite_of_finite (ZMod 7)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 7 ^ h.natDegree := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 7) (V := K)
    rw [ZMod.card, hfinrank] at h1
    exact h1
  have hα_pow : α ^ (7 ^ h.natDegree - 1) = 1 := by
    let u : Kˣ := Units.mk0 α hα_ne0
    have hu : u ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
    have hcard_u : Fintype.card Kˣ = 7 ^ h.natDegree - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_u] at hu
    exact congrArg Units.val hu
  have hcases : h.natDegree = 1 ∨ h.natDegree = 2 ∨ h.natDegree = 3 := by omega
  rcases hcases with hd | hd | hd
  · rw [hd] at hα_pow
    change α ^ 6 = 1 at hα_pow
    rw [hα6, ← map_one (algebraMap (ZMod 7) K)] at hα_pow
    exact h51 ((algebraMap (ZMod 7) K).injective hα_pow)
  · rw [hd] at hα_pow
    have h48 : 7 ^ 2 - 1 = 6 * 8 := by norm_num
    rw [h48, pow_mul, hα6, ← map_pow, ← map_one (algebraMap (ZMod 7) K)] at hα_pow
    exact h58 ((algebraMap (ZMod 7) K).injective hα_pow)
  · rw [hd] at hα_pow
    have h342 : 7 ^ 3 - 1 = 6 * 57 := by norm_num
    rw [h342, pow_mul, hα6, ← map_pow, ← map_one (algebraMap (ZMod 7) K)] at hα_pow
    exact h557 ((algebraMap (ZMod 7) K).injective hα_pow)

end OMA.S_mo_48705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := fun h =>
  h 0 2 OMA.S_mo_48705.irreducible_X6_add_2
