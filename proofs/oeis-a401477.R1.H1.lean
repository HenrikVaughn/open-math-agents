import OMAReductions.R_oeis_a401477_R1
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

-- Credit: @ashikul

open Finset Polynomial
open scoped Pointwise

namespace OMA.A401477Local

/-- The nonzero fibers of the fifth-power map have at most five elements. -/
lemma five_fifths {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∃ a b c d e : ZMod p, a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 = t := by
  classical
  let A := (Finset.univ : Finset (ZMod p)).image (fun x => x ^ 5)
  have hz : (0 : ZMod p) ∈ A := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hA : A.Nonempty := ⟨0, hz⟩
  have cover : p - 1 ≤ 5 * (A.card - 1) := by
    have bound := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ZMod p => x ^ 5)
      (s := (Finset.univ : Finset (ZMod p)).erase 0) (t := A.erase 0)
      (fun x hx => Finset.mem_erase.mpr ⟨pow_ne_zero 5 (Finset.mem_erase.mp hx).1,
        Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩) 5
      (fun b _ => by
        have sub : (((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x => x ^ 5 = b))
            ⊆ (Polynomial.nthRoots 5 b).toFinset := by
          intro x hx
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide : 0 < 5)).mpr
            (Finset.mem_filter.mp hx).2)
        exact (Finset.card_le_card sub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 5 b)))
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_erase_of_mem hz, Finset.card_univ, ZMod.card] using bound
  have h2 := ZMod.cauchy_davenport (Fact.out : p.Prime) hA hA
  have h3 := ZMod.cauchy_davenport (Fact.out : p.Prime) (hA.add hA) hA
  have h4 := ZMod.cauchy_davenport (Fact.out : p.Prime) ((hA.add hA).add hA) hA
  have h5 := ZMod.cauchy_davenport (Fact.out : p.Prime) (((hA.add hA).add hA).add hA) hA
  have hfull : A + A + A + A + A = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    apply le_antisymm (Finset.card_le_univ _)
    rw [ZMod.card]
    have hpos := Finset.card_pos.mpr hA
    have hp := (Fact.out : p.Prime).pos
    omega
  have ht : t ∈ A + A + A + A + A := by rw [hfull]; exact Finset.mem_univ _
  obtain ⟨s4, hS4, e5, he5, rfl⟩ := Finset.mem_add.mp ht
  obtain ⟨s3, hS3, d5, hd5, rfl⟩ := Finset.mem_add.mp hS4
  obtain ⟨s2, hS2, c5, hc5, rfl⟩ := Finset.mem_add.mp hS3
  obtain ⟨a5, ha5, b5, hb5, rfl⟩ := Finset.mem_add.mp hS2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha5
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb5
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc5
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd5
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he5
  exact ⟨a, b, c, d, e, rfl⟩

/-- If 1 is a simple root of X^d + s - n modulo p, it lifts at every precision. -/
lemma lift_at_one {p : ℕ} [Fact p.Prime] {d s n : ℕ} (hc : p.Coprime d)
    (h : 1 + (s : ZMod p) = (n : ZMod p)) (k : ℕ) :
    ∃ x : ℕ, Nat.ModEq (p ^ k) (x ^ d + s) n := by
  let F : ℤ[X] := X ^ d + C (s : ℤ) - C (n : ℤ)
  have hdvd : (p : ℤ) ∣ 1 + (s : ℤ) - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr h
  have hsmall : ‖(((1 + (s : ℤ) - n : ℤ) : ℤ_[p]))‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mpr hdvd
  have hval : F.aeval (1 : ℤ_[p]) = ((1 + (s : ℤ) - n : ℤ) : ℤ_[p]) := by simp [F]
  have hder : F.derivative.aeval (1 : ℤ_[p]) = (d : ℤ_[p]) := by
    simp [F, Polynomial.derivative_X_pow]
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa only [hval, hder, PadicInt.norm_natCast_eq_one_iff.mpr hc, one_pow] using hsmall
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  have hz' : z ^ d + (s : ℤ_[p]) = (n : ℤ_[p]) :=
    sub_eq_zero.mp (by simpa [F] using hz)
  let u := PadicInt.toZModPow k z
  refine ⟨u.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simpa [u, ZMod.natCast_zmod_val] using congrArg (PadicInt.toZModPow k) hz'

/-- In the two exceptional characteristics, two further summands equal to zero or one suffice. -/
lemma small_residues {p : ℕ} (hp : p = 2 ∨ p = 3) (n : ZMod p) :
    ∃ b c : Fin 2, 1 + ((b.val : ZMod p) ^ 5 + (c.val : ZMod p) ^ 5) = n := by
  rcases hp with rfl | rfl
  · exact (by decide : ∀ n : ZMod 2, ∃ b c : Fin 2,
      1 + ((b.val : ZMod 2) ^ 5 + (c.val : ZMod 2) ^ 5) = n) n
  · exact (by decide : ∀ n : ZMod 3, ∃ b c : Fin 2,
      1 + ((b.val : ZMod 3) ^ 5 + (c.val : ZMod 3) ^ 5) = n) n

end OMA.A401477Local

theorem OMA.solution : OMA.R_oeis_a401477_R1.H1 := by
  intro n p hp k
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hs : p = 2 ∨ p = 3
  · obtain ⟨b, c, h⟩ := OMA.A401477Local.small_residues hs (n : ZMod p)
    have hc : p.Coprime 5 := by rcases hs with rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := OMA.A401477Local.lift_at_one (s := b.val ^ 5 + c.val ^ 5) hc
      (by simpa only [Nat.cast_add, Nat.cast_pow] using h) k
    exact ⟨x, b.val, c.val, 0, 0, 0, by simpa [add_assoc] using hx⟩
  · have hc : p.Coprime 6 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      change p ∣ 2 * 3 at hd
      rcases hp.dvd_mul.mp hd with h2 | h3
      · exact hs (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
      · exact hs (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3))
    obtain ⟨a, b, c, d, e, h⟩ := OMA.A401477Local.five_fifths ((n : ZMod p) - 1)
    let s := a.val ^ 5 + b.val ^ 5 + c.val ^ 5 + d.val ^ 5 + e.val ^ 5
    have hs0 : 1 + (s : ZMod p) = (n : ZMod p) := by
      simp only [s, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
      rw [h]
      abel
    obtain ⟨x, hx⟩ := OMA.A401477Local.lift_at_one hc hs0 k
    exact ⟨a.val, b.val, c.val, d.val, e.val, x, by simpa only [s, add_comm (x ^ 6)] using hx⟩
