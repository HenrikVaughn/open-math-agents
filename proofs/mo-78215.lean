import OMAStatements.S_mo_78215
import Mathlib

open OMA.S_mo_78215

private lemma primeFactors_eq_of_prod_pow {n : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hprod : n = ∏ p ∈ S, p ^ e p)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hpos : ∀ p ∈ S, 0 < e p) :
    n.primeFactors = S := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    rw [hprod] at hdvd
    obtain ⟨q, hqS, hdvdq⟩ := (hp.prime.dvd_finset_prod_iff _).mp hdvd
    have hdvd' : p ∣ q := hp.dvd_of_dvd_pow hdvdq
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hprime q hqS)).mp hdvd']
  · intro hpS
    refine ⟨hprime p hpS, ?_, ?_⟩
    · rw [hprod]
      exact dvd_trans (dvd_pow_self p (hpos p hpS).ne') (Finset.dvd_prod_of_mem _ hpS)
    · rw [hprod]
      exact Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hprime q hq).ne_zero

private lemma primeFactors_eq_of_prod {n : ℕ} {S : Finset ℕ}
    (hprod : n = ∏ p ∈ S, p)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    n.primeFactors = S :=
  primeFactors_eq_of_prod_pow (e := fun _ => 1) (by simpa using hprod) hprime (fun _ _ => Nat.one_pos)

theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stepMinus
    have hprod : (∏ p ∈ ({5, 7} : Finset ℕ), p) - 1 = 34 := by decide
    rw [hprod]
    have hpf : Nat.primeFactors 34 = {2, 17} :=
      primeFactors_eq_of_prod (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    rw [hpf]
    decide
  · unfold stepMinus
    have hprod : (∏ p ∈ ({2, 5, 7, 17} : Finset ℕ), p) - 1 = 1189 := by decide
    rw [hprod]
    have hpf : Nat.primeFactors 1189 = {29, 41} :=
      primeFactors_eq_of_prod (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    rw [hpf]
    decide
  · unfold stepMinus
    have hprod : (∏ p ∈ ({5, 11} : Finset ℕ), p) - 1 = 54 := by decide
    rw [hprod]
    have hpf : Nat.primeFactors 54 = {2, 3} :=
      primeFactors_eq_of_prod_pow (e := fun p => if p = 2 then 1 else 3) (by decide)
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    rw [hpf]
    decide
  · unfold stepMinus
    have hprod : (∏ p ∈ ({2, 3, 5, 11} : Finset ℕ), p) - 1 = 329 := by decide
    rw [hprod]
    have hpf : Nat.primeFactors 329 = {7, 47} :=
      primeFactors_eq_of_prod (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    rw [hpf]
    decide
  · unfold stepMinus
    have hprod : (∏ p ∈ ({2, 3, 5, 7, 11, 47} : Finset ℕ), p) - 1 = 108569 := by decide
    rw [hprod]
    have hpf : Nat.primeFactors 108569 = {151, 719} :=
      primeFactors_eq_of_prod (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    rw [hpf]
    decide
  · intro heq
    have h67 : 67 ∈ stepMinus {2, 3, 5, 7, 11, 47, 151, 719} := by
      rw [heq]; decide
    unfold stepMinus at h67
    rw [Finset.mem_union] at h67
    rcases h67 with h1 | h2
    · exact absurd h1 (by decide)
    · have hdvd : 67 ∣ (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1 :=
        (Nat.mem_primeFactors.mp h2).2.1
      have hval : (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1 = 11787336329 := by
        norm_num
      rw [hval] at hdvd
      norm_num at hdvd
  · unfold stepPlus
    have hprod : (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) + 1 = 11787336331 := by
      norm_num
    rw [hprod]
    have hpf : Nat.primeFactors 11787336331 = {67, 79, 1249, 1783} :=
      primeFactors_eq_of_prod (by norm_num)
        (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
    rw [hpf]
    decide
