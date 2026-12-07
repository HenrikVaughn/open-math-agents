import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

/-!
# Step `CollatzConjecture.collatz_conjecture.R3.H2.R2.H1`

For every positive `a` not divisible by `3`, we construct an explicit predecessor `b ≡ 13 (mod 24)`
reaching `a` in `s ≤ 9` iterations of `collatzStep` via one odd step followed by `k ∈ {3, …, 8}`
halving steps, splitting on the six residue classes of `a` modulo `9` coprime to `3`.
-/

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H2.R2
-- Credit: @ApolloLaboratory

namespace CollatzR3H2R2H1Proof

open CollatzConjecture

private lemma collatzStep_even (m : ℕ) : collatzStep (2 * m) = m := by
  unfold collatzStep
  rw [if_pos ⟨m, by ring⟩]
  omega

private lemma collatzStep_odd (m : ℕ) : collatzStep (2 * m + 1) = 6 * m + 4 := by
  unfold collatzStep
  rw [if_neg (by rintro ⟨k, hk⟩; omega)]
  omega

private lemma collatzStep_pow_two_mul (k a : ℕ) : collatzStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring,
      collatzStep_even, ih]

private lemma odd_step_then_halve {a b k : ℕ} (hb : Odd b) (heq : 3 * b + 1 = 2 ^ k * a) :
    collatzStep^[k + 1] b = a := by
  obtain ⟨m, rfl⟩ := hb
  rw [Function.iterate_succ_apply, collatzStep_odd]
  have h1 : 6 * m + 4 = 2 ^ k * a := by omega
  rw [h1, collatzStep_pow_two_mul]

end CollatzR3H2R2H1Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a _ h3
  let q := a / 9
  have hdiv : 9 * q + a % 9 = a := Nat.div_add_mod a 9
  have hlt : a % 9 < 9 := Nat.mod_lt a (by decide)
  rcases (show a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 by omega) with
    hr | hr | hr | hr | hr | hr
  · refine ⟨768 * q + 85, 9, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 8) ⟨384 * q + 42, by omega⟩ (by omega)
  · refine ⟨384 * q + 85, 8, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 7) ⟨192 * q + 42, by omega⟩ (by omega)
  · refine ⟨192 * q + 85, 7, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 6) ⟨96 * q + 42, by omega⟩ (by omega)
  · refine ⟨24 * q + 13, 4, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 3) ⟨12 * q + 6, by omega⟩ (by omega)
  · refine ⟨48 * q + 37, 5, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 4) ⟨24 * q + 18, by omega⟩ (by omega)
  · refine ⟨96 * q + 85, 6, by omega, by decide, ?_⟩
    exact CollatzR3H2R2H1Proof.odd_step_then_halve (k := 5) ⟨48 * q + 42, by omega⟩ (by omega)
