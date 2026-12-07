import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1
import Mathlib

/-!
Step CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction
CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R1.

If every positive multiple `56973301988652 * k` has another number with the same totient, then
every positive `n` divisible by `108`, `49`, `1849`, `361` and `16129` satisfies
`CarmichaelTotientFor n`.

Proof. The five moduli are pairwise coprime, so their product `56973301988652` divides `n`.
Write `n = 56973301988652 * k`; `n > 0` forces `k ≥ 1`, and the hypothesis at `k` gives the
required `m ≠ n` with `φ m = φ n`.
-/

theorem OMA.solution :
    OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1.H1 := by
  intro h n hn h108 h49 h1849 h361 h16129
  have a : 108 * 49 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h108 h49
  have b : 108 * 49 * 1849 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a h1849
  have c : 108 * 49 * 1849 * 361 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) b h361
  have d : 108 * 49 * 1849 * 361 * 16129 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) c h16129
  have e : (108 * 49 * 1849 * 361 * 16129 : ℕ) = 56973301988652 := by norm_num
  rw [e] at d
  obtain ⟨k, rfl⟩ := d
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hn
    · exact h0
  obtain ⟨m, hm, hφ⟩ := h k hk
  unfold CarmichaelTotient.CarmichaelTotientFor
  exact ⟨m, hm, hφ⟩
