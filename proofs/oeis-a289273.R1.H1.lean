import OMAReductions.R_oeis_a289273_R1
import Mathlib

-- Step oeis-a289273.R1.H1: hypothesis H1 of reduction oeis-a289273.R1

/-!
A242410 is strictly increasing. By induction `seqList n` has length `n`, is strictly
increasing and starts with `1`. Each new term is the `sInf` of a set of numbers above the
last term, and this set is nonempty: a prime `p` larger than the last term is in it, because
every modulus is an earlier term with index at least `2`, hence lies strictly between `1`
and `p`, so it cannot divide `p`.
-/

namespace O10A289273
open OMA.S_oeis_a289273

lemma lastD (l : List ℕ) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

lemma lt_of_pw {l : List ℕ} (hpw : l.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : l.getD i 0 < l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

lemma le_of_pw {l : List ℕ} (hpw : l.Pairwise (· < ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : l.getD i 0 ≤ l.getD j 0 := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact (lt_of_pw hpw h hj).le

lemma step (n : ℕ) (hn : 1 ≤ n) (hlen : (seqList n).length = n)
    (hpw : (seqList n).Pairwise (· < ·)) (hhead : (seqList n).getD 0 0 = 1) :
    ∃ m, seqList (n + 1) = seqList n ++ [m] ∧ (seqList n).getLastD 0 < m := by
  set S := {m : ℕ | (seqList n).getLastD 0 < m ∧
      ∀ d ∈ Nat.divisors (n + 1), d ≠ 1 → d ≠ n + 1 →
        ¬ ((seqList n).getD (d - 1) 0 ∣ m)} with hSdef
  have heq : seqList (n + 1) = seqList n ++ [sInf S] := by
    rw [seqList, if_neg (by omega)]
  refine ⟨sInf S, heq, ?_⟩
  set L := (seqList n).getLastD 0 with hL
  have hL' : L = (seqList n).getD (n - 1) 0 := by rw [hL, lastD, hlen]
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (L + 1)
  have hpS : p ∈ S := by
    refine ⟨by omega, fun d hd hd1 hdn hdiv => ?_⟩
    rw [Nat.mem_divisors] at hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    have hdle : d ≤ n + 1 := Nat.le_of_dvd (by omega) hd.1
    have h1 : 1 < (seqList n).getD (d - 1) 0 := by
      have := lt_of_pw hpw (i := 0) (j := d - 1) (by omega) (by omega)
      omega
    have h2 : (seqList n).getD (d - 1) 0 ≤ L := by
      rw [hL']; exact le_of_pw hpw (by omega) (by omega)
    rcases hp.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega
  exact (Nat.sInf_mem ⟨p, hpS⟩).1

theorem inv : ∀ n, (seqList n).length = n ∧ (seqList n).Pairwise (· < ·) ∧
    (1 ≤ n → (seqList n).getD 0 0 = 1) := by
  intro n
  induction n with
  | zero => simp [seqList]
  | succ n ih =>
    obtain ⟨hlen, hpw, hhead⟩ := ih
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [seqList]
    · obtain ⟨m, heq, hm⟩ := step n hn hlen hpw (hhead hn)
      rw [heq]
      refine ⟨by simp [hlen], ?_, fun _ => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, by simp, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have : (seqList n)[i] ≤ (seqList n).getLastD 0 := by
          rw [lastD, ← List.getD_eq_getElem _ 0 hi]
          exact le_of_pw hpw (by omega) (by omega)
        omega
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hhead hn

end O10A289273

theorem OMA.solution : OMA.R_oeis_a289273_R1.H1 := by
  unfold OMA.R_oeis_a289273_R1.H1
  intro n hn
  obtain ⟨hlen, hpw, hhead⟩ := O10A289273.inv n
  obtain ⟨m, heq, hm⟩ := O10A289273.step n hn hlen hpw (hhead hn)
  have h1 : OMA.S_oeis_a289273.a n = (OMA.S_oeis_a289273.seqList n).getLastD 0 := by
    rw [O10A289273.lastD, hlen]; rfl
  have h2 : OMA.S_oeis_a289273.a (n + 1) = m := by
    show (OMA.S_oeis_a289273.seqList (n + 1)).getD (n + 1 - 1) 0 = m
    rw [heq, show n + 1 - 1 = n by omega, List.getD_append_right _ _ _ _ (by omega), hlen]
    simp
  rw [h1, h2]; exact hm
