import OMAReductions.R_oeis_a384955_R1_H1_R1
import Mathlib

theorem a384955h4_digit (d : ℕ) (hd : d < 10) :
    2 * (if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1) + (Nat.digits 5 d).sum ≤
      4 * (Nat.digits 2 d).sum := by
  interval_cases d <;> simp

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1.H4 := by
  intro ds hds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    have hd : d < 10 := hds d (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))
    have key := a384955h4_digit d hd
    omega
