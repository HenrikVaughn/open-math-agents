import OMAStatements.S_mo_389251

namespace OMA.S_mo_389251_Proof

theorem aux : ∀ (n : ℕ) (a : ℕ → ℂ),
      let q := Complex.exp (Complex.I / 2)
      ∀ k < n,
        (∑ j ∈ Finset.range n, a j * Complex.exp (Complex.I * (k : ℂ)) ^ j) =
          (∑ j ∈ Finset.range n, (a j / q ^ (j ^ 2)) * q ^ ((k + j) ^ 2)) /
            q ^ (k ^ 2) := by
  intro n a q k _
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp (Complex.I * (k : ℂ)) = q ^ (2 * k) := by
    simp only [q, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [eq_div_iff (pow_ne_zero _ hq), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hexp, ← pow_mul]
  have h1 : (k + j) ^ 2 = j ^ 2 + (2 * k * j + k ^ 2) := by ring
  rw [h1, pow_add, pow_add]
  field_simp

end OMA.S_mo_389251_Proof

theorem OMA.solution : type_of% @OMA.S_mo_389251.main :=
  OMA.S_mo_389251_Proof.aux
