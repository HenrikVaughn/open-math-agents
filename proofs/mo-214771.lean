import OMAStatements.S_mo_214771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  simp only []
  have hp : (Finset.Icc 1 n).product (Finset.Icc 1 n) = Finset.Icc 1 n ×ˢ Finset.Icc 1 n := rfl
  rw [hp]
  have hsub : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => Nat.lcm ab.1 ab.2)
      ⊆ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => ab.1 * ab.2) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists] at hx ⊢
    obtain ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ := hx
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha1
    have hgb : Nat.gcd a b ≤ b := Nat.gcd_le_right _ hb1
    refine ⟨a, b / Nat.gcd a b, ⟨⟨ha1, ha2⟩, ⟨Nat.div_pos hgb hg, le_trans (Nat.div_le_self _ _) hb2⟩⟩, ?_⟩
    rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨n * n, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    exact ⟨n, n, ⟨⟨by omega, le_refl _⟩, ⟨by omega, le_refl _⟩⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists, not_exists, not_and]
    rintro a b ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ h
    have hle : Nat.lcm a b ≤ a * b :=
      Nat.le_of_dvd (Nat.mul_pos ha1 hb1) (Nat.lcm_dvd_mul a b)
    have hab : a * b ≤ n * n := Nat.mul_le_mul ha2 hb2
    have heq : a * b = n * n := by omega
    have ha : a = n := by
      by_contra hne
      have : a < n := lt_of_le_of_ne ha2 hne
      have : a * b < n * n := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this hb1) (Nat.mul_le_mul_left n hb2)
      omega
    have hb : b = n := by
      by_contra hne
      have : b < n := lt_of_le_of_ne hb2 hne
      have : a * b < a * n := Nat.mul_lt_mul_of_pos_left this ha1
      rw [ha] at this heq
      omega
    rw [ha, hb, Nat.lcm_self] at h
    have : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
