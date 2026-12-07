import OMAStatements.S_mo_218280

/-!
# Proof of OMA.S_mo_218280.main

Extends any metric `ρ : LevelDistance` on equal-semilength Dyck words to a metric `d` on all
`DyckWord`s via `d x y = A x + A y` whenever `x.semilength ≠ y.semilength`, where
`A w = (diam w.semilength + 1) / 2 + 1 / (4 * (depth w + 1))` and `diam n` bounds `ρ.dist` on
level `n`.
-/

namespace OMA.Proof_mo_218280

open OMA.S_mo_218280

private lemma dyckWord_toList_injective : Function.Injective DyckWord.toList := by
  intro a b h
  cases a; cases b
  simp only at h
  subst h
  rfl

private lemma list_bool_le_finite (m : ℕ) : Finite { l : List Bool // l.length ≤ m } := by
  induction m with
  | zero =>
    refine Finite.of_equiv Unit ?_
    exact
      { toFun := fun _ => ⟨[], Nat.zero_le 0⟩
        invFun := fun _ => ()
        left_inv := fun ⟨⟩ => rfl
        right_inv := fun ⟨l, hl⟩ => by
          cases l with
          | nil => rfl
          | cons _ _ => simp at hl }
  | succ m ih =>
    let _ := ih
    refine Finite.of_equiv (Unit ⊕ (Bool × { l : List Bool // l.length ≤ m })) ?_
    exact
      { toFun := fun s => match s with
          | Sum.inl _ => ⟨[], Nat.zero_le _⟩
          | Sum.inr ⟨b, ⟨l, hl⟩⟩ => ⟨b :: l, Nat.succ_le_succ hl⟩
        invFun := fun ⟨l, hl⟩ => match l, hl with
          | [], _ => Sum.inl ()
          | b :: t, hl => Sum.inr ⟨b, ⟨t, Nat.le_of_succ_le_succ hl⟩⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨b, ⟨l, hl⟩⟩ <;> rfl
        right_inv := fun ⟨l, hl⟩ => by
          cases l <;> rfl }

private lemma dyckStep_decide_inj :
    Function.Injective (fun s : DyckStep => decide (s = DyckStep.U)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private lemma dyckStep_list_length (l : List DyckStep) :
    l.length = l.count DyckStep.U + l.count DyckStep.D := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x <;> simp [ih] <;> omega

private lemma finite_semilength (n : ℕ) : Set.Finite { w : DyckWord | w.semilength = n } := by
  have hle : ∀ w : DyckWord, w.semilength = n →
      (w.toList.map (fun s => decide (s = DyckStep.U))).length ≤ 2 * n := by
    intro w hw
    rw [List.length_map]
    have hlen := dyckStep_list_length w.toList
    have hUD := w.count_U_eq_count_D
    have hU : w.toList.count DyckStep.U = n := hw
    omega
  let f : { w : DyckWord // w.semilength = n } → { l : List Bool // l.length ≤ 2 * n } :=
    fun ⟨w, hw⟩ => ⟨w.toList.map (fun s => decide (s = DyckStep.U)), hle w hw⟩
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hmap : a.toList.map (fun s => decide (s = DyckStep.U)) =
        b.toList.map (fun s => decide (s = DyckStep.U)) := congrArg Subtype.val hab
    exact Subtype.ext (dyckWord_toList_injective (List.map_injective_iff.mpr dyckStep_decide_inj hmap))
  have : Finite { l : List Bool // l.length ≤ 2 * n } := list_bool_le_finite (2 * n)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

private theorem main_proof : ∀ ρ : LevelDistance, ∃ d : DyckWord → DyckWord → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, x.semilength = y.semilength → d x y = ρ.dist x y) ∧
    (∀ x y z, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → d x y < d x z) ∧
    d singlePair nestedTriple < d singlePair flatTriple := by
  intro ρ
  let DSet (n : ℕ) : Set ℕ :=
    { k : ℕ | ∃ u v : DyckWord, u.semilength = n ∧ v.semilength = n ∧ ρ.dist u v = k }
  have hDSet_bdd (n : ℕ) : BddAbove (DSet n) := by
    have hprod : ({ u : DyckWord | u.semilength = n } ×ˢ
        { v : DyckWord | v.semilength = n }).Finite :=
      (finite_semilength n).prod (finite_semilength n)
    have himg : ((fun p : DyckWord × DyckWord => ρ.dist p.1 p.2) ''
        ({ u : DyckWord | u.semilength = n } ×ˢ { v : DyckWord | v.semilength = n })).Finite :=
      hprod.image _
    have heq : DSet n = (fun p : DyckWord × DyckWord => ρ.dist p.1 p.2) ''
        ({ u : DyckWord | u.semilength = n } ×ˢ { v : DyckWord | v.semilength = n }) := by
      ext k
      simp [DSet]
    rw [heq]
    exact himg.bddAbove
  let diam (n : ℕ) : ℕ := sSup (DSet n)
  have hdiam_le (n : ℕ) {u v : DyckWord} (hu : u.semilength = n) (hv : v.semilength = n) :
      ρ.dist u v ≤ diam n :=
    le_csSup (hDSet_bdd n) ⟨u, v, hu, hv, rfl⟩
  let A (w : DyckWord) : ℝ :=
    ((diam w.semilength : ℝ) + 1) / 2 + 1 / (4 * ((depth w : ℝ) + 1))
  let d (x y : DyckWord) : ℝ :=
    if x.semilength = y.semilength then (ρ.dist x y : ℝ) else A x + A y
  have hA_gt (w : DyckWord) : (diam w.semilength : ℝ) / 2 < A w := by
    dsimp [A]
    have hpos : (0 : ℝ) < 1 / (4 * ((depth w : ℝ) + 1)) := by positivity
    linarith
  have hA_ge_half (w : DyckWord) : (1 / 2 : ℝ) ≤ A w := by
    dsimp [A]
    have h1 : (0 : ℝ) ≤ (diam w.semilength : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < 1 / (4 * ((depth w : ℝ) + 1)) := by positivity
    linarith
  have hA_pos (w : DyckWord) : 0 < A w := by linarith [hA_ge_half w]
  have hA_step {u v : DyckWord} (huv : u.semilength = v.semilength) :
      A u ≤ (ρ.dist u v : ℝ) + A v := by
    by_cases heq : u = v
    · subst heq
      rw [ρ.self]
      simp
    · have hne0 : ρ.dist u v ≠ 0 := fun h0 => heq (ρ.eq_of_zero u v huv h0)
      have h1le : (1 : ℝ) ≤ (ρ.dist u v : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne0
      have hdiff : A u - A v < 1 := by
        dsimp [A]
        rw [huv]
        have hu1 : (1 : ℝ) / (4 * ((depth u : ℝ) + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ depth u := Nat.cast_nonneg _
          nlinarith
        have hv1 : (0 : ℝ) < 1 / (4 * ((depth v : ℝ) + 1)) := by positivity
        linarith
      linarith
  have hnonneg : ∀ x y, 0 ≤ d x y := by
    intro x y
    dsimp [d]
    split_ifs
    · exact Nat.cast_nonneg _
    · linarith [hA_pos x, hA_pos y]
  have hzero : ∀ x y, d x y = 0 ↔ x = y := by
    intro x y
    dsimp [d]
    split_ifs with h
    · constructor
      · intro h0
        have : ρ.dist x y = 0 := by exact_mod_cast h0
        exact ρ.eq_of_zero x y h this
      · rintro rfl
        simp [ρ.self]
    · constructor
      · intro h0
        exfalso
        linarith [hA_pos x, hA_pos y]
      · rintro rfl
        exact absurd rfl h
  have hsymm : ∀ x y, d x y = d y x := by
    intro x y
    dsimp [d]
    split_ifs with h1 h2 h2
    · rw [ρ.symm x y h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  have htri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    dsimp [d]
    by_cases hxz : x.semilength = z.semilength
    · rw [if_pos hxz]
      by_cases hxy : x.semilength = y.semilength
      · have hyz : y.semilength = z.semilength := hxy.symm.trans hxz
        rw [if_pos hxy, if_pos hyz]
        exact_mod_cast ρ.triangle x y z hxy hyz
      · have hyz : y.semilength ≠ z.semilength := fun h => hxy (hxz.trans h.symm)
        rw [if_neg hxy, if_neg hyz]
        have hbd : (ρ.dist x z : ℝ) ≤ (diam x.semilength : ℝ) := by
          exact_mod_cast hdiam_le x.semilength rfl hxz.symm
        have hAx := hA_gt x
        have hAz := hA_gt z
        rw [← hxz] at hAz
        linarith [hA_pos y]
    · rw [if_neg hxz]
      by_cases hxy : x.semilength = y.semilength
      · have hyz : y.semilength ≠ z.semilength := fun h => hxz (hxy.trans h)
        rw [if_pos hxy, if_neg hyz]
        linarith [hA_step hxy]
      · by_cases hyz : y.semilength = z.semilength
        · rw [if_neg hxy, if_pos hyz]
          have hstep : A z ≤ (ρ.dist y z : ℝ) + A y := by
            rw [ρ.symm y z hyz]
            exact hA_step hyz.symm
          linarith
        · rw [if_neg hxy, if_neg hyz]
          linarith [hA_pos y]
  have hlevel : ∀ x y, x.semilength = y.semilength → d x y = ρ.dist x y := by
    intro x y h
    dsimp [d]
    rw [if_pos h]
  have hdepth : ∀ x y z, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → d x y < d x z := by
    intro x y z hxy hyz hlt
    have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
    dsimp [d]
    rw [if_neg hxy, if_neg hxz]
    dsimp [A]
    rw [hyz]
    have hden : 4 * ((depth z : ℝ) + 1) < 4 * ((depth y : ℝ) + 1) := by
      have : (depth z : ℝ) < (depth y : ℝ) := by exact_mod_cast hlt
      linarith
    have hdiv : 1 / (4 * ((depth y : ℝ) + 1)) < 1 / (4 * ((depth z : ℝ) + 1)) :=
      one_div_lt_one_div_of_lt (by positivity) hden
    linarith
  have hex : d singlePair nestedTriple < d singlePair flatTriple := by
    have hs1 : singlePair.semilength = 1 := by decide
    have hs2 : nestedTriple.semilength = 3 := by decide
    have hs3 : flatTriple.semilength = 3 := by decide
    have hd2 : depth nestedTriple = 2 := by decide
    have hd3 : depth flatTriple = 1 := by decide
    exact hdepth singlePair nestedTriple flatTriple (by omega) (by omega) (by omega)
  exact ⟨d, hnonneg, hzero, hsymm, htri, hlevel, hdepth, hex⟩

end OMA.Proof_mo_218280

open OMA.Proof_mo_218280 in
theorem OMA.solution : type_of% @OMA.S_mo_218280.main := main_proof
