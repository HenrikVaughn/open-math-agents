import OMAStatements.S_mo_265148
import Mathlib

namespace MO265148Disproof

open Cardinal Ordinal Set OMA.S_mo_265148
open scoped Cardinal

/-! ### 1. Cardinal setup: `c1 = 2^ℵ₀`, `c2 = 2^c1`, `c3 = 2^c2`, `μ = (c3)⁺` -/

noncomputable def c1 : Cardinal.{0} := (2 : Cardinal.{0}) ^ ℵ₀
noncomputable def c2 : Cardinal.{0} := (2 : Cardinal.{0}) ^ c1
noncomputable def c3 : Cardinal.{0} := (2 : Cardinal.{0}) ^ c2
noncomputable def μ0 : Cardinal.{0} := Order.succ c3

theorem aleph0_lt_c1 : ℵ₀ < c1 := Cardinal.cantor ℵ₀
theorem c1_lt_c2 : c1 < c2 := Cardinal.cantor c1
theorem c2_lt_c3 : c2 < c3 := Cardinal.cantor c2
theorem c3_lt_mu0 : c3 < μ0 := Order.lt_succ c3
theorem aleph0_le_c1 : ℵ₀ ≤ c1 := aleph0_lt_c1.le
theorem aleph0_le_c2 : ℵ₀ ≤ c2 := (aleph0_lt_c1.trans c1_lt_c2).le
theorem aleph0_le_c3 : ℵ₀ ≤ c3 := (aleph0_le_c2.trans_lt c2_lt_c3).le
theorem aleph0_lt_mu0 : ℵ₀ < μ0 := aleph0_le_c3.trans_lt c3_lt_mu0

theorem mk_points (κ : Cardinal.{0}) : #(Points κ) = κ := by
  simp [Points]

theorem mk_lex_bool (X : Type) : #(Lex (X → Bool)) = (2 : Cardinal.{0}) ^ #X := by
  change #(X → Bool) = _
  simp

/-! ### 2. Erdős–Rado stepping-up counterexample: `¬ Arrow μ0 ℵ₀ 4 c1` -/

section SteppingUp

noncomputable def firstDiff {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {f g : Lex (X → Bool)} (h : f ≠ g) : X :=
  WellFounded.min (IsWellFounded.wf (r := ((· < ·) : X → X → Prop)))
    {x : X | ofLex f x ≠ ofLex g x}
    (by
      by_contra hem
      apply h
      apply (ofLex).injective
      ext x
      exact of_not_not fun hne => hem ⟨x, hne⟩)

theorem firstDiff_lt_vals {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {f g : Lex (X → Bool)} (h : f < g) :
    ofLex f (firstDiff h.ne) = false ∧ ofLex g (firstDiff h.ne) = true := by
  have hfg : f ≠ g := h.ne
  set d := firstDiff hfg
  rcases h with ⟨x₀, hprev, hlt⟩
  have hwf := IsWellFounded.wf (r := ((· < ·) : X → X → Prop))
  have hmem : ofLex f d ≠ ofLex g d :=
    WellFounded.min_mem hwf {x : X | ofLex f x ≠ ofLex g x} _
  have hle : d ≤ x₀ := not_lt.mp fun hgt =>
    WellFounded.not_lt_min hwf {x : X | ofLex f x ≠ ofLex g x} (ne_of_lt hlt) hgt
  have heq : d = x₀ := le_antisymm hle (not_lt.mp fun hlt' => hmem (hprev d hlt'))
  have hlt' : ofLex f d < ofLex g d := heq ▸ hlt
  cases hf : ofLex f d <;> cases hg : ofLex g d <;> rw [hf, hg] at hlt'
  · exact absurd hlt' (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd hlt' (by decide)
  · exact absurd hlt' (lt_irrefl _)

theorem firstDiff_eq_of_lt {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {f g : Lex (X → Bool)} (h : f ≠ g) {x : X} (hx : x < firstDiff h) :
    ofLex f x = ofLex g x :=
  of_not_not fun hne =>
    WellFounded.not_lt_min (IsWellFounded.wf (r := ((· < ·) : X → X → Prop)))
      {y : X | ofLex f y ≠ ofLex g y} hne hx

theorem firstDiff_ne_adj {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {f g h : Lex (X → Bool)} (hfg : f < g) (hgh : g < h) :
    firstDiff hfg.ne ≠ firstDiff hgh.ne := by
  intro heq
  have h1 := (firstDiff_lt_vals hfg).2
  have h2 := (firstDiff_lt_vals hgh).1
  rw [heq] at h1
  exact Bool.false_ne_true (h2.symm.trans h1)

theorem firstDiff_min {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {f g h : Lex (X → Bool)} (hfg : f < g) (hgh : g < h) :
    firstDiff (hfg.trans hgh).ne = min (firstDiff hfg.ne) (firstDiff hgh.ne) := by
  have hwf := IsWellFounded.wf (r := ((· < ·) : X → X → Prop))
  set d1 := firstDiff hfg.ne
  set d2 := firstDiff hgh.ne
  set m := min d1 d2
  have hm_ne : ofLex f m ≠ ofLex h m := by
    rcases lt_or_gt_of_ne (firstDiff_ne_adj hfg hgh) with hlt | hgt
    · have hm : m = d1 := min_eq_left hlt.le
      rw [hm, (firstDiff_lt_vals hfg).1, ← firstDiff_eq_of_lt hgh.ne hlt, (firstDiff_lt_vals hfg).2]
      decide
    · have hm : m = d2 := min_eq_right hgt.le
      rw [hm, firstDiff_eq_of_lt hfg.ne hgt, (firstDiff_lt_vals hgh).1, (firstDiff_lt_vals hgh).2]
      decide
  refine le_antisymm (not_lt.mp fun hgt =>
    WellFounded.not_lt_min hwf {y : X | ofLex f y ≠ ofLex h y} hm_ne hgt) ?_
  by_contra hnot
  have hlt : firstDiff (hfg.trans hgh).ne < m := lt_of_not_ge hnot
  have he1 := firstDiff_eq_of_lt hfg.ne (lt_of_lt_of_le hlt (min_le_left _ _))
  have he2 := firstDiff_eq_of_lt hgh.ne (lt_of_lt_of_le hlt (min_le_right _ _))
  have hmem : ofLex f (firstDiff (hfg.trans hgh).ne) ≠ ofLex h (firstDiff (hfg.trans hgh).ne) :=
    WellFounded.min_mem IsWellFounded.wf {y : X | ofLex f y ≠ ofLex h y} _
  exact hmem (he1.trans he2)

def FinRamsey (X : Type) (m r : ℕ) (C : Type) : Prop :=
  ∀ col : Finset X → C, ∃ S : Finset X, S.card = m ∧
    ∀ u v : Finset X, u ⊆ S → v ⊆ S → u.card = r → v.card = r → col u = col v

theorem finRamsey_of_injective {X Y C D : Type} {m r : ℕ}
    (f : X → Y) (hf : Function.Injective f) (g : C → D) (hg : Function.Injective g)
    (h : FinRamsey X m r D) : FinRamsey Y m r C := by
  classical
  intro col
  obtain ⟨S, hSc, hmono⟩ := h (fun u => g (col (u.image f)))
  refine ⟨S.image f, by rwa [Finset.card_image_of_injective _ hf], ?_⟩
  intro u v hu hv huc hvc
  have hu' : (S.filter fun x => f x ∈ u).image f = u := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx, fun hy => ?_⟩
    rcases Finset.mem_image.mp (hu hy) with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hv' : (S.filter fun x => f x ∈ v).image f = v := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx, fun hy => ?_⟩
    rcases Finset.mem_image.mp (hv hy) with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  apply hg
  have := hmono (S.filter fun x => f x ∈ u) (S.filter fun x => f x ∈ v)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (by rw [← Finset.card_image_of_injective _ hf, hu']; exact huc)
    (by rw [← Finset.card_image_of_injective _ hf, hv']; exact hvc)
  simpa only [hu', hv'] using this

theorem finset_orderEmb_spec {Y : Type} [LinearOrder Y] [DecidableEq Y] {r : ℕ}
    (f : Fin r → Y) (hf : StrictMono f) :
    ∃ hc : (Finset.image f Finset.univ).card = r,
      ∀ k : Fin r, (Finset.image f Finset.univ).orderEmbOfFin hc k = f k := by
  have hc : (Finset.image f Finset.univ).card = r := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  refine ⟨hc, fun k => ?_⟩
  have hu := Finset.orderEmbOfFin_unique hc
    (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  exact (congr_fun hu k).symm

theorem firstDiff_congr {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {a1 a2 b1 b2 : Lex (X → Bool)} (ha : a1 = a2) (hb : b1 = b2)
    (p1 : a1 ≠ b1) (p2 : a2 ≠ b2) : firstDiff p1 = firstDiff p2 := by
  subst ha; subst hb; rfl

theorem not_finRamsey_2 (X : Type) [LinearOrder X] [IsWellOrder X (· < ·)] [Inhabited X] :
    ¬ FinRamsey (Lex (X → Bool)) 3 2 X := by
  classical
  intro hR
  let col : Finset (Lex (X → Bool)) → X := fun u =>
    if hc : u.card = 2 then
      let e := u.orderEmbOfFin hc
      firstDiff (e.strictMono (by decide : (0 : Fin 2) < 1)).ne
    else default
  obtain ⟨S, hSc, hmono⟩ := hR col
  let s := S.orderEmbOfFin hSc
  have hs : StrictMono s := s.strictMono
  have eval2 : ∀ i j : Fin 3, (hij : i < j) →
      ∃ u : Finset (Lex (X → Bool)), u ⊆ S ∧ u.card = 2 ∧
        col u = firstDiff (hs hij).ne := fun i j hij => by
    let f : Fin 2 → Lex (X → Bool) := ![s i, s j]
    have hf : StrictMono f := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [f, hs hij]
    obtain ⟨hc, hspec⟩ := finset_orderEmb_spec f hf
    refine ⟨Finset.image f Finset.univ, ?_, hc, ?_⟩
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      fin_cases k <;> exact Finset.orderEmbOfFin_mem S hSc _
    · dsimp only [col]; rw [dif_pos hc]
      exact firstDiff_congr (hspec 0) (hspec 1) _ (hs hij).ne
  obtain ⟨u01, hu01S, hu01c, hu01e⟩ := eval2 0 1 (by decide)
  obtain ⟨u12, hu12S, hu12c, hu12e⟩ := eval2 1 2 (by decide)
  have heq := hmono u01 u12 hu01S hu12S hu01c hu12c
  rw [hu01e, hu12e] at heq
  exact firstDiff_ne_adj (hs (by decide : (0 : Fin 3) < 1)) (hs (by decide : (1 : Fin 3) < 2)) heq

theorem not_finRamsey_3 {X C : Type} [LinearOrder X] [IsWellOrder X (· < ·)] [Inhabited C]
    (h2 : ¬ FinRamsey X 3 2 C) : ¬ FinRamsey (Lex (X → Bool)) 4 3 (Bool × C) := by
  classical
  intro hR
  apply h2
  intro c
  let col : Finset (Lex (X → Bool)) → Bool × C := fun u =>
    if hc : u.card = 3 then
      let e := u.orderEmbOfFin hc
      let d0 := firstDiff (e.strictMono (by decide : (0 : Fin 3) < 1)).ne
      let d1 := firstDiff (e.strictMono (by decide : (1 : Fin 3) < 2)).ne
      (decide (d0 < d1), c {d0, d1})
    else default
  obtain ⟨S, hSc, hmono⟩ := hR col
  let s := S.orderEmbOfFin hSc
  have hs : StrictMono s := s.strictMono
  have eval3 : ∀ i j k : Fin 4, (hij : i < j) → (hjk : j < k) →
      ∃ u : Finset (Lex (X → Bool)), u ⊆ S ∧ u.card = 3 ∧
        col u = (decide (firstDiff (hs hij).ne < firstDiff (hs hjk).ne),
          c {firstDiff (hs hij).ne, firstDiff (hs hjk).ne}) := fun i j k hij hjk => by
    let f : Fin 3 → Lex (X → Bool) := ![s i, s j, s k]
    have hf : StrictMono f := fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact absurd hab (lt_irrefl _)
      · exact hs hij
      · exact hs (hij.trans hjk)
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
      · exact hs hjk
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    obtain ⟨hc, hspec⟩ := finset_orderEmb_spec f hf
    refine ⟨Finset.image f Finset.univ, ?_, hc, ?_⟩
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      fin_cases t <;> exact Finset.orderEmbOfFin_mem S hSc _
    · dsimp only [col]; rw [dif_pos hc]
      have e01 := firstDiff_congr (hspec 0) (hspec 1)
        ((Finset.orderEmbOfFin _ hc).strictMono (by decide : (0 : Fin 3) < 1)).ne (hs hij).ne
      have e12 := firstDiff_congr (hspec 1) (hspec 2)
        ((Finset.orderEmbOfFin _ hc).strictMono (by decide : (1 : Fin 3) < 2)).ne (hs hjk).ne
      exact congr_arg₂ (fun a b => (decide (a < b), c {a, b})) e01 e12
  let d0 := firstDiff (hs (by decide : (0 : Fin 4) < 1)).ne
  let d1 := firstDiff (hs (by decide : (1 : Fin 4) < 2)).ne
  let d2 := firstDiff (hs (by decide : (2 : Fin 4) < 3)).ne
  obtain ⟨u012, s012, c012, e012⟩ := eval3 0 1 2 (by decide) (by decide)
  obtain ⟨u123, s123, c123, e123⟩ := eval3 1 2 3 (by decide) (by decide)
  obtain ⟨u023, s023, c023, e023⟩ := eval3 0 2 3 (by decide) (by decide)
  obtain ⟨u013, s013, c013, e013⟩ := eval3 0 1 3 (by decide) (by decide)
  have h_b : decide (d0 < d1) = decide (d1 < d2) :=
    congr_arg Prod.fst (e012.symm.trans ((hmono _ _ s012 s123 c012 c123).trans e123))
  have hc12 : c {d0, d1} = c {d1, d2} :=
    congr_arg Prod.snd (e012.symm.trans ((hmono _ _ s012 s123 c012 c123).trans e123))
  have hne01 : d0 ≠ d1 := firstDiff_ne_adj (hs (by decide)) (hs (by decide))
  have hne12 : d1 ≠ d2 := firstDiff_ne_adj (hs (by decide)) (hs (by decide))
  have pair_cases : ∀ {a b p : X}, a ≠ b → b ≠ p → a ≠ p →
      c {a, b} = c {b, p} → c {a, b} = c {a, p} →
      ∀ u : Finset X, u ⊆ ({a, b, p} : Finset X) → u.card = 2 → c u = c {a, b} := by
    intro a b p hab hbp hap e1 e2 u hu huc
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp huc
    have hx := hu (Finset.mem_insert_self x {y})
    have hy := hu (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact e2.symm
    · rw [Finset.pair_comm]
    · exact absurd rfl hxy
    · exact e1.symm
    · rw [Finset.pair_comm]; exact e2.symm
    · rw [Finset.pair_comm]; exact e1.symm
    · exact absurd rfl hxy
  by_cases h01 : d0 < d1
  · have h12 : d1 < d2 := of_decide_eq_true (h_b ▸ decide_eq_true h01)
    have h02 : firstDiff (hs (by decide : (0 : Fin 4) < 2)).ne = d0 := by
      rw [firstDiff_min (hs (by decide : (0 : Fin 4) < 1)) (hs (by decide : (1 : Fin 4) < 2))]
      exact min_eq_left h01.le
    have hc02 : c {d0, d1} = c {d0, d2} := by
      have := congr_arg Prod.snd (e012.symm.trans ((hmono _ _ s012 s023 c012 c023).trans e023))
      simpa only [h02] using this
    have hcard : ({d0, d1, d2} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, (h01.trans h12).ne]),
          Finset.card_pair h12.ne]
    exact ⟨{d0, d1, d2}, hcard, fun u v hu hv huc hvc =>
      (pair_cases h01.ne h12.ne (h01.trans h12).ne hc12 hc02 u hu huc).trans
      (pair_cases h01.ne h12.ne (h01.trans h12).ne hc12 hc02 v hv hvc).symm⟩
  · have h01' : d1 < d0 := lt_of_le_of_ne (not_lt.mp h01) hne01.symm
    have h12' : d2 < d1 := by
      have : ¬ d1 < d2 := of_decide_eq_false (h_b ▸ decide_eq_false h01)
      exact lt_of_le_of_ne (not_lt.mp this) hne12.symm
    have h13 : firstDiff (hs (by decide : (1 : Fin 4) < 3)).ne = d2 := by
      rw [firstDiff_min (hs (by decide : (1 : Fin 4) < 2)) (hs (by decide : (2 : Fin 4) < 3))]
      exact min_eq_right h12'.le
    have hc02 : c {d0, d1} = c {d0, d2} := by
      have := congr_arg Prod.snd (e012.symm.trans ((hmono _ _ s012 s013 c012 c013).trans e013))
      simpa only [h13] using this
    have hcard : ({d0, d1, d2} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01'.ne', (h12'.trans h01').ne']),
          Finset.card_pair h12'.ne']
    exact ⟨{d0, d1, d2}, hcard, fun u v hu hv huc hvc =>
      (pair_cases h01'.ne' h12'.ne' (h12'.trans h01').ne' hc12 hc02 u hu huc).trans
      (pair_cases h01'.ne' h12'.ne' (h12'.trans h01').ne' hc12 hc02 v hv hvc).symm⟩

theorem not_finRamsey_4 {X C : Type} [LinearOrder X] [IsWellOrder X (· < ·)] [Inhabited C]
    (h3 : ¬ FinRamsey X 4 3 C) : ¬ FinRamsey (Lex (X → Bool)) 5 4 (Bool × Bool × C) := by
  classical
  intro hR
  apply h3
  intro c
  let col : Finset (Lex (X → Bool)) → Bool × Bool × C := fun u =>
    if hc : u.card = 4 then
      let e := u.orderEmbOfFin hc
      let d0 := firstDiff (e.strictMono (by decide : (0 : Fin 4) < 1)).ne
      let d1 := firstDiff (e.strictMono (by decide : (1 : Fin 4) < 2)).ne
      let d2 := firstDiff (e.strictMono (by decide : (2 : Fin 4) < 3)).ne
      (decide (d0 < d1), decide (d1 < d2), c {d0, d1, d2})
    else default
  obtain ⟨S, hSc, hmono⟩ := hR col
  let s := S.orderEmbOfFin hSc
  have hs : StrictMono s := s.strictMono
  have eval4 : ∀ i j k l : Fin 5, (hij : i < j) → (hjk : j < k) → (hkl : k < l) →
      ∃ u : Finset (Lex (X → Bool)), u ⊆ S ∧ u.card = 4 ∧
        col u = (decide (firstDiff (hs hij).ne < firstDiff (hs hjk).ne),
          decide (firstDiff (hs hjk).ne < firstDiff (hs hkl).ne),
          c {firstDiff (hs hij).ne, firstDiff (hs hjk).ne, firstDiff (hs hkl).ne}) := by
    intro i j k l hij hjk hkl
    let f : Fin 4 → Lex (X → Bool) := ![s i, s j, s k, s l]
    have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun a => by
      fin_cases a
      · exact hs hij
      · exact hs hjk
      · exact hs hkl
    obtain ⟨hc, hspec⟩ := finset_orderEmb_spec f hf
    refine ⟨Finset.image f Finset.univ, ?_, hc, ?_⟩
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      fin_cases t <;> exact Finset.orderEmbOfFin_mem S hSc _
    · dsimp only [col]; rw [dif_pos hc]
      have e01 := firstDiff_congr (hspec 0) (hspec 1)
        ((Finset.orderEmbOfFin _ hc).strictMono (by decide : (0 : Fin 4) < 1)).ne (hs hij).ne
      have e12 := firstDiff_congr (hspec 1) (hspec 2)
        ((Finset.orderEmbOfFin _ hc).strictMono (by decide : (1 : Fin 4) < 2)).ne (hs hjk).ne
      have e23 := firstDiff_congr (hspec 2) (hspec 3)
        ((Finset.orderEmbOfFin _ hc).strictMono (by decide : (2 : Fin 4) < 3)).ne (hs hkl).ne
      let F : X → X → X → Bool × Bool × C := fun a b d => (decide (a < b), decide (b < d), c {a, b, d})
      exact (congr_arg₂ (fun a b => F a b _) e01 e12).trans (congr_arg (F _ _) e23)
  let d0 := firstDiff (hs (by decide : (0 : Fin 5) < 1)).ne
  let d1 := firstDiff (hs (by decide : (1 : Fin 5) < 2)).ne
  let d2 := firstDiff (hs (by decide : (2 : Fin 5) < 3)).ne
  let d3 := firstDiff (hs (by decide : (3 : Fin 5) < 4)).ne
  obtain ⟨u0123, s0123, c0123, e0123⟩ := eval4 0 1 2 3 (by decide) (by decide) (by decide)
  obtain ⟨u1234, s1234, c1234, e1234⟩ := eval4 1 2 3 4 (by decide) (by decide) (by decide)
  obtain ⟨u0134, s0134, c0134, e0134⟩ := eval4 0 1 3 4 (by decide) (by decide) (by decide)
  obtain ⟨u0234, s0234, c0234, e0234⟩ := eval4 0 2 3 4 (by decide) (by decide) (by decide)
  obtain ⟨u0124, s0124, c0124, e0124⟩ := eval4 0 1 2 4 (by decide) (by decide) (by decide)
  have eqA := e0123.symm.trans ((hmono _ _ s0123 s1234 c0123 c1234).trans e1234)
  have hb1 : decide (d0 < d1) = decide (d1 < d2) := congr_arg Prod.fst eqA
  have hb2 : decide (d1 < d2) = decide (d2 < d3) := congr_arg (fun p => p.2.1) eqA
  have hc_123 : c {d0, d1, d2} = c {d1, d2, d3} := congr_arg (fun p => p.2.2) eqA
  have triple_cases : ∀ (g : Fin 4 → X), Function.Injective g →
      c {g 0, g 1, g 2} = c {g 1, g 2, g 3} →
      c {g 0, g 1, g 2} = c {g 0, g 1, g 3} →
      c {g 0, g 1, g 2} = c {g 0, g 2, g 3} →
      ∃ T : Finset X, T.card = 4 ∧
        ∀ u v, u ⊆ T → v ⊆ T → u.card = 3 → v.card = 3 → c u = c v := by
    intro g hg e1 e2 e3
    let T := Finset.image g Finset.univ
    have hTc : T.card = 4 := by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
    have one : ∀ u : Finset X, u ⊆ T → u.card = 3 → c u = c {g 0, g 1, g 2} := by
      intro u hu huc
      have hsd : (T \ u).card = 1 := by rw [Finset.card_sdiff_of_subset hu, hTc, huc]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsd
      have hwT : w ∈ T := (Finset.sdiff_subset) (hw ▸ Finset.mem_singleton_self w)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwT
      have hu_eq : u = (Finset.univ.erase k).image g := by
        ext x; constructor
        · intro hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hu hx)
          refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨fun hjk => ?_, Finset.mem_univ j⟩, rfl⟩
          subst hjk
          have : g j ∈ T \ u := hw ▸ Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp this).2 hx
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hne : g j ≠ g k := hg.ne (Finset.mem_erase.mp hj).1
          have hjT : g j ∈ T := Finset.mem_image_of_mem g (Finset.mem_univ j)
          by_contra hnu
          have : g j ∈ ({g k} : Finset X) := hw ▸ Finset.mem_sdiff.mpr ⟨hjT, hnu⟩
          exact hne (Finset.mem_singleton.mp this)
      have set_eq : ∀ (k : Fin 4), (Finset.univ.erase k).image g =
          match k with
          | 0 => {g 1, g 2, g 3}
          | 1 => {g 0, g 2, g 3}
          | 2 => {g 0, g 1, g 3}
          | 3 => {g 0, g 1, g 2} := by
        intro k; ext x; fin_cases k <;>
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ] <;>
          constructor
        · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h); exact absurd rfl h; tauto; tauto; tauto; exact Fin.elim0 h.choose
        · rintro (rfl | rfl | rfl); exact Or.inr (Or.inl ⟨by decide, rfl⟩); exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h); tauto; exact absurd rfl h; tauto; tauto; exact Fin.elim0 h.choose
        · rintro (rfl | rfl | rfl); exact Or.inl ⟨by decide, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | h); tauto; tauto; exact absurd rfl h; tauto; exact Fin.elim0 h.choose
        · rintro (rfl | rfl | rfl); exact Or.inl ⟨by decide, rfl⟩; exact Or.inr (Or.inl ⟨by decide, rfl⟩); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | h); tauto; tauto; tauto; exact absurd rfl h; exact Fin.elim0 h.choose
        · rintro (rfl | rfl | rfl); exact Or.inl ⟨by decide, rfl⟩; exact Or.inr (Or.inl ⟨by decide, rfl⟩); exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
      rw [hu_eq, set_eq k]
      fin_cases k
      · exact e1.symm
      · exact e3.symm
      · exact e2.symm
      · rfl
    exact ⟨T, hTc, fun u v hu hv huc hvc => (one u hu huc).trans (one v hv hvc).symm⟩
  have hne01 : d0 ≠ d1 := firstDiff_ne_adj (hs (by decide)) (hs (by decide))
  have hne12 : d1 ≠ d2 := firstDiff_ne_adj (hs (by decide)) (hs (by decide))
  have hne23 : d2 ≠ d3 := firstDiff_ne_adj (hs (by decide)) (hs (by decide))
  by_cases h01 : d0 < d1
  · have h12 : d1 < d2 := of_decide_eq_true (hb1 ▸ decide_eq_true h01)
    have h23 : d2 < d3 := of_decide_eq_true (hb2 ▸ decide_eq_true h12)
    have hm13 : firstDiff (hs (by decide : (1 : Fin 5) < 3)).ne = d1 := by
      rw [firstDiff_min (hs (by decide : (1 : Fin 5) < 2)) (hs (by decide : (2 : Fin 5) < 3))]
      exact min_eq_left h12.le
    have hm02 : firstDiff (hs (by decide : (0 : Fin 5) < 2)).ne = d0 := by
      rw [firstDiff_min (hs (by decide : (0 : Fin 5) < 1)) (hs (by decide : (1 : Fin 5) < 2))]
      exact min_eq_left h01.le
    have hc_013 : c {d0, d1, d2} = c {d0, d1, d3} := by
      have := congr_arg (fun p => p.2.2) (e0123.symm.trans ((hmono _ _ s0123 s0134 c0123 c0134).trans e0134))
      simpa only [hm13] using this
    have hc_023 : c {d0, d1, d2} = c {d0, d2, d3} := by
      have := congr_arg (fun p => p.2.2) (e0123.symm.trans ((hmono _ _ s0123 s0234 c0123 c0234).trans e0234))
      simpa only [hm02] using this
    have hg : StrictMono (![d0, d1, d2, d3] : Fin 4 → X) :=
      Fin.strictMono_iff_lt_succ.mpr fun a => by
        fin_cases a
        · exact h01
        · exact h12
        · exact h23
    exact triple_cases ![d0, d1, d2, d3] hg.injective hc_123 hc_013 hc_023
  · have h01' : d1 < d0 := lt_of_le_of_ne (not_lt.mp h01) hne01.symm
    have h12n : ¬ d1 < d2 := of_decide_eq_false (hb1 ▸ decide_eq_false h01)
    have h12' : d2 < d1 := lt_of_le_of_ne (not_lt.mp h12n) hne12.symm
    have h23n : ¬ d2 < d3 := of_decide_eq_false (hb2 ▸ decide_eq_false h12n)
    have h23' : d3 < d2 := lt_of_le_of_ne (not_lt.mp h23n) hne23.symm
    have hm24 : firstDiff (hs (by decide : (2 : Fin 5) < 4)).ne = d3 := by
      rw [firstDiff_min (hs (by decide : (2 : Fin 5) < 3)) (hs (by decide : (3 : Fin 5) < 4))]
      exact min_eq_right h23'.le
    have hm13 : firstDiff (hs (by decide : (1 : Fin 5) < 3)).ne = d2 := by
      rw [firstDiff_min (hs (by decide : (1 : Fin 5) < 2)) (hs (by decide : (2 : Fin 5) < 3))]
      exact min_eq_right h12'.le
    have hc_013 : c {d0, d1, d2} = c {d0, d1, d3} := by
      have := congr_arg (fun p => p.2.2) (e0123.symm.trans ((hmono _ _ s0123 s0124 c0123 c0124).trans e0124))
      simpa only [hm24] using this
    have hc_023 : c {d0, d1, d2} = c {d0, d2, d3} := by
      have := congr_arg (fun p => p.2.2) (e0123.symm.trans ((hmono _ _ s0123 s0134 c0123 c0134).trans e0134))
      simpa only [hm13] using this
    have hg : StrictAnti (![d0, d1, d2, d3] : Fin 4 → X) :=
      Fin.strictAnti_iff_succ_lt.mpr fun a => by
        fin_cases a
        · exact h01'
        · exact h12'
        · exact h23'
    exact triple_cases ![d0, d1, d2, d3] hg.injective hc_123 hc_013 hc_023

theorem not_arrow_mu0 : ¬ Arrow μ0 ℵ₀ (2 * 2) ((2 : Cardinal.{0}) ^ ℵ₀) := by
  have inh1 : Inhabited (Points c1) :=
    ⟨Classical.choice (Cardinal.mk_ne_zero_iff.mp (by rw [mk_points]; exact (aleph0_pos.trans aleph0_lt_c1).ne'))⟩
  have h2_lex : ¬ FinRamsey (Lex (Points c1 → Bool)) 3 2 (Points c1) := not_finRamsey_2 (Points c1)
  have h2 : ¬ FinRamsey (Points c2) 3 2 (Points c1) := by
    have hle : #(Points c2) ≤ #(Lex (Points c1 → Bool)) := by
      rw [mk_points, mk_lex_bool, mk_points]; rfl
    rcases hle with ⟨⟨f, hf⟩⟩
    exact fun h => h2_lex (finRamsey_of_injective f hf id Function.injective_id h)
  have h3_lex : ¬ FinRamsey (Lex (Points c2 → Bool)) 4 3 (Bool × Points c1) := not_finRamsey_3 h2
  have h3 : ¬ FinRamsey (Points c3) 4 3 (Bool × Points c1) := by
    have hle : #(Points c3) ≤ #(Lex (Points c2 → Bool)) := by
      rw [mk_points, mk_lex_bool, mk_points]; rfl
    rcases hle with ⟨⟨f, hf⟩⟩
    exact fun h => h3_lex (finRamsey_of_injective f hf id Function.injective_id h)
  have h4_lex : ¬ FinRamsey (Lex (Points c3 → Bool)) 5 4 (Bool × Bool × Bool × Points c1) :=
    not_finRamsey_4 h3
  have hle_mu : #(Points μ0) ≤ #(Lex (Points c3 → Bool)) := by
    rw [mk_points, mk_lex_bool, mk_points]
    exact Order.succ_le_of_lt (Cardinal.cantor c3)
  have hle_col : #(Bool × Bool × Bool × Points c1) ≤ #(Points c1) := by
    have hmul : (2 : Cardinal.{0}) * c1 = c1 :=
      Cardinal.mul_eq_right aleph0_le_c1
        ((by norm_num : (2 : Cardinal.{0}) ≤ ℵ₀).trans aleph0_le_c1) two_ne_zero
    simp only [Cardinal.mk_prod, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
      Cardinal.lift_id, mk_points, hmul, le_rfl]
  rcases hle_mu with ⟨⟨f, hf⟩⟩
  rcases hle_col with ⟨⟨g, hg⟩⟩
  have h4 : ¬ FinRamsey (Points μ0) 5 4 (Points c1) :=
    fun h => h4_lex (finRamsey_of_injective f hf g hg h)
  intro harr
  apply h4
  intro col
  obtain ⟨E, hEc, hmono⟩ := harr col
  have hinf : E.Infinite := by
    rw [← Set.infinite_coe_iff]; exact Cardinal.infinite_iff.mpr (by rw [hEc])
  obtain ⟨S, hSE, hSc⟩ := hinf.exists_subset_card_eq 5
  exact ⟨S, hSc, fun u v hu hv huc hvc =>
    hmono u v ⟨huc, (Finset.coe_subset.mpr hu).trans hSE⟩
      ⟨hvc, (Finset.coe_subset.mpr hv).trans hSE⟩⟩

end SteppingUp

/-! ### 3. Self-contained 3-tuple Erdős–Rado theorem: `μ0 → ((c1)⁺)³_{c1}` -/

section ErdosRado3

/-- End-homogeneity for 3-tuples: `((2^κ)⁺, (κ)⁺)` with `λ` colors when `λ^κ ≤ 2^κ`. -/
theorem end_homog_3 {X C : Type} [LinearOrder X] [IsWellOrder X (· < ·)] [Nonempty C]
    {κ τ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hτ : ℵ₀ ≤ τ)
    (hX : #X = Order.succ τ) (hκτ : Order.succ κ ≤ τ) (hC : #C ^ κ ≤ τ)
    (col : X → X → X → C) :
    ∃ H : Set X, #H = Order.succ κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z₁ ∈ H, ∀ z₂ ∈ H,
        x < y → y < z₁ → y < z₂ → col x y z₁ = col x y z₂ := by
  classical
  let J := (Order.succ κ).ord.ToType
  have hJ : #J = Order.succ κ := by simp [J]
  let stepSet : ∀ (z : X) (ξ : J) (_ : {η : J // η < ξ} → X), Set X :=
    fun z ξ prev =>
      {x : X | ∀ η : {η : J // η < ξ}, prev η < x ∧
        ∀ ζ : {ζ : J // ζ < ξ}, ζ.1 < η.1 → col (prev ζ) (prev η) x = col (prev ζ) (prev η) z}
  let g : X → J → X := fun z =>
    WellFounded.fix (IsWellFounded.wf (r := ((· < ·) : J → J → Prop)))
      (fun ξ rec =>
        let S := stepSet z ξ (fun η => rec η.1 η.2)
        if hS : S.Nonempty then
          WellFounded.min (IsWellFounded.wf (r := ((· < ·) : X → X → Prop))) S hS
        else z)
  have g_eq : ∀ (z : X) (ξ : J), g z ξ =
      (let S := stepSet z ξ (fun η => g z η.1)
       if hS : S.Nonempty then WellFounded.min IsWellFounded.wf S hS else z) :=
    fun z ξ => WellFounded.fix_eq _ _ ξ
  by_cases hgood : ∃ z : X, ∀ ξ : J, g z ξ < z
  · rcases hgood with ⟨z, hz⟩
    have hmem : ∀ ξ : J, g z ξ ∈ stepSet z ξ (fun η => g z η.1) := fun ξ => by
      have hne : (stepSet z ξ (fun η => g z η.1)).Nonempty :=
        ⟨z, fun η => ⟨hz η.1, fun _ _ => rfl⟩⟩
      rw [g_eq z ξ, dif_pos hne]
      exact WellFounded.min_mem IsWellFounded.wf _ hne
    have hsm : StrictMono (g z) := fun η ξ hlt => (hmem ξ ⟨η, hlt⟩).1
    refine ⟨Set.range (g z), ?_, ?_⟩
    · rw [Cardinal.mk_range_eq _ hsm.injective, hJ]
    · rintro _ ⟨ζ, rfl⟩ _ ⟨η, rfl⟩ _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩ h1 h2 h3
      have hζη : ζ < η := hsm.lt_iff_lt.mp h1
      have hη1 : η < ξ₁ := hsm.lt_iff_lt.mp h2
      have hη2 : η < ξ₂ := hsm.lt_iff_lt.mp h3
      exact ((hmem ξ₁ ⟨η, hη1⟩).2 ⟨ζ, hζη.trans hη1⟩ hζη).trans
        ((hmem ξ₂ ⟨η, hη2⟩).2 ⟨ζ, hζη.trans hη2⟩ hζη).symm
  · exfalso
    push Not at hgood
    have hhit : ∀ z : X, ∃ ξ : J, g z ξ = z ∧ ∀ η < ξ, g z η < z := fun z => by
      let T : Set J := {ξ : J | z ≤ g z ξ}
      have hT : T.Nonempty := hgood z
      let ξ := WellFounded.min (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) T hT
      have hlt : ∀ η < ξ, g z η < z := fun η hη =>
        lt_of_not_ge fun hge => WellFounded.not_lt_min
          (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) T hge hη
      have hzmem : z ∈ stepSet z ξ (fun η => g z η.1) := fun η => ⟨hlt η.1 η.2, fun _ _ => rfl⟩
      have hne : (stepSet z ξ (fun η => g z η.1)).Nonempty := ⟨z, hzmem⟩
      have hle : g z ξ ≤ z := by
        rw [g_eq z ξ, dif_pos hne]
        exact not_lt.mp (WellFounded.not_lt_min
          (IsWellFounded.wf (r := ((· < ·) : X → X → Prop))) _ hzmem)
      exact ⟨ξ, le_antisymm hle (WellFounded.min_mem IsWellFounded.wf T hT), hlt⟩
    let idx : X → J := fun z => (hhit z).choose
    let Prof : Type := Σ ξ : J, ({η : J // η < ξ} × {η : J // η < ξ} → C)
    let prof : X → Prof := fun z =>
      ⟨idx z, fun p => col (g z p.1.1) (g z p.2.1) z⟩
    have hinj : Function.Injective prof := by
      intro z₁ z₂ heq
      have hξ : idx z₁ = idx z₂ := congr_arg Sigma.fst heq
      have hp : ∀ (ζ η : J) (hζ : ζ < idx z₁) (hη : η < idx z₁),
          col (g z₁ ζ) (g z₁ η) z₁ = col (g z₂ ζ) (g z₂ η) z₂ := by
        have aux : ∀ (i₁ i₂ : J) (f₁ : {a : J // a < i₁} × {a : J // a < i₁} → C)
            (f₂ : {a : J // a < i₂} × {a : J // a < i₂} → C),
            (⟨i₁, f₁⟩ : Prof) = ⟨i₂, f₂⟩ → ∀ (hi : i₁ = i₂) (ζ η : J) (hζ : ζ < i₁) (hη : η < i₁),
              f₁ (⟨ζ, hζ⟩, ⟨η, hη⟩) = f₂ (⟨ζ, hi ▸ hζ⟩, ⟨η, hi ▸ hη⟩) := by
          rintro i _ f₁ f₂ he rfl ζ η hζ hη
          exact congr_fun (eq_of_heq (Sigma.mk.inj he).2) (⟨ζ, hζ⟩, ⟨η, hη⟩)
        intro ζ η hζ hη
        exact aux (idx z₁) (idx z₂) _ _ heq hξ ζ η hζ hη
      have hagree : ∀ α ≤ idx z₁, g z₁ α = g z₂ α := fun α => by
        refine WellFounded.induction (C := fun β => β ≤ idx z₁ → g z₁ β = g z₂ β) (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) α ?_
        intro β ih hβξ
        have hSeq : stepSet z₁ β (fun η => g z₁ η.1) = stepSet z₂ β (fun η => g z₂ η.1) := by
          ext x; simp only [stepSet]
          refine forall_congr' fun η => ?_
          have hηξ : η.1 < idx z₁ := lt_of_lt_of_le η.2 hβξ
          rw [ih η.1 η.2 hηξ.le]
          refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun hζη => ?_
          have hζξ : ζ.1 < idx z₁ := hζη.trans hηξ
          have he := hp ζ.1 η.1 hζξ hηξ
          rw [ih ζ.1 ζ.2 hζξ.le, ih η.1 η.2 hηξ.le] at he
          rw [ih ζ.1 ζ.2 hζξ.le, he]
        have hne1 : (stepSet z₁ β (fun η => g z₁ η.1)).Nonempty :=
          ⟨z₁, fun η => ⟨(hhit z₁).choose_spec.2 η.1 (lt_of_lt_of_le η.2 hβξ), fun _ _ => rfl⟩⟩
        have hne2 : (stepSet z₂ β (fun η => g z₂ η.1)).Nonempty := hSeq ▸ hne1
        rw [g_eq z₁ β, g_eq z₂ β, dif_pos hne1, dif_pos hne2]
        simp_rw [hSeq]
      have h1 : g z₁ (idx z₁) = z₁ := (hhit z₁).choose_spec.1
      have h2 : g z₂ (idx z₁) = z₂ := hξ.symm ▸ (hhit z₂).choose_spec.1
      exact h1.symm.trans ((hagree (idx z₁) le_rfl).trans h2)
    have hcard_le : #X ≤ τ := by
      calc #X ≤ #Prof := Cardinal.mk_le_of_injective hinj
        _ = Cardinal.sum fun ξ : J => #C ^ (#({η : J // η < ξ}) * #({η : J // η < ξ})) := by
            simp [Prof, Cardinal.mk_sigma, Cardinal.mk_prod]
        _ ≤ Cardinal.sum fun _ : J => τ := by
            refine Cardinal.sum_le_sum _ _ fun ξ => ?_
            have hinit : #({η : J // η < ξ}) ≤ κ := by
              have ho : Ordinal.typein ((· < ·) : J → J → Prop) ξ < (Order.succ κ).ord := by
                simpa [J] using Ordinal.typein_lt_type ((· < ·) : J → J → Prop) ξ
              have hc : (Ordinal.typein ((· < ·) : J → J → Prop) ξ).card = #({η : J // η < ξ}) := by
                simp [Ordinal.card_typein]
              have hlt : #({η : J // η < ξ}) < Order.succ κ := by
                rw [← hc]
                exact by_contra fun hge => not_le_of_gt ho ((Cardinal.ord_le_ord.mpr (not_lt.mp hge)).trans (Cardinal.ord_card_le _))
              exact Order.le_of_lt_succ hlt
            have hmul : #({η : J // η < ξ}) * #({η : J // η < ξ}) ≤ κ :=
              (mul_le_mul' hinit hinit).trans (le_of_eq (Cardinal.mul_eq_self hκ))
            calc #C ^ (#({η : J // η < ξ}) * #({η : J // η < ξ}))
                ≤ #C ^ κ := Cardinal.power_le_power_left (Cardinal.mk_ne_zero C) hmul
              _ ≤ τ := hC
        _ = #J * τ := by simp
        _ ≤ τ * τ := mul_le_mul' (by rwa [hJ]) le_rfl
        _ = τ := Cardinal.mul_eq_self hτ
    exact not_lt_of_ge hcard_le (hX ▸ Order.lt_succ τ)

/-- End-homogeneity for 2-tuples (specialization of `end_homog_3` ignoring middle arg). -/
theorem end_homog_2 {X C : Type} [LinearOrder X] [IsWellOrder X (· < ·)] [Nonempty C]
    {κ τ : Cardinal.{0}} (_ : ℵ₀ ≤ κ) (hτ : ℵ₀ ≤ τ)
    (hX : #X = Order.succ τ) (hκτ : Order.succ κ ≤ τ) (hC : #C ^ κ ≤ τ)
    (col : X → X → C) :
    ∃ H : Set X, #H = Order.succ κ ∧
      ∀ x ∈ H, ∀ y₁ ∈ H, ∀ y₂ ∈ H, x < y₁ → x < y₂ → col x y₁ = col x y₂ := by
  classical
  let J := (Order.succ κ).ord.ToType
  have hJ : #J = Order.succ κ := by simp [J]
  let stepSet : ∀ (z : X) (ξ : J), ({η : J // η < ξ} → X) → Set X := fun z ξ prev =>
    {x : X | ∀ η : {η : J // η < ξ}, prev η < x ∧ col (prev η) x = col (prev η) z}
  let g : X → J → X := fun z =>
    WellFounded.fix (IsWellFounded.wf (r := ((· < ·) : J → J → Prop)))
      (fun ξ rec =>
        let S := stepSet z ξ (fun η => rec η.1 η.2)
        if hS : S.Nonempty then
          WellFounded.min (IsWellFounded.wf (r := ((· < ·) : X → X → Prop))) S hS
        else z)
  have g_eq : ∀ (z : X) (ξ : J), g z ξ =
      (let S := stepSet z ξ (fun η => g z η.1)
       if hS : S.Nonempty then WellFounded.min IsWellFounded.wf S hS else z) :=
    fun z ξ => WellFounded.fix_eq _ _ ξ
  by_cases hgood : ∃ z : X, ∀ ξ : J, g z ξ < z
  · rcases hgood with ⟨z, hz⟩
    have hmem : ∀ ξ : J, g z ξ ∈ stepSet z ξ (fun η => g z η.1) := fun ξ => by
      have hne : (stepSet z ξ (fun η => g z η.1)).Nonempty := ⟨z, fun η => ⟨hz η.1, rfl⟩⟩
      rw [g_eq z ξ, dif_pos hne]
      exact WellFounded.min_mem IsWellFounded.wf _ hne
    have hsm : StrictMono (g z) := fun η ξ hlt => (hmem ξ ⟨η, hlt⟩).1
    refine ⟨Set.range (g z), ?_, ?_⟩
    · rw [Cardinal.mk_range_eq _ hsm.injective, hJ]
    · rintro _ ⟨η, rfl⟩ _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩ h1 h2
      exact ((hmem ξ₁ ⟨η, hsm.lt_iff_lt.mp h1⟩).2).trans ((hmem ξ₂ ⟨η, hsm.lt_iff_lt.mp h2⟩).2).symm
  · exfalso
    push Not at hgood
    have hhit : ∀ z : X, ∃ ξ : J, g z ξ = z ∧ ∀ η < ξ, g z η < z := fun z => by
      let T : Set J := {ξ : J | z ≤ g z ξ}
      have hT : T.Nonempty := hgood z
      let ξ := WellFounded.min (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) T hT
      have hlt : ∀ η < ξ, g z η < z := fun η hη =>
        lt_of_not_ge (fun hge => WellFounded.not_lt_min (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) T hge hη)
      have hzmem : z ∈ stepSet z ξ (fun η => g z η.1) := fun η => ⟨hlt η.1 η.2, rfl⟩
      have hne : (stepSet z ξ (fun η => g z η.1)).Nonempty := ⟨z, hzmem⟩
      have hle : g z ξ ≤ z := by
        rw [g_eq z ξ, dif_pos hne]
        exact not_lt.mp (WellFounded.not_lt_min
          (IsWellFounded.wf (r := ((· < ·) : X → X → Prop))) _ hzmem)
      exact ⟨ξ, le_antisymm hle (WellFounded.min_mem IsWellFounded.wf T hT), hlt⟩
    let idx : X → J := fun z => (hhit z).choose
    let Prof : Type := Σ ξ : J, ({η : J // η < ξ} → C)
    let prof : X → Prof := fun z => ⟨idx z, fun η => col (g z η.1) z⟩
    have hinj : Function.Injective prof := by
      intro z₁ z₂ heq
      have hξ : idx z₁ = idx z₂ := congr_arg Sigma.fst heq
      have hp : ∀ (η : J) (h1 : η < idx z₁),
          col (g z₁ η) z₁ = col (g z₂ η) z₂ := by
        have aux : ∀ (i₁ i₂ : J) (f₁ : {a : J // a < i₁} → C) (f₂ : {a : J // a < i₂} → C),
            (⟨i₁, f₁⟩ : Prof) = ⟨i₂, f₂⟩ → ∀ (hi : i₁ = i₂) (η : J) (h1 : η < i₁),
              f₁ ⟨η, h1⟩ = f₂ ⟨η, hi ▸ h1⟩ := by
          rintro i _ f₁ f₂ he rfl η h1
          exact congr_fun (eq_of_heq (Sigma.mk.inj he).2) ⟨η, h1⟩
        exact aux (idx z₁) (idx z₂) _ _ heq hξ
      have hagree : ∀ α ≤ idx z₁, g z₁ α = g z₂ α := fun α => by
        refine WellFounded.induction (C := fun β => β ≤ idx z₁ → g z₁ β = g z₂ β) (IsWellFounded.wf (r := ((· < ·) : J → J → Prop))) α ?_
        intro β ih hβξ
        have hSeq : stepSet z₁ β (fun η => g z₁ η.1) = stepSet z₂ β (fun η => g z₂ η.1) := by
          ext x; simp only [stepSet]; refine forall_congr' fun η => ?_
          have hηξ : η.1 < idx z₁ := lt_of_lt_of_le η.2 hβξ
          have he := hp η.1 hηξ
          rw [ih η.1 η.2 hηξ.le] at he
          rw [ih η.1 η.2 hηξ.le, he]
        have hne1 : (stepSet z₁ β (fun η => g z₁ η.1)).Nonempty :=
          ⟨z₁, fun η => ⟨(hhit z₁).choose_spec.2 η.1 (lt_of_lt_of_le η.2 hβξ), rfl⟩⟩
        have hne2 : (stepSet z₂ β (fun η => g z₂ η.1)).Nonempty := hSeq ▸ hne1
        rw [g_eq z₁ β, g_eq z₂ β, dif_pos hne1, dif_pos hne2]
        simp_rw [hSeq]
      exact (hhit z₁).choose_spec.1.symm.trans
        ((hagree (idx z₁) le_rfl).trans (hξ.symm ▸ (hhit z₂).choose_spec.1))
    have hcard_le : #X ≤ τ := by
      calc #X ≤ #Prof := Cardinal.mk_le_of_injective hinj
        _ = Cardinal.sum fun ξ : J => #C ^ #({η : J // η < ξ}) := by
            simp [Prof, Cardinal.mk_sigma]
        _ ≤ Cardinal.sum fun _ : J => τ := by
            refine Cardinal.sum_le_sum _ _ fun ξ => ?_
            have hinit : #({η : J // η < ξ}) ≤ κ := by
              have ho : Ordinal.typein ((· < ·) : J → J → Prop) ξ < (Order.succ κ).ord := by
                simpa [J] using Ordinal.typein_lt_type ((· < ·) : J → J → Prop) ξ
              have hlt : #({η : J // η < ξ}) < Order.succ κ := by
                have hc : (Ordinal.typein ((· < ·) : J → J → Prop) ξ).card = #({η : J // η < ξ}) := by
                  simp [Ordinal.card_typein]
                rw [← hc]
                exact by_contra fun hge => not_le_of_gt ho ((Cardinal.ord_le_ord.mpr (not_lt.mp hge)).trans (Cardinal.ord_card_le _))
              exact Order.le_of_lt_succ hlt
            exact (Cardinal.power_le_power_left (Cardinal.mk_ne_zero C) hinit).trans hC
        _ = #J * τ := by simp
        _ ≤ τ * τ := mul_le_mul' (by rwa [hJ]) le_rfl
        _ = τ := Cardinal.mul_eq_self hτ
    exact not_lt_of_ge hcard_le (hX ▸ Order.lt_succ τ)

/-- Full 3-tuple Erdős–Rado at `μ0 = (c3)⁺`: `μ0 → ((c1)⁺)³_{c1}`. -/
theorem erdos_rado_mu0 {C : Type} [Nonempty C] (hC : #C ≤ c1)
    (col : Points μ0 → Points μ0 → Points μ0 → C) :
    ∃ (f : (Order.succ c1).ord.ToType → Points μ0) (c₀ : C),
      StrictMono f ∧ ∀ α β γ, α < β → β < γ → col (f α) (f β) (f γ) = c₀ := by
  classical
  have hpow2 : #C ^ c2 ≤ c3 := by
    calc #C ^ c2 ≤ c1 ^ c2 := Cardinal.power_le_power_right hC
      _ ≤ (2 ^ c1) ^ c2 := Cardinal.power_le_power_right c1_lt_c2.le
      _ = 2 ^ (c1 * c2) := (Cardinal.power_mul).symm
      _ = 2 ^ c2 := by rw [Cardinal.mul_eq_right aleph0_le_c2 c1_lt_c2.le (aleph0_pos.trans aleph0_lt_c1).ne']
      _ = c3 := rfl
  obtain ⟨H₂, hH₂, hmono3⟩ := end_homog_3 aleph0_le_c2 aleph0_le_c3 (mk_points μ0)
    (Order.succ_le_of_lt c2_lt_c3) hpow2 col
  let c_def : C := Classical.arbitrary C
  let col₂ : H₂ → H₂ → C := fun x y =>
    if h : ∃ z : H₂, y < z then col x.1 y.1 h.choose.1 else c_def
  have hpow1 : #C ^ c1 ≤ c2 := by
    calc #C ^ c1 ≤ c1 ^ c1 := Cardinal.power_le_power_right hC
      _ = 2 ^ c1 := Cardinal.power_self_eq aleph0_le_c1
      _ = c2 := rfl
  obtain ⟨H₁, hH₁, hmono2⟩ := end_homog_2 aleph0_le_c1 aleph0_le_c2 hH₂
    (Order.succ_le_of_lt c1_lt_c2) hpow1 col₂
  let col₁ : H₁ → C := fun x =>
    if h : ∃ y : H₁, x < y then col₂ x.1 h.choose.1 else c_def
  have hpig : ∃ c₀ : C, #({x : H₁ | col₁ x = c₀}) = Order.succ c1 := by
    by_contra hall; push Not at hall
    have hle : ∀ c : C, #({x : H₁ | col₁ x = c}) ≤ c1 := fun c =>
      Order.le_of_lt_succ (lt_of_le_of_ne
        ((Cardinal.mk_subtype_le _).trans_eq hH₁) (hall c))
    have hsum : #H₁ ≤ c1 := by
      calc #H₁ = #((c : C) × {x : H₁ // col₁ x = c}) :=
            (Cardinal.mk_congr (Equiv.sigmaFiberEquiv col₁)).symm
        _ = Cardinal.sum (fun c : C => #({x : H₁ | col₁ x = c})) := Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : C => c1) := Cardinal.sum_le_sum _ _ hle
        _ = #C * c1 := by simp
        _ ≤ c1 * c1 := mul_le_mul' hC le_rfl
        _ = c1 := Cardinal.mul_eq_self aleph0_le_c1
    exact not_lt_of_ge hsum (hH₁ ▸ Order.lt_succ c1)
  obtain ⟨c₀, hc₀⟩ := hpig
  let H₀ : Set (Points μ0) := (fun x : H₁ => x.1.1) '' {x : H₁ | col₁ x = c₀}
  have hinj1 : Function.Injective (fun x : H₁ => x.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hH₀_card : #H₀ = Order.succ c1 := by
    rw [Cardinal.mk_image_eq hinj1, hc₀]
  -- Extract strictly increasing `f : (Order.succ c1).ord.ToType → Points μ0` from `H₀`
  have hord_le : Ordinal.type ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) ≤
      Ordinal.type ((· < ·) : H₀ → H₀ → Prop) := by
    rw [Ordinal.type_toType, ← hH₀_card]; exact Cardinal.ord_le_type _
  obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hord_le
  -- `seg : ((· < ·) on (Order.succ c1).ord.ToType) ↪r ((· < ·) on H₀)`
  let g0 : (Order.succ c1).ord.ToType → {x : H₁ | col₁ x = c₀} := fun α =>
    let y : H₀ := seg α
    ⟨(Set.mem_image _ _ _).mp y.2 |>.choose,
      (Set.mem_image _ _ _).mp y.2 |>.choose_spec.1⟩
  have hg0_val : ∀ α, ((g0 α).1.1.1 : Points μ0) = (seg α).1 := fun α =>
    ((Set.mem_image _ _ _).mp (seg α).2).choose_spec.2
  have hg0_sm : StrictMono (fun α => (g0 α).1.1.1) := fun α β h => by
    change ((g0 α).1.1.1 : Points μ0) < (g0 β).1.1.1
    rw [hg0_val, hg0_val]; exact seg.lt_iff_lt.mpr h
  have hno_max : ∀ α : (Order.succ c1).ord.ToType, ∃ β, α < β := fun α => by
    by_contra hall; push Not at hall
    have hord := Ordinal.typein_lt_type ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) α
    have hlim : Order.IsSuccLimit (Order.succ c1).ord :=
      Cardinal.isSuccLimit_ord (aleph0_le_c1.trans (Order.le_succ c1))
    have ht : Ordinal.type ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) = (Order.succ c1).ord :=
      Ordinal.type_toType _
    have hsucc : Order.succ (Ordinal.typein ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) α) <
        Ordinal.type ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) := by
      rw [ht] at hord ⊢
      exact hlim.succ_lt hord
    let β := Ordinal.enum ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) ⟨Order.succ (Ordinal.typein ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop) α), hsucc⟩
    have hlt : α < β := by
      rw [← Ordinal.typein_lt_typein ((· < ·) : (Order.succ c1).ord.ToType → _ → Prop),
        Ordinal.typein_enum]
      exact Order.lt_succ _
    exact not_lt_of_ge (hall β) hlt
  refine ⟨fun α => (g0 α).1.1.1, c₀, hg0_sm, ?_⟩
  intro α β γ hαβ hβγ
  let x : H₁ := (g0 α).1
  let y : H₁ := (g0 β).1
  let z : H₁ := (g0 γ).1
  have hxy : x < y := hg0_sm hαβ
  have hyz : y < z := hg0_sm hβγ
  have hx_col : col₁ x = c₀ := (g0 α).2
  have hex1 : ∃ y' : H₁, x < y' := ⟨y, hxy⟩
  have h1 : col₂ x.1 y.1 = c₀ := by
    rw [← hx_col]; dsimp only [col₁]; rw [dif_pos hex1]
    exact hmono2 x.1 x.2 y.1 y.2 hex1.choose.1 hex1.choose.2 hxy hex1.choose_spec
  have hex2 : ∃ z' : H₂, y.1 < z' := ⟨z.1, hyz⟩
  have h2 : col₂ x.1 y.1 = col x.1.1 y.1.1 hex2.choose.1 := dif_pos hex2
  exact (hmono3 x.1.1 x.1.2 y.1.1 y.1.2 z.1.1 z.1.2 hex2.choose.1 hex2.choose.2
    hxy hyz hex2.choose_spec).trans (h2.symm.trans h1)

end ErdosRado3

/-! ### 4. Proof of `Delta 2 ℵ₀ μ0` from 3-tuple Erdős–Rado + bipartite ordinal thinning -/

section ProveDelta

theorem wellOrder_orderIso_unique {A B : Type} [LinearOrder A] [LinearOrder B]
    [IsWellOrder A (· < ·)] (e₁ e₂ : A ≃o B) : e₁ = e₂ := by
  ext x
  by_contra hne
  have hwf := IsWellFounded.wf (r := ((· < ·) : A → A → Prop))
  let S : Set A := {a : A | e₁ a ≠ e₂ a}
  have hS : S.Nonempty := ⟨x, hne⟩
  let m := WellFounded.min hwf S hS
  have hm : e₁ m ≠ e₂ m := WellFounded.min_mem hwf S hS
  have hprev : ∀ a < m, e₁ a = e₂ a := fun a ha =>
    of_not_not fun h => WellFounded.not_lt_min hwf S h ha
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · obtain ⟨a, ha⟩ := e₂.surjective (e₁ m)
    have ham : a < m := e₂.lt_iff_lt.mp (ha.symm ▸ hlt)
    exact (e₁.lt_iff_lt.mpr ham).ne ((hprev a ham).trans ha)
  · obtain ⟨a, ha⟩ := e₁.surjective (e₂ m)
    have ham : a < m := e₁.lt_iff_lt.mp (ha.symm ▸ hgt)
    exact (e₂.lt_iff_lt.mpr ham).ne ((hprev a ham).symm.trans ha)

theorem no_strictAnti_wellOrder {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    (f : ℕ → X) : ¬ StrictAnti f := by
  intro hf
  have hwf := IsWellFounded.wf (r := ((· < ·) : X → X → Prop))
  let S := Set.range f
  have hS : S.Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := WellFounded.min_mem hwf S hS
  have hmem : f (n + 1) ∈ S := ⟨n + 1, rfl⟩
  exact WellFounded.not_lt_min hwf S hmem (hn ▸ hf (Nat.lt_succ_self n))

theorem strictMono_of_infinite_wellOrder {X : Type} [LinearOrder X] [IsWellOrder X (· < ·)]
    {S : Set X} (hS : S.Infinite) : ∃ f : ℕ → X, StrictMono f ∧ ∀ n, f n ∈ S := by
  have hwf := IsWellFounded.wf (r := ((· < ·) : X → X → Prop))
  have step : ∀ T : Set X, T.Infinite → ∃ m ∈ T, {x ∈ T | m < x}.Infinite := fun T hT => by
    let m := WellFounded.min hwf T hT.nonempty
    refine ⟨m, WellFounded.min_mem hwf T hT.nonempty, ?_⟩
    have heq : {x ∈ T | m < x} = T \ {m} := by
      ext x; constructor
      · exact fun ⟨h1, h2⟩ => ⟨h1, h2.ne'⟩
      · rintro ⟨h1, h2⟩
        have hle : m ≤ x := not_lt.mp (WellFounded.not_lt_min hwf T h1)
        exact ⟨h1, lt_of_le_of_ne hle (Ne.symm h2)⟩
    rw [heq]; exact Set.Infinite.sdiff hT (Set.finite_singleton m)
  let seq : ℕ → {T : Set X // T ⊆ S ∧ T.Infinite} :=
    Nat.rec ⟨S, Subset.rfl, hS⟩ fun _ cur =>
      let m := (step cur.1 cur.2.2).choose
      ⟨{x ∈ cur.1 | m < x}, fun _ hx => cur.2.1 hx.1, (step cur.1 cur.2.2).choose_spec.2⟩
  let f : ℕ → X := fun n => (step (seq n).1 (seq n).2.2).choose
  have hmem_n : ∀ n, f n ∈ (seq n).1 := fun n => (step (seq n).1 (seq n).2.2).choose_spec.1
  have hsub : ∀ n m, n < m → (seq m).1 ⊆ {x ∈ (seq n).1 | f n < x} := by
    intro n m hlt
    induction hlt with
    | refl => exact Subset.rfl
    | step _ ih => exact fun _ hx => ih hx.1
  exact ⟨f, fun n m hlt => (hsub n m hlt (hmem_n m)).2, fun n => (seq n).2.1 (hmem_n n)⟩

abbrev Idx1 : Type := (Order.succ c1).ord.ToType

theorem idx1_exists_gt_countable (S : Set Idx1) (hS : S.Countable) :
    ∃ γ : Idx1, ∀ s ∈ S, s < γ := by
  have hcard : #S < Order.succ c1 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hS).trans_lt
      (aleph0_lt_c1.trans (Order.lt_succ c1))
  have hreg : (Order.succ c1).IsRegular := Cardinal.isRegular_succ aleph0_le_c1
  let g : S → Ordinal := fun s => Ordinal.typein ((· < ·) : Idx1 → Idx1 → Prop) s.1
  have hlt : ∀ s : S, g s < (Order.succ c1).ord := fun s => by
    simpa [Idx1] using Ordinal.typein_lt_type ((· < ·) : Idx1 → Idx1 → Prop) s.1
  have hsup_lt : (⨆ s, g s) < (Order.succ c1).ord :=
    Ordinal.iSup_lt_of_lt_cof (hreg.cof_ord.symm ▸ hcard) hlt
  have hsucc_lt : Order.succ (⨆ s, g s) <
      Ordinal.type ((· < ·) : Idx1 → Idx1 → Prop) := by
    rw [Ordinal.type_toType]
    exact (Cardinal.isSuccLimit_ord (aleph0_le_c1.trans (Order.le_succ c1))).succ_lt hsup_lt
  refine ⟨Ordinal.enum ((· < ·) : Idx1 → Idx1 → Prop) ⟨Order.succ (⨆ s, g s), hsucc_lt⟩, fun s hs => ?_⟩
  rw [← Ordinal.typein_lt_typein ((· < ·) : Idx1 → Idx1 → Prop), Ordinal.typein_enum]
  exact (le_ciSup (f := g) Ordinal.bddAbove_of_small (⟨s, hs⟩ : S)).trans_lt (Order.lt_succ _)

noncomputable def succIdx1 (α : Idx1) : Idx1 :=
  (idx1_exists_gt_countable {α} (Set.countable_singleton α)).choose

theorem lt_succIdx1 (α : Idx1) : α < succIdx1 α :=
  (idx1_exists_gt_countable {α} (Set.countable_singleton α)).choose_spec α rfl

noncomputable def natIdx1 : ℕ → Idx1
  | 0 => (idx1_exists_gt_countable ∅ Set.countable_empty).choose
  | n + 1 => succIdx1 (natIdx1 n)

theorem strictMono_natIdx1 : StrictMono natIdx1 :=
  strictMono_nat_of_lt_succ fun n => lt_succIdx1 (natIdx1 n)

abbrev TripleCode : Type := Set ℕ × Set (ℕ × ℕ) × (Fin 9 → Set ℕ)

theorem mk_tripleCode_le_c1 : #TripleCode ≤ c1 := by
  have hN : #(Set ℕ) = c1 := by simp [c1]
  have hNN : #(Set (ℕ × ℕ)) = c1 := by
    rw [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.mul_eq_self le_rfl]; rfl
  have hF : #(Fin 9 → Set ℕ) = c1 := by
    have he : #(Fin 9 → Set ℕ) = #(Set (Fin 9 × ℕ)) :=
      Cardinal.mk_congr ⟨fun f p => p.2 ∈ f p.1, fun S i => {n | (i, n) ∈ S},
        fun _ => rfl, fun _ => rfl⟩
    rw [he, Cardinal.mk_set, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_nat]
    change (2 : Cardinal.{0}) ^ ((9 : Cardinal.{0}) * ℵ₀) = c1
    have hm : (9 : Cardinal.{0}) * ℵ₀ = ℵ₀ := by simp
    rw [hm]; rfl
  rw [show #TripleCode = #(Set ℕ) * (#(Set (ℕ × ℕ)) * #(Fin 9 → Set ℕ)) by
    simp [TripleCode, Cardinal.mk_prod], hN, hNN, hF,
    Cardinal.mul_eq_self aleph0_le_c1, Cardinal.mul_eq_self aleph0_le_c1]

theorem carries_of_preimage {X Tag : Type} [LinearOrder X] {a b : Set X}
    (Φa : Tag → X) (Φb : Tag → X) (e : a ≃o b)
    (ha : ∀ s, Φa s ∈ a) (hb : ∀ s, Φb s ∈ b)
    (he : ∀ s, (e ⟨Φa s, ha s⟩).1 = Φb s)
    (M : Set Tag) {p q : Set X} (hp : p = Φa '' M) (hq : q = Φb '' M) :
    Carries e p q := by
  have hpa : p ⊆ a := by rw [hp]; rintro _ ⟨s, _, rfl⟩; exact ha s
  have hqb : q ⊆ b := by rw [hq]; rintro _ ⟨s, _, rfl⟩; exact hb s
  have hmap : ∀ x : p, (e ⟨x.1, hpa x.2⟩).1 ∈ q := by
    rintro ⟨_, hx⟩; rw [hp] at hx; rcases hx with ⟨s, hs, rfl⟩
    rw [he s, hq]; exact ⟨s, hs, rfl⟩
  have hmap_inv : ∀ y : q, (e.symm ⟨y.1, hqb y.2⟩).1 ∈ p := by
    rintro ⟨_, hy⟩; rw [hq] at hy; rcases hy with ⟨s, hs, rfl⟩
    have h1 : e.symm ⟨Φb s, hb s⟩ = ⟨Φa s, ha s⟩ :=
      e.symm_apply_eq.mpr (Subtype.ext (he s).symm)
    rw [h1, hp]; exact ⟨s, hs, rfl⟩
  refine ⟨hpa, hqb,
    { toFun := fun x => ⟨(e ⟨x.1, hpa x.2⟩).1, hmap x⟩
      invFun := fun y => ⟨(e.symm ⟨y.1, hqb y.2⟩).1, hmap_inv y⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_rel_iff' := fun {x₁ x₂} => by
        change e ⟨x₁.1, hpa x₁.2⟩ ≤ e ⟨x₂.1, hpa x₂.2⟩ ↔ x₁ ≤ x₂
        rw [e.map_rel_iff]; rfl },
    fun _ => rfl⟩

theorem orderIso_of_cmp_eq {X Tag : Type} [LinearOrder X] {a b : Set X}
    (Φa : Tag → X) (Φb : Tag → X)
    (ha : a = Set.range Φa) (hb : b = Set.range Φb)
    (hcmp : ∀ s t : Tag, Φa s < Φa t ↔ Φb s < Φb t) :
    ∃ (e : a ≃o b) (ha' : ∀ s, Φa s ∈ a) (_ : ∀ s, Φb s ∈ b),
      ∀ s, (e ⟨Φa s, ha' s⟩).1 = Φb s := by
  have heq : ∀ s t : Tag, Φa s = Φa t ↔ Φb s = Φb t := fun s t => by
    simp only [le_antisymm_iff, ← not_lt, hcmp]
  have ha' : ∀ s, Φa s ∈ a := fun s => ha ▸ ⟨s, rfl⟩
  have hb' : ∀ s, Φb s ∈ b := fun s => hb ▸ ⟨s, rfl⟩
  have hex_a : ∀ x : a, ∃ s, Φa s = x.1 := fun x => by
    have : x.1 ∈ Set.range Φa := ha ▸ x.2; exact this
  have hex_b : ∀ y : b, ∃ s, Φb s = y.1 := fun y => by
    have : y.1 ∈ Set.range Φb := hb ▸ y.2; exact this
  refine ⟨{
    toFun := fun x => ⟨Φb (hex_a x).choose, hb' _⟩
    invFun := fun y => ⟨Φa (hex_b y).choose, ha' _⟩
    left_inv := fun x => Subtype.ext <| by
      have h1 : Φb (hex_b ⟨Φb (hex_a x).choose, hb' _⟩).choose = Φb (hex_a x).choose :=
        (hex_b _).choose_spec
      exact ((heq _ _).mpr h1).trans (hex_a x).choose_spec
    right_inv := fun y => Subtype.ext <| by
      have h1 : Φa (hex_a ⟨Φa (hex_b y).choose, ha' _⟩).choose = Φa (hex_b y).choose :=
        (hex_a _).choose_spec
      exact ((heq _ _).mp h1).trans (hex_b y).choose_spec
    map_rel_iff' := fun {x₁ x₂} => by
      change Φb (hex_a x₁).choose ≤ Φb (hex_a x₂).choose ↔ x₁.1 ≤ x₂.1
      rw [← not_lt, ← hcmp, (hex_a x₁).choose_spec, (hex_a x₂).choose_spec, not_lt] }, ha', hb', fun s =>
    (heq _ _).mp (hex_a ⟨Φa s, ha' s⟩).choose_spec⟩

theorem exists_pair_system (raw : Finset (Points μ0) → Set (Points μ0))
    (hraw : ∀ u, u.card = 2 → #(raw u) ≤ ℵ₀) :
    let R : Points μ0 → Points μ0 → Set (Points μ0) := fun x y => raw {x, y} ∪ {x, y}
    let i0 := natIdx1 0; let i1 := natIdx1 1
    ∃ (h : Idx1 → Points μ0) (hh_sm : StrictMono h)
      (ρ : Type) (_ : LinearOrder ρ) (_ : IsWellOrder ρ (· < ·)) (_ : Countable ρ)
      (π : ∀ {α β : Idx1}, α < β → (ρ ≃o ↥(R (h α) (h β)))),
      (∀ {α β : Idx1} (hαβ : α < β) (ξ : ρ),
        (π hαβ ξ).1 ∈ raw {h α, h β} ↔ (π (strictMono_natIdx1 (by decide : 0 < 1)) ξ).1 ∈ raw {h i0, h i1}) ∧
      (∀ {α β : Idx1} (hαβ : α < β) (ξ : ρ),
        (π hαβ ξ).1 = h α ↔ (π (strictMono_natIdx1 (by decide : 0 < 1)) ξ).1 = h i0) ∧
      (∀ {α β : Idx1} (hαβ : α < β) (ξ : ρ),
        (π hαβ ξ).1 = h β ↔ (π (strictMono_natIdx1 (by decide : 0 < 1)) ξ).1 = h i1) ∧
      (∀ {α β γ α' β' γ' : Idx1} (h1 : α < β) (h2 : β < γ) (h1' : α' < β') (h2' : β' < γ')
        (k₁ k₂ : Fin 3) (ξ₁ ξ₂ : ρ),
        (match k₁ with | 0 => (π h1 ξ₁).1 | 1 => (π (h1.trans h2) ξ₁).1 | 2 => (π h2 ξ₁).1) <
        (match k₂ with | 0 => (π h1 ξ₂).1 | 1 => (π (h1.trans h2) ξ₂).1 | 2 => (π h2 ξ₂).1) ↔
        (match k₁ with | 0 => (π h1' ξ₁).1 | 1 => (π (h1'.trans h2') ξ₁).1 | 2 => (π h2' ξ₁).1) <
        (match k₂ with | 0 => (π h1' ξ₂).1 | 1 => (π (h1'.trans h2') ξ₂).1 | 2 => (π h2' ξ₂).1)) := by
  classical
  intro R i0 i1
  have hR_cnt : ∀ {x y : Points μ0}, x < y → (R x y).Countable := fun {x y} hxy =>
    (Cardinal.le_aleph0_iff_set_countable.mp (hraw {x, y} (Finset.card_pair hxy.ne))).union
      ((Set.countable_singleton y).insert x)
  let U3 : Points μ0 → Points μ0 → Points μ0 → Set (Points μ0) :=
    fun x y z => R x y ∪ R x z ∪ R y z
  have hU3_inj : ∀ x y z : Points μ0,
      ∃ g : Points μ0 → ℕ, ∀ a b, x < y → y < z → a ∈ U3 x y z → b ∈ U3 x y z →
        g a = g b → a = b := fun x y z => by
    by_cases h : x < y ∧ y < z
    · have hcnt : (U3 x y z).Countable :=
        ((hR_cnt h.1).union (hR_cnt (h.1.trans h.2))).union (hR_cnt h.2)
      have hle : #(U3 x y z) ≤ #ℕ := by
        rw [Cardinal.mk_nat]; exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
      rcases hle with ⟨⟨f, hf⟩⟩
      refine ⟨fun a => if ha : a ∈ U3 x y z then f ⟨a, ha⟩ else 0,
        fun a b _ _ ha hb he => ?_⟩
      simp only [dif_pos ha, dif_pos hb] at he
      exact congr_arg Subtype.val (hf he)
    · exact ⟨fun _ => 0, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
  let enc : Points μ0 → Points μ0 → Points μ0 → Points μ0 → ℕ :=
    fun x y z => (hU3_inj x y z).choose
  let mk9 : Points μ0 → Points μ0 → Points μ0 → Fin 9 → Set (Points μ0) :=
    fun x y z k =>
      match k with
      | 0 => R x y | 1 => R x z | 2 => R y z
      | 3 => raw {x, y} | 4 => raw {x, z} | 5 => raw {y, z}
      | 6 => {x} | 7 => {y} | 8 => {z}
  have mk9_sub : ∀ x y z k, mk9 x y z k ⊆ U3 x y z := by
    intro x y z k w hw; fin_cases k <;> simp only [mk9] at hw <;>
      simp only [U3, R, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢ <;> tauto
  let tcol : Points μ0 → Points μ0 → Points μ0 → TripleCode := fun x y z =>
    let g := enc x y z
    let U := U3 x y z
    (g '' U,
     {p : ℕ × ℕ | ∃ a ∈ U, ∃ b ∈ U, g a = p.1 ∧ g b = p.2 ∧ a < b},
     fun k => g '' mk9 x y z k)
  obtain ⟨h, c₀, hh_sm, hh_hom⟩ := erdos_rado_mu0 mk_tripleCode_le_c1 tcol
  -- From `tcol x y z = tcol x' y' z'`, obtain an order iso `U3 x y z ≃o U3 x' y' z'` preserving all 9 sets
  have triple_iso : ∀ {α β γ α' β' γ' : Idx1}, α < β → β < γ → α' < β' → β' < γ' →
      ∃ e : ↥(U3 (h α) (h β) (h γ)) ≃o ↥(U3 (h α') (h β') (h γ')),
        ∀ (k : Fin 9) (w : U3 (h α) (h β) (h γ)),
          w.1 ∈ mk9 (h α) (h β) (h γ) k ↔ (e w).1 ∈ mk9 (h α') (h β') (h γ') k := by
    intro α β γ α' β' γ' h1 h2 h1' h2'
    have heq : tcol (h α) (h β) (h γ) = tcol (h α') (h β') (h γ') :=
      (hh_hom α β γ h1 h2).trans (hh_hom α' β' γ' h1' h2').symm
    set x := h α; set y := h β; set z := h γ
    set x' := h α'; set y' := h β'; set z' := h γ'
    have hinj1 := (hU3_inj x y z).choose_spec
    have hinj2 := (hU3_inj x' y' z').choose_spec
    have hdom : enc x y z '' U3 x y z = enc x' y' z' '' U3 x' y' z' := congr_arg Prod.fst heq
    have hlt_eq : {p : ℕ × ℕ | ∃ a ∈ U3 x y z, ∃ b ∈ U3 x y z, enc x y z a = p.1 ∧ enc x y z b = p.2 ∧ a < b} =
        {p : ℕ × ℕ | ∃ a ∈ U3 x' y' z', ∃ b ∈ U3 x' y' z', enc x' y' z' a = p.1 ∧ enc x' y' z' b = p.2 ∧ a < b} :=
      congr_arg (fun q => q.2.1) heq
    have hmk_eq : ∀ k : Fin 9, enc x y z '' mk9 x y z k = enc x' y' z' '' mk9 x' y' z' k :=
      fun k => congr_fun (congr_arg (fun q => q.2.2) heq) k
    have fwd : ∀ w : U3 x y z, ∃ w' : U3 x' y' z', enc x' y' z' w'.1 = enc x y z w.1 := fun w => by
      have : enc x y z w.1 ∈ enc x' y' z' '' U3 x' y' z' := hdom ▸ ⟨w.1, w.2, rfl⟩
      rcases this with ⟨a, ha, he⟩; exact ⟨⟨a, ha⟩, he⟩
    have bwd : ∀ w' : U3 x' y' z', ∃ w : U3 x y z, enc x y z w.1 = enc x' y' z' w'.1 := fun w' => by
      have : enc x' y' z' w'.1 ∈ enc x y z '' U3 x y z := hdom.symm ▸ ⟨w'.1, w'.2, rfl⟩
      rcases this with ⟨a, ha, he⟩; exact ⟨⟨a, ha⟩, he⟩
    let e : ↥(U3 x y z) ≃o ↥(U3 x' y' z') :=
      { toFun := fun w => (fwd w).choose
        invFun := fun w' => (bwd w').choose
        left_inv := fun w => Subtype.ext <| hinj1 _ _ (hh_sm h1) (hh_sm h2)
          (bwd _).choose.2 w.2 ((bwd _).choose_spec.trans (fwd w).choose_spec)
        right_inv := fun w' => Subtype.ext <| hinj2 _ _ (hh_sm h1') (hh_sm h2')
          (fwd _).choose.2 w'.2 ((fwd _).choose_spec.trans (bwd w').choose_spec)
        map_rel_iff' := fun {w₁ w₂} => by
          have hmem : (enc x y z w₂.1, enc x y z w₁.1) ∈
              {p : ℕ × ℕ | ∃ a ∈ U3 x y z, ∃ b ∈ U3 x y z, enc x y z a = p.1 ∧ enc x y z b = p.2 ∧ a < b} ↔
              w₂ < w₁ := by
            refine ⟨fun ⟨a, ha, b, hb, ea, eb, hab⟩ => ?_, fun h => ⟨w₂.1, w₂.2, w₁.1, w₁.2, rfl, rfl, h⟩⟩
            rwa [hinj1 _ _ (hh_sm h1) (hh_sm h2) ha w₂.2 ea,
                 hinj1 _ _ (hh_sm h1) (hh_sm h2) hb w₁.2 eb] at hab
          have hmem' : (enc x y z w₂.1, enc x y z w₁.1) ∈
              {p : ℕ × ℕ | ∃ a ∈ U3 x' y' z', ∃ b ∈ U3 x' y' z', enc x' y' z' a = p.1 ∧ enc x' y' z' b = p.2 ∧ a < b} ↔
              (fwd w₂).choose < (fwd w₁).choose := by
            refine ⟨fun ⟨a, ha, b, hb, ea, eb, hab⟩ => ?_,
              fun h => ⟨_, (fwd w₂).choose.2, _, (fwd w₁).choose.2, (fwd w₂).choose_spec, (fwd w₁).choose_spec, h⟩⟩
            rwa [hinj2 _ _ (hh_sm h1') (hh_sm h2') ha (fwd w₂).choose.2 (ea.trans (fwd w₂).choose_spec.symm),
                 hinj2 _ _ (hh_sm h1') (hh_sm h2') hb (fwd w₁).choose.2 (eb.trans (fwd w₁).choose_spec.symm)] at hab
          change (fwd w₁).choose ≤ (fwd w₂).choose ↔ w₁ ≤ w₂
          simp only [← not_lt]
          exact not_congr (hmem'.symm.trans (hlt_eq ▸ hmem)) }
    refine ⟨e, fun k w => ?_⟩
    have hew : enc x' y' z' (e w).1 = enc x y z w.1 := (fwd w).choose_spec
    constructor
    · intro hw
      have : enc x y z w.1 ∈ enc x' y' z' '' mk9 x' y' z' k := hmk_eq k ▸ ⟨w.1, hw, rfl⟩
      rcases this with ⟨a, ha, ea⟩
      rwa [← hinj2 _ _ (hh_sm h1') (hh_sm h2') (mk9_sub _ _ _ k ha) (e w).2 (ea.trans hew.symm)]
    · intro hw
      have : enc x' y' z' (e w).1 ∈ enc x y z '' mk9 x y z k := (hmk_eq k).symm ▸ ⟨(e w).1, hw, rfl⟩
      rcases this with ⟨a, ha, ea⟩
      rwa [← hinj1 _ _ (hh_sm h1) (hh_sm h2) (mk9_sub _ _ _ k ha) w.2 (ea.trans hew)]
  -- Extract restriction iso between marked subsets of `U3`
  have restrict_iso : ∀ {U V : Set (Points μ0)} (e : U ≃o V) {P Q : Set (Points μ0)}
      (hP : P ⊆ U) (hQ : Q ⊆ V) (hiff : ∀ w : U, w.1 ∈ P ↔ (e w).1 ∈ Q),
      ∃ f : P ≃o Q, ∀ p : P, (f p).1 = (e ⟨p.1, hP p.2⟩).1 := by
    intro U V e P Q hP hQ hiff
    refine ⟨{
      toFun := fun p => ⟨(e ⟨p.1, hP p.2⟩).1, (hiff ⟨p.1, hP p.2⟩).mp p.2⟩
      invFun := fun q => ⟨(e.symm ⟨q.1, hQ q.2⟩).1, by
        have := hiff (e.symm ⟨q.1, hQ q.2⟩); rw [e.apply_symm_apply] at this; exact this.mpr q.2⟩
      left_inv := fun p => by ext; simp
      right_inv := fun q => by ext; simp
      map_rel_iff' := fun {p₁ p₂} => by
        change e ⟨p₁.1, hP p₁.2⟩ ≤ e ⟨p₂.1, hP p₂.2⟩ ↔ p₁ ≤ p₂
        rw [e.map_rel_iff]; rfl }, fun _ => rfl⟩
  have hrec : ∀ {U V : Set (Points μ0)} (e : U ≃o V) {P Q : Set (Points μ0)}
      (hP : P ⊆ U) (hQ : Q ⊆ V) (hiff : ∀ w : U, w.1 ∈ P ↔ (e w).1 ∈ Q),
      ∃ f : P ≃o Q, ∀ p : P, (f p).1 = (e ⟨p.1, hP p.2⟩).1 := restrict_iso
  let i2 := natIdx1 2
  have hi01 : i0 < i1 := strictMono_natIdx1 (by decide : 0 < 1)
  have hi12 : i1 < i2 := strictMono_natIdx1 (by decide : 1 < 2)
  let ρ : Type := ↥(R (h i0) (h i1))
  have hρ_cnt : Countable ρ := Set.countable_coe_iff.mpr (hR_cnt (hh_sm hi01))
  have pair_iso_ex : ∀ {α β : Idx1}, α < β →
      ∃ f : ρ ≃o ↥(R (h α) (h β)),
        (∀ ξ : ρ, ξ.1 ∈ raw {h i0, h i1} ↔ (f ξ).1 ∈ raw {h α, h β}) ∧
        (∀ ξ : ρ, ξ.1 = h i0 ↔ (f ξ).1 = h α) ∧
        (∀ ξ : ρ, ξ.1 = h i1 ↔ (f ξ).1 = h β) := by
    intro α β hαβ
    obtain ⟨e, he⟩ := triple_iso hi01 hi12 hαβ (lt_succIdx1 β)
    obtain ⟨f, hf⟩ := hrec e (mk9_sub _ _ _ 0) (mk9_sub _ _ _ 0) (he 0)
    refine ⟨f, fun ξ => ?_, fun ξ => ?_, fun ξ => ?_⟩
    · simpa [mk9, hf ξ] using he 3 ⟨ξ.1, mk9_sub _ _ _ 0 ξ.2⟩
    · simpa [mk9, hf ξ] using he 6 ⟨ξ.1, mk9_sub _ _ _ 0 ξ.2⟩
    · simpa [mk9, hf ξ] using he 7 ⟨ξ.1, mk9_sub _ _ _ 0 ξ.2⟩
  let π : ∀ {α β : Idx1}, α < β → (ρ ≃o ↥(R (h α) (h β))) := fun hαβ => (pair_iso_ex hαβ).choose
  have hπ01 : π hi01 = OrderIso.refl ρ := wellOrder_orderIso_unique _ _
  have hπ01_val : ∀ ξ : ρ, (π hi01 ξ).1 = ξ.1 := fun ξ => by rw [hπ01]; rfl
  refine ⟨h, hh_sm, ρ, inferInstance, inferInstance, hρ_cnt, @π,
    fun hαβ ξ => by rw [hπ01_val]; exact ((pair_iso_ex hαβ).choose_spec.1 ξ).symm,
    fun hαβ ξ => by rw [hπ01_val]; exact ((pair_iso_ex hαβ).choose_spec.2.1 ξ).symm,
    fun hαβ ξ => by rw [hπ01_val]; exact ((pair_iso_ex hαβ).choose_spec.2.2 ξ).symm, ?_⟩
  intro α β γ α' β' γ' h1 h2 h1' h2' k₁ k₂ ξ₁ ξ₂
  obtain ⟨e, he⟩ := triple_iso h1 h2 h1' h2'
  let tsel : ∀ {a b c : Idx1}, a < b → b < c → Fin 3 → ρ → Points μ0 := fun p q k ξ =>
    match k with | 0 => (π p ξ).1 | 1 => (π (p.trans q) ξ).1 | 2 => (π q ξ).1
  have hcomm : ∀ (k : Fin 3) (ξ : ρ),
      ∃ hk : tsel h1 h2 k ξ ∈ U3 (h α) (h β) (h γ),
        (e ⟨tsel h1 h2 k ξ, hk⟩).1 = tsel h1' h2' k ξ := fun k ξ => by
    fin_cases k
    · obtain ⟨f, hf⟩ := hrec e (mk9_sub _ _ _ 0) (mk9_sub _ _ _ 0) (he 0)
      have hu : (π h1).trans f = π h1' := wellOrder_orderIso_unique _ _
      exact ⟨mk9_sub _ _ _ 0 (π h1 ξ).2,
        (hf (π h1 ξ)).symm.trans (congr_arg Subtype.val (DFunLike.congr_fun hu ξ))⟩
    · obtain ⟨f, hf⟩ := hrec e (mk9_sub _ _ _ 1) (mk9_sub _ _ _ 1) (he 1)
      have hu : (π (h1.trans h2)).trans f = π (h1'.trans h2') := wellOrder_orderIso_unique _ _
      exact ⟨mk9_sub _ _ _ 1 (π (h1.trans h2) ξ).2,
        (hf (π (h1.trans h2) ξ)).symm.trans (congr_arg Subtype.val (DFunLike.congr_fun hu ξ))⟩
    · obtain ⟨f, hf⟩ := hrec e (mk9_sub _ _ _ 2) (mk9_sub _ _ _ 2) (he 2)
      have hu : (π h2).trans f = π h2' := wellOrder_orderIso_unique _ _
      exact ⟨mk9_sub _ _ _ 2 (π h2 ξ).2,
        (hf (π h2 ξ)).symm.trans (congr_arg Subtype.val (DFunLike.congr_fun hu ξ))⟩
  obtain ⟨hk1, he1⟩ := hcomm k₁ ξ₁
  obtain ⟨hk2, he2⟩ := hcomm k₂ ξ₂
  change tsel h1 h2 k₁ ξ₁ < tsel h1 h2 k₂ ξ₂ ↔ tsel h1' h2' k₁ ξ₁ < tsel h1' h2' k₂ ξ₂
  rw [← he1, ← he2]
  exact (e.lt_iff_lt (x := ⟨tsel h1 h2 k₁ ξ₁, hk1⟩) (y := ⟨tsel h1 h2 k₂ ξ₂, hk2⟩)).symm

theorem delta_two_aleph0_mu0 : Delta 2 ℵ₀ μ0 := by
  classical
  intro raw hraw
  let R : Points μ0 → Points μ0 → Set (Points μ0) := fun x y => raw {x, y} ∪ {x, y}
  have hR_cnt : ∀ {x y : Points μ0}, x < y → (R x y).Countable := fun {x y} hxy =>
    (Cardinal.le_aleph0_iff_set_countable.mp (hraw {x, y} (Finset.card_pair hxy.ne))).union
      ((Set.countable_singleton y).insert x)
  let i0 := natIdx1 0; let i1 := natIdx1 1; let i2 := natIdx1 2; let i3 := natIdx1 3
  have hi01 : i0 < i1 := strictMono_natIdx1 (by decide : 0 < 1)
  have hi12 : i1 < i2 := strictMono_natIdx1 (by decide : 1 < 2)
  have hi23 : i2 < i3 := strictMono_natIdx1 (by decide : 2 < 3)
  have hi02 : i0 < i2 := hi01.trans hi12
  have hi03 : i0 < i3 := hi02.trans hi23
  have hi13 : i1 < i3 := hi12.trans hi23
  obtain ⟨h, hh_sm, ρ, _, _, _, π, val_raw, val_fst, val_snd, triple_cmp⟩ :=
    exists_pair_system raw hraw
  let val : ∀ {α β : Idx1}, α < β → ρ → Points μ0 := fun hαβ ξ => (π hαβ ξ).1
  have val_mem : ∀ {α β : Idx1} (hαβ : α < β) (ξ : ρ), val hαβ ξ ∈ R (h α) (h β) :=
    fun hαβ ξ => (π hαβ ξ).2
  have val_surj : ∀ {α β : Idx1} (hαβ : α < β) {z : Points μ0}, z ∈ R (h α) (h β) →
      ∃ ξ : ρ, val hαβ ξ = z := fun {_ _} hαβ {z} hz => by
    obtain ⟨ξ, hξ⟩ := (π hαβ).surjective ⟨z, hz⟩
    exact ⟨ξ, congr_arg Subtype.val hξ⟩
  have val_lt : ∀ {α β : Idx1} (hαβ : α < β) (ξ η : ρ),
      val hαβ ξ < val hαβ η ↔ ξ < η := fun hαβ ξ η => (π hαβ).lt_iff_lt
  let tsel : ∀ {α β γ : Idx1}, α < β → β < γ → Fin 3 → ρ → Points μ0 :=
    fun h1 h2 k ξ => match k with | 0 => val h1 ξ | 1 => val (h1.trans h2) ξ | 2 => val h2 ξ
  have triple_eq : ∀ {α β γ α' β' γ' : Idx1}
      (h1 : α < β) (h2 : β < γ) (h1' : α' < β') (h2' : β' < γ')
      (k₁ k₂ : Fin 3) (ξ₁ ξ₂ : ρ),
      tsel h1 h2 k₁ ξ₁ = tsel h1 h2 k₂ ξ₂ ↔ tsel h1' h2' k₁ ξ₁ = tsel h1' h2' k₂ ξ₂ := by
    intro α β γ α' β' γ' h1 h2 h1' h2' k₁ k₂ ξ₁ ξ₂
    simp only [le_antisymm_iff, ← not_lt]
    rw [triple_cmp h1 h2 h1' h2', triple_cmp h1 h2 h1' h2']
  -- Classify indices: `isL`, `isR`, `isC`
  let isL : ρ → Prop := fun ξ => val hi01 ξ = val hi02 ξ
  let isR : ρ → Prop := fun ξ => val hi02 ξ = val hi12 ξ
  let isC : ρ → Prop := fun ξ => isL ξ ∧ isR ξ
  let valL : Idx1 → ρ → Points μ0 := fun α ξ => val (lt_succIdx1 α) ξ
  let valR : ∀ {β : Idx1}, i0 < β → ρ → Points μ0 := fun hβ ξ => val hβ ξ
  let valC : ρ → Points μ0 := fun ξ => val hi01 ξ
  have isL_eq : ∀ {ξ : ρ}, isL ξ → ∀ {α β₁ β₂ : Idx1} (h1 : α < β₁) (h2 : α < β₂),
      val h1 ξ = val h2 ξ := by
    intro ξ hL α β₁ β₂ h1 h2
    rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
    · exact (triple_eq hi01 hi12 h1 hlt 0 1 ξ ξ).mp hL
    · rfl
    · exact ((triple_eq hi01 hi12 h2 hgt 0 1 ξ ξ).mp hL).symm
  have val_eq_valL : ∀ {ξ : ρ}, isL ξ → ∀ {α β : Idx1} (h1 : α < β), val h1 ξ = valL α ξ :=
    fun {_} hL {_ _} h1 => isL_eq hL h1 (lt_succIdx1 _)
  have isR_eq : ∀ {ξ : ρ}, isR ξ → ∀ {α₁ α₂ β : Idx1} (h1 : α₁ < β) (h2 : α₂ < β),
      val h1 ξ = val h2 ξ := by
    intro ξ hR α₁ α₂ β h1 h2
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact (triple_eq hi01 hi12 hlt h2 1 2 ξ ξ).mp hR
    · rfl
    · exact ((triple_eq hi01 hi12 hgt h1 1 2 ξ ξ).mp hR).symm
  have val_eq_valR : ∀ {ξ : ρ}, isR ξ → ∀ {α β : Idx1} (h1 : α < β) (hβ : i0 < β),
      val h1 ξ = valR hβ ξ := fun {_} hR {_ _} h1 hβ => isR_eq hR h1 hβ
  have val_eq_valC : ∀ {ξ : ρ}, isC ξ → ∀ {α β : Idx1} (h1 : α < β), val h1 ξ = valC ξ := by
    intro ξ ⟨hL, hR⟩ α β h1
    obtain ⟨γ, hγ⟩ := idx1_exists_gt_countable {i1, β} ((Set.countable_singleton β).insert i1)
    have hγ1 : i1 < γ := hγ i1 (by simp)
    have hγb : β < γ := hγ β (by simp)
    calc val h1 ξ = val (h1.trans hγb) ξ := isL_eq hL h1 (h1.trans hγb)
      _ = val (hi01.trans hγ1) ξ := isR_eq hR (h1.trans hγb) (hi01.trans hγ1)
      _ = val hi01 ξ := isL_eq hL (hi01.trans hγ1) hi01
  -- Monotonicity of `val` in both arguments (no infinite descent in ordinals!)
  have not_isL_lt : ∀ {ξ : ρ}, ¬ isL ξ → ∀ {α β₁ β₂ : Idx1} (h1 : α < β₁) (h2 : β₁ < β₂),
      val h1 ξ < val (h1.trans h2) ξ := by
    intro ξ hnL α β₁ β₂ h1 h2
    have h0 : val hi01 ξ < val hi02 ξ := by
      rcases lt_trichotomy (val hi01 ξ) (val hi02 ξ) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hnL
      · exfalso; refine no_strictAnti_wellOrder
          (fun n => val (strictMono_natIdx1 (Nat.succ_pos n)) ξ)
          (strictAnti_nat_of_succ_lt fun n => ?_)
        exact (triple_cmp hi01 hi12 (strictMono_natIdx1 (Nat.succ_pos n))
          (strictMono_natIdx1 (Nat.lt_succ_self (n + 1))) 1 0 ξ ξ).mp hgt
    exact (triple_cmp hi01 hi12 h1 h2 0 1 ξ ξ).mp h0
  have val_mono_right : ∀ (ξ : ρ) {α β₁ β₂ : Idx1} (h1 : α < β₁) (h2 : α < β₂),
      β₁ ≤ β₂ → val h1 ξ ≤ val h2 ξ := by
    intro ξ α β₁ β₂ h1 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · by_cases hL : isL ξ
      · exact (isL_eq hL h1 h2).le
      · exact (not_isL_lt hL h1 hlt).le
  have not_isR_lt : ∀ {ξ : ρ}, ¬ isR ξ → ∀ {α₁ α₂ β : Idx1} (h1 : α₁ < α₂) (h2 : α₂ < β),
      val (h1.trans h2) ξ < val h2 ξ := by
    intro ξ hnR α₁ α₂ β h1 h2
    have h0 : val hi02 ξ < val hi12 ξ := by
      rcases lt_trichotomy (val hi02 ξ) (val hi12 ξ) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hnR
      · exfalso
        obtain ⟨w0, hw0⟩ := idx1_exists_gt_countable (Set.range natIdx1) (Set.countable_range _)
        refine no_strictAnti_wellOrder (fun n => val (hw0 _ ⟨n, rfl⟩) ξ)
          (strictAnti_nat_of_succ_lt fun n => ?_)
        exact (triple_cmp hi01 hi12 (strictMono_natIdx1 (Nat.lt_succ_self n))
          (hw0 _ ⟨n + 1, rfl⟩) 2 1 ξ ξ).mp hgt
    exact (triple_cmp hi01 hi12 h1 h2 1 2 ξ ξ).mp h0
  have valL_strictMono : ∀ {ξ : ρ}, isL ξ → ¬ isC ξ → StrictMono (fun α => valL α ξ) := by
    intro ξ hL hnC α β hαβ
    have hnR : ¬ isR ξ := fun hR => hnC ⟨hL, hR⟩
    have hβs := lt_succIdx1 β
    have e1 : val (hαβ.trans hβs) ξ = valL α ξ := val_eq_valL hL (hαβ.trans hβs)
    have e2 : val hβs ξ = valL β ξ := val_eq_valL hL hβs
    dsimp only
    rw [← e1, ← e2]
    exact not_isR_lt hnR hαβ hβs
  have valR_strictMono : ∀ {ξ : ρ}, isR ξ → ¬ isC ξ →
      ∀ {β₁ β₂ : Idx1} (h1 : i0 < β₁) (h2 : i0 < β₂), β₁ < β₂ → valR h1 ξ < valR h2 ξ := by
    intro ξ hR hnC β₁ β₂ h1 h2 hlt
    have hnL : ¬ isL ξ := fun hL => hnC ⟨hL, hR⟩
    exact not_isL_lt hnL h1 hlt
  -- Cross-intersection lemmas for 1-overlap pairs and L/R sets
  have overlap_fst : ∀ {α β γ : Idx1} (h1 : α < β) (h2 : β < γ) {ξ η : ρ},
      val h1 ξ = val (h1.trans h2) η → isL η := by
    intro α β γ h1 h2 ξ η heq
    have h0 : val hi01 ξ = val hi02 η := (triple_eq h1 h2 hi01 hi12 0 1 ξ η).mp heq
    have h0' : val hi01 ξ = val hi03 η := (triple_eq hi01 hi12 hi01 hi13 0 1 ξ η).mp h0
    exact (triple_eq hi02 hi23 hi01 hi12 0 1 η η).mp (h0.symm.trans h0')
  have overlap_snd : ∀ {α β γ : Idx1} (h1 : α < β) (h2 : β < γ) {ξ η : ρ},
      val (h1.trans h2) ξ = val h2 η → isR ξ := by
    intro α β γ h1 h2 ξ η heq
    have h0 : val hi02 ξ = val hi12 η := (triple_eq h1 h2 hi01 hi12 1 2 ξ η).mp heq
    have h1' : val hi03 ξ = val hi23 η := (triple_eq hi01 hi12 hi02 hi23 1 2 ξ η).mp h0
    have h2' : val hi13 ξ = val hi23 η := (triple_eq hi01 hi12 hi12 hi23 1 2 ξ η).mp h0
    exact (triple_eq hi01 hi13 hi01 hi12 1 2 ξ ξ).mp (h1'.trans h2'.symm)
  have overlap_mid : ∀ {α β γ : Idx1} (h1 : α < β) (h2 : β < γ) {ξ η : ρ},
      val h1 ξ = val h2 η → isR ξ ∧ isL η := by
    intro α β γ h1 h2 ξ η heq
    have h0 : val hi01 ξ = val hi12 η := (triple_eq h1 h2 hi01 hi12 0 2 ξ η).mp heq
    have hL : isL η := by
      have h0' : val hi01 ξ = val hi13 η := (triple_eq hi01 hi12 hi01 hi13 0 2 ξ η).mp h0
      exact (triple_eq hi12 hi23 hi01 hi12 0 1 η η).mp (h0.symm.trans h0')
    have hR : isR ξ := by
      have h1' : val hi02 ξ = val hi23 η := (triple_eq hi01 hi12 hi02 hi23 0 2 ξ η).mp h0
      have h2' : val hi12 ξ = val hi23 η := (triple_eq hi01 hi12 hi12 hi23 0 2 ξ η).mp h0
      exact (triple_eq hi01 hi12 hi01 hi12 1 2 ξ ξ).mp (h1'.trans h2'.symm)
    exact ⟨hR, hL⟩
  have valL_eq_valL : ∀ {α β : Idx1}, α < β → ∀ {ξ η : ρ}, isL ξ → isL η →
      valL α ξ = valL β η → isC ξ := by
    intro α β hαβ ξ η hLξ hLη heq
    have hβs := lt_succIdx1 β
    rw [← val_eq_valL hLξ (hαβ.trans hβs), ← val_eq_valL hLη hβs] at heq
    exact ⟨hLξ, overlap_snd hαβ hβs heq⟩
  have valR_eq_valR : ∀ {β₁ β₂ : Idx1} (h1 : i0 < β₁) (h2 : i0 < β₂), β₁ < β₂ →
      ∀ {ξ η : ρ}, isR ξ → isR η → valR h1 ξ = valR h2 η → isC η := by
    intro β₁ β₂ h1 h2 hlt ξ η hRξ hRη heq
    exact ⟨overlap_fst h1 hlt heq, hRη⟩
  have valL_eq_valR : ∀ {α β : Idx1} (hαβ : α < β) (hβ : i0 < β) {ξ η : ρ},
      isL ξ → isR η → valL α ξ = valR hβ η → isC ξ := by
    intro α β hαβ hβ ξ η hL hR heq
    rw [← val_eq_valL hL hαβ, ← val_eq_valR hR hαβ hβ] at heq
    have : ξ = η := (π hαβ).injective (Subtype.ext heq)
    subst this; exact ⟨hL, hR⟩
  -- Bipartite ordinal finiteness lemma
  have bip_finite : ∀ {η : ρ}, ¬ isR η → ∀ z : Points μ0,
      ({γ : Idx1 | ∃ (δ : Idx1) (h : γ < δ), val h η = z}).Finite := by
    intro η hnR z
    by_contra hinf
    obtain ⟨γs, hγs, hδs⟩ := strictMono_of_infinite_wellOrder (S := {γ : Idx1 | ∃ (δ : Idx1) (h : γ < δ), val h η = z}) hinf
    let δs : ℕ → Idx1 := fun n => (hδs n).choose
    refine no_strictAnti_wellOrder δs (strictAnti_nat_of_succ_lt fun n => ?_)
    by_contra hge
    have hle : δs n ≤ δs (n + 1) := not_lt.mp hge
    obtain ⟨hn, hvn⟩ := (hδs n).choose_spec
    obtain ⟨hn1, hvn1⟩ := (hδs (n + 1)).choose_spec
    have hγlt : γs n < γs (n + 1) := hγs (Nat.lt_succ_self n)
    have h1 : val hn η ≤ val (hγlt.trans hn1) η := val_mono_right η hn (hγlt.trans hn1) hle
    have h2 : val (hγlt.trans hn1) η < val hn1 η := not_isR_lt hnR hγlt hn1
    exact (lt_of_le_of_lt h1 h2).ne (hvn.trans hvn1.symm)
  -- Cofinality separation for `(valR α ξ, valL β η)` with `ξ ∈ R \ C`, `η ∈ L \ C`
  let isRnc : ρ → Prop := fun ξ => isR ξ ∧ ¬ isC ξ
  let isLnc : ρ → Prop := fun η => isL η ∧ ¬ isC η
  let crosses : ρ → ρ → Prop := fun ξ η =>
    ∀ (α : Idx1) (hα : i0 < α), ∃ β : Idx1, α < β ∧ valR hα ξ < valL β η
  have not_crosses_bound : ∀ {ξ η : ρ}, isRnc ξ → isLnc η → ¬ crosses ξ η →
      ∃ α₀ : Idx1, i0 < α₀ ∧ ∀ (α : Idx1) (hα : i0 < α), α₀ < α →
        ∀ β : Idx1, valL β η < valR hα ξ := by
    intro ξ η hξ hη hnc
    unfold crosses at hnc; push Not at hnc
    rcases hnc with ⟨α₀, hα₀, hle⟩
    refine ⟨α₀, hα₀, fun α hα hlt β => ?_⟩
    have hltR : valR hα₀ ξ < valR hα ξ := valR_strictMono hξ.1 hξ.2 hα₀ hα hlt
    rcases lt_or_ge α₀ β with h1 | h1
    · exact lt_of_le_of_lt (hle β h1) hltR
    · have : valL β η ≤ valL (succIdx1 α₀) η :=
        (valL_strictMono hη.1 hη.2).monotone (h1.trans (lt_succIdx1 α₀).le)
      exact lt_of_le_of_lt (this.trans (hle _ (lt_succIdx1 α₀))) hltR
  -- Inductively pick `e : ℕ → Idx1` strictly increasing above `i0`
  let initSet : Set Idx1 :=
    {i0} ∪ Set.range fun p : {p : ρ × ρ // isRnc p.1 ∧ isLnc p.2 ∧ ¬ crosses p.1 p.2} =>
      (not_crosses_bound p.2.1 p.2.2.1 p.2.2.2).choose
  have hinit_cnt : initSet.Countable :=
    (Set.countable_singleton i0).union (Set.countable_range _)
  let e0 : Idx1 := (idx1_exists_gt_countable initSet hinit_cnt).choose
  have he0_gt : ∀ s ∈ initSet, s < e0 :=
    (idx1_exists_gt_countable initSet hinit_cnt).choose_spec
  have step_choice : ∀ (n : ℕ) (prev : Fin (n + 1) → Idx1) (hprev0 : ∀ a, i0 < prev a),
      ∃ γ : Idx1,
        (∀ a : Fin (n + 1), prev a < γ) ∧
        (∀ (a : Fin (n + 1)) (ξ η : ρ), isRnc ξ → isLnc η → crosses ξ η →
          valR (hprev0 a) ξ < valL γ η) ∧
        (∀ z ∈ (⋃ (a : Fin (n + 1)) (b : Fin (n + 1)),
                  if prev a < prev b then R (h (prev a)) (h (prev b)) else ∅) ∪
               (⋃ (a : Fin (n + 1)), Set.range (valL (prev a))),
          (∀ η : ρ, ¬ isR η → ∀ (δ : Idx1) (hδ : γ < δ), val hδ η ≠ z) ∧
          (∀ η : ρ, isRnc η → ∀ (hγ : i0 < γ), valR hγ η ≠ z) ∧
          (∀ (a : Fin (n + 1)) (ξ : ρ), ¬ isL ξ → ∀ (ha : prev a < γ), val ha ξ ≠ z)) := by
    intro n prev hprev0
    let Z : Set (Points μ0) :=
      (⋃ (a : Fin (n + 1)) (b : Fin (n + 1)),
        if prev a < prev b then R (h (prev a)) (h (prev b)) else ∅) ∪
      (⋃ (a : Fin (n + 1)), Set.range (valL (prev a)))
    have hZ_cnt : Z.Countable := by
      refine (Set.countable_iUnion fun a => Set.countable_iUnion fun b => ?_).union
        (Set.countable_iUnion fun a => Set.countable_range _)
      by_cases hab : prev a < prev b
      · rw [if_pos hab]; exact hR_cnt (hh_sm hab)
      · rw [if_neg hab]; exact Set.countable_empty
    have hZ_inst : Countable Z := Set.countable_coe_iff.mpr hZ_cnt
    let B1 : Set Idx1 := Set.range prev
    let B2 : Set Idx1 := Set.range fun p :
        {p : Fin (n + 1) × ρ × ρ // isRnc p.2.1 ∧ isLnc p.2.2 ∧ crosses p.2.1 p.2.2} =>
      (p.2.2.2 (prev p.1.1) (hprev0 p.1.1)).choose
    let B3 : Set Idx1 := ⋃ (z : Z) (η : {η : ρ // ¬ isR η}),
      {γ : Idx1 | ∃ (δ : Idx1) (h : γ < δ), val h η.1 = z.1}
    let B4 : Set Idx1 := ⋃ (z : Z) (η : {η : ρ // isRnc η}),
      {δ : Idx1 | ∃ hδ : i0 < δ, valR hδ η.1 = z.1}
    let B5 : Set Idx1 := ⋃ (z : Z) (a : Fin (n + 1)) (ξ : {ξ : ρ // ¬ isL ξ}),
      {β : Idx1 | ∃ ha : prev a < β, val ha ξ.1 = z.1}
    have hB4_sub : ∀ (z : Z) (η : {η : ρ // isRnc η}),
        ({δ : Idx1 | ∃ hδ : i0 < δ, valR hδ η.1 = z.1}).Subsingleton := by
      rintro z ⟨η, hη⟩ δ₁ ⟨h1, e1⟩ δ₂ ⟨h2, e2⟩
      rcases lt_trichotomy δ₁ δ₂ with hlt | rfl | hgt
      · exact absurd (e1.trans e2.symm) (valR_strictMono hη.1 hη.2 h1 h2 hlt).ne
      · rfl
      · exact absurd (e2.trans e1.symm) (valR_strictMono hη.1 hη.2 h2 h1 hgt).ne
    have hB5_sub : ∀ (z : Z) (a : Fin (n + 1)) (ξ : {ξ : ρ // ¬ isL ξ}),
        ({β : Idx1 | ∃ ha : prev a < β, val ha ξ.1 = z.1}).Subsingleton := by
      rintro z a ⟨ξ, hξ⟩ β₁ ⟨h1, e1⟩ β₂ ⟨h2, e2⟩
      rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
      · exact absurd (e1.trans e2.symm) (not_isL_lt hξ h1 hlt).ne
      · rfl
      · exact absurd (e2.trans e1.symm) (not_isL_lt hξ h2 hgt).ne
    have hB1 : B1.Countable := Set.countable_range prev
    have hB2 : B2.Countable := by
      have : Countable {p : Fin (n + 1) × ρ × ρ // isRnc p.2.1 ∧ isLnc p.2.2 ∧ crosses p.2.1 p.2.2} :=
        Subtype.countable
      exact @Set.countable_range _ _ this _
    have hB3 : B3.Countable :=
      @Set.countable_iUnion _ _ _ hZ_inst fun z =>
        @Set.countable_iUnion _ _ _ Subtype.countable fun η => (bip_finite η.2 z.1).countable
    have hB4 : B4.Countable :=
      @Set.countable_iUnion _ _ _ hZ_inst fun z =>
        @Set.countable_iUnion _ _ _ Subtype.countable fun η => (hB4_sub z η).countable
    have hB5 : B5.Countable :=
      @Set.countable_iUnion _ _ _ hZ_inst fun z =>
        Set.countable_iUnion fun a =>
          @Set.countable_iUnion _ _ _ Subtype.countable fun ξ => (hB5_sub z a ξ).countable
    have hBad : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).Countable :=
      (((hB1.union hB2).union hB3).union hB4).union hB5
    obtain ⟨γ, hγ⟩ := idx1_exists_gt_countable _ hBad
    have notMem : ∀ {S : Set Idx1}, S ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 → γ ∉ S :=
      fun hsub hm => lt_irrefl γ (hγ γ (hsub hm))
    refine ⟨γ, fun a => hγ (prev a) (by simp [B1]), ?_, ?_⟩
    · intro a ξ η hξ hη hcr
      let q : {p : Fin (n + 1) × ρ × ρ // isRnc p.2.1 ∧ isLnc p.2.2 ∧ crosses p.2.1 p.2.2} :=
        ⟨(a, ξ, η), hξ, hη, hcr⟩
      have hβlt : (hcr (prev a) (hprev0 a)).choose < γ :=
        hγ _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, rfl⟩))))
      exact (hcr (prev a) (hprev0 a)).choose_spec.2.trans
        (valL_strictMono hη.1 hη.2 hβlt)
    · intro z hz
      refine ⟨fun η hnR δ hδ he => ?_, fun η hη hγ0 he => ?_, fun a ξ hnL ha he => ?_⟩
      · exact notMem (fun x hx => Or.inl (Or.inl (Or.inr hx)))
          (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Set.mem_iUnion.mpr ⟨⟨η, hnR⟩, ⟨δ, hδ, he⟩⟩⟩)
      · exact notMem (fun x hx => Or.inl (Or.inr hx))
          (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Set.mem_iUnion.mpr ⟨⟨η, hη⟩, ⟨hγ0, he⟩⟩⟩)
      · exact notMem (fun x hx => Or.inr hx)
          (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Set.mem_iUnion.mpr ⟨a,
            Set.mem_iUnion.mpr ⟨⟨ξ, hnL⟩, ⟨ha, he⟩⟩⟩⟩)
  -- Package prefix tuple `pref n : {f : Fin (n + 1) → Idx1 // ∀ a, i0 < f a}`
  let pref : ∀ n : ℕ, {f : Fin (n + 1) → Idx1 // ∀ a, i0 < f a} :=
    Nat.rec ⟨fun _ => e0, fun _ => he0_gt i0 (Or.inl rfl)⟩ fun n cur =>
      let γ := (step_choice n cur.1 cur.2).choose
      have hγ_gt := (step_choice n cur.1 cur.2).choose_spec.1
      ⟨Fin.snoc cur.1 γ, Fin.lastCases (by simpa only [Fin.snoc_last] using (cur.2 0).trans (hγ_gt 0))
        (fun i => by simpa only [Fin.snoc_castSucc] using cur.2 i)⟩
  have pref_cast : ∀ (n m : ℕ) (i : Fin (n + 1)) (h : i.1 < m + 1),
      n ≤ m → (pref m).1 ⟨i.1, h⟩ = (pref n).1 i := by
    intro n m i h hle
    induction hle with
    | refl => rfl
    | @step k hnk ih =>
      have hk : i.1 < k + 1 := Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hnk 1)
      change @Fin.snoc (k + 1) (fun _ => Idx1) (pref k).1 (step_choice k (pref k).1 (pref k).2).choose ⟨i.1, h⟩ = _
      rw [show (⟨i.1, h⟩ : Fin (k + 2)) = (⟨i.1, hk⟩ : Fin (k + 1)).castSucc from rfl,
        Fin.snoc_castSucc]
      exact ih hk
  let es : ℕ → Idx1 := fun n => (pref n).1 (Fin.last n)
  have pref_apply : ∀ (n : ℕ) (a : Fin (n + 1)), (pref n).1 a = es a.1 := fun n a =>
    pref_cast a.1 n (Fin.last a.1) a.2 (Nat.le_of_lt_succ a.2)
  have hes0 : es 0 = e0 := rfl
  have hes_step : ∀ n : ℕ, es (n + 1) = (step_choice n (pref n).1 (pref n).2).choose := fun _ => by
    simp [es, pref, Fin.snoc_last]
  have hes_sm : StrictMono es := fun a b hab => by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have ha : a < m + 1 := hab
    rw [hes_step m, ← pref_apply m ⟨a, ha⟩]
    exact (step_choice m (pref m).1 (pref m).2).choose_spec.1 ⟨a, ha⟩
  have hes_i0 : ∀ n : ℕ, i0 < es n := fun n => (pref n).2 (Fin.last n)
  have mem_Z : ∀ {m : ℕ} {z : Points μ0},
      ((∃ a b : ℕ, a < b ∧ b < m + 1 ∧ z ∈ R (h (es a)) (h (es b))) ∨
       (∃ a : ℕ, a < m + 1 ∧ z ∈ Set.range (valL (es a)))) →
      z ∈ (⋃ (a : Fin (m + 1)) (b : Fin (m + 1)),
            if (pref m).1 a < (pref m).1 b then R (h ((pref m).1 a)) (h ((pref m).1 b)) else ∅) ∪
          (⋃ (a : Fin (m + 1)), Set.range (valL ((pref m).1 a))) := by
    rintro m z (⟨a, b, hab, hbm, hz⟩ | ⟨a, ham, hz⟩)
    · refine Or.inl (Set.mem_iUnion.mpr ⟨⟨a, hab.trans hbm⟩, Set.mem_iUnion.mpr ⟨⟨b, hbm⟩, ?_⟩⟩)
      have hlt : (pref m).1 ⟨a, hab.trans hbm⟩ < (pref m).1 ⟨b, hbm⟩ := by
        simp only [pref_apply]; exact hes_sm hab
      rw [if_pos hlt]
      simpa only [pref_apply] using hz
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨a, ham⟩, ?_⟩)
      simpa only [pref_apply] using hz
  have avoid_bip : ∀ {m : ℕ} {z : Points μ0},
      ((∃ a b, a < b ∧ b ≤ m ∧ z ∈ R (h (es a)) (h (es b))) ∨
       (∃ a, a ≤ m ∧ z ∈ Set.range (valL (es a)))) →
      ∀ {η : ρ}, ¬ isR η → ∀ {k : ℕ} (hk : m + 1 < k), val (hes_sm hk) η ≠ z := by
    intro m z hz η hnR k hk
    have hsp := ((step_choice m (pref m).1 (pref m).2).choose_spec.2.2 z (mem_Z (by
      rcases hz with ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩
      · exact Or.inl ⟨a, b, h1, Nat.lt_succ_of_le h2, h3⟩
      · exact Or.inr ⟨a, Nat.lt_succ_of_le h1, h2⟩))).1 η hnR (es k)
    have he : (step_choice m (pref m).1 (pref m).2).choose = es (m + 1) := (hes_step m).symm
    revert hsp; generalize (step_choice m (pref m).1 (pref m).2).choose = x at he
    subst he; intro hsp; exact hsp (hes_sm hk)
  have avoid_R : ∀ {m : ℕ} {z : Points μ0},
      ((∃ a b, a < b ∧ b ≤ m ∧ z ∈ R (h (es a)) (h (es b))) ∨
       (∃ a, a ≤ m ∧ z ∈ Set.range (valL (es a)))) →
      ∀ {η : ρ}, isRnc η → valR (hes_i0 (m + 1)) η ≠ z := by
    intro m z hz η hη
    have hsp := ((step_choice m (pref m).1 (pref m).2).choose_spec.2.2 z (mem_Z (by
      rcases hz with ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩
      · exact Or.inl ⟨a, b, h1, Nat.lt_succ_of_le h2, h3⟩
      · exact Or.inr ⟨a, Nat.lt_succ_of_le h1, h2⟩))).2.1 η hη
    have he : (step_choice m (pref m).1 (pref m).2).choose = es (m + 1) := (hes_step m).symm
    revert hsp; generalize (step_choice m (pref m).1 (pref m).2).choose = x at he
    subst he; intro hsp; exact hsp (hes_i0 (m + 1))
  have avoid_L : ∀ {m a : ℕ} (ham : a ≤ m) {z : Points μ0},
      ((∃ p q, p < q ∧ q ≤ m ∧ z ∈ R (h (es p)) (h (es q))) ∨
       (∃ p, p ≤ m ∧ z ∈ Set.range (valL (es p)))) →
      ∀ {ξ : ρ}, ¬ isL ξ → val (hes_sm (Nat.lt_succ_of_le ham)) ξ ≠ z := by
    intro m a ham z hz ξ hnL
    have hsp := ((step_choice m (pref m).1 (pref m).2).choose_spec.2.2 z (mem_Z (by
      rcases hz with ⟨p, q, h1, h2, h3⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, q, h1, Nat.lt_succ_of_le h2, h3⟩
      · exact Or.inr ⟨p, Nat.lt_succ_of_le h1, h2⟩))).2.2 ⟨a, Nat.lt_succ_of_le ham⟩ ξ hnL
    have he1 : (pref m).1 ⟨a, Nat.lt_succ_of_le ham⟩ = es a := pref_apply m ⟨a, Nat.lt_succ_of_le ham⟩
    have he2 : (step_choice m (pref m).1 (pref m).2).choose = es (m + 1) := (hes_step m).symm
    revert hsp
    generalize (pref m).1 ⟨a, Nat.lt_succ_of_le ham⟩ = x at he1
    generalize (step_choice m (pref m).1 (pref m).2).choose = y at he2
    subst he1; subst he2; intro hsp; exact hsp (hes_sm (Nat.lt_succ_of_le ham))
  -- Key disjoint-pair theorem for `R (h (es p)) (h (es q))`!
  let A0 : Set (Points μ0) := valC '' {ξ : ρ | isC ξ}
  have disj_R : ∀ {p q p' q' : ℕ} (hpq : p < q) (hpq' : p' < q'),
      p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' →
      R (h (es p)) (h (es q)) ∩ R (h (es p')) (h (es q')) ⊆ A0 := by
    have ord_case : ∀ {p q p' q' : ℕ} (hpq : p < q) (hpq' : p' < q'),
        p < p' → q ≠ p' → q ≠ q' →
        R (h (es p)) (h (es q)) ∩ R (h (es p')) (h (es q')) ⊆ A0 := by
      intro p q p' q' hpq hpq' hpp' hqp' hqq' z ⟨hz1, hz2⟩
      obtain ⟨ξ, rfl⟩ := val_surj (hes_sm hpq) hz1
      obtain ⟨η, hη⟩ := val_surj (hes_sm hpq') hz2
      rcases lt_or_gt_of_ne hqp' with hqp_lt | hqp_gt
      · -- Separated: `p < q < p' < q'`
        by_cases hRη : isR η
        · by_cases hCη : isC η
          · exact ⟨η, hCη, (val_eq_valC hCη (hes_sm hpq')).symm.trans hη⟩
          · obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
            rw [val_eq_valR hRη (hes_sm hpq') (hes_i0 (m + 1))] at hη
            exact absurd hη (avoid_R (Or.inl ⟨p, q, hpq, by omega, val_mem _ ξ⟩) ⟨hRη, hCη⟩)
        · obtain ⟨m, rfl⟩ : ∃ m, p' = m + 1 := ⟨p' - 1, by omega⟩
          exact absurd hη (avoid_bip (Or.inl ⟨p, q, hpq, by omega, val_mem _ ξ⟩) hRη hpq')
      · rcases lt_or_gt_of_ne hqq' with hqq_lt | hqq_gt
        · -- Crossing: `p < p' < q < q'`
          by_cases hLη : isL η
          · rw [val_eq_valL hLη (hes_sm hpq')] at hη
            by_cases hLξ : isL ξ
            · rw [val_eq_valL hLξ (hes_sm hpq)] at hη
              have hCξ : isC ξ := valL_eq_valL (hes_sm hpp') hLξ hLη hη.symm
              exact ⟨ξ, hCξ, (val_eq_valC hCξ (hes_sm hpq)).symm⟩
            · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
              exact absurd hη.symm (avoid_L (a := p) (by omega)
                (Or.inr ⟨p', by omega, ⟨η, rfl⟩⟩) hLξ)
          · obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
            exact absurd hη (avoid_L (a := p') (by omega)
              (Or.inl ⟨p, q, hpq, by omega, val_mem _ ξ⟩) hLη)
        · -- Nested: `p < p' < q' < q`
          by_cases hLξ : isL ξ
          · have heqL : val (hes_sm hpq') η = valL (es p) ξ :=
              hη.trans (val_eq_valL hLξ (hes_sm hpq))
            by_cases hRη : isR η
            · by_cases hCη : isC η
              · exact ⟨η, hCη, (val_eq_valC hCη (hes_sm hpq')).symm.trans hη⟩
              · obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
                rw [val_eq_valR hRη (hes_sm hpq') (hes_i0 (m + 1))] at heqL
                exact absurd heqL (avoid_R (Or.inr ⟨p, by omega, ⟨ξ, rfl⟩⟩) ⟨hRη, hCη⟩)
            · obtain ⟨m, rfl⟩ : ∃ m, p' = m + 1 := ⟨p' - 1, by omega⟩
              exact absurd heqL (avoid_bip (Or.inr ⟨p, by omega, ⟨ξ, rfl⟩⟩) hRη hpq')
          · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
            exact (avoid_L (m := m) (a := p) (by omega)
              (Or.inl ⟨p', q', hpq', by omega, hz2⟩) hLξ rfl).elim
    intro p q p' q' hpq hpq' h1 h2 h3 h4
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact ord_case hpq hpq' hlt h3 h4
    · rw [Set.inter_comm]; exact ord_case hpq' hpq hgt h2.symm h4.symm
  -- Cofinality separation holds for ALL `0 < a < b`!
  have sep_RL : ∀ {a b a' b' : ℕ}, a < b → a' < b' →
      ∀ {ξ η : ρ}, isRnc ξ → isLnc η →
      (valR (hes_i0 a) ξ < valL (es b) η ↔ valR (hes_i0 a') ξ < valL (es b') η) := by
    intro a b a' b' hab hab' ξ η hξ hη
    by_cases hcr : crosses ξ η
    · have one : ∀ {p q : ℕ}, p < q → valR (hes_i0 p) ξ < valL (es q) η := by
        intro p q hpq
        obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have hpm : p < m + 1 := hpq
        have hsp := (step_choice m (pref m).1 (pref m).2).choose_spec.2.1 ⟨p, hpm⟩ ξ η hξ hη hcr
        have : valR (hes_i0 p) ξ = valR ((pref m).2 ⟨p, hpm⟩) ξ := by
          have he : (pref m).1 ⟨p, hpm⟩ = es p := pref_apply m ⟨p, hpm⟩
          revert he; generalize (pref m).1 ⟨p, hpm⟩ = x, (pref m).2 ⟨p, hpm⟩ = hx
          rintro rfl; rfl
        rw [this, hes_step m]; exact hsp
      exact iff_of_true (one hab) (one hab')
    · have one : ∀ {p q : ℕ}, valL (es q) η < valR (hes_i0 p) ξ := by
        intro p q
        let r : {p : ρ × ρ // isRnc p.1 ∧ isLnc p.2 ∧ ¬ crosses p.1 p.2} := ⟨(ξ, η), hξ, hη, hcr⟩
        have h0gt : (not_crosses_bound hξ hη hcr).choose < es 0 := he0_gt _ (Or.inr ⟨r, rfl⟩)
        have hpgt : (not_crosses_bound hξ hη hcr).choose < es p :=
          lt_of_lt_of_le h0gt (hes_sm.monotone (Nat.zero_le p))
        exact (not_crosses_bound hξ hη hcr).choose_spec.2 (es p) (hes_i0 p) hpgt (es q)
      exact iff_of_false (not_lt_of_gt one) (not_lt_of_gt one)
  -- Define `E` and `A`!
  let pt : ℕ → Points μ0 := fun k => h (es (k + 1))
  have hpt_sm : StrictMono pt := fun i j hij => hh_sm (hes_sm (Nat.add_lt_add_right hij 1))
  let E : Set (Points μ0) := Set.range pt
  have hE_card : #E = ℵ₀ := by
    rw [Cardinal.mk_range_eq pt hpt_sm.injective, Cardinal.mk_nat]
  let A1 : ℕ → Set (Points μ0) := fun k =>
    (valL (es (k + 1)) '' {ξ : ρ | isL ξ}) ∪ (valR (hes_i0 (k + 1)) '' {ξ : ρ | isR ξ})
  let A2 : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Set (Points μ0) := fun {k₁ k₂} hlt =>
    R (pt k₁) (pt k₂) ∪
      (valR (hes_i0 (k₁ + 1)) '' {ξ : ρ | isR ξ}) ∪
      (valL (es (k₂ + 1)) '' {ξ : ρ | isL ξ})
  let A : Finset (Points μ0) → Set (Points μ0) := fun u =>
    if u.card = 0 then A0
    else if h1 : ∃ k : ℕ, u = {pt k} then A1 h1.choose
    else if h2 : ∃ k₁ : ℕ, ∃ k₂ : ℕ, k₁ < k₂ ∧ u = {pt k₁, pt k₂} then
      A2 h2.choose_spec.choose_spec.1
    else ∅
  have A_empty : A ∅ = A0 := by simp [A]
  have A_sing : ∀ k : ℕ, A {pt k} = A1 k := fun k => by
    have hex : ∃ j, ({pt k} : Finset (Points μ0)) = {pt j} := ⟨k, rfl⟩
    simp only [A, Finset.card_singleton, one_ne_zero, if_false, dif_pos hex]
    have : hex.choose = k := hpt_sm.injective (Finset.singleton_injective hex.choose_spec.symm)
    rw [this]
  have A_pair : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A {pt k₁, pt k₂} = A2 hlt := fun {k₁ k₂} hlt => by
    have hc2 : ({pt k₁, pt k₂} : Finset (Points μ0)).card = 2 :=
      Finset.card_pair (hpt_sm hlt).ne
    have hn1 : ¬ ∃ j, ({pt k₁, pt k₂} : Finset (Points μ0)) = {pt j} := by
      rintro ⟨j, hj⟩; have := congr_arg Finset.card hj; simp [hc2] at this
    have hex : ∃ a b : ℕ, a < b ∧ ({pt k₁, pt k₂} : Finset (Points μ0)) = {pt a, pt b} :=
      ⟨k₁, k₂, hlt, rfl⟩
    simp only [A, hc2, OfNat.ofNat_ne_zero, if_false, dif_neg hn1, dif_pos hex]
    set a := hex.choose
    set b := hex.choose_spec.choose
    have hab : a < b := hex.choose_spec.choose_spec.1
    have heq : ({pt k₁, pt k₂} : Finset (Points μ0)) = {pt a, pt b} := hex.choose_spec.choose_spec.2
    have h1 : pt k₁ ∈ ({pt a, pt b} : Finset (Points μ0)) := heq ▸ by simp
    have h2 : pt k₂ ∈ ({pt a, pt b} : Finset (Points μ0)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hpt_sm.injective.eq_iff] at h1 h2
    have ha : a = k₁ := by omega
    have hb : b = k₂ := by omega
    have hgoal : ∀ (a' b' : ℕ) (h' : a' < b'), a' = k₁ → b' = k₂ → A2 h' = A2 hlt := by
      rintro _ _ h' rfl rfl; rfl
    exact hgoal a b hab ha hb
  have onLevel_pair : ∀ {u : Finset (Points μ0)}, OnLevel E 2 u →
      ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ u = {pt k₁, pt k₂} := by
    intro u ⟨huc, huE⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp huc
    obtain ⟨a, rfl⟩ : x ∈ E := huE (by simp)
    obtain ⟨b, rfl⟩ : y ∈ E := huE (by simp)
    rcases lt_or_gt_of_ne (fun e => hxy (congr_arg pt e)) with hlt | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hgt, Finset.pair_comm _ _⟩
  -- Canonical indexing `Σ0 := ρ ⊕ {ξ // isRnc ξ} ⊕ {η // isLnc η}` of `A2 hlt`
  let Tag : Type := ρ ⊕ {ξ : ρ // isRnc ξ} ⊕ {η : ρ // isLnc η}
  let Φ : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Tag → Points μ0 := fun {k₁ k₂} hlt s =>
    match s with
    | Sum.inl ξ => val (hes_sm (Nat.add_lt_add_right hlt 1)) ξ
    | Sum.inr (Sum.inl ξ) => valR (hes_i0 (k₁ + 1)) ξ.1
    | Sum.inr (Sum.inr η) => valL (es (k₂ + 1)) η.1
  have A2_eq_range : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A2 hlt = Set.range (Φ hlt) := by
    intro k₁ k₂ hlt
    have hk : es (k₁ + 1) < es (k₂ + 1) := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; constructor
    · rintro ((hz | ⟨ξ, hR, rfl⟩) | ⟨η, hL, rfl⟩)
      · obtain ⟨ξ, rfl⟩ := val_surj hk hz; exact ⟨Sum.inl ξ, rfl⟩
      · by_cases hC : isC ξ
        · exact ⟨Sum.inl ξ, (val_eq_valC hC hk).trans (val_eq_valC hC (hes_i0 (k₁ + 1))).symm⟩
        · exact ⟨Sum.inr (Sum.inl ⟨ξ, hR, hC⟩), rfl⟩
      · by_cases hC : isC η
        · exact ⟨Sum.inl η, (val_eq_valC hC hk).trans (val_eq_valC hC (lt_succIdx1 _)).symm⟩
        · exact ⟨Sum.inr (Sum.inr ⟨η, hL, hC⟩), rfl⟩
    · rintro ⟨s, rfl⟩
      rcases s with ξ | (⟨ξ, hR, _⟩ | ⟨η, hL, _⟩)
      · exact Or.inl (Or.inl (val_mem hk ξ))
      · exact Or.inl (Or.inr ⟨ξ, hR, rfl⟩)
      · exact Or.inr ⟨η, hL, rfl⟩
  have Φ_cmp : ∀ {k₁ k₂ k₁' k₂' : ℕ} (hlt : k₁ < k₂) (hlt' : k₁' < k₂') (s t : Tag),
      Φ hlt s < Φ hlt t ↔ Φ hlt' s < Φ hlt' t := by
    intro k₁ k₂ k₁' k₂' hlt hlt' s t
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    have hk' := hes_sm (Nat.add_lt_add_right hlt' 1)
    have h0a := hes_i0 (k₁ + 1); have h0a' := hes_i0 (k₁' + 1)
    have hbs := lt_succIdx1 (es (k₂ + 1)); have hbs' := lt_succIdx1 (es (k₂' + 1))
    rcases s with ξ₁ | (⟨ξ₁, hξ₁⟩ | ⟨η₁, hη₁⟩) <;>
      rcases t with ξ₂ | (⟨ξ₂, hξ₂⟩ | ⟨η₂, hη₂⟩)
    · exact (val_lt hk ξ₁ ξ₂).trans (val_lt hk' ξ₁ ξ₂).symm
    · exact triple_cmp h0a hk h0a' hk' 2 0 ξ₁ ξ₂
    · exact triple_cmp hk hbs hk' hbs' 0 2 ξ₁ η₂
    · exact triple_cmp h0a hk h0a' hk' 0 2 ξ₁ ξ₂
    · exact (val_lt h0a ξ₁ ξ₂).trans (val_lt h0a' ξ₁ ξ₂).symm
    · exact sep_RL (Nat.add_lt_add_right hlt 1) (Nat.add_lt_add_right hlt' 1) hξ₁ hη₂
    · exact triple_cmp hk hbs hk' hbs' 2 0 η₁ ξ₂
    · have h1 := sep_RL (Nat.add_lt_add_right hlt 1) (Nat.add_lt_add_right hlt' 1) hξ₂ hη₁
      have hne : ∀ {a b : ℕ}, a < b → valR (hes_i0 a) ξ₂ ≠ valL (es b) η₁ := by
        intro a b hab he
        by_cases hcr : crosses ξ₂ η₁
        · have : valR (hes_i0 a) ξ₂ < valL (es b) η₁ := by
            obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
            have hsp := (step_choice m (pref m).1 (pref m).2).choose_spec.2.1
              ⟨a, hab⟩ ξ₂ η₁ hξ₂ hη₁ hcr
            have heq : valR (hes_i0 a) ξ₂ = valR ((pref m).2 ⟨a, hab⟩) ξ₂ := by
              have hp := pref_apply m ⟨a, hab⟩
              revert hp; generalize (pref m).1 ⟨a, hab⟩ = x, (pref m).2 ⟨a, hab⟩ = hx
              rintro rfl; rfl
            rw [heq, hes_step m]; exact hsp
          exact this.ne he
        · let r : {p : ρ × ρ // isRnc p.1 ∧ isLnc p.2 ∧ ¬ crosses p.1 p.2} :=
            ⟨(ξ₂, η₁), hξ₂, hη₁, hcr⟩
          have hpgt := lt_of_lt_of_le (he0_gt _ (Or.inr ⟨r, rfl⟩)) (hes_sm.monotone (Nat.zero_le a))
          exact ((not_crosses_bound hξ₂ hη₁ hcr).choose_spec.2 _ (hes_i0 a) hpgt (es b)).ne' he
      have flip : ∀ {x y : Points μ0}, y ≠ x → (x < y ↔ ¬ y < x) := fun hne' =>
        ⟨not_lt_of_gt, fun hn => lt_of_le_of_ne (not_lt.mp hn) hne'.symm⟩
      change valL (es (k₂ + 1)) η₁ < valR h0a ξ₂ ↔ valL (es (k₂' + 1)) η₁ < valR h0a' ξ₂
      rw [flip (hne (Nat.add_lt_add_right hlt 1)), flip (hne (Nat.add_lt_add_right hlt' 1)), h1]
    · exact (val_lt hbs η₁ η₂).trans (val_lt hbs' η₁ η₂).symm
  -- Marked subsets of `Tag`
  let M_pair : Set Tag := Sum.inl '' {ξ : ρ | val hi01 ξ = h i0 ∨ val hi01 ξ = h i1}
  let M_raw : Set Tag := Sum.inl '' {ξ : ρ | val hi01 ξ ∈ raw {h i0, h i1}}
  let M_0 : Set Tag := Sum.inl '' {ξ : ρ | isC ξ}
  let M_fst : Set Tag := (Sum.inl '' {ξ : ρ | isL ξ}) ∪ Set.range (fun x => Sum.inr (Sum.inl x))
  let M_snd : Set Tag := (Sum.inl '' {ξ : ρ | isR ξ}) ∪ Set.range (fun x => Sum.inr (Sum.inr x))
  have img_pair : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂),
      (({pt k₁, pt k₂} : Finset (Points μ0)) : Set (Points μ0)) = Φ hlt '' M_pair := by
    intro k₁ k₂ hlt
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; simp only [M_pair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨ξ, hξ⟩ := val_surj hk (Or.inr (by simp) : pt k₁ ∈ R (pt k₁) (pt k₂))
        exact ⟨Sum.inl ξ, ⟨ξ, Or.inl ((val_fst hk ξ).mp hξ), rfl⟩, hξ⟩
      · obtain ⟨ξ, hξ⟩ := val_surj hk (Or.inr (by simp) : pt k₂ ∈ R (pt k₁) (pt k₂))
        exact ⟨Sum.inl ξ, ⟨ξ, Or.inr ((val_snd hk ξ).mp hξ), rfl⟩, hξ⟩
    · rintro ⟨_, ⟨ξ, hξ | hξ, rfl⟩, rfl⟩
      · exact Or.inl ((val_fst hk ξ).mpr hξ)
      · exact Or.inr ((val_snd hk ξ).mpr hξ)
  have img_raw : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂),
      raw {pt k₁, pt k₂} = Φ hlt '' M_raw := by
    intro k₁ k₂ hlt
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; simp only [M_raw, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨ξ, rfl⟩ := val_surj hk (Or.inl hz)
      exact ⟨Sum.inl ξ, ⟨ξ, (val_raw hk ξ).mp hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; exact (val_raw hk ξ).mpr hξ
  have img_0 : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A0 = Φ hlt '' M_0 := by
    intro k₁ k₂ hlt
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; simp only [A0, M_0, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ξ, hC, hz⟩ => ⟨Sum.inl ξ, ⟨ξ, hC, rfl⟩, (val_eq_valC hC hk).trans hz⟩, ?_⟩
    rintro ⟨_, ⟨ξ, hC, rfl⟩, rfl⟩; exact ⟨ξ, hC, (val_eq_valC hC hk).symm⟩
  have img_fst : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A1 k₁ = Φ hlt '' M_fst := by
    intro k₁ k₂ hlt
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; constructor
    · rintro (⟨ξ, hL, rfl⟩ | ⟨ξ, hR, rfl⟩)
      · exact ⟨Sum.inl ξ, Or.inl ⟨ξ, hL, rfl⟩, val_eq_valL hL hk⟩
      · by_cases hC : isC ξ
        · exact ⟨Sum.inl ξ, Or.inl ⟨ξ, hC.1, rfl⟩,
            (val_eq_valC hC hk).trans (val_eq_valC hC (hes_i0 (k₁ + 1))).symm⟩
        · exact ⟨Sum.inr (Sum.inl ⟨ξ, hR, hC⟩), Or.inr ⟨⟨ξ, hR, hC⟩, rfl⟩, rfl⟩
    · rintro ⟨_, (⟨ξ, hL, rfl⟩ | ⟨⟨ξ, hR, _⟩, rfl⟩), rfl⟩
      · exact Or.inl ⟨ξ, hL, (val_eq_valL hL hk).symm⟩
      · exact Or.inr ⟨ξ, hR, rfl⟩
  have img_snd : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A1 k₂ = Φ hlt '' M_snd := by
    intro k₁ k₂ hlt
    have hk := hes_sm (Nat.add_lt_add_right hlt 1)
    ext z; constructor
    · rintro (⟨η, hL, rfl⟩ | ⟨ξ, hR, rfl⟩)
      · by_cases hC : isC η
        · exact ⟨Sum.inl η, Or.inl ⟨η, hC.2, rfl⟩,
            (val_eq_valC hC hk).trans (val_eq_valC hC (lt_succIdx1 _)).symm⟩
        · exact ⟨Sum.inr (Sum.inr ⟨η, hL, hC⟩), Or.inr ⟨⟨η, hL, hC⟩, rfl⟩, rfl⟩
      · exact ⟨Sum.inl ξ, Or.inl ⟨ξ, hR, rfl⟩, val_eq_valR hR hk (hes_i0 (k₂ + 1))⟩
    · rintro ⟨_, (⟨ξ, hR, rfl⟩ | ⟨⟨η, hL, _⟩, rfl⟩), rfl⟩
      · exact Or.inr ⟨ξ, hR, (val_eq_valR hR hk (hes_i0 (k₂ + 1))).symm⟩
      · exact Or.inl ⟨η, hL, rfl⟩
  -- Helper: write `valR (hes_i0 (k + 1)) ξ = val (es 0 < es (k + 1)) ξ` and
  -- `valL (es (k + 1)) η = val (es (k + 1) < es M) η` for any `M > k + 1`!
  have memR_0 : ∀ (k : ℕ) {z : Points μ0},
      z ∈ valR (hes_i0 (k + 1)) '' {ξ : ρ | isR ξ} → z ∈ R (h (es 0)) (h (es (k + 1))) := by
    rintro k _ ⟨ξ, hR, rfl⟩
    rw [← val_eq_valR hR (hes_sm (Nat.succ_pos k)) (hes_i0 (k + 1))]
    exact val_mem _ ξ
  have memL_M : ∀ {k M : ℕ} (hkM : k + 1 < M) {z : Points μ0},
      z ∈ valL (es (k + 1)) '' {ξ : ρ | isL ξ} → z ∈ R (h (es (k + 1))) (h (es M)) := by
    rintro k M hkM _ ⟨ξ, hL, rfl⟩
    rw [← val_eq_valL hL (hes_sm hkM)]
    exact val_mem _ ξ
  have inter_RR : ∀ {a b : ℕ}, a ≠ b →
      (valR (hes_i0 (a + 1)) '' {ξ : ρ | isR ξ}) ∩
      (valR (hes_i0 (b + 1)) '' {ξ : ρ | isR ξ}) ⊆ A0 := by
    rintro a b hne _ ⟨⟨ξ, hRξ, rfl⟩, ⟨η, hRη, he⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hC : isC η := valR_eq_valR (hes_i0 (a + 1)) (hes_i0 (b + 1))
        (hes_sm (Nat.add_lt_add_right hlt 1)) hRξ hRη he.symm
      exact ⟨η, hC, (val_eq_valC hC (hes_i0 (b + 1))).symm.trans he⟩
    · have hC : isC ξ := valR_eq_valR (hes_i0 (b + 1)) (hes_i0 (a + 1))
        (hes_sm (Nat.add_lt_add_right hgt 1)) hRη hRξ he
      exact ⟨ξ, hC, (val_eq_valC hC (hes_i0 (a + 1))).symm⟩
  have A0_sub_A1 : ∀ k, A0 ⊆ A1 k := by
    rintro k _ ⟨ξ, hC, rfl⟩
    exact Or.inl ⟨ξ, hC.1, val_eq_valC hC (lt_succIdx1 _)⟩
  have A1_sub_A2_fst : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A1 k₁ ⊆ A2 hlt := by
    intro k₁ k₂ hlt z hz
    rw [img_fst hlt] at hz; rw [A2_eq_range hlt]
    rcases hz with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have A1_sub_A2_snd : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A1 k₂ ⊆ A2 hlt := by
    intro k₁ k₂ hlt z hz
    rw [img_snd hlt] at hz; rw [A2_eq_range hlt]
    rcases hz with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have A0_sub_A2 : ∀ {k₁ k₂ : ℕ} (hlt : k₁ < k₂), A0 ⊆ A2 hlt :=
    fun hlt => (A0_sub_A1 _).trans (A1_sub_A2_fst hlt)
  -- Assemble `Delta 2 ℵ₀ μ0`!
  refine ⟨E, hE_card, A, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `#(A u) ≤ ℵ₀`
    intro u _
    rw [Cardinal.le_aleph0_iff_set_countable]
    dsimp only [A]
    split_ifs with h0 h1 h2
    · exact (Set.to_countable _).image _
    · exact ((Set.to_countable _).image _).union
        ((Set.to_countable _).image _)
    · exact ((hR_cnt (hpt_sm h2.choose_spec.choose_spec.1)).union
        ((Set.to_countable _).image _)).union
        ((Set.to_countable _).image _)
    · exact Set.countable_empty
  · -- (2) `raw u ⊆ A u`
    intro u hu
    obtain ⟨k₁, k₂, hlt, rfl⟩ := onLevel_pair hu
    rw [A_pair hlt]; exact fun z hz => Or.inl (Or.inl (Or.inl hz))
  · -- (3) `∃ e : A u ≃o A v, Carries e u v ∧ Carries e (raw u) (raw v)`
    intro u v hu hv
    obtain ⟨k₁, k₂, hlt, rfl⟩ := onLevel_pair hu
    obtain ⟨k₁', k₂', hlt', rfl⟩ := onLevel_pair hv
    rw [A_pair hlt, A_pair hlt']
    obtain ⟨e, ha', hb', he⟩ := orderIso_of_cmp_eq (Φ hlt) (Φ hlt')
      (A2_eq_range hlt) (A2_eq_range hlt') (Φ_cmp hlt hlt')
    exact ⟨e,
      carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he M_pair (img_pair hlt) (img_pair hlt'),
      carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he M_raw (img_raw hlt) (img_raw hlt')⟩
  · -- (4) `A u ∩ A v = A (u ∩ v)` for ALL pairs `u, v ∈ [E]^2`!
    intro u v hu hv
    obtain ⟨a, b, hab, rfl⟩ := onLevel_pair hu
    obtain ⟨c, d, hcd, rfl⟩ := onLevel_pair hv
    have pt_eq : ∀ i j, pt i = pt j ↔ i = j := fun i j => hpt_sm.injective.eq_iff
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd; simp
      · have hint : ({pt a, pt b} ∩ {pt a, pt d} : Finset (Points μ0)) = {pt a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h2 | h2⟩
            · rfl
            · rfl
            · exact h2
            · exact absurd (hpt_sm.injective h2) hbd
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hint, A_pair hab, A_pair hcd, A_sing a]
        refine Subset.antisymm ?_ (subset_inter (A1_sub_A2_fst hab) (A1_sub_A2_fst hcd))
        let M1 := max b d + 2; let M2 := max b d + 3
        rintro z ⟨(hz1 | hz1) | hz1, (hz2 | hz2) | hz2⟩
        · -- `R(a, b) ∩ R(a, d)`
          obtain ⟨ξ, rfl⟩ := val_surj (hes_sm (Nat.add_lt_add_right hab 1)) hz1
          obtain ⟨η, hη⟩ := val_surj (hes_sm (Nat.add_lt_add_right hcd 1)) hz2
          rcases lt_or_gt_of_ne hbd with hlt | hgt
          · have hL : isL η := overlap_fst (hes_sm (Nat.add_lt_add_right hab 1))
              (hes_sm (Nat.add_lt_add_right hlt 1)) hη.symm
            exact Or.inl ⟨η, hL, (val_eq_valL hL _).symm.trans hη⟩
          · have hL : isL ξ := overlap_fst (hes_sm (Nat.add_lt_add_right hcd 1))
              (hes_sm (Nat.add_lt_add_right hgt 1)) hη
            exact Or.inl ⟨ξ, hL, (val_eq_valL hL _).symm⟩
        · exact Or.inr hz2
        · exact A0_sub_A1 a (disj_R (Nat.add_lt_add_right hab 1) (show d + 1 < M1 by omega)
            (by omega) (by omega) (by omega) (by omega) ⟨hz1, memL_M (by omega) hz2⟩)
        · exact Or.inr hz1
        · exact Or.inr hz1
        · exact A0_sub_A1 a (disj_R (Nat.succ_pos a) (show d + 1 < M1 by omega)
            (by omega) (by omega) (by omega) (by omega) ⟨memR_0 a hz1, memL_M (by omega) hz2⟩)
        · exact A0_sub_A1 a (disj_R (show b + 1 < M1 by omega) (Nat.add_lt_add_right hcd 1)
            (by omega) (by omega) (by omega) (by omega) ⟨memL_M (by omega) hz1, hz2⟩)
        · exact Or.inr hz2
        · exact A0_sub_A1 a (disj_R (show b + 1 < M1 by omega) (show d + 1 < M2 by omega)
            (by omega) (by omega) (by omega) (by omega)
            ⟨memL_M (by omega) hz1, memL_M (by omega) hz2⟩)
    · by_cases hbd : b = d
      · subst hbd
        have hint : ({pt a, pt b} ∩ {pt c, pt b} : Finset (Points μ0)) = {pt b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, fun h => by subst h; exact ⟨Or.inr rfl, Or.inr rfl⟩⟩
          rintro ⟨rfl | rfl, h2 | h2⟩
          · exact absurd (hpt_sm.injective h2) hac
          · exact h2
          · rfl
          · rfl
        rw [hint, A_pair hab, A_pair hcd, A_sing b]
        refine Subset.antisymm ?_ (subset_inter (A1_sub_A2_snd hab) (A1_sub_A2_snd hcd))
        rintro z ⟨(hz1 | hz1) | hz1, (hz2 | hz2) | hz2⟩
        · obtain ⟨ξ, rfl⟩ := val_surj (hes_sm (Nat.add_lt_add_right hab 1)) hz1
          obtain ⟨η, hη⟩ := val_surj (hes_sm (Nat.add_lt_add_right hcd 1)) hz2
          rcases lt_or_gt_of_ne hac with hlt | hgt
          · have hR : isR ξ := overlap_snd (hes_sm (Nat.add_lt_add_right hlt 1))
              (hes_sm (Nat.add_lt_add_right hcd 1)) hη.symm
            exact Or.inr ⟨ξ, hR, (val_eq_valR hR _ (hes_i0 (b + 1))).symm⟩
          · have hR : isR η := overlap_snd (hes_sm (Nat.add_lt_add_right hgt 1))
              (hes_sm (Nat.add_lt_add_right hab 1)) hη
            exact Or.inr ⟨η, hR, (val_eq_valR hR _ (hes_i0 (b + 1))).symm.trans hη⟩
        · exact A0_sub_A1 b (disj_R (Nat.add_lt_add_right hab 1) (Nat.succ_pos c)
            (by omega) (by omega) (by omega) (by omega) ⟨hz1, memR_0 c hz2⟩)
        · exact Or.inl hz2
        · exact A0_sub_A1 b (disj_R (Nat.succ_pos a) (Nat.add_lt_add_right hcd 1)
            (by omega) (by omega) (by omega) (by omega) ⟨memR_0 a hz1, hz2⟩)
        · exact A0_sub_A1 b (inter_RR hac ⟨hz1, hz2⟩)
        · exact Or.inl hz2
        · exact Or.inl hz1
        · exact Or.inl hz1
        · exact Or.inl hz1
      · -- Helper for middle overlap `u = {p, q}, v = {q, r}` with `p < q < r`
        have mid_case : ∀ {p q r : ℕ} (hpq : p < q) (hqr : q < r),
            A2 hpq ∩ A2 hqr = A1 q := by
          intro p q r hpq hqr
          refine Subset.antisymm ?_ (subset_inter (A1_sub_A2_snd hpq) (A1_sub_A2_fst hqr))
          let M := r + 2
          rintro z ⟨(hz1 | hz1) | hz1, (hz2 | hz2) | hz2⟩
          · obtain ⟨ξ, rfl⟩ := val_surj (hes_sm (Nat.add_lt_add_right hpq 1)) hz1
            obtain ⟨η, hη⟩ := val_surj (hes_sm (Nat.add_lt_add_right hqr 1)) hz2
            have hR : isR ξ := (overlap_mid (hes_sm (Nat.add_lt_add_right hpq 1))
              (hes_sm (Nat.add_lt_add_right hqr 1)) hη.symm).1
            exact Or.inr ⟨ξ, hR, (val_eq_valR hR _ (hes_i0 (q + 1))).symm⟩
          · exact Or.inr hz2
          · exact A0_sub_A1 q (disj_R (Nat.add_lt_add_right hpq 1) (show r + 1 < M by omega)
              (by omega) (by omega) (by omega) (by omega) ⟨hz1, memL_M (by omega) hz2⟩)
          · exact A0_sub_A1 q (disj_R (Nat.succ_pos p) (Nat.add_lt_add_right hqr 1)
              (by omega) (by omega) (by omega) (by omega) ⟨memR_0 p hz1, hz2⟩)
          · exact A0_sub_A1 q (inter_RR hpq.ne ⟨hz1, hz2⟩)
          · exact A0_sub_A1 q (disj_R (Nat.succ_pos p) (show r + 1 < M by omega)
              (by omega) (by omega) (by omega) (by omega)
              ⟨memR_0 p hz1, memL_M (by omega) hz2⟩)
          · exact Or.inl hz1
          · exact Or.inl hz1
          · exact Or.inl hz1
        by_cases hbc : b = c
        · subst hbc
          have hint : ({pt a, pt b} ∩ {pt b, pt d} : Finset (Points μ0)) = {pt b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨?_, fun h => by subst h; exact ⟨Or.inr rfl, Or.inl rfl⟩⟩
            rintro ⟨rfl | rfl, h2 | h2⟩
            · exact absurd (hpt_sm.injective h2) hab.ne
            · exact absurd (hpt_sm.injective h2) (hab.trans hcd).ne
            · rfl
            · rfl
          rw [hint, A_pair hab, A_pair hcd, A_sing b]; exact mid_case hab hcd
        · by_cases had : a = d
          · subst had
            have hint : ({pt a, pt b} ∩ {pt c, pt a} : Finset (Points μ0)) = {pt a} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨?_, fun h => by subst h; exact ⟨Or.inl rfl, Or.inr rfl⟩⟩
              rintro ⟨rfl | rfl, h2 | h2⟩
              · rfl
              · rfl
              · exact absurd (hpt_sm.injective h2) (hcd.trans hab).ne'
              · exact absurd (hpt_sm.injective h2) hab.ne'
            rw [hint, A_pair hab, A_pair hcd, A_sing a, Set.inter_comm]; exact mid_case hcd hab
          · -- Disjoint: `{a, b} ∩ {c, d} = ∅`!
            have hint : ({pt a, pt b} ∩ {pt c, pt d} : Finset (Points μ0)) = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl) (h | h) <;>
                [exact hac (hpt_sm.injective h); exact had (hpt_sm.injective h);
                 exact hbc (hpt_sm.injective h); exact hbd (hpt_sm.injective h)]
            rw [hint, A_pair hab, A_pair hcd, A_empty]
            refine Subset.antisymm ?_ (subset_inter (A0_sub_A2 hab) (A0_sub_A2 hcd))
            let M1 := max b d + 2; let M2 := max b d + 3
            rintro z ⟨(hz1 | hz1) | hz1, (hz2 | hz2) | hz2⟩
            · exact disj_R (Nat.add_lt_add_right hab 1) (Nat.add_lt_add_right hcd 1)
                (by omega) (by omega) (by omega) (by omega) ⟨hz1, hz2⟩
            · exact disj_R (Nat.add_lt_add_right hab 1) (Nat.succ_pos c)
                (by omega) (by omega) (by omega) (by omega) ⟨hz1, memR_0 c hz2⟩
            · exact disj_R (Nat.add_lt_add_right hab 1) (show d + 1 < M1 by omega)
                (by omega) (by omega) (by omega) (by omega) ⟨hz1, memL_M (by omega) hz2⟩
            · exact disj_R (Nat.succ_pos a) (Nat.add_lt_add_right hcd 1)
                (by omega) (by omega) (by omega) (by omega) ⟨memR_0 a hz1, hz2⟩
            · exact inter_RR hac ⟨hz1, hz2⟩
            · exact disj_R (Nat.succ_pos a) (show d + 1 < M1 by omega)
                (by omega) (by omega) (by omega) (by omega)
                ⟨memR_0 a hz1, memL_M (by omega) hz2⟩
            · exact disj_R (show b + 1 < M1 by omega) (Nat.add_lt_add_right hcd 1)
                (by omega) (by omega) (by omega) (by omega) ⟨memL_M (by omega) hz1, hz2⟩
            · exact disj_R (show b + 1 < M1 by omega) (Nat.succ_pos c)
                (by omega) (by omega) (by omega) (by omega)
                ⟨memL_M (by omega) hz1, memR_0 c hz2⟩
            · exact disj_R (show b + 1 < M1 by omega) (show d + 1 < M2 by omega)
                (by omega) (by omega) (by omega) (by omega)
                ⟨memL_M (by omega) hz1, memL_M (by omega) hz2⟩
  · -- (5) `MarkedIso u s v t → MarkedIso (A u) (A s) (A v) (A t)`
    intro u v hu hv s hs t ht ⟨eu, _, _, f, hf⟩
    obtain ⟨k₁, k₂, hlt, rfl⟩ := onLevel_pair hu
    obtain ⟨k₁', k₂', hlt', rfl⟩ := onLevel_pair hv
    have hab : pt k₁ < pt k₂ := hpt_sm hlt
    have hab' : pt k₁' < pt k₂' := hpt_sm hlt'
    have eu_fst : (eu ⟨pt k₁, by simp⟩).1 = pt k₁' := by
      have hm := (eu ⟨pt k₁, by simp⟩).2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hm
      rcases hm with h1 | h2
      · exact h1
      · exfalso
        have hlt2 : eu ⟨pt k₁, by simp⟩ < eu ⟨pt k₂, by simp⟩ := eu.lt_iff_lt.mpr hab
        change (eu ⟨pt k₁, by simp⟩).1 < (eu ⟨pt k₂, by simp⟩).1 at hlt2
        rw [h2] at hlt2
        have hm2 := (eu ⟨pt k₂, by simp⟩).2
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hm2
        rcases hm2 with e | e <;> rw [e] at hlt2
        · exact not_lt_of_gt hab' hlt2
        · exact lt_irrefl _ hlt2
    have eu_snd : (eu ⟨pt k₂, by simp⟩).1 = pt k₂' := by
      have hm := (eu ⟨pt k₂, by simp⟩).2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hm
      rcases hm with h1 | h2
      · exfalso
        have : eu ⟨pt k₁, by simp⟩ = eu ⟨pt k₂, by simp⟩ := Subtype.ext (eu_fst.trans h1.symm)
        exact hab.ne (congr_arg Subtype.val (eu.injective this))
      · exact h2
    have mem_fst : pt k₁ ∈ s ↔ pt k₁' ∈ t := by
      constructor
      · intro hm
        have := (f ⟨pt k₁, hm⟩).2
        rw [← hf ⟨pt k₁, hm⟩, eu_fst] at this; exact this
      · intro hm
        obtain ⟨x, hx⟩ := f.surjective ⟨pt k₁', hm⟩
        have h1 : (eu ⟨x.1, Finset.coe_subset.mpr hs x.2⟩).1 = pt k₁' :=
          (hf x).trans (congr_arg Subtype.val hx)
        have : x.1 = pt k₁ :=
          congr_arg Subtype.val (eu.injective (Subtype.ext (h1.trans eu_fst.symm)))
        exact this ▸ x.2
    have mem_snd : pt k₂ ∈ s ↔ pt k₂' ∈ t := by
      constructor
      · intro hm
        have := (f ⟨pt k₂, hm⟩).2
        rw [← hf ⟨pt k₂, hm⟩, eu_snd] at this; exact this
      · intro hm
        obtain ⟨x, hx⟩ := f.surjective ⟨pt k₂', hm⟩
        have h1 : (eu ⟨x.1, Finset.coe_subset.mpr hs x.2⟩).1 = pt k₂' :=
          (hf x).trans (congr_arg Subtype.val hx)
        have : x.1 = pt k₂ :=
          congr_arg Subtype.val (eu.injective (Subtype.ext (h1.trans eu_snd.symm)))
        exact this ▸ x.2
    have sub_eq : ∀ {w : Finset (Points μ0)} {x y : Points μ0}, w ⊆ {x, y} →
        w = (if x ∈ w then {x} else ∅) ∪ (if y ∈ w then {y} else ∅) := by
      intro w x y hw; ext z
      by_cases hx : x ∈ w <;> by_cases hy : y ∈ w <;> simp only [hx, hy, if_true, if_false,
        Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton]
      · refine ⟨fun hz => by simpa using hw hz, ?_⟩
        rintro (rfl | rfl) <;> assumption
      · exact ⟨fun hz => by rcases Finset.mem_insert.mp (hw hz) with rfl | h; exact rfl; exact absurd (Finset.mem_singleton.mp h ▸ hz) hy,
          fun hz => hz ▸ hx⟩
      · exact ⟨fun hz => by rcases Finset.mem_insert.mp (hw hz) with rfl | h; exact absurd hz hx; exact Finset.mem_singleton.mp h,
          fun hz => hz ▸ hy⟩
      · simp only [Finset.notMem_empty, iff_false]
        intro hz; rcases Finset.mem_insert.mp (hw hz) with rfl | h
        · exact hx hz
        · exact hy (Finset.mem_singleton.mp h ▸ hz)
    rw [A_pair hlt, A_pair hlt']
    obtain ⟨e, ha', hb', he⟩ := orderIso_of_cmp_eq (Φ hlt) (Φ hlt')
      (A2_eq_range hlt) (A2_eq_range hlt') (Φ_cmp hlt hlt')
    rw [sub_eq hs, sub_eq ht]
    by_cases h1 : pt k₁ ∈ s <;> by_cases h2 : pt k₂ ∈ s
    · have h1' := mem_fst.mp h1; have h2' := mem_snd.mp h2
      have es1 : ({pt k₁} ∪ {pt k₂} : Finset (Points μ0)) = {pt k₁, pt k₂} := rfl
      have et1 : ({pt k₁'} ∪ {pt k₂'} : Finset (Points μ0)) = {pt k₁', pt k₂'} := rfl
      simp only [h1, h2, h1', h2', if_true, es1, et1, A_pair hlt, A_pair hlt']
      exact ⟨e, carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he Set.univ
        (by rw [Set.image_univ]; exact A2_eq_range hlt)
        (by rw [Set.image_univ]; exact A2_eq_range hlt')⟩
    · have h1' := mem_fst.mp h1; have h2' := mt mem_snd.mpr h2
      simp only [h1, h2, h1', h2', if_true, if_false, Finset.union_empty, A_sing]
      exact ⟨e, carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he M_fst
        (img_fst hlt) (img_fst hlt')⟩
    · have h1' := mt mem_fst.mpr h1; have h2' := mem_snd.mp h2
      simp only [h1, h2, h1', h2', if_true, if_false, Finset.empty_union, A_sing]
      exact ⟨e, carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he M_snd
        (img_snd hlt) (img_snd hlt')⟩
    · have h1' := mt mem_fst.mpr h1; have h2' := mt mem_snd.mpr h2
      simp only [h1, h2, h1', h2', if_false, Finset.union_empty, A_empty]
      exact ⟨e, carries_of_preimage (Φ hlt) (Φ hlt') e ha' hb' he M_0
        (img_0 hlt) (img_0 hlt')⟩

end ProveDelta


end MO265148Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265148.main) := fun h =>
  MO265148Disproof.not_arrow_mu0
    (h 2 Cardinal.aleph0 MO265148Disproof.μ0 le_rfl le_rfl
      MO265148Disproof.aleph0_lt_mu0 MO265148Disproof.delta_two_aleph0_mu0)
