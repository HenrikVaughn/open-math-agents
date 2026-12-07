import OMAStatements.S_mo_474314

/-!
Disproof of MO 474314:
We construct an explicit 48-vertex straight-line 1-planar graph G on Fin 24 ⊕ Fin 24
with minimum degree 7 containing a K_6 clique, so G is not 5-colorable.
The construction glues a K_6 triangular prism between an outer 24-vertex 7-regular
rhombicuboctahedron Schlegel diagram R (with crossed diagonals in all 18 squares)
and an inner affine-scaled copy (-1/26) • R inside the empty central triangle of R.
-/

namespace Mo474314Disproof

open OMA.S_mo_474314

/-! ### Part 1: 2D Integer and Real Geometry Helpers -/

private abbrev PtZ := ℤ × ℤ

private def isub (a b : PtZ) : PtZ := (a.1 - b.1, a.2 - b.2)
private def icross (a b : PtZ) : ℤ := a.1 * b.2 - a.2 * b.1
private def idot (a b : PtZ) : ℤ := a.1 * b.1 + a.2 * b.2

private def toPlane (p : PtZ) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

private lemma toPlane_apply_0 (p : PtZ) : toPlane p 0 = (p.1 : ℝ) := rfl
private lemma toPlane_apply_1 (p : PtZ) : toPlane p 1 = (p.2 : ℝ) := rfl

private lemma toPlane_inj : Function.Injective toPlane := by
  intro a b h
  have h0 : (a.1 : ℝ) = (b.1 : ℝ) := by
    simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (a.2 : ℝ) = (b.2 : ℝ) := by
    simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp h) 1
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

private def segArc (p q : Plane) : C(unitInterval, Plane) where
  toFun t := (1 - (t : ℝ)) • p + (t : ℝ) • q
  continuous_toFun := by fun_prop

private lemma segArc_zero (p q : Plane) : segArc p q 0 = p := by
  ext i; fin_cases i <;> simp [segArc]

private lemma segArc_one (p q : Plane) : segArc p q 1 = q := by
  ext i; fin_cases i <;> simp [segArc]

private lemma segArc_injective {p q : Plane} (hpq : p ≠ q) : Function.Injective (segArc p q) := by
  intro t₁ t₂ h
  have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (q - p) = 0 := by
    have h0 : (1 - (t₁ : ℝ)) • p + (t₁ : ℝ) • q - ((1 - (t₂ : ℝ)) • p + (t₂ : ℝ) • q) = 0 :=
      sub_eq_zero.mpr h
    rw [← h0]
    module
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have ht : (t₁ : ℝ) - (t₂ : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hqp
  exact Subtype.ext (sub_eq_zero.mp ht)

private lemma mem_edgeInterior_segArc {p q x : Plane} :
    x ∈ edgeInterior (segArc p q) ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1 - t) • p + t • q := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, rfl⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨⟨t, le_of_lt ht0, le_of_lt ht1⟩, ⟨ht0, ht1⟩, rfl⟩

private lemma mem_edgeInterior_smul_iff {c : ℝ} (hc : c ≠ 0) (p q x : Plane) :
    x ∈ edgeInterior (segArc (c • p) (c • q)) ↔ c⁻¹ • x ∈ edgeInterior (segArc p q) := by
  simp only [mem_edgeInterior_segArc]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp [hc]
  · rintro ⟨t, ht0, ht1, hx⟩
    refine ⟨t, ht0, ht1, ?_⟩
    have hcx : c • (c⁻¹ • x) = x := smul_inv_smul₀ hc x
    rw [← hcx, hx]
    ext i; fin_cases i <;> simp <;> ring

private lemma point_not_mem_segInt_of_cert {a b p : PtZ}
    (hab : a ≠ b)
    (hcert : (icross (isub b a) (isub p a) != 0 ||
              idot (isub b a) (isub p a) <= 0 ||
              idot (isub b a) (isub p a) >= idot (isub b a) (isub b a)) = true) :
    toPlane p ∉ edgeInterior (segArc (toPlane a) (toPlane b)) := by
  rw [mem_edgeInterior_segArc]
  rintro ⟨t, ht0, ht1, hx⟩
  have hx0 : (p.1 : ℝ) = (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) := by
    simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp hx) 0
  have hx1 : (p.2 : ℝ) = (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) := by
    simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp hx) 1
  have hcr : ((icross (isub b a) (isub p a) : ℤ) : ℝ) = 0 := by
    simp only [icross, isub, Int.cast_sub, Int.cast_mul]
    rw [hx0, hx1]; ring
  have hcrZ : icross (isub b a) (isub p a) = 0 := by exact_mod_cast hcr
  have hdt : ((idot (isub b a) (isub p a) : ℤ) : ℝ) =
      t * ((idot (isub b a) (isub b a) : ℤ) : ℝ) := by
    simp only [idot, isub, Int.cast_add, Int.cast_mul, Int.cast_sub]
    rw [hx0, hx1]; ring
  have hdd_pos : (0 : ℝ) < ((idot (isub b a) (isub b a) : ℤ) : ℝ) := by
    simp only [idot, isub, Int.cast_add, Int.cast_mul, Int.cast_sub]
    by_contra hlt
    have hle : ((b.1 : ℝ) - (a.1 : ℝ)) * ((b.1 : ℝ) - (a.1 : ℝ)) +
        ((b.2 : ℝ) - (a.2 : ℝ)) * ((b.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := le_of_not_gt hlt
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by nlinarith
    have h2 : (a.2 : ℝ) = (b.2 : ℝ) := by nlinarith
    have h1' : a.1 = b.1 := by exact_mod_cast h1
    have h2' : a.2 = b.2 := by exact_mod_cast h2
    exact hab (Prod.ext h1' h2')
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcert
  rcases hcert with (hc | hle) | hge
  · exact hc hcrZ
  · have hleR : ((idot (isub b a) (isub p a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  · have hgeR : ((idot (isub b a) (isub b a) : ℤ) : ℝ) ≤ ((idot (isub b a) (isub p a) : ℤ) : ℝ) := by
      exact_mod_cast hge
    nlinarith

private def segDisjointCoreB (a b c d : PtZ) : Bool :=
  let ab := isub b a
  let c1 := icross ab (isub c a)
  let c2 := icross ab (isub d a)
  if (c1 >= 0 && c2 >= 0 && (c1 > 0 || c2 > 0)) ||
     (c1 <= 0 && c2 <= 0 && (c1 < 0 || c2 < 0)) then true
  else
    let cd := isub d c
    let c3 := icross cd (isub a c)
    let c4 := icross cd (isub b c)
    if (c3 >= 0 && c4 >= 0 && (c3 > 0 || c4 > 0)) ||
       (c3 <= 0 && c4 <= 0 && (c3 < 0 || c4 < 0)) then true
    else
      let r2 := idot ab ab
      let t0 := idot (isub c a) ab
      let t1 := idot (isub d a) ab
      r2 > 0 && c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 &&
        ((t0 <= 0 && t1 <= 0) || (t0 >= r2 && t1 >= r2))

private lemma segInt_disjoint_of_core {a b c d : PtZ} (h : segDisjointCoreB a b c d = true) :
    Disjoint (edgeInterior (segArc (toPlane a) (toPlane b)))
             (edgeInterior (segArc (toPlane c) (toPlane d))) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_edgeInterior_segArc] at hx1 hx2
  rcases hx1 with ⟨t, ht0, ht1, hxt⟩
  rcases hx2 with ⟨s, hs0, hs1, hxs⟩
  have h0 : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ) := by
    simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp (hxt.symm.trans hxs)) 0
  have h1 : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) := by
    simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp (hxt.symm.trans hxs)) 1
  have hlin12 : (1 - s) * ((icross (isub b a) (isub c a) : ℤ) : ℝ) +
      s * ((icross (isub b a) (isub d a) : ℤ) : ℝ) = 0 := by
    simp only [icross, isub, Int.cast_sub, Int.cast_mul]
    have e0 : ((1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ)) - (a.1 : ℝ) = t * ((b.1 : ℝ) - (a.1 : ℝ)) := by linarith
    have e1 : ((1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ)) - (a.2 : ℝ) = t * ((b.2 : ℝ) - (a.2 : ℝ)) := by linarith
    calc (1 - s) * (((b.1 : ℝ) - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) +
         s * (((b.1 : ℝ) - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1))
        = ((b.1 : ℝ) - a.1) * (((1 - s) * c.2 + s * d.2) - a.2) -
          ((b.2 : ℝ) - a.2) * (((1 - s) * c.1 + s * d.1) - a.1) := by ring
      _ = ((b.1 : ℝ) - a.1) * (t * (b.2 - a.2)) - ((b.2 : ℝ) - a.2) * (t * (b.1 - a.1)) := by rw [e0, e1]
      _ = 0 := by ring
  have hlin34 : (1 - t) * ((icross (isub d c) (isub a c) : ℤ) : ℝ) +
      t * ((icross (isub d c) (isub b c) : ℤ) : ℝ) = 0 := by
    simp only [icross, isub, Int.cast_sub, Int.cast_mul]
    have e0 : ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ)) - (c.1 : ℝ) = s * ((d.1 : ℝ) - (c.1 : ℝ)) := by linarith
    have e1 : ((1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ)) - (c.2 : ℝ) = s * ((d.2 : ℝ) - (c.2 : ℝ)) := by linarith
    calc (1 - t) * (((d.1 : ℝ) - c.1) * (a.2 - c.2) - (d.2 - c.2) * (a.1 - c.1)) +
         t * (((d.1 : ℝ) - c.1) * (b.2 - c.2) - (d.2 - c.2) * (b.1 - c.1))
        = ((d.1 : ℝ) - c.1) * (((1 - t) * a.2 + t * b.2) - c.2) -
          ((d.2 : ℝ) - c.2) * (((1 - t) * a.1 + t * b.1) - c.1) := by ring
      _ = ((d.1 : ℝ) - c.1) * (s * (d.2 - c.2)) - ((d.2 : ℝ) - c.2) * (s * (d.1 - c.1)) := by rw [e0, e1]
      _ = 0 := by ring
  have hdot : (1 - s) * ((idot (isub c a) (isub b a) : ℤ) : ℝ) +
      s * ((idot (isub d a) (isub b a) : ℤ) : ℝ) =
      t * ((idot (isub b a) (isub b a) : ℤ) : ℝ) := by
    simp only [idot, isub, Int.cast_add, Int.cast_sub, Int.cast_mul]
    have e0 : ((1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ)) - (a.1 : ℝ) = t * ((b.1 : ℝ) - (a.1 : ℝ)) := by linarith
    have e1 : ((1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ)) - (a.2 : ℝ) = t * ((b.2 : ℝ) - (a.2 : ℝ)) := by linarith
    calc (1 - s) * ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) +
         s * ((d.1 - a.1) * (b.1 - a.1) + (d.2 - a.2) * (b.2 - a.2))
        = (((1 - s) * c.1 + s * d.1) - a.1) * (b.1 - a.1) +
          (((1 - s) * c.2 + s * d.2) - a.2) * (b.2 - a.2) := by ring
      _ = (t * (b.1 - a.1)) * (b.1 - a.1) + (t * (b.2 - a.2)) * (b.2 - a.2) := by rw [e0, e1]
      _ = t * ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) := by ring
  unfold segDisjointCoreB at h
  dsimp only at h
  split_ifs at h with h12 h34
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h12
    rcases h12 with ⟨⟨h1', h2'⟩, h3'⟩ | ⟨⟨h1', h2'⟩, h3'⟩
    · have : (0 : ℝ) ≤ (icross (isub b a) (isub c a) : ℤ) := by exact_mod_cast h1'
      have : (0 : ℝ) ≤ (icross (isub b a) (isub d a) : ℤ) := by exact_mod_cast h2'
      rcases h3' with h3' | h3'
      · have : (0 : ℝ) < (icross (isub b a) (isub c a) : ℤ) := by exact_mod_cast h3'
        nlinarith
      · have : (0 : ℝ) < (icross (isub b a) (isub d a) : ℤ) := by exact_mod_cast h3'
        nlinarith
    · have : ((icross (isub b a) (isub c a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1'
      have : ((icross (isub b a) (isub d a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2'
      rcases h3' with h3' | h3'
      · have : ((icross (isub b a) (isub c a) : ℤ) : ℝ) < 0 := by exact_mod_cast h3'
        nlinarith
      · have : ((icross (isub b a) (isub d a) : ℤ) : ℝ) < 0 := by exact_mod_cast h3'
        nlinarith
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h34
    rcases h34 with ⟨⟨h1', h2'⟩, h3'⟩ | ⟨⟨h1', h2'⟩, h3'⟩
    · have : (0 : ℝ) ≤ (icross (isub d c) (isub a c) : ℤ) := by exact_mod_cast h1'
      have : (0 : ℝ) ≤ (icross (isub d c) (isub b c) : ℤ) := by exact_mod_cast h2'
      rcases h3' with h3' | h3'
      · have : (0 : ℝ) < (icross (isub d c) (isub a c) : ℤ) := by exact_mod_cast h3'
        nlinarith
      · have : (0 : ℝ) < (icross (isub d c) (isub b c) : ℤ) := by exact_mod_cast h3'
        nlinarith
    · have : ((icross (isub d c) (isub a c) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1'
      have : ((icross (isub d c) (isub b c) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2'
      rcases h3' with h3' | h3'
      · have : ((icross (isub d c) (isub a c) : ℤ) : ℝ) < 0 := by exact_mod_cast h3'
        nlinarith
      · have : ((icross (isub d c) (isub b c) : ℤ) : ℝ) < 0 := by exact_mod_cast h3'
        nlinarith
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hr2, _⟩, _⟩, _⟩, _⟩, hcol⟩
    have hr2R : (0 : ℝ) < (idot (isub b a) (isub b a) : ℤ) := by exact_mod_cast hr2
    rcases hcol with ⟨ht0', ht1'⟩ | ⟨ht0', ht1'⟩
    · have : ((idot (isub c a) (isub b a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ht0'
      have : ((idot (isub d a) (isub b a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ht1'
      nlinarith
    · have : ((idot (isub b a) (isub b a) : ℤ) : ℝ) ≤ (idot (isub c a) (isub b a) : ℤ) := by exact_mod_cast ht0'
      have : ((idot (isub b a) (isub b a) : ℤ) : ℝ) ≤ (idot (isub d a) (isub b a) : ℤ) := by exact_mod_cast ht1'
      nlinarith

private lemma segInt_inter_subsingleton_of_nonparallel {a b c d : PtZ}
    (hnp : icross (isub b a) (isub d c) ≠ 0) :
    Set.Subsingleton (edgeInterior (segArc (toPlane a) (toPlane b)) ∩
                      edgeInterior (segArc (toPlane c) (toPlane d))) := by
  intro x hx y hy
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  rw [mem_edgeInterior_segArc] at hx1 hx2 hy1 hy2
  rcases hx1 with ⟨t₁, _, _, rfl⟩
  rcases hx2 with ⟨s₁, _, _, hxs⟩
  rcases hy1 with ⟨t₂, _, _, rfl⟩
  rcases hy2 with ⟨s₂, _, _, hys⟩
  have hx0 : (1 - t₁) * (a.1 : ℝ) + t₁ * (b.1 : ℝ) = (1 - s₁) * (c.1 : ℝ) + s₁ * (d.1 : ℝ) := by
    simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp hxs) 0
  have hx1' : (1 - t₁) * (a.2 : ℝ) + t₁ * (b.2 : ℝ) = (1 - s₁) * (c.2 : ℝ) + s₁ * (d.2 : ℝ) := by
    simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp hxs) 1
  have hy0 : (1 - t₂) * (a.1 : ℝ) + t₂ * (b.1 : ℝ) = (1 - s₂) * (c.1 : ℝ) + s₂ * (d.1 : ℝ) := by
    simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp hys) 0
  have hy1' : (1 - t₂) * (a.2 : ℝ) + t₂ * (b.2 : ℝ) = (1 - s₂) * (c.2 : ℝ) + s₂ * (d.2 : ℝ) := by
    simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp hys) 1
  have hdet : ((icross (isub b a) (isub d c) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hnp
  have hmul : (t₁ - t₂) * ((icross (isub b a) (isub d c) : ℤ) : ℝ) = 0 := by
    simp only [icross, isub, Int.cast_sub, Int.cast_mul]
    have d0 : (t₁ - t₂) * ((b.1 : ℝ) - a.1) = (s₁ - s₂) * ((d.1 : ℝ) - c.1) := by linarith
    have d1 : (t₁ - t₂) * ((b.2 : ℝ) - a.2) = (s₁ - s₂) * ((d.2 : ℝ) - c.2) := by linarith
    calc (t₁ - t₂) * (((b.1 : ℝ) - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1))
        = ((t₁ - t₂) * (b.1 - a.1)) * (d.2 - c.2) - ((t₁ - t₂) * (b.2 - a.2)) * (d.1 - c.1) := by ring
      _ = ((s₁ - s₂) * (d.1 - c.1)) * (d.2 - c.2) - ((s₁ - s₂) * (d.2 - c.2)) * (d.1 - c.1) := by rw [d0, d1]
      _ = 0 := by ring
  have ht : t₁ = t₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet)
  subst ht; rfl

/-! ### Part 2: Region Separation Predicates (Triangle T1 and Inner Triangle B) -/

private def inIntT1 (p : Plane) : Prop :=
  -2 * p 1 < 6 ∧ p 0 + p 1 < 6 ∧ -p 0 + p 1 < 6

private def inClosedB (p : Plane) : Prop :=
  -2 * p 1 ≤ 3 ∧ p 0 + p 1 ≤ 3 ∧ -p 0 + p 1 ≤ 3

private lemma inIntT1_of_inClosedB {p : Plane} (h : inClosedB p) : inIntT1 p := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private def segAvoidsIntT1B (a b : PtZ) : Bool :=
  let l0a := -2 * a.2
  let l0b := -2 * b.2
  let l1a := a.1 + a.2
  let l1b := b.1 + b.2
  let l2a := -a.1 + a.2
  let l2b := -b.1 + b.2
  let d := isub b a
  let c0 := icross d (isub (0, 6) a)
  let c1 := icross d (isub (-9, -3) a)
  let c2 := icross d (isub (9, -3) a)
  (l0a >= 6 && l0b >= 6) ||
  (l1a >= 6 && l1b >= 6) ||
  (l2a >= 6 && l2b >= 6) ||
  (c0 >= 0 && c1 >= 0 && c2 >= 0 && (c0 > 0 || c1 > 0 || c2 > 0)) ||
  (c0 <= 0 && c1 <= 0 && c2 <= 0 && (c0 < 0 || c1 < 0 || c2 < 0))

private lemma segInt_avoids_intT1_of_cert {a b : PtZ} (h : segAvoidsIntT1B a b = true)
    {x : Plane} (hx : x ∈ edgeInterior (segArc (toPlane a) (toPlane b))) :
    ¬ inIntT1 x := by
  intro hint
  rw [mem_edgeInterior_segArc] at hx
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  rcases hint with ⟨hi0, hi1, hi2⟩
  have hpx0 : ((1 - t) • toPlane a + t • toPlane b) 0 = (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) := by
    simp [toPlane_apply_0]
  have hpx1 : ((1 - t) • toPlane a + t • toPlane b) 1 = (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) := by
    simp [toPlane_apply_1]
  simp only [hpx0, hpx1] at hi0 hi1 hi2
  set px : ℝ := (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ)
  set py : ℝ := (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ)
  have hcr0 : ((b.1 : ℝ) - a.1) * (py - a.2) - ((b.2 : ℝ) - a.2) * (px - a.1) = 0 := by
    simp only [px, py]; ring
  have hbary :
      (6 + 2 * py) * ((icross (isub b a) (isub (0, 6) a) : ℤ) : ℝ) +
      (6 - px - py) * ((icross (isub b a) (isub (-9, -3) a) : ℤ) : ℝ) +
      (6 + px - py) * ((icross (isub b a) (isub (9, -3) a) : ℤ) : ℝ) =
      18 * (((b.1 : ℝ) - a.1) * (py - a.2) - ((b.2 : ℝ) - a.2) * (px - a.1)) := by
    simp only [icross, isub, Int.cast_sub, Int.cast_mul, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
    ring
  rw [hcr0, mul_zero] at hbary
  have hw0 : 0 < 6 + 2 * py := by linarith
  have hw1 : 0 < 6 - px - py := by linarith
  have hw2 : 0 < 6 + px - py := by linarith
  unfold segAvoidsIntT1B at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨⟨⟨hc0, hc1⟩, hc2⟩, hpos⟩) | ⟨⟨⟨hc0, hc1⟩, hc2⟩, hneg⟩)
  · have haR : (6 : ℝ) ≤ -2 * (a.2 : ℝ) := by exact_mod_cast ha
    have hbR : (6 : ℝ) ≤ -2 * (b.2 : ℝ) := by exact_mod_cast hb
    nlinarith
  · have haR : (6 : ℝ) ≤ (a.1 : ℝ) + (a.2 : ℝ) := by exact_mod_cast ha
    have hbR : (6 : ℝ) ≤ (b.1 : ℝ) + (b.2 : ℝ) := by exact_mod_cast hb
    nlinarith
  · have haR : (6 : ℝ) ≤ -(a.1 : ℝ) + (a.2 : ℝ) := by exact_mod_cast ha
    have hbR : (6 : ℝ) ≤ -(b.1 : ℝ) + (b.2 : ℝ) := by exact_mod_cast hb
    nlinarith
  · have hc0R : (0 : ℝ) ≤ (icross (isub b a) (isub (0, 6) a) : ℤ) := by exact_mod_cast hc0
    have hc1R : (0 : ℝ) ≤ (icross (isub b a) (isub (-9, -3) a) : ℤ) := by exact_mod_cast hc1
    have hc2R : (0 : ℝ) ≤ (icross (isub b a) (isub (9, -3) a) : ℤ) := by exact_mod_cast hc2
    rcases hpos with (hp | hp) | hp
    · have hpR : (0 : ℝ) < (icross (isub b a) (isub (0, 6) a) : ℤ) := by exact_mod_cast hp
      nlinarith
    · have hpR : (0 : ℝ) < (icross (isub b a) (isub (-9, -3) a) : ℤ) := by exact_mod_cast hp
      nlinarith
    · have hpR : (0 : ℝ) < (icross (isub b a) (isub (9, -3) a) : ℤ) := by exact_mod_cast hp
      nlinarith
  · have hc0R : ((icross (isub b a) (isub (0, 6) a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc0
    have hc1R : ((icross (isub b a) (isub (-9, -3) a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc1
    have hc2R : ((icross (isub b a) (isub (9, -3) a) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc2
    rcases hneg with (hn | hn) | hn
    · have hnR : ((icross (isub b a) (isub (0, 6) a) : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      nlinarith
    · have hnR : ((icross (isub b a) (isub (-9, -3) a) : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      nlinarith
    · have hnR : ((icross (isub b a) (isub (9, -3) a) : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      nlinarith

/-! ### Part 3: The 24-Vertex 7-Regular 1-Planar Rhombicuboctahedron R -/

private def coordR (u : Fin 24) : PtZ :=
  match u.val with
  | 0 => (0, 6)
  | 1 => (-9, -3)
  | 2 => (9, -3)
  | 3 => (0, -78)
  | 4 => (117, 39)
  | 5 => (-117, 39)
  | 6 => (-39, 30)
  | 7 => (-65, 4)
  | 8 => (-39, 13)
  | 9 => (39, 30)
  | 10 => (0, 14)
  | 11 => (-26, -35)
  | 12 => (-7, 9)
  | 13 => (-22, -7)
  | 14 => (-18, -1)
  | 15 => (65, 4)
  | 16 => (39, 13)
  | 17 => (26, -35)
  | 18 => (7, 9)
  | 19 => (0, -26)
  | 20 => (-11, -8)
  | 21 => (22, -7)
  | 22 => (18, -1)
  | 23 => (11, -8)
  | _ => (0, 0)

private lemma coordR_0 : coordR 0 = (0, 6) := rfl
private lemma coordR_1 : coordR 1 = (-9, -3) := rfl
private lemma coordR_2 : coordR 2 = (9, -3) := rfl
private lemma coordR_3 : coordR 3 = (0, -78) := rfl
private lemma coordR_4 : coordR 4 = (117, 39) := rfl
private lemma coordR_5 : coordR 5 = (-117, 39) := rfl

private def coordsRList : List PtZ :=
  [(0, 6), (-9, -3), (9, -3), (0, -78), (117, 39), (-117, 39), (-39, 30), (-65, 4), (-39, 13), (39, 30), (0, 14), (-26, -35), (-7, 9), (-22, -7), (-18, -1), (65, 4), (39, 13), (26, -35), (7, 9), (0, -26), (-11, -8), (22, -7), (18, -1), (11, -8)]

private lemma mem_coordsRList (w : Fin 24) : coordR w ∈ coordsRList := by
  revert w; decide

private def adjListR (u : Fin 24) : List (Fin 24) :=
  match u.val with
  | 0 => [1, 2, 10, 12, 14, 18, 22]
  | 1 => [0, 2, 12, 13, 14, 20, 23]
  | 2 => [0, 1, 18, 20, 21, 22, 23]
  | 3 => [4, 5, 7, 11, 15, 17, 19]
  | 4 => [3, 5, 6, 9, 15, 16, 17]
  | 5 => [3, 4, 6, 7, 8, 9, 11]
  | 6 => [4, 5, 7, 8, 9, 10, 12]
  | 7 => [3, 5, 6, 8, 11, 13, 14]
  | 8 => [5, 6, 7, 10, 12, 13, 14]
  | 9 => [4, 5, 6, 10, 15, 16, 18]
  | 10 => [0, 6, 8, 9, 12, 16, 18]
  | 11 => [3, 5, 7, 13, 17, 19, 20]
  | 12 => [0, 1, 6, 8, 10, 14, 18]
  | 13 => [1, 7, 8, 11, 14, 19, 20]
  | 14 => [0, 1, 7, 8, 12, 13, 20]
  | 15 => [3, 4, 9, 16, 17, 21, 22]
  | 16 => [4, 9, 10, 15, 18, 21, 22]
  | 17 => [3, 4, 11, 15, 19, 21, 23]
  | 18 => [0, 2, 9, 10, 12, 16, 22]
  | 19 => [3, 11, 13, 17, 20, 21, 23]
  | 20 => [1, 2, 11, 13, 14, 19, 23]
  | 21 => [2, 15, 16, 17, 19, 22, 23]
  | 22 => [0, 2, 15, 16, 18, 21, 23]
  | 23 => [1, 2, 17, 19, 20, 21, 22]
  | _ => []

private def adjR (u v : Fin 24) : Bool := v ∈ adjListR u

private lemma adjR_symm : ∀ u v : Fin 24, adjR u v = adjR v u := by decide
private lemma adjR_loopless : ∀ u : Fin 24, adjR u u = false := by decide

private def graphR : SimpleGraph (Fin 24) where
  Adj u v := adjR u v = true
  symm := ⟨by intro u v h; rwa [adjR_symm]⟩
  loopless := ⟨by intro u h; rw [adjR_loopless] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel graphR.Adj :=
  fun u v => inferInstanceAs (Decidable (adjR u v = true))

private lemma graphR_degree (u : Fin 24) : graphR.degree u = 7 := by
  have h : ∀ w : Fin 24, (Finset.univ.filter (fun v : Fin 24 => adjR w v = true)).card = 7 := by
    decide
  rw [SimpleGraph.degree]
  convert h u using 2
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  simp [graphR]

private structure EdgeData where
  u : Fin 24
  v : Fin 24
  a : PtZ
  b : PtZ
  xLo : Nat
  xHi : Nat
  yLo : Nat
  yHi : Nat
  deriving DecidableEq

private def edgesRData : List EdgeData := [
  ⟨0, 1, (0, 6), (-9, -3), 111, 120, 117, 126⟩,
  ⟨0, 2, (0, 6), (9, -3), 120, 129, 117, 126⟩,
  ⟨0, 10, (0, 6), (0, 14), 120, 120, 126, 134⟩,
  ⟨0, 12, (0, 6), (-7, 9), 113, 120, 126, 129⟩,
  ⟨0, 14, (0, 6), (-18, -1), 102, 120, 119, 126⟩,
  ⟨0, 18, (0, 6), (7, 9), 120, 127, 126, 129⟩,
  ⟨0, 22, (0, 6), (18, -1), 120, 138, 119, 126⟩,
  ⟨1, 2, (-9, -3), (9, -3), 111, 129, 117, 117⟩,
  ⟨1, 12, (-9, -3), (-7, 9), 111, 113, 117, 129⟩,
  ⟨1, 13, (-9, -3), (-22, -7), 98, 111, 113, 117⟩,
  ⟨1, 14, (-9, -3), (-18, -1), 102, 111, 117, 119⟩,
  ⟨1, 20, (-9, -3), (-11, -8), 109, 111, 112, 117⟩,
  ⟨1, 23, (-9, -3), (11, -8), 111, 131, 112, 117⟩,
  ⟨2, 18, (9, -3), (7, 9), 127, 129, 117, 129⟩,
  ⟨2, 20, (9, -3), (-11, -8), 109, 129, 112, 117⟩,
  ⟨2, 21, (9, -3), (22, -7), 129, 142, 113, 117⟩,
  ⟨2, 22, (9, -3), (18, -1), 129, 138, 117, 119⟩,
  ⟨2, 23, (9, -3), (11, -8), 129, 131, 112, 117⟩,
  ⟨3, 4, (0, -78), (117, 39), 120, 237, 42, 159⟩,
  ⟨3, 5, (0, -78), (-117, 39), 3, 120, 42, 159⟩,
  ⟨3, 7, (0, -78), (-65, 4), 55, 120, 42, 124⟩,
  ⟨3, 11, (0, -78), (-26, -35), 94, 120, 42, 85⟩,
  ⟨3, 15, (0, -78), (65, 4), 120, 185, 42, 124⟩,
  ⟨3, 17, (0, -78), (26, -35), 120, 146, 42, 85⟩,
  ⟨3, 19, (0, -78), (0, -26), 120, 120, 42, 94⟩,
  ⟨4, 5, (117, 39), (-117, 39), 3, 237, 159, 159⟩,
  ⟨4, 6, (117, 39), (-39, 30), 81, 237, 150, 159⟩,
  ⟨4, 9, (117, 39), (39, 30), 159, 237, 150, 159⟩,
  ⟨4, 15, (117, 39), (65, 4), 185, 237, 124, 159⟩,
  ⟨4, 16, (117, 39), (39, 13), 159, 237, 133, 159⟩,
  ⟨4, 17, (117, 39), (26, -35), 146, 237, 85, 159⟩,
  ⟨5, 6, (-117, 39), (-39, 30), 3, 81, 150, 159⟩,
  ⟨5, 7, (-117, 39), (-65, 4), 3, 55, 124, 159⟩,
  ⟨5, 8, (-117, 39), (-39, 13), 3, 81, 133, 159⟩,
  ⟨5, 9, (-117, 39), (39, 30), 3, 159, 150, 159⟩,
  ⟨5, 11, (-117, 39), (-26, -35), 3, 94, 85, 159⟩,
  ⟨6, 7, (-39, 30), (-65, 4), 55, 81, 124, 150⟩,
  ⟨6, 8, (-39, 30), (-39, 13), 81, 81, 133, 150⟩,
  ⟨6, 9, (-39, 30), (39, 30), 81, 159, 150, 150⟩,
  ⟨6, 10, (-39, 30), (0, 14), 81, 120, 134, 150⟩,
  ⟨6, 12, (-39, 30), (-7, 9), 81, 113, 129, 150⟩,
  ⟨7, 8, (-65, 4), (-39, 13), 55, 81, 124, 133⟩,
  ⟨7, 11, (-65, 4), (-26, -35), 55, 94, 85, 124⟩,
  ⟨7, 13, (-65, 4), (-22, -7), 55, 98, 113, 124⟩,
  ⟨7, 14, (-65, 4), (-18, -1), 55, 102, 119, 124⟩,
  ⟨8, 10, (-39, 13), (0, 14), 81, 120, 133, 134⟩,
  ⟨8, 12, (-39, 13), (-7, 9), 81, 113, 129, 133⟩,
  ⟨8, 13, (-39, 13), (-22, -7), 81, 98, 113, 133⟩,
  ⟨8, 14, (-39, 13), (-18, -1), 81, 102, 119, 133⟩,
  ⟨9, 10, (39, 30), (0, 14), 120, 159, 134, 150⟩,
  ⟨9, 15, (39, 30), (65, 4), 159, 185, 124, 150⟩,
  ⟨9, 16, (39, 30), (39, 13), 159, 159, 133, 150⟩,
  ⟨9, 18, (39, 30), (7, 9), 127, 159, 129, 150⟩,
  ⟨10, 12, (0, 14), (-7, 9), 113, 120, 129, 134⟩,
  ⟨10, 16, (0, 14), (39, 13), 120, 159, 133, 134⟩,
  ⟨10, 18, (0, 14), (7, 9), 120, 127, 129, 134⟩,
  ⟨11, 13, (-26, -35), (-22, -7), 94, 98, 85, 113⟩,
  ⟨11, 17, (-26, -35), (26, -35), 94, 146, 85, 85⟩,
  ⟨11, 19, (-26, -35), (0, -26), 94, 120, 85, 94⟩,
  ⟨11, 20, (-26, -35), (-11, -8), 94, 109, 85, 112⟩,
  ⟨12, 14, (-7, 9), (-18, -1), 102, 113, 119, 129⟩,
  ⟨12, 18, (-7, 9), (7, 9), 113, 127, 129, 129⟩,
  ⟨13, 14, (-22, -7), (-18, -1), 98, 102, 113, 119⟩,
  ⟨13, 19, (-22, -7), (0, -26), 98, 120, 94, 113⟩,
  ⟨13, 20, (-22, -7), (-11, -8), 98, 109, 112, 113⟩,
  ⟨14, 20, (-18, -1), (-11, -8), 102, 109, 112, 119⟩,
  ⟨15, 16, (65, 4), (39, 13), 159, 185, 124, 133⟩,
  ⟨15, 17, (65, 4), (26, -35), 146, 185, 85, 124⟩,
  ⟨15, 21, (65, 4), (22, -7), 142, 185, 113, 124⟩,
  ⟨15, 22, (65, 4), (18, -1), 138, 185, 119, 124⟩,
  ⟨16, 18, (39, 13), (7, 9), 127, 159, 129, 133⟩,
  ⟨16, 21, (39, 13), (22, -7), 142, 159, 113, 133⟩,
  ⟨16, 22, (39, 13), (18, -1), 138, 159, 119, 133⟩,
  ⟨17, 19, (26, -35), (0, -26), 120, 146, 85, 94⟩,
  ⟨17, 21, (26, -35), (22, -7), 142, 146, 85, 113⟩,
  ⟨17, 23, (26, -35), (11, -8), 131, 146, 85, 112⟩,
  ⟨18, 22, (7, 9), (18, -1), 127, 138, 119, 129⟩,
  ⟨19, 20, (0, -26), (-11, -8), 109, 120, 94, 112⟩,
  ⟨19, 21, (0, -26), (22, -7), 120, 142, 94, 113⟩,
  ⟨19, 23, (0, -26), (11, -8), 120, 131, 94, 112⟩,
  ⟨20, 23, (-11, -8), (11, -8), 109, 131, 112, 112⟩,
  ⟨21, 22, (22, -7), (18, -1), 138, 142, 113, 119⟩,
  ⟨21, 23, (22, -7), (11, -8), 131, 142, 112, 113⟩,
  ⟨22, 23, (18, -1), (11, -8), 131, 138, 112, 119⟩
]

private def edgesR : List (Fin 24 × Fin 24) :=
  edgesRData.map fun d => (d.u, d.v)

private def partnerR (e : Fin 24 × Fin 24) : Option (Fin 24 × Fin 24) :=
  match (e.1.val, e.2.val) with
  | (0, 10) => some (12, 18)
  | (0, 14) => some (1, 12)
  | (0, 22) => some (2, 18)
  | (1, 12) => some (0, 14)
  | (1, 13) => some (14, 20)
  | (1, 23) => some (2, 20)
  | (2, 18) => some (0, 22)
  | (2, 20) => some (1, 23)
  | (2, 21) => some (22, 23)
  | (3, 7) => some (5, 11)
  | (3, 15) => some (4, 17)
  | (3, 19) => some (11, 17)
  | (4, 6) => some (5, 9)
  | (4, 16) => some (9, 15)
  | (4, 17) => some (3, 15)
  | (5, 8) => some (6, 7)
  | (5, 9) => some (4, 6)
  | (5, 11) => some (3, 7)
  | (6, 7) => some (5, 8)
  | (6, 12) => some (8, 10)
  | (7, 14) => some (8, 13)
  | (8, 10) => some (6, 12)
  | (8, 13) => some (7, 14)
  | (9, 15) => some (4, 16)
  | (9, 18) => some (10, 16)
  | (10, 16) => some (9, 18)
  | (11, 17) => some (3, 19)
  | (11, 20) => some (13, 19)
  | (12, 18) => some (0, 10)
  | (13, 19) => some (11, 20)
  | (14, 20) => some (1, 13)
  | (15, 22) => some (16, 21)
  | (16, 21) => some (15, 22)
  | (17, 23) => some (19, 21)
  | (19, 21) => some (17, 23)
  | (22, 23) => some (2, 21)
  | _ => none

private lemma coordR_inj : Function.Injective coordR := by
  have h : ∀ u v : Fin 24, coordR u = coordR v → u = v := by decide
  exact fun _ _ heq => h _ _ heq

private lemma edgesRData_nodup : edgesRData.Nodup := by decide

private lemma mem_edgesR_of_adj {u v : Fin 24} (huv : u < v) (hadj : adjR u v = true) :
    (u, v) ∈ edgesR := by
  have h : ∀ a b : Fin 24, a < b → adjR a b = true → (a, b) ∈ edgesR := by decide
  exact h u v huv hadj

private lemma partnerR_symm {e₁ e₂ : Fin 24 × Fin 24} (he₁ : e₁ ∈ edgesR)
    (hp : partnerR e₁ = some e₂) : partnerR e₂ = some e₁ := by
  have h : edgesR.all (fun e => match partnerR e with
      | none => true
      | some e' => partnerR e' == some e) = true := by decide
  have h1 := List.all_eq_true.mp h e₁ he₁
  rw [hp] at h1
  simpa using h1

private lemma coordR_inT2 (u : Fin 24) :
    -2 * (coordR u).2 ≥ -78 ∧ (coordR u).1 + (coordR u).2 ≥ -78 ∧
    -(coordR u).1 + (coordR u).2 ≥ -78 := by
  have h : ∀ w : Fin 24,
      -2 * (coordR w).2 ≥ -78 ∧ (coordR w).1 + (coordR w).2 ≥ -78 ∧
      -(coordR w).1 + (coordR w).2 ≥ -78 := by decide
  exact h u

private lemma coordR_outside_intT1 (u : Fin 24) :
    -2 * (coordR u).2 ≥ 6 ∨ (coordR u).1 + (coordR u).2 ≥ 6 ∨
    -(coordR u).1 + (coordR u).2 ≥ 6 := by
  have h : ∀ w : Fin 24,
      -2 * (coordR w).2 ≥ 6 ∨ (coordR w).1 + (coordR w).2 ≥ 6 ∨
      -(coordR w).1 + (coordR w).2 ≥ 6 := by decide
  exact h u

private lemma toPlane_coordR_not_inIntT1 (u : Fin 24) : ¬ inIntT1 (toPlane (coordR u)) := by
  rintro ⟨h0, h1, h2⟩
  simp only [toPlane_apply_0, toPlane_apply_1] at h0 h1 h2
  rcases coordR_outside_intT1 u with hc | hc | hc
  · have hcR : (6 : ℝ) ≤ -2 * ((coordR u).2 : ℝ) := by exact_mod_cast hc
    linarith
  · have hcR : (6 : ℝ) ≤ ((coordR u).1 : ℝ) + ((coordR u).2 : ℝ) := by exact_mod_cast hc
    linarith
  · have hcR : (6 : ℝ) ≤ -((coordR u).1 : ℝ) + ((coordR u).2 : ℝ) := by exact_mod_cast hc
    linarith

private def validEdgeData (d : EdgeData) : Bool :=
  (d.u < d.v) && (d.a == coordR d.u) && (d.b == coordR d.v) &&
  ((d.xLo : Int) <= d.a.1 + 120) && ((d.xLo : Int) <= d.b.1 + 120) &&
  (d.a.1 + 120 <= (d.xHi : Int)) && (d.b.1 + 120 <= (d.xHi : Int)) &&
  ((d.yLo : Int) <= d.a.2 + 120) && ((d.yLo : Int) <= d.b.2 + 120) &&
  (d.a.2 + 120 <= (d.yHi : Int)) && (d.b.2 + 120 <= (d.yHi : Int)) &&
  (!(d.xLo < d.xHi) || (d.a.1 != d.b.1)) &&
  (!(d.yLo < d.yHi) || (d.a.2 != d.b.2))

private lemma edgesRData_valid : edgesRData.all validEdgeData = true := by decide

private lemma edgesRData_avoids_intT1 :
    edgesRData.all (fun d => segAvoidsIntT1B d.a d.b) = true := by decide

private lemma edgesRData_vertex_avoid :
    edgesRData.all (fun d =>
      coordsRList.all (fun p =>
        (icross (isub d.b d.a) (isub p d.a) != 0) ||
        (idot (isub d.b d.a) (isub p d.a) <= 0) ||
        (idot (isub d.b d.a) (isub p d.a) >= idot (isub d.b d.a) (isub d.b d.a)))) = true := by decide

private def natBoxSep (d₁ d₂ : EdgeData) : Bool :=
  (d₁.xHi < d₂.xLo) || (d₂.xHi < d₁.xLo) ||
  (d₁.yHi < d₂.yLo) || (d₂.yHi < d₁.yLo) ||
  (d₁.xHi == d₂.xLo && (d₁.xLo < d₁.xHi || d₂.xLo < d₂.xHi)) ||
  (d₂.xHi == d₁.xLo && (d₁.xLo < d₁.xHi || d₂.xLo < d₂.xHi)) ||
  (d₁.yHi == d₂.yLo && (d₁.yLo < d₁.yHi || d₂.yLo < d₂.yHi)) ||
  (d₂.yHi == d₁.yLo && (d₁.yLo < d₁.yHi || d₂.yLo < d₂.yHi))

private lemma interval_disjoint_of_bounds {a₁ b₁ a₂ b₂ : ℝ} {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (_h1a : lo₁ ≤ a₁) (_h1b : lo₁ ≤ b₁) (h1c : a₁ ≤ hi₁) (h1d : b₁ ≤ hi₁)
    (h2a : lo₂ ≤ a₂) (h2b : lo₂ ≤ b₂) (_h2c : a₂ ≤ hi₂) (_h2d : b₂ ≤ hi₂)
    (hne1 : lo₁ < hi₁ → a₁ ≠ b₁) (hne2 : lo₂ < hi₂ → a₂ ≠ b₂)
    (hsep : hi₁ < lo₂ ∨ (hi₁ = lo₂ ∧ (lo₁ < hi₁ ∨ lo₂ < hi₂)))
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    (1 - t) * a₁ + t * b₁ ≠ (1 - s) * a₂ + s * b₂ := by
  intro heq
  rcases hsep with hlt | ⟨heqb, hne⟩
  · nlinarith
  · rcases hne with h1 | h2
    · have hab := hne1 h1
      have hlt' : (1 - t) * a₁ + t * b₁ < hi₁ := by
        by_contra hge
        have ha : a₁ = hi₁ := by nlinarith
        have hb : b₁ = hi₁ := by nlinarith
        exact hab (ha.trans hb.symm)
      nlinarith
    · have hab := hne2 h2
      have hgt' : lo₂ < (1 - s) * a₂ + s * b₂ := by
        by_contra hle
        have ha : a₂ = lo₂ := by nlinarith
        have hb : b₂ = lo₂ := by nlinarith
        exact hab (ha.trans hb.symm)
      nlinarith

private lemma segInt_disjoint_of_natBox {d₁ d₂ : EdgeData}
    (hv₁ : validEdgeData d₁ = true) (hv₂ : validEdgeData d₂ = true)
    (hsep : natBoxSep d₁ d₂ = true) :
    Disjoint (edgeInterior (segArc (toPlane d₁.a) (toPlane d₁.b)))
             (edgeInterior (segArc (toPlane d₂.a) (toPlane d₂.b))) := by
  unfold validEdgeData at hv₁ hv₂
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
    ne_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hv₁ hv₂
  rcases hv₁ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hx1a⟩, hx1b⟩, hx1c⟩, hx1d⟩, hy1a⟩, hy1b⟩, hy1c⟩, hy1d⟩, hnx1⟩, hny1⟩
  rcases hv₂ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hx2a⟩, hx2b⟩, hx2c⟩, hx2d⟩, hy2a⟩, hy2b⟩, hy2c⟩, hy2d⟩, hnx2⟩, hny2⟩
  have hx1aR : (d₁.xLo : ℝ) ≤ (d₁.a.1 : ℝ) + 120 := by exact_mod_cast hx1a
  have hx1bR : (d₁.xLo : ℝ) ≤ (d₁.b.1 : ℝ) + 120 := by exact_mod_cast hx1b
  have hx1cR : (d₁.a.1 : ℝ) + 120 ≤ (d₁.xHi : ℝ) := by exact_mod_cast hx1c
  have hx1dR : (d₁.b.1 : ℝ) + 120 ≤ (d₁.xHi : ℝ) := by exact_mod_cast hx1d
  have hy1aR : (d₁.yLo : ℝ) ≤ (d₁.a.2 : ℝ) + 120 := by exact_mod_cast hy1a
  have hy1bR : (d₁.yLo : ℝ) ≤ (d₁.b.2 : ℝ) + 120 := by exact_mod_cast hy1b
  have hy1cR : (d₁.a.2 : ℝ) + 120 ≤ (d₁.yHi : ℝ) := by exact_mod_cast hy1c
  have hy1dR : (d₁.b.2 : ℝ) + 120 ≤ (d₁.yHi : ℝ) := by exact_mod_cast hy1d
  have hx2aR : (d₂.xLo : ℝ) ≤ (d₂.a.1 : ℝ) + 120 := by exact_mod_cast hx2a
  have hx2bR : (d₂.xLo : ℝ) ≤ (d₂.b.1 : ℝ) + 120 := by exact_mod_cast hx2b
  have hx2cR : (d₂.a.1 : ℝ) + 120 ≤ (d₂.xHi : ℝ) := by exact_mod_cast hx2c
  have hx2dR : (d₂.b.1 : ℝ) + 120 ≤ (d₂.xHi : ℝ) := by exact_mod_cast hx2d
  have hy2aR : (d₂.yLo : ℝ) ≤ (d₂.a.2 : ℝ) + 120 := by exact_mod_cast hy2a
  have hy2bR : (d₂.yLo : ℝ) ≤ (d₂.b.2 : ℝ) + 120 := by exact_mod_cast hy2b
  have hy2cR : (d₂.a.2 : ℝ) + 120 ≤ (d₂.yHi : ℝ) := by exact_mod_cast hy2c
  have hy2dR : (d₂.b.2 : ℝ) + 120 ≤ (d₂.yHi : ℝ) := by exact_mod_cast hy2d
  have hnx1R : (d₁.xLo : ℝ) < (d₁.xHi : ℝ) → (d₁.a.1 : ℝ) + 120 ≠ (d₁.b.1 : ℝ) + 120 := by
    intro hlt heq
    have hltN : d₁.xLo < d₁.xHi := by exact_mod_cast hlt
    rcases hnx1 with hnot | hne
    · exact hnot hltN
    · have heqR : (d₁.a.1 : ℝ) = (d₁.b.1 : ℝ) := by linarith
      exact hne (by exact_mod_cast heqR)
  have hny1R : (d₁.yLo : ℝ) < (d₁.yHi : ℝ) → (d₁.a.2 : ℝ) + 120 ≠ (d₁.b.2 : ℝ) + 120 := by
    intro hlt heq
    have hltN : d₁.yLo < d₁.yHi := by exact_mod_cast hlt
    rcases hny1 with hnot | hne
    · exact hnot hltN
    · have heqR : (d₁.a.2 : ℝ) = (d₁.b.2 : ℝ) := by linarith
      exact hne (by exact_mod_cast heqR)
  have hnx2R : (d₂.xLo : ℝ) < (d₂.xHi : ℝ) → (d₂.a.1 : ℝ) + 120 ≠ (d₂.b.1 : ℝ) + 120 := by
    intro hlt heq
    have hltN : d₂.xLo < d₂.xHi := by exact_mod_cast hlt
    rcases hnx2 with hnot | hne
    · exact hnot hltN
    · have heqR : (d₂.a.1 : ℝ) = (d₂.b.1 : ℝ) := by linarith
      exact hne (by exact_mod_cast heqR)
  have hny2R : (d₂.yLo : ℝ) < (d₂.yHi : ℝ) → (d₂.a.2 : ℝ) + 120 ≠ (d₂.b.2 : ℝ) + 120 := by
    intro hlt heq
    have hltN : d₂.yLo < d₂.yHi := by exact_mod_cast hlt
    rcases hny2 with hnot | hne
    · exact hnot hltN
    · have heqR : (d₂.a.2 : ℝ) = (d₂.b.2 : ℝ) := by linarith
      exact hne (by exact_mod_cast heqR)
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_edgeInterior_segArc] at hx1 hx2
  rcases hx1 with ⟨t, ht0, ht1, hxt⟩
  rcases hx2 with ⟨s, hs0, hs1, hxs⟩
  have h0 : (1 - t) * ((d₁.a.1 : ℝ) + 120) + t * ((d₁.b.1 : ℝ) + 120) =
      (1 - s) * ((d₂.a.1 : ℝ) + 120) + s * ((d₂.b.1 : ℝ) + 120) := by
    have h0' : (1 - t) * (d₁.a.1 : ℝ) + t * (d₁.b.1 : ℝ) = (1 - s) * (d₂.a.1 : ℝ) + s * (d₂.b.1 : ℝ) := by
      simpa [toPlane_apply_0] using congrFun (congrArg WithLp.ofLp (hxt.symm.trans hxs)) 0
    linarith
  have h1 : (1 - t) * ((d₁.a.2 : ℝ) + 120) + t * ((d₁.b.2 : ℝ) + 120) =
      (1 - s) * ((d₂.a.2 : ℝ) + 120) + s * ((d₂.b.2 : ℝ) + 120) := by
    have h1' : (1 - t) * (d₁.a.2 : ℝ) + t * (d₁.b.2 : ℝ) = (1 - s) * (d₂.a.2 : ℝ) + s * (d₂.b.2 : ℝ) := by
      simpa [toPlane_apply_1] using congrFun (congrArg WithLp.ofLp (hxt.symm.trans hxs)) 1
    linarith
  unfold natBoxSep at hsep
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsep
  rcases hsep with ((((((hs | hs) | hs) | hs) | ⟨heq, hne⟩) | ⟨heq, hne⟩) | ⟨heq, hne⟩) | ⟨heq, hne⟩
  · exact interval_disjoint_of_bounds hx1aR hx1bR hx1cR hx1dR hx2aR hx2bR hx2cR hx2dR hnx1R hnx2R
      (Or.inl (by exact_mod_cast hs)) ht0 ht1 hs0 hs1 h0
  · exact interval_disjoint_of_bounds hx2aR hx2bR hx2cR hx2dR hx1aR hx1bR hx1cR hx1dR hnx2R hnx1R
      (Or.inl (by exact_mod_cast hs)) hs0 hs1 ht0 ht1 h0.symm
  · exact interval_disjoint_of_bounds hy1aR hy1bR hy1cR hy1dR hy2aR hy2bR hy2cR hy2dR hny1R hny2R
      (Or.inl (by exact_mod_cast hs)) ht0 ht1 hs0 hs1 h1
  · exact interval_disjoint_of_bounds hy2aR hy2bR hy2cR hy2dR hy1aR hy1bR hy1cR hy1dR hny2R hny1R
      (Or.inl (by exact_mod_cast hs)) hs0 hs1 ht0 ht1 h1.symm
  · exact interval_disjoint_of_bounds hx1aR hx1bR hx1cR hx1dR hx2aR hx2bR hx2cR hx2dR hnx1R hnx2R
      (Or.inr ⟨by exact_mod_cast heq, hne.elim (fun h => Or.inl (by exact_mod_cast h)) (fun h => Or.inr (by exact_mod_cast h))⟩)
      ht0 ht1 hs0 hs1 h0
  · exact interval_disjoint_of_bounds hx2aR hx2bR hx2cR hx2dR hx1aR hx1bR hx1cR hx1dR hnx2R hnx1R
      (Or.inr ⟨by exact_mod_cast heq, hne.elim (fun h => Or.inr (by exact_mod_cast h)) (fun h => Or.inl (by exact_mod_cast h))⟩)
      hs0 hs1 ht0 ht1 h0.symm
  · exact interval_disjoint_of_bounds hy1aR hy1bR hy1cR hy1dR hy2aR hy2bR hy2cR hy2dR hny1R hny2R
      (Or.inr ⟨by exact_mod_cast heq, hne.elim (fun h => Or.inl (by exact_mod_cast h)) (fun h => Or.inr (by exact_mod_cast h))⟩)
      ht0 ht1 hs0 hs1 h1
  · exact interval_disjoint_of_bounds hy2aR hy2bR hy2cR hy2dR hy1aR hy1bR hy1cR hy1dR hny2R hny1R
      (Or.inr ⟨by exact_mod_cast heq, hne.elim (fun h => Or.inr (by exact_mod_cast h)) (fun h => Or.inl (by exact_mod_cast h))⟩)
      hs0 hs1 ht0 ht1 h1.symm

private def pairwiseB {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (f x) && pairwiseB f xs

private lemma pairwiseB_spec {α : Type} {f : α → α → Bool} :
    ∀ {l : List α}, l.Nodup → pairwiseB f l = true →
      ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → f x y = true ∨ f y x = true
  | [], _, _, _, _, hx, _, _ => absurd hx (List.not_mem_nil)
  | a :: as, hnd, hpb, x, y, hx, hy, hne => by
    rw [List.nodup_cons] at hnd
    simp only [pairwiseB, Bool.and_eq_true] at hpb
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (List.all_eq_true.mp hpb.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (List.all_eq_true.mp hpb.1 x hx')
      · exact pairwiseB_spec hnd.2 hpb.2 hx' hy' hne

private def checkPairData (d₁ d₂ : EdgeData) : Bool :=
  if natBoxSep d₁ d₂ then true
  else if segDisjointCoreB d₁.a d₁.b d₂.a d₂.b then true
  else (partnerR (d₁.u, d₁.v) == some (d₂.u, d₂.v)) &&
       (icross (isub d₁.b d₁.a) (isub d₂.b d₂.a) != 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma edgesRData_pairwise_ok : pairwiseB checkPairData edgesRData = true := by decide

private lemma icross_skew (a b : PtZ) : icross b a = -icross a b := by
  simp only [icross]; ring

private lemma validEdgeData_coords {d : EdgeData} (hv : validEdgeData d = true) :
    d.u < d.v ∧ d.a = coordR d.u ∧ d.b = coordR d.v := by
  unfold validEdgeData at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.1.1.1.1.1.1.1.1.1, hv.1.1.1.1.1.1.1.1.1.1.1.2, hv.1.1.1.1.1.1.1.1.1.1.2⟩

private lemma edgesR_disjoint_or_partner {e₁ e₂ : Fin 24 × Fin 24}
    (he₁ : e₁ ∈ edgesR) (he₂ : e₂ ∈ edgesR) (hne : e₁ ≠ e₂) :
    (partnerR e₁ = some e₂ ∧
      Set.Subsingleton
        (edgeInterior (segArc (toPlane (coordR e₁.1)) (toPlane (coordR e₁.2))) ∩
         edgeInterior (segArc (toPlane (coordR e₂.1)) (toPlane (coordR e₂.2))))) ∨
    Disjoint
      (edgeInterior (segArc (toPlane (coordR e₁.1)) (toPlane (coordR e₁.2))))
      (edgeInterior (segArc (toPlane (coordR e₂.1)) (toPlane (coordR e₂.2)))) := by
  obtain ⟨d₁, hd₁, hde₁⟩ := List.mem_map.mp he₁
  obtain ⟨d₂, hd₂, hde₂⟩ := List.mem_map.mp he₂
  have hdne : d₁ ≠ d₂ := by
    intro h; subst h; exact hne (hde₁.symm.trans hde₂)
  have hv₁ := List.all_eq_true.mp edgesRData_valid d₁ hd₁
  have hv₂ := List.all_eq_true.mp edgesRData_valid d₂ hd₂
  obtain ⟨_, ha₁, hb₁⟩ := validEdgeData_coords hv₁
  obtain ⟨_, ha₂, hb₂⟩ := validEdgeData_coords hv₂
  subst hde₁; subst hde₂
  dsimp only
  rw [← ha₁, ← hb₁, ← ha₂, ← hb₂]
  have hpair := pairwiseB_spec edgesRData_nodup edgesRData_pairwise_ok hd₁ hd₂ hdne
  rcases hpair with h12 | h21
  · unfold checkPairData at h12
    split_ifs at h12 with hbox hcore
    · exact Or.inr (segInt_disjoint_of_natBox hv₁ hv₂ hbox)
    · exact Or.inr (segInt_disjoint_of_core hcore)
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h12
      exact Or.inl ⟨h12.1, segInt_inter_subsingleton_of_nonparallel h12.2⟩
  · unfold checkPairData at h21
    split_ifs at h21 with hbox hcore
    · exact Or.inr (segInt_disjoint_of_natBox hv₂ hv₁ hbox).symm
    · exact Or.inr (segInt_disjoint_of_core hcore).symm
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h21
      have hp1 : partnerR (d₁.u, d₁.v) = some (d₂.u, d₂.v) := partnerR_symm he₂ h21.1
      have hnp1 : icross (isub d₁.b d₁.a) (isub d₂.b d₂.a) ≠ 0 := by
        intro h0
        apply h21.2
        rw [icross_skew, h0, neg_zero]
      exact Or.inl ⟨hp1, segInt_inter_subsingleton_of_nonparallel hnp1⟩

/-! ### Part 4: Layer 2 (The 9 Cross Edges of the K_6 Prism) -/

private def isA (u : Fin 24) : Bool := decide (u.val < 3)
private def isB (v : Fin 24) : Bool := decide (3 ≤ v.val ∧ v.val < 6)

private lemma isA_cases {u : Fin 24} (h : isA u = true) : u = 0 ∨ u = 1 ∨ u = 2 := by
  revert u h; decide

private lemma isB_cases {v : Fin 24} (h : isB v = true) : v = 3 ∨ v = 4 ∨ v = 5 := by
  revert v h; decide

private def edgesL2 : List (Fin 24 × Fin 24) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

private def partnerL2 (e : Fin 24 × Fin 24) : Option (Fin 24 × Fin 24) :=
  match (e.1.val, e.2.val) with
  | (0, 4) => some (1, 3)
  | (1, 3) => some (0, 4)
  | (1, 5) => some (2, 4)
  | (2, 4) => some (1, 5)
  | (2, 3) => some (0, 5)
  | (0, 5) => some (2, 3)
  | _ => none

private def coordL2A (u : Fin 24) : PtZ := (2 * (coordR u).1, 2 * (coordR u).2)

private def coordL2B (v : Fin 24) : PtZ :=
  match v.val with
  | 3 => (0, 6)
  | 4 => (-9, -3)
  | 5 => (9, -3)
  | _ => (0, 0)

private lemma coordL2B_3 : coordL2B 3 = (0, 6) := rfl
private lemma coordL2B_4 : coordL2B 4 = (-9, -3) := rfl
private lemma coordL2B_5 : coordL2B 5 = (9, -3) := rfl

private def checkPairL2 (e₁ e₂ : Fin 24 × Fin 24) : Bool :=
  let a := coordL2A e₁.1
  let b := coordL2B e₁.2
  let c := coordL2A e₂.1
  let d := coordL2B e₂.2
  if segDisjointCoreB a b c d then true
  else (partnerL2 e₁ == some e₂) && (icross (isub b a) (isub d c) != 0)

private lemma edgesL2_nodup : edgesL2.Nodup := by decide
private lemma edgesL2_pairwise_ok : pairwiseB checkPairL2 edgesL2 = true := by decide

private lemma partnerL2_symm {e₁ e₂ : Fin 24 × Fin 24} (he₁ : e₁ ∈ edgesL2)
    (hp : partnerL2 e₁ = some e₂) : partnerL2 e₂ = some e₁ := by
  have h : edgesL2.all (fun e => match partnerL2 e with
      | none => true
      | some e' => partnerL2 e' == some e) = true := by decide
  have h1 := List.all_eq_true.mp h e₁ he₁
  rw [hp] at h1
  simpa using h1

private lemma mem_edgesL2_of_isAB {u v : Fin 24} (hu : isA u = true) (hv : isB v = true) :
    (u, v) ∈ edgesL2 := by
  have h : ∀ a b : Fin 24, isA a = true → isB b = true → (a, b) ∈ edgesL2 := by decide
  exact h u v hu hv

/-! ### Part 5: The Full 48-Vertex Counterexample Graph G on Fin 24 ⊕ Fin 24 -/

private abbrev V := Fin 24 ⊕ Fin 24

private def adjG : V → V → Bool
  | Sum.inl u, Sum.inl v => adjR u v
  | Sum.inr u, Sum.inr v => adjR u v
  | Sum.inl u, Sum.inr v => isA u && isB v
  | Sum.inr u, Sum.inl v => isB u && isA v

private lemma adjG_symm : ∀ x y : V, adjG x y = adjG y x := by
  intro x y
  cases x <;> cases y <;> simp only [adjG]
  · exact adjR_symm _ _
  · exact Bool.and_comm _ _
  · exact Bool.and_comm _ _
  · exact adjR_symm _ _

private lemma adjG_loopless : ∀ x : V, adjG x x = false := by
  intro x
  cases x <;> simp only [adjG, adjR_loopless]

private def graphG : SimpleGraph V where
  Adj x y := adjG x y = true
  symm := ⟨by intro x y h; rwa [adjG_symm]⟩
  loopless := ⟨by intro x h; rw [adjG_loopless] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel graphG.Adj :=
  fun x y => inferInstanceAs (Decidable (adjG x y = true))

/-! #### 5a. Minimum degree of G equals 7 -/

private lemma graphG_degree_ge_7 (x : V) : 7 ≤ graphG.degree x := by
  cases x with
  | inl u =>
    have hsub : (graphR.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
        graphG.neighborFinset (Sum.inl u) := by
      intro y hy
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset] at hy ⊢
      rcases hy with ⟨v, hv, rfl⟩
      exact hv
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, graphR_degree] at hcard
    exact hcard
  | inr u =>
    have hsub : (graphR.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆
        graphG.neighborFinset (Sum.inr u) := by
      intro y hy
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset] at hy ⊢
      rcases hy with ⟨v, hv, rfl⟩
      exact hv
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, graphR_degree] at hcard
    exact hcard

private lemma isA_6 : isA 6 = false := by decide

private lemma graphG_degree_inl6 : graphG.degree (Sum.inl 6) = 7 := by
  have heq : graphG.neighborFinset (Sum.inl 6) =
      (graphR.neighborFinset 6).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext y
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
    cases y with
    | inl v =>
      simp [graphG, graphR, adjG]
    | inr v =>
      simp [graphG, adjG, isA_6]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, graphR_degree]

private lemma graphG_minDegree : graphG.minDegree = 7 := by
  apply le_antisymm
  · rw [← graphG_degree_inl6]
    exact graphG.minDegree_le_degree (Sum.inl 6)
  · obtain ⟨v, hv⟩ := graphG.exists_minimal_degree_vertex
    rw [hv]
    exact graphG_degree_ge_7 v

/-! #### 5b. G is not 5-colorable (contains K_6) -/

private def k6Emb (i : Fin 6) : V :=
  match i.val with
  | 0 => Sum.inl 0
  | 1 => Sum.inl 1
  | 2 => Sum.inl 2
  | 3 => Sum.inr 3
  | 4 => Sum.inr 4
  | _ => Sum.inr 5

private lemma k6_clique : ∀ i j : Fin 6, i ≠ j → graphG.Adj (k6Emb i) (k6Emb j) := by decide

private lemma graphG_not_colorable_5 : ¬ graphG.Colorable 5 := by
  rintro ⟨c⟩
  have hinj : Function.Injective (fun i : Fin 6 => c (k6Emb i)) := by
    intro i j hij
    by_contra hne
    exact c.valid (k6_clique i j hne) hij
  have hle := Fintype.card_le_of_injective _ hinj
  simp at hle

/-! #### 5c. Straight-line 1-planar drawing of G -/

private noncomputable def posG : V → Plane
  | Sum.inl u => toPlane (coordR u)
  | Sum.inr v => (-1 / 26 : ℝ) • toPlane (coordR v)

private lemma posG_inr_inClosedB (v : Fin 24) : inClosedB (posG (Sum.inr v)) := by
  obtain ⟨h0, h1, h2⟩ := coordR_inT2 v
  have h0R : (-78 : ℝ) ≤ -2 * ((coordR v).2 : ℝ) := by exact_mod_cast h0
  have h1R : (-78 : ℝ) ≤ ((coordR v).1 : ℝ) + ((coordR v).2 : ℝ) := by exact_mod_cast h1
  have h2R : (-78 : ℝ) ≤ -((coordR v).1 : ℝ) + ((coordR v).2 : ℝ) := by exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩ <;> simp [posG, toPlane_apply_0, toPlane_apply_1] <;> linarith

private lemma posG_inl_not_inIntT1 (u : Fin 24) : ¬ inIntT1 (posG (Sum.inl u)) :=
  toPlane_coordR_not_inIntT1 u

private lemma posG_inj : Function.Injective posG := by
  intro x y h
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact congrArg Sum.inl (coordR_inj (toPlane_inj h))
    | inr v =>
      exfalso
      apply posG_inl_not_inIntT1 u
      rw [h]
      exact inIntT1_of_inClosedB (posG_inr_inClosedB v)
  | inr u =>
    cases y with
    | inl v =>
      exfalso
      apply posG_inl_not_inIntT1 v
      rw [← h]
      exact inIntT1_of_inClosedB (posG_inr_inClosedB u)
    | inr v =>
      have hc : (-1 / 26 : ℝ) ≠ 0 := by norm_num
      have h' : toPlane (coordR u) = toPlane (coordR v) := smul_right_injective Plane hc h
      exact congrArg Sum.inr (coordR_inj (toPlane_inj h'))

private lemma posG_L2_eq_half (u v : Fin 24) (hv : isB v = true) :
    posG (Sum.inl u) = (1 / 2 : ℝ) • toPlane (coordL2A u) ∧
    posG (Sum.inr v) = (1 / 2 : ℝ) • toPlane (coordL2B v) := by
  constructor
  · ext i; fin_cases i <;> simp [posG, coordL2A, toPlane_apply_0, toPlane_apply_1]
  · rcases isB_cases hv with rfl | rfl | rfl
    · ext i; fin_cases i <;> simp [posG, coordR_3, coordL2B_3, toPlane_apply_0, toPlane_apply_1]; norm_num
    · ext i; fin_cases i <;> simp [posG, coordR_4, coordL2B_4, toPlane_apply_0, toPlane_apply_1] <;> norm_num
    · ext i; fin_cases i <;> simp [posG, coordR_5, coordL2B_5, toPlane_apply_0, toPlane_apply_1] <;> norm_num

private lemma layer3_inClosedB {u v : Fin 24} {x : Plane}
    (hx : x ∈ edgeInterior (segArc (posG (Sum.inr u)) (posG (Sum.inr v)))) :
    inClosedB x := by
  rw [mem_edgeInterior_segArc] at hx
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  obtain ⟨u0, u1, u2⟩ := posG_inr_inClosedB u
  obtain ⟨v0, v1, v2⟩ := posG_inr_inClosedB v
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith

private lemma layer2_inIntT1_and_not_inClosedB {u v : Fin 24}
    (hu : isA u = true) (hv : isB v = true) {x : Plane}
    (hx : x ∈ edgeInterior (segArc (posG (Sum.inl u)) (posG (Sum.inr v)))) :
    inIntT1 x ∧ ¬ inClosedB x := by
  rw [mem_edgeInterior_segArc] at hx
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  rcases isA_cases hu with rfl | rfl | rfl <;>
  rcases isB_cases hv with rfl | rfl | rfl <;>
  (constructor
   · refine ⟨?_, ?_, ?_⟩ <;>
       simp [posG, coordR_0, coordR_1, coordR_2, coordR_3, coordR_4, coordR_5,
             toPlane_apply_0, toPlane_apply_1] <;> nlinarith
   · rintro ⟨h0, h1, h2⟩
     simp [posG, coordR_0, coordR_1, coordR_2, coordR_3, coordR_4, coordR_5,
           toPlane_apply_0, toPlane_apply_1] at h0 h1 h2
     nlinarith)

private lemma layer1_not_inIntT1 {u v : Fin 24} (huv : (u, v) ∈ edgesR) {x : Plane}
    (hx : x ∈ edgeInterior (segArc (posG (Sum.inl u)) (posG (Sum.inl v)))) :
    ¬ inIntT1 x := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp huv
  obtain ⟨_, ha, hb⟩ := validEdgeData_coords (List.all_eq_true.mp edgesRData_valid d hd)
  have hc := List.all_eq_true.mp edgesRData_avoids_intT1 d hd
  have hu : d.u = u := congrArg Prod.fst hde
  have hv : d.v = v := congrArg Prod.snd hde
  subst hu; subst hv
  simp only [posG] at hx
  rw [← ha, ← hb] at hx
  exact segInt_avoids_intT1_of_cert hc hx

private def toIdx : V → Fin 48
  | Sum.inl u => ⟨u.val, by omega⟩
  | Sum.inr v => ⟨24 + v.val, by omega⟩

private lemma toIdx_inj : Function.Injective toIdx := by
  intro x y h
  cases x with
  | inl u =>
    cases y with
    | inl v => exact congrArg Sum.inl (Fin.ext (by simpa [toIdx] using congrArg Fin.val h))
    | inr v => have := congrArg Fin.val h; simp [toIdx] at this; omega
  | inr u =>
    cases y with
    | inl v => have := congrArg Fin.val h; simp [toIdx] at this; omega
    | inr v => exact congrArg Sum.inr (Fin.ext (by have := congrArg Fin.val h; simp [toIdx] at this; omega))

private def canonPair (s : Sym2 V) : V × V :=
  Sym2.lift ⟨fun a b => if toIdx a ≤ toIdx b then (a, b) else (b, a), by
    intro a b
    by_cases h : toIdx a ≤ toIdx b
    · by_cases h' : toIdx b ≤ toIdx a
      · have hab : a = b := toIdx_inj (le_antisymm h h')
        subst hab; simp
      · simp [h, h']
    · have h' : toIdx b ≤ toIdx a := le_of_not_ge h
      simp [h, h']⟩ s

private lemma canonPair_sym2 (s : Sym2 V) : s((canonPair s).1, (canonPair s).2) = s := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [canonPair, Sym2.lift_mk]
    split_ifs
    · rfl
    · exact Sym2.eq_swap

private lemma canonPair_inj : Function.Injective canonPair := by
  intro s₁ s₂ h
  rw [← canonPair_sym2 s₁, ← canonPair_sym2 s₂, h]

private lemma canonPair_mem_classify (e : graphG.edgeSet) :
    (∃ u v : Fin 24, canonPair e.1 = (Sum.inl u, Sum.inl v) ∧ (u, v) ∈ edgesR) ∨
    (∃ u v : Fin 24, canonPair e.1 = (Sum.inl u, Sum.inr v) ∧ isA u = true ∧ isB v = true) ∨
    (∃ u v : Fin 24, canonPair e.1 = (Sum.inr u, Sum.inr v) ∧ (u, v) ∈ edgesR) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj : graphG.Adj a b := hs
    have hne : a ≠ b := graphG.ne_of_adj hadj
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        left
        have huv_ne : u ≠ v := fun h => hne (congrArg Sum.inl h)
        simp only [canonPair, Sym2.lift_mk, toIdx, Fin.le_def]
        by_cases hle : u.val ≤ v.val
        · have hlt : u < v := lt_of_le_of_ne hle huv_ne
          simp only [hle, ↓reduceIte]
          exact ⟨u, v, rfl, mem_edgesR_of_adj hlt hadj⟩
        · have hlt : v < u := lt_of_not_ge hle
          simp only [hle, ↓reduceIte]
          have hadj' : adjR v u = true := by
            change adjR u v = true at hadj
            rwa [adjR_symm] at hadj
          exact ⟨v, u, rfl, mem_edgesR_of_adj hlt hadj'⟩
      | inr v =>
        right; left
        have hle : (toIdx (Sum.inl u)) ≤ (toIdx (Sum.inr v)) := by
          simp only [toIdx, Fin.le_def]; omega
        simp only [canonPair, Sym2.lift_mk, hle, ↓reduceIte]
        have h' : isA u = true ∧ isB v = true := Bool.and_eq_true_iff.mp hadj
        exact ⟨u, v, rfl, h'.1, h'.2⟩
    | inr u =>
      cases b with
      | inl v =>
        right; left
        have hnotle : ¬ (toIdx (Sum.inr u)) ≤ (toIdx (Sum.inl v)) := by
          simp only [toIdx, Fin.le_def]; omega
        simp only [canonPair, Sym2.lift_mk, hnotle, ↓reduceIte]
        have h' : isB u = true ∧ isA v = true := Bool.and_eq_true_iff.mp hadj
        exact ⟨v, u, rfl, h'.2, h'.1⟩
      | inr v =>
        right; right
        have huv_ne : u ≠ v := fun h => hne (congrArg Sum.inr h)
        simp only [canonPair, Sym2.lift_mk, toIdx, Fin.le_def]
        by_cases hle : 24 + u.val ≤ 24 + v.val
        · have hlt : u < v := lt_of_le_of_ne (by omega) huv_ne
          simp only [hle, ↓reduceIte]
          exact ⟨u, v, rfl, mem_edgesR_of_adj hlt hadj⟩
        · have hlt : v < u := by omega
          simp only [hle, ↓reduceIte]
          have hadj' : adjR v u = true := by
            change adjR u v = true at hadj
            rwa [adjR_symm] at hadj
          exact ⟨v, u, rfl, mem_edgesR_of_adj hlt hadj'⟩

private noncomputable def arcG (e : graphG.edgeSet) : C(unitInterval, Plane) :=
  segArc (posG (canonPair e.1).1) (posG (canonPair e.1).2)

private lemma arcG_eq_segArc (e : graphG.edgeSet) {a b : V} (h : canonPair e.1 = (a, b)) :
    arcG e = segArc (posG a) (posG b) := by
  simp only [arcG, h]

private def partnerG : V × V → Option (V × V)
  | (Sum.inl u, Sum.inl v) => (partnerR (u, v)).map fun p => (Sum.inl p.1, Sum.inl p.2)
  | (Sum.inl u, Sum.inr v) => (partnerL2 (u, v)).map fun p => (Sum.inl p.1, Sum.inr p.2)
  | (Sum.inr u, Sum.inr v) => (partnerR (u, v)).map fun p => (Sum.inr p.1, Sum.inr p.2)
  | (Sum.inr _, Sum.inl _) => none

private lemma edgesL2_disjoint_or_partner {e₁ e₂ : Fin 24 × Fin 24}
    (he₁ : e₁ ∈ edgesL2) (he₂ : e₂ ∈ edgesL2) (hne : e₁ ≠ e₂) :
    (partnerL2 e₁ = some e₂ ∧
      Set.Subsingleton
        (edgeInterior (segArc (toPlane (coordL2A e₁.1)) (toPlane (coordL2B e₁.2))) ∩
         edgeInterior (segArc (toPlane (coordL2A e₂.1)) (toPlane (coordL2B e₂.2))))) ∨
    Disjoint
      (edgeInterior (segArc (toPlane (coordL2A e₁.1)) (toPlane (coordL2B e₁.2))))
      (edgeInterior (segArc (toPlane (coordL2A e₂.1)) (toPlane (coordL2B e₂.2)))) := by
  have hpair := pairwiseB_spec edgesL2_nodup edgesL2_pairwise_ok he₁ he₂ hne
  rcases hpair with h12 | h21
  · unfold checkPairL2 at h12
    dsimp only at h12
    split_ifs at h12 with hdisj
    · exact Or.inr (segInt_disjoint_of_core hdisj)
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h12
      exact Or.inl ⟨h12.1, segInt_inter_subsingleton_of_nonparallel h12.2⟩
  · unfold checkPairL2 at h21
    dsimp only at h21
    split_ifs at h21 with hdisj
    · exact Or.inr (segInt_disjoint_of_core hdisj).symm
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h21
      have hp1 : partnerL2 e₁ = some e₂ := partnerL2_symm he₂ h21.1
      have hnp1 : icross (isub (coordL2B e₁.2) (coordL2A e₁.1))
          (isub (coordL2B e₂.2) (coordL2A e₂.1)) ≠ 0 := by
        intro h0
        apply h21.2
        rw [icross_skew, h0, neg_zero]
      exact Or.inl ⟨hp1, segInt_inter_subsingleton_of_nonparallel hnp1⟩

private lemma disjoint_smul_segInt {c : ℝ} (hc : c ≠ 0) {p q r s : Plane}
    (hd : Disjoint (edgeInterior (segArc p q)) (edgeInterior (segArc r s))) :
    Disjoint (edgeInterior (segArc (c • p) (c • q))) (edgeInterior (segArc (c • r) (c • s))) := by
  rw [Set.disjoint_left] at hd ⊢
  intro x hx1 hx2
  rw [mem_edgeInterior_smul_iff hc] at hx1 hx2
  exact hd hx1 hx2

private lemma subsingleton_smul_segInt {c : ℝ} (hc : c ≠ 0) {p q r s : Plane}
    (hs : Set.Subsingleton (edgeInterior (segArc p q) ∩ edgeInterior (segArc r s))) :
    Set.Subsingleton
      (edgeInterior (segArc (c • p) (c • q)) ∩ edgeInterior (segArc (c • r) (c • s))) := by
  intro x hx y hy
  have hx' : c⁻¹ • x ∈ edgeInterior (segArc p q) ∩ edgeInterior (segArc r s) :=
    ⟨(mem_edgeInterior_smul_iff hc p q x).mp hx.1, (mem_edgeInterior_smul_iff hc r s x).mp hx.2⟩
  have hy' : c⁻¹ • y ∈ edgeInterior (segArc p q) ∩ edgeInterior (segArc r s) :=
    ⟨(mem_edgeInterior_smul_iff hc p q y).mp hy.1, (mem_edgeInterior_smul_iff hc r s y).mp hy.2⟩
  have heq : c⁻¹ • x = c⁻¹ • y := hs hx' hy'
  exact smul_right_injective Plane (inv_ne_zero hc) heq

private lemma edgesG_disjoint_or_partner (e₁ e₂ : graphG.edgeSet) (hne : e₁ ≠ e₂) :
    (partnerG (canonPair e₁.1) = some (canonPair e₂.1) ∧
      Set.Subsingleton (edgeInterior (arcG e₁) ∩ edgeInterior (arcG e₂))) ∨
    Disjoint (edgeInterior (arcG e₁)) (edgeInterior (arcG e₂)) := by
  have hcne : canonPair e₁.1 ≠ canonPair e₂.1 := fun h => hne (Subtype.ext (canonPair_inj h))
  rcases canonPair_mem_classify e₁ with ⟨u₁, v₁, h₁, he₁⟩ | ⟨u₁, v₁, h₁, ha₁, hb₁⟩ | ⟨u₁, v₁, h₁, he₁⟩ <;>
  rcases canonPair_mem_classify e₂ with ⟨u₂, v₂, h₂, he₂⟩ | ⟨u₂, v₂, h₂, ha₂, hb₂⟩ | ⟨u₂, v₂, h₂, he₂⟩
  · have hpair_ne : (u₁, v₁) ≠ (u₂, v₂) := by
      intro h; apply hcne; rw [h₁, h₂]; cases h; rfl
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂]
    rcases edgesR_disjoint_or_partner he₁ he₂ hpair_ne with ⟨hp, hs⟩ | hd
    · left; exact ⟨by simp [partnerG, h₁, h₂, hp], hs⟩
    · right; exact hd
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact layer1_not_inIntT1 he₁ hx1 (layer2_inIntT1_and_not_inClosedB ha₂ hb₂ hx2).1
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact layer1_not_inIntT1 he₁ hx1 (inIntT1_of_inClosedB (layer3_inClosedB hx2))
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact layer1_not_inIntT1 he₂ hx2 (layer2_inIntT1_and_not_inClosedB ha₁ hb₁ hx1).1
  · have hpair_ne : (u₁, v₁) ≠ (u₂, v₂) := by
      intro h; apply hcne; rw [h₁, h₂]; cases h; rfl
    have he₁' : (u₁, v₁) ∈ edgesL2 := mem_edgesL2_of_isAB ha₁ hb₁
    have he₂' : (u₂, v₂) ∈ edgesL2 := mem_edgesL2_of_isAB ha₂ hb₂
    have ⟨hp1a, hp1b⟩ := posG_L2_eq_half u₁ v₁ hb₁
    have ⟨hp2a, hp2b⟩ := posG_L2_eq_half u₂ v₂ hb₂
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, hp1a, hp1b, hp2a, hp2b]
    rcases edgesL2_disjoint_or_partner he₁' he₂' hpair_ne with ⟨hp, hs⟩ | hd
    · left; exact ⟨by simp [partnerG, h₁, h₂, hp], subsingleton_smul_segInt hhalf hs⟩
    · right; exact disjoint_smul_segInt hhalf hd
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact (layer2_inIntT1_and_not_inClosedB ha₁ hb₁ hx1).2 (layer3_inClosedB hx2)
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact layer1_not_inIntT1 he₂ hx2 (inIntT1_of_inClosedB (layer3_inClosedB hx1))
  · right
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂, Set.disjoint_left]
    intro x hx1 hx2
    exact (layer2_inIntT1_and_not_inClosedB ha₂ hb₂ hx2).2 (layer3_inClosedB hx1)
  · have hpair_ne : (u₁, v₁) ≠ (u₂, v₂) := by
      intro h; apply hcne; rw [h₁, h₂]; cases h; rfl
    have hc : (-1 / 26 : ℝ) ≠ 0 := by norm_num
    rw [arcG_eq_segArc e₁ h₁, arcG_eq_segArc e₂ h₂]
    simp only [posG]
    rcases edgesR_disjoint_or_partner he₁ he₂ hpair_ne with ⟨hp, hs⟩ | hd
    · left; exact ⟨by simp [partnerG, h₁, h₂, hp], subsingleton_smul_segInt hc hs⟩
    · right; exact disjoint_smul_segInt hc hd

private lemma edgesR_point_avoid {u v : Fin 24} (huv : (u, v) ∈ edgesR) (z : Fin 24) :
    toPlane (coordR z) ∉ edgeInterior (segArc (toPlane (coordR u)) (toPlane (coordR v))) := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp huv
  obtain ⟨hlt, ha, hb⟩ := validEdgeData_coords (List.all_eq_true.mp edgesRData_valid d hd)
  have hu : d.u = u := congrArg Prod.fst hde
  have hv : d.v = v := congrArg Prod.snd hde
  subst hu; subst hv
  rw [← ha, ← hb]
  have hne : d.a ≠ d.b := by rw [ha, hb]; exact fun h => ne_of_lt hlt (coordR_inj h)
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp edgesRData_vertex_avoid d hd)
    (coordR z) (mem_coordsRList z)
  exact point_not_mem_segInt_of_cert hne hcert

private lemma graphG_isOnePlanar : IsOnePlanar graphG := by
  refine ⟨posG, arcG, posG_inj, ?_, ?_, ?_, ?_⟩
  · intro e
    apply segArc_injective
    intro heq
    have hv := posG_inj heq
    have hmem : e.1 ∈ graphG.edgeSet := e.2
    rw [← canonPair_sym2 e.1] at hmem
    have hadj : graphG.Adj (canonPair e.1).1 (canonPair e.1).2 := hmem
    exact graphG.ne_of_adj hadj hv
  · intro e
    simp only [arcG, segArc_zero, segArc_one]
    conv_lhs => rw [← canonPair_sym2 e.1]
    rfl
  · intro e w
    rcases canonPair_mem_classify e with ⟨u, v, he, huv⟩ | ⟨u, v, he, ha, hb⟩ | ⟨u, v, he, huv⟩
    · rw [arcG_eq_segArc e he]
      cases w with
      | inl z => exact edgesR_point_avoid huv z
      | inr z =>
        intro hx
        exact layer1_not_inIntT1 huv hx (inIntT1_of_inClosedB (posG_inr_inClosedB z))
    · rw [arcG_eq_segArc e he]
      cases w with
      | inl z =>
        intro hx
        exact posG_inl_not_inIntT1 z (layer2_inIntT1_and_not_inClosedB ha hb hx).1
      | inr z =>
        intro hx
        exact (layer2_inIntT1_and_not_inClosedB ha hb hx).2 (posG_inr_inClosedB z)
    · rw [arcG_eq_segArc e he]
      cases w with
      | inl z =>
        intro hx
        exact posG_inl_not_inIntT1 z (inIntT1_of_inClosedB (layer3_inClosedB hx))
      | inr z =>
        have hc : (-1 / 26 : ℝ) ≠ 0 := by norm_num
        simp only [posG]
        rw [mem_edgeInterior_smul_iff hc, inv_smul_smul₀ hc]
        exact edgesR_point_avoid huv z
  · intro e
    rintro ⟨e₁, p₁⟩ ⟨hne₁, hp₁⟩ ⟨e₂, p₂⟩ ⟨hne₂, hp₂⟩
    have h1 := edgesG_disjoint_or_partner e e₁ hne₁.symm
    have h2 := edgesG_disjoint_or_partner e e₂ hne₂.symm
    have h1' : partnerG (canonPair e.1) = some (canonPair e₁.1) ∧
        Set.Subsingleton (edgeInterior (arcG e) ∩ edgeInterior (arcG e₁)) := by
      rcases h1 with h1 | hd
      · exact h1
      · exact absurd hp₁.2 (Set.disjoint_left.mp hd hp₁.1)
    have h2' : partnerG (canonPair e.1) = some (canonPair e₂.1) ∧
        Set.Subsingleton (edgeInterior (arcG e) ∩ edgeInterior (arcG e₂)) := by
      rcases h2 with h2 | hd
      · exact h2
      · exact absurd hp₂.2 (Set.disjoint_left.mp hd hp₂.1)
    have he12 : e₁ = e₂ := by
      have hsome : some (canonPair e₁.1) = some (canonPair e₂.1) := h1'.1.symm.trans h2'.1
      exact Subtype.ext (canonPair_inj (Option.some.inj hsome))
    subst he12
    have hp12 : p₁ = p₂ := h1'.2 hp₁ hp₂
    exact Prod.ext rfl hp12

end Mo474314Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474314.main) := by
  intro h
  exact Mo474314Disproof.graphG_not_colorable_5
    (h Mo474314Disproof.V Mo474314Disproof.graphG
      Mo474314Disproof.graphG_isOnePlanar
      (Or.inr Mo474314Disproof.graphG_minDegree))
