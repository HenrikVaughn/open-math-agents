import OMAReductions.R_arxiv_2410_19186_R1

/-!
The sufficient direction of the rational-integral classification in
arXiv:2410.19186. Polynomial substitutions give the four infinite
families, and the explicit fractions from Table 4 give the other cases.
-/

noncomputable section

open Polynomial

private abbrev Pol := Polynomial ℂ
private abbrev RF := RatFunc ℂ
private abbrev liftP : Pol →+* RF := algebraMap Pol RF
private abbrev liftC : ℂ →+* RF := algebraMap ℂ RF

private def fracD (p q : Pol) : RF :=
  liftP (p.derivative * q - p * q.derivative) / (liftP q) ^ 2

private theorem fracD_scale (p q s : Pol) (hq : q ≠ 0) (hs : s ≠ 0) :
    fracD (p * s) (q * s) = fracD p q := by
  simp only [fracD, derivative_mul, map_mul, map_sub, map_add]
  field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]; ring

private def D (u : RF) : RF := fracD u.num u.denom

private theorem D_div (p q : Pol) (hq : q ≠ 0) :
    D (liftP p / liftP q) = fracD p q := by
  let u := liftP p / liftP q
  have hu := (RatFunc.num_mul_eq_mul_denom_iff (x := u) hq).mpr rfl
  change fracD u.num u.denom = fracD p q
  calc
    fracD u.num u.denom = fracD (u.num * q) (u.denom * q) :=
      (fracD_scale _ _ _ u.denom_ne_zero hq).symm
    _ = fracD (p * u.denom) (q * u.denom) := by rw [hu, mul_comm u.denom q]
    _ = fracD p q := fracD_scale _ _ _ hq u.denom_ne_zero

private theorem D_add (u v : RF) : D (u + v) = D u + D v := by
  induction u using RatFunc.induction_on with
  | _ p q hq =>
    induction v using RatFunc.induction_on with
    | _ r s hs =>
      have hq' := RatFunc.algebraMap_ne_zero hq
      have hs' := RatFunc.algebraMap_ne_zero hs
      have h : liftP p / liftP q + liftP r / liftP s =
          liftP (p * s + r * q) / liftP (q * s) := by
        simp only [map_add, map_mul]
        rw [div_add_div _ _ hq' hs', mul_comm (liftP q) (liftP r)]
      rw [h, D_div _ _ (mul_ne_zero hq hs), D_div _ _ hq, D_div _ _ hs]
      simp only [fracD, derivative_mul, map_mul, map_sub, map_add]
      field_simp [hq', hs']; ring

private theorem D_mul (u v : RF) : D (u * v) = D u * v + u * D v := by
  induction u using RatFunc.induction_on with
  | _ p q hq =>
    induction v using RatFunc.induction_on with
    | _ r s hs =>
      have h : liftP p / liftP q * (liftP r / liftP s) =
          liftP (p * r) / liftP (q * s) := by simp [div_mul_div_comm]
      rw [h, D_div _ _ (mul_ne_zero hq hs), D_div _ _ hq, D_div _ _ hs]
      simp only [fracD, derivative_mul, map_mul, map_sub, map_add]
      field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]; ring

private theorem D_poly (p : Pol) : D (liftP p) = liftP p.derivative := by
  simpa [fracD] using D_div p 1 one_ne_zero

private theorem D_const (a : ℂ) : D (liftC a) = 0 := by
  simpa [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C] using D_poly (Polynomial.C a)

private theorem D_pow_succ (u : RF) (n : ℕ) :
    D (u ^ (n + 1)) = (n + 1 : RF) * u ^ n * D u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ u (n + 1), D_mul, ih, pow_succ u n, Nat.cast_succ]
    ring

private theorem chain_aeval (p : Pol) (u : RF) :
    D (aeval u p) = aeval u p.derivative * D u := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    rw [map_add, D_add, hp, hq, derivative_add, map_add, add_mul]
  · intro n a
    cases n with
    | zero =>
      rw [Polynomial.aeval_monomial, pow_zero, mul_one, D_const]
      simp
    | succ n =>
      simp only [Polynomial.aeval_monomial, D_mul, D_const,
        zero_mul, zero_add, D_pow_succ, derivative_monomial_succ, map_mul, map_add,
        map_natCast, map_one]
      ring

private theorem derivative_surjective (p : Pol) :
    ∃ q : Pol, q.derivative = p := by
  refine p.induction_on' ?_ ?_
  · rintro p q ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, by rw [derivative_add, hP, hQ]⟩
  · intro n a
    refine ⟨monomial (n + 1) (a / (n + 1 : ℂ)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by exact_mod_cast n.succ_ne_zero)]

private def Primitive (f : RF) : Prop := ∃ u : RF, D u = f

private theorem primitive_aeval (p : Pol) (s : RF) :
    Primitive (aeval s p * D s) := by
  obtain ⟨q, hq⟩ := derivative_surjective p
  exact ⟨aeval s q, by rw [chain_aeval, hq]⟩

private theorem primitive_witness {f : RF} (hf : Primitive f) :
    ∃ p q : Pol, q ≠ 0 ∧
      liftP (p.derivative * q - p * q.derivative) = f * liftP (q ^ 2) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨u.num, u.denom, u.denom_ne_zero, ?_⟩
  rw [map_pow]
  exact (div_eq_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero u.denom_ne_zero))).mp hu

private abbrev xp : Pol := Polynomial.X
private abbrev x : RF := RatFunc.X

private def quadraticA : Pol := 1 - xp ^ 2
private def quadraticB : Pol := 1 + xp - xp ^ 2
private def quadraticC : Pol := 1 - 4 * xp - xp ^ 2
private def quadraticPlus : Pol := 1 + xp ^ 2

private abbrev aR : RF := 1 - x ^ 2
private abbrev bR : RF := 1 + x - x ^ 2
private abbrev cR : RF := 1 - 4 * x - x ^ 2

private theorem image_A : liftP quadraticA = aR := by simp [quadraticA]
private theorem image_B : liftP quadraticB = bR := by simp [quadraticB]
private theorem image_C : liftP quadraticC = cR := by
  rw [quadraticC, map_sub, map_sub, map_one, map_mul, map_pow,
    RatFunc.algebraMap_X, _root_.map_ofNat liftP 4]
private theorem image_plus : liftP quadraticPlus = 1 + x ^ 2 := by simp [quadraticPlus]

private theorem quadraticA_ne : quadraticA ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [quadraticA] at h0

private theorem quadraticB_ne : quadraticB ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [quadraticB] at h0

private theorem quadraticC_ne : quadraticC ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [quadraticC] at h0

private theorem aR_ne : aR ≠ 0 := image_A ▸ RatFunc.algebraMap_ne_zero quadraticA_ne
private theorem bR_ne : bR ≠ 0 := image_B ▸ RatFunc.algebraMap_ne_zero quadraticB_ne
private theorem cR_ne : cR ≠ 0 := image_C ▸ RatFunc.algebraMap_ne_zero quadraticC_ne

/-- The derivative of the substitution has the first-power numerator. The
rest of the integrand is a power of a polynomial in that substitution. -/
private theorem integrate_family (u v s : RF) (poly : Pol) (c : ℂ) (hc : c ≠ 0)
    (hd : D s = liftC c * (u / v ^ 2))
    (hv : aeval s poly = u ^ 2 / v ^ 2) (m : ℕ) :
    Primitive (u ^ (2 * m + 1) / v ^ (2 * m + 2)) := by
  have h := primitive_aeval (Polynomial.C c⁻¹ * poly ^ m) s
  have hc' : liftC c⁻¹ * liftC c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have heq : aeval s (Polynomial.C c⁻¹ * poly ^ m) * D s =
      u ^ (2 * m + 1) / v ^ (2 * m + 2) := calc
    _ = (liftC c⁻¹ * liftC c) * ((u ^ 2 / v ^ 2) ^ m * (u / v ^ 2)) := by
      simp only [map_mul, map_pow, Polynomial.aeval_C, hd, hv]
      ring
    _ = _ := by
      rw [hc', one_mul, div_pow, div_mul_div_comm, ← pow_mul, ← pow_mul,
        pow_add u (2 * m) 1, pow_add v (2 * m) 2, pow_one]
  exact heq ▸ h

private theorem family_one (m : ℕ) :
    Primitive (cR ^ (2 * m + 1) / bR ^ (2 * m + 2)) := by
  apply integrate_family cR bR (liftP quadraticPlus / liftP quadraticB)
    (5 * xp ^ 2 - 4) (-1) (by norm_num)
  · have h : quadraticPlus.derivative * quadraticB -
        quadraticPlus * quadraticB.derivative = -quadraticC := by
      simp [quadraticPlus, quadraticB, quadraticC, derivative_sub, derivative_add,
        derivative_sq, C_ofNat]
      ring
    rw [D_div _ _ quadraticB_ne, fracD, h, map_neg, image_B, image_C]
    rw [show liftC (-1) = -1 by simp]
    ring
  · simp only [image_B, image_plus, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    field_simp [bR_ne]; ring

private theorem family_two (m : ℕ) :
    Primitive (aR ^ (2 * m + 1) / x ^ (2 * m + 2)) := by
  apply integrate_family aR x (liftP quadraticPlus / liftP xp) (xp ^ 2 - 4)
    (-1) (by norm_num)
  · have h : quadraticPlus.derivative * xp -
        quadraticPlus * xp.derivative = -quadraticA := by
      simp [quadraticPlus, quadraticA, derivative_add, derivative_sq, C_ofNat]
      ring
    rw [D_div _ _ Polynomial.X_ne_zero, fracD, h, map_neg, image_A, RatFunc.algebraMap_X]
    rw [show liftC (-1) = -1 by simp]
    ring
  · simp only [image_plus, RatFunc.algebraMap_X, map_sub, map_pow, map_ofNat, aeval_X]
    field_simp [RatFunc.X_ne_zero]; ring

private theorem family_three (m : ℕ) :
    Primitive (x ^ (2 * m + 1) / aR ^ (2 * m + 2)) := by
  apply integrate_family x aR (liftP 1 / liftP quadraticA) (xp ^ 2 - xp)
    2 (by norm_num)
  · have h : (1 : Pol).derivative * quadraticA -
        (1 : Pol) * quadraticA.derivative = 2 * xp := by
      simp [quadraticA, derivative_sub, derivative_sq, C_ofNat]
    rw [D_div _ _ quadraticA_ne, fracD, h, map_mul, image_A, RatFunc.algebraMap_X]
    rw [_root_.map_ofNat liftP 2, _root_.map_ofNat liftC 2, mul_div_assoc]
  · simp only [image_A, map_one, map_sub, map_pow, aeval_X]
    field_simp [aR_ne]; ring

private theorem family_four (m : ℕ) :
    Primitive (bR ^ (2 * m + 1) / cR ^ (2 * m + 2)) := by
  apply integrate_family bR cR (liftP quadraticPlus / liftP quadraticC)
    (Polynomial.C (5 / 4 : ℂ) * xp ^ 2 - Polynomial.C (1 / 4 : ℂ))
    4 (by norm_num)
  · have h : quadraticPlus.derivative * quadraticC -
        quadraticPlus * quadraticC.derivative = 4 * quadraticB := by
      simp [quadraticPlus, quadraticB, quadraticC, derivative_sub, derivative_add,
        derivative_sq, derivative_mul, C_ofNat]
      ring
    rw [D_div _ _ quadraticC_ne, fracD, h, map_mul, image_B, image_C]
    rw [_root_.map_ofNat liftP 4, _root_.map_ofNat liftC 4, mul_div_assoc]
  · simp only [image_C, image_plus, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      map_div₀, map_ofNat, map_one]
    field_simp [cR_ne]; ring

private def integrand (a b c : ℤ) : RF :=
  aR ^ a * bR ^ b * cR ^ c / x ^ (a + b + c + 1)

private theorem positive_exponent (m : ℕ) :
    2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; rfl

private theorem negative_exponent (m : ℕ) :
    -2 * (m : ℤ) - 2 = -((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring

private theorem parameter_one (m : ℕ) :
    Primitive (integrand 0 (-2 * (m : ℤ) - 2) (2 * (m : ℤ) + 1)) := by
  have he : (0 : ℤ) + (-2 * (m : ℤ) - 2) + (2 * (m : ℤ) + 1) + 1 = 0 := by ring
  unfold integrand
  rw [he, positive_exponent, negative_exponent, zpow_zero, one_mul, zpow_zero, div_one,
    zpow_neg, zpow_natCast, zpow_natCast, mul_comm, ← div_eq_mul_inv]
  exact family_one m

private theorem parameter_two (m : ℕ) :
    Primitive (integrand (2 * (m : ℤ) + 1) 0 0) := by
  have he : (2 * (m : ℤ) + 1) + 0 + 0 + 1 = ((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring
  unfold integrand
  rw [he, positive_exponent, zpow_zero, mul_one, zpow_zero, mul_one, zpow_natCast,
    zpow_natCast]
  exact family_two m

private theorem parameter_three (m : ℕ) :
    Primitive (integrand (-2 * (m : ℤ) - 2) 0 0) := by
  have he : (-2 * (m : ℤ) - 2) + 0 + 0 + 1 = -((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  unfold integrand
  rw [he, negative_exponent, zpow_zero, mul_one, zpow_zero, mul_one, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast, div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact family_three m

private theorem parameter_four (m : ℕ) :
    Primitive (integrand 0 (2 * (m : ℤ) + 1) (-2 * (m : ℤ) - 2)) := by
  have he : (0 : ℤ) + (2 * (m : ℤ) + 1) + (-2 * (m : ℤ) - 2) + 1 = 0 := by ring
  unfold integrand
  rw [he, positive_exponent, negative_exponent, zpow_zero, one_mul, zpow_zero, div_one,
    zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv]
  exact family_four m

private theorem primitive_frac (f : RF) (p q : Pol) (hq : q ≠ 0)
    (h : fracD p q = f) : Primitive f :=
  ⟨liftP p / liftP q, (D_div p q hq).trans h⟩

private abbrev listedTriples : List (ℤ × ℤ × ℤ) :=
  [(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2), (1, -4, 0), (0, 2, 1),
    (-4, 1, 2), (2, 0, -4), (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)]

/-- The finite cases use the explicit fractions in Table 4 of Cooper, Huber
and Opoku, *Ramanujan–Fine integrals for level 10*, arXiv:2410.19186. -/
private theorem finite_cases (a b c : ℤ) (h : (a, b, c) ∈ listedTriples) :
    Primitive (integrand a b c) := by
  simp only [listedTriples, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases Prod.mk.inj h with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
  all_goals
    first
    | exact (parameter_one 0 : Primitive (integrand 0 (-2) 1))
    | exact (parameter_two 0 : Primitive (integrand 1 0 0))
    | exact (parameter_three 0 : Primitive (integrand (-2) 0 0))
    | exact (parameter_four 0 : Primitive (integrand 0 1 (-2)))
    | apply primitive_frac (integrand 1 (-4) 0) (2 + 6 * xp - 5 * xp ^ 3)
        (15 * quadraticB ^ 3) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticB_ne))
    | apply primitive_frac (integrand 0 2 1)
        (-(1 + xp ^ 2) * (1 - 3 * xp - 31 * xp ^ 2 + 3 * xp ^ 3 + xp ^ 4))
        (3 * xp ^ 3) (mul_ne_zero (by norm_num) (pow_ne_zero _ Polynomial.X_ne_zero))
    | apply primitive_frac (integrand (-4) 1 2)
        (-29 + 6 * xp + 66 * xp ^ 2 - 21 * xp ^ 4 - 6 * xp ^ 5)
        (6 * quadraticA ^ 3) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticA_ne))
    | apply primitive_frac (integrand 2 0 (-4))
        (-1 + 12 * xp - 30 * xp ^ 2 + 20 * xp ^ 3 + 15 * xp ^ 4)
        (30 * quadraticC ^ 3) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticC_ne))
    | apply primitive_frac (integrand 0 (-5) 1)
        (2 + 8 * xp + 4 * xp ^ 2 - 16 * xp ^ 3 - 5 * xp ^ 4)
        (20 * quadraticB ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticB_ne))
    | apply primitive_frac (integrand 1 3 0)
        (-(1 + xp ^ 2) * (1 + 4 * xp - 3 * xp ^ 2 - 36 * xp ^ 3 +
          3 * xp ^ 4 + 4 * xp ^ 5 - xp ^ 6))
        (4 * xp ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ Polynomial.X_ne_zero))
    | apply primitive_frac (integrand (-5) 0 3)
        (-7 + 29 * xp ^ 2 - 8 * xp ^ 3 - 21 * xp ^ 4 - 8 * xp ^ 5 - xp ^ 6)
        (2 * quadraticA ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticA_ne))
    | apply primitive_frac (integrand 3 1 (-5))
        (1 - 6 * xp + 37 * xp ^ 2 - 98 * xp ^ 3 + 35 * xp ^ 4 + 110 * xp ^ 5 +
          55 * xp ^ 6 + 10 * xp ^ 7)
        (10 * quadraticC ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ quadraticC_ne))
  all_goals
    norm_num [integrand, fracD, quadraticA, quadraticB, quadraticC, derivative_mul,
      derivative_sub, derivative_pow, Polynomial.C_ofNat, zpow_neg, zpow_natCast]
    simp only [_root_.map_ofNat]
    field_simp [aR_ne, bR_ne, cR_ne, RatFunc.X_ne_zero]; ring

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1.H1 := by
  intro a b c
  dsimp only
  intro hlist
  apply primitive_witness
  change Primitive (integrand a b c)
  rcases hlist with ht | ⟨m, hm⟩
  · exact finite_cases a b c ht
  simp only [Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact parameter_one m
  · exact parameter_two m
  · exact parameter_three m
  · exact parameter_four m
