import OMAReductions.R_oeis_a360930_R1

-- Proof of oeis-a360930.R1.H1
-- Any prime q with q*(q-1) ≤ 772277 satisfies q < 880. Binary trial division
-- through 879 rejects every such q. Each odd n in (772277, 772299] has an
-- explicit prime witness, checked the same way.

open OMA.S_oeis_a360930

/-- `hasFactor n lo hi` is true when some `d ∈ [lo, hi)` with `d * d ≤ n` divides `n`. -/
def hasFactor (n lo hi : ℕ) : Bool :=
  if hi ≤ lo then
    false
  else if n < lo * lo then
    false
  else if hi = lo + 1 then
    n % lo == 0
  else
    hasFactor n lo ((lo + hi) / 2) || hasFactor n ((lo + hi) / 2) hi
termination_by hi - lo
decreasing_by
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : (lo + hi) / 2 < hi := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    omega
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : lo < (lo + hi) / 2 := by
      rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
      omega
    omega

/-- Primality for `n < 880 ^ 2`, by trial division through `879`. -/
def primeB (n : ℕ) : Bool :=
  decide (1 < n) && !hasFactor n 2 880

theorem hasFactor_sound (n : ℕ) : ∀ lo hi d, hasFactor n lo hi = false →
    lo ≤ d → d < hi → d * d ≤ n → ¬ d ∣ n
  | lo, hi, d, h, hdlo, hdhi, hsq => by
    unfold hasFactor at h
    split at h
    · omega
    · next =>
      split at h
      · have : lo * lo ≤ d * d := Nat.mul_le_mul hdlo hdlo
        omega
      · next =>
        split at h
        · next heq =>
          have hd : d = lo := by omega
          rw [hd, Nat.dvd_iff_mod_eq_zero]
          simpa using h
        · next =>
          simp only [Bool.or_eq_false_iff] at h
          by_cases hdm : d < (lo + hi) / 2
          · exact hasFactor_sound n lo ((lo + hi) / 2) d h.1 hdlo hdm hsq
          · exact hasFactor_sound n ((lo + hi) / 2) hi d h.2 (by omega) hdhi hsq
termination_by lo hi d _ _ _ _ => hi - lo
decreasing_by
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : (lo + hi) / 2 < hi := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    omega
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : lo < (lo + hi) / 2 := by
      rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
      omega
    omega

theorem hasFactor_of_prime {n : ℕ} (hp : n.Prime) : ∀ lo hi, 2 ≤ lo → hasFactor n lo hi = false
  | lo, hi, hlo => by
    unfold hasFactor
    split
    · rfl
    · next hnot =>
      split
      · rfl
      · next hsq =>
        split
        · next heq =>
          have hmod : n % lo ≠ 0 := by
            intro hzero
            rw [Nat.prime_def_le_sqrt] at hp
            have hdvd : lo ∣ n := (Nat.dvd_iff_mod_eq_zero).mpr hzero
            have hle : lo ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
            exact hp.2 lo hlo hle hdvd
          simpa [beq_eq_false_iff_ne] using hmod
        · next hne =>
          have hpos : 0 < 2 := by decide
          have hmid_lo : 2 ≤ (lo + hi) / 2 := by
            have h2 : lo + 2 ≤ hi := by omega
            have : lo < (lo + hi) / 2 := by
              rw [Nat.lt_div_iff_mul_lt hpos]
              omega
            omega
          simp only [Bool.or_eq_false_iff]
          exact ⟨hasFactor_of_prime hp lo ((lo + hi) / 2) hlo,
            hasFactor_of_prime hp ((lo + hi) / 2) hi hmid_lo⟩
termination_by lo hi _ => hi - lo
decreasing_by
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : (lo + hi) / 2 < hi := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    omega
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : lo < (lo + hi) / 2 := by
      rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
      omega
    omega

theorem primeB_prime {n : ℕ} (hbd : n < 880 * 880) (h : primeB n = true) : n.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn1, hnot⟩ := h
  have hfac : hasFactor n 2 880 = false := Bool.eq_false_of_not_eq_true' hnot
  rw [Nat.prime_def_lt']
  refine ⟨by omega, ?_⟩
  intro m hm2 hmn
  by_contra hdvd
  have hdvd' : m ∣ n := hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hsq : m * m ≤ n ∨ k * k ≤ n := by
    by_contra hc
    push_neg at hc
    have hmul : n * n < m * k * (m * k) := by
      calc
        n * n < m * m * (k * k) := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hc.1) hc.2 (by omega)
        _ = m * k * (m * k) := by ring
    rw [← hk] at hmul
    omega
  have small {d : ℕ} (hd2 : 2 ≤ d) (hdsq : d * d ≤ n) (hdd : d ∣ n) : False := by
    have hd880 : d < 880 := by
      by_contra hge
      have : 880 * 880 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact hasFactor_sound n 2 880 d hfac hd2 hd880 hdsq hdd
  rcases hsq with hsq | hsq
  · exact small hm2 hsq hdvd'
  · have hk2 : 2 ≤ k := by
      cases k with
      | zero =>
        simp at hk
        omega
      | succ k =>
        cases k with
        | zero => simp at hk; omega
        | succ _ => omega
    exact small hk2 hsq ⟨m, by rw [Nat.mul_comm, hk]⟩

theorem prime_primeB {n : ℕ} (hp : n.Prime) : primeB n = true := by
  have hfac : hasFactor n 2 880 = false := hasFactor_of_prime hp 2 880 (by decide)
  simp [primeB, hp.one_lt, hfac]

/-- Every `q < 880` fails to witness `772277 = p + q*(q-1)` with both prime. -/
def allClear (lo hi : ℕ) : Bool :=
  if hi ≤ lo then
    true
  else if hi = lo + 1 then
    !primeB lo || !primeB (772277 - lo * (lo - 1))
  else
    allClear lo ((lo + hi) / 2) && allClear ((lo + hi) / 2) hi
termination_by hi - lo
decreasing_by
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : (lo + hi) / 2 < hi := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    omega
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : lo < (lo + hi) / 2 := by
      rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
      omega
    omega

theorem allClear_true : allClear 0 880 = true := by
  decide +kernel

theorem allClear_sound : ∀ lo hi q, hi ≤ 880 → allClear lo hi = true → lo ≤ q → q < hi →
    q.Prime → ¬ (772277 - q * (q - 1)).Prime
  | lo, hi, q, hhi, h, hqlo, hqhi, hq => by
    unfold allClear at h
    split at h
    · omega
    · next =>
      split at h
      · next heq =>
        have hqeq : q = lo := by omega
        subst hqeq
        simp only [Bool.or_eq_true] at h
        have hqB : primeB q = true := prime_primeB hq
        cases h with
        | inl h => simp [hqB, Bool.not_true] at h
        | inr h =>
          intro hp
          have hpB : primeB (772277 - q * (q - 1)) = true := prime_primeB hp
          rw [Bool.eq_false_of_not_eq_true' h] at hpB
          simp at hpB
      · next =>
        simp only [Bool.and_eq_true] at h
        by_cases hqm : q < (lo + hi) / 2
        · exact allClear_sound lo ((lo + hi) / 2) q (by omega) h.1 hqlo hqm hq
        · exact allClear_sound ((lo + hi) / 2) hi q hhi h.2 (by omega) hqhi hq
termination_by lo hi q _ _ _ _ _ => hi - lo
decreasing_by
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : (lo + hi) / 2 < hi := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    omega
  · have h2 : lo + 2 ≤ hi := by omega
    have hlt : lo < (lo + hi) / 2 := by
      rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
      omega
    omega

theorem not_expressible_772277 : ¬ Expressible 772277 := by
  rintro ⟨p, q, hp, hq, hn⟩
  have hq880 : q < 880 := by
    by_contra hge
    have hq' : 880 ≤ q := Nat.le_of_not_lt hge
    have hsub : 879 ≤ q - 1 := by omega
    have hmul : 880 * 879 ≤ q * (q - 1) := Nat.mul_le_mul hq' hsub
    have hprod : 880 * 879 = 773520 := by decide
    omega
  have hp' : p = 772277 - q * (q - 1) := by omega
  exact allClear_sound 0 880 q (by decide) allClear_true (Nat.zero_le _) hq880 hq (hp' ▸ hp)

theorem express_of_primeB {n p q : ℕ} (hpbd : p < 880 * 880) (hqbd : q < 880 * 880)
    (hp : primeB p = true) (hq : primeB q = true) (hn : n = p + q * (q - 1)) : Expressible n :=
  ⟨p, q, primeB_prime hpbd hp, primeB_prime hqbd hq, hn⟩

theorem OMA.solution : OMA.R_oeis_a360930_R1.H1 := by
  refine ⟨not_expressible_772277, ?_⟩
  intro n hn hgt hle
  interval_cases n
  · omega
  · exact express_of_primeB (p := 772273) (q := 3) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772279) (q := 2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772127) (q := 13) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772279) (q := 3) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 771781) (q := 23) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 771359) (q := 31) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772181) (q := 11) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772273) (q := 5) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772139) (q := 13) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 770657) (q := 41) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  · omega
  · exact express_of_primeB (p := 772297) (q := 2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
