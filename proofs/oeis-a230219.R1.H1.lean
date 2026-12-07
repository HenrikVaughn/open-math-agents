import OMAReductions.R_oeis_a230219_R1

-- Kernel prime-sieve toolkit (namespace KT) copied from proofs/OeisA130911.conjecture.R1.H1.lean, lines 24-433.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/OeisA130911.conjecture.R1.H1.lean#L24-L433 (via LTS Wiki)
namespace KT

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

/-- Bits at the multiples of `p` from `2 * p` on (up to past `N` when `N ≤ p * 2 ^ pj N p`). -/
def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal: matching `m + 1` against
`k + 1` binds `k` to a numeral, so a big mask is not recomputed at every use inside `f`. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

/-- Side conditions, checked by the kernel: `L` reaches `√N`, every entry is at least 2 and its
mask reaches `N`, and every `d ≤ B` outside `L` is already marked composite. -/
def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr


/-- Count of `f` on `[lo, lo + 2 ^ d)` by binary splitting (recursion depth `d`, no thunk chain). -/
def cntR (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => cond (f lo) 1 0
  | d + 1, lo => cntR f d lo + cntR f d (lo + 2 ^ d)

theorem cntR_spec (f : ℕ → Bool) (d lo : ℕ) :
    Nat.count (fun i => f i = true) (lo + 2 ^ d) =
      Nat.count (fun i => f i = true) lo + cntR f d lo := by
  induction d generalizing lo with
  | zero =>
    rw [pow_zero, Nat.count_succ, cntR]
    cases f lo <;> simp
  | succ d ih =>
    have : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rw [this, ih, ih, cntR]
    ring

theorem count_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (n : ℕ)
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    simp only [h n (by omega)]

/-- Prime counting from the sieve: the number of primes below `2 ^ d`. -/
theorem primeCounting'_two_pow (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (d : ℕ)
    (hd : 2 ^ d ≤ N) :
    Nat.primeCounting' (2 ^ d) =
      withVal (cm N L) fun m => cntR (fun i => decide (2 ≤ i) && !m.testBit i) d 0 := by
  rw [withVal_eq]
  have := cntR_spec (fun i => decide (2 ≤ i) && !(cm N L).testBit i) d 0
  rw [Nat.count_zero, zero_add, zero_add] at this
  rw [← this, Nat.primeCounting']
  apply count_congr
  intro i hi
  by_cases h2 : 2 ≤ i
  · rw [← sieve_spec N B L h i h2 (by omega)]
    simp [h2]
  · have : ¬ i.Prime := fun hp => h2 hp.two_le
    simp [h2, this]

/- ## Fast verified popcount: about `3 * w` big-`Nat` operations for any size.
For each residue `r < w`, `(x >>> r) &&& R` keeps one bit per `w`-bit field (`R` has a 1 at the
bottom of each field), and a number whose base-`2 ^ w` digits are 0/1 is congruent to its digit
sum modulo `2 ^ w - 1`. So one `%` counts the set bits at positions `≡ r mod w`. -/

/-- Spec popcount of the low `k` bits. -/
def pcS : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x % 2 + pcS k (x >>> 1)

theorem pcS_add (a b x : ℕ) : pcS (a + b) x = pcS a x + pcS b (x >>> a) := by
  induction a generalizing x with
  | zero => simp [pcS]
  | succ a ih =>
    have e : x >>> (a + 1) = (x >>> 1) >>> a := by rw [Nat.add_comm, Nat.shiftRight_add]
    rw [show a + 1 + b = (a + b) + 1 by ring, pcS, pcS, ih, e]
    ring

theorem pcS_eq_sum (k x : ℕ) : pcS k x = ∑ t ∈ Finset.range k, (x >>> t) % 2 := by
  induction k generalizing x with
  | zero => simp [pcS]
  | succ k ih =>
    rw [pcS, ih, Finset.sum_range_succ']
    simp only [Nat.shiftRight_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, Nat.add_comm]

theorem pcS_eq_count (k x : ℕ) : pcS k x = Nat.count (fun i => x.testBit i = true) k := by
  induction k generalizing x with
  | zero => simp [pcS]
  | succ k ih =>
    rw [pcS, ih, show k + 1 = 1 + k by omega, Nat.count_add]
    simp only [Nat.testBit_shiftRight]
    congr 1
    rw [Nat.count_succ, Nat.count_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- Spec count of the set bits at positions `0, w, 2w, ..., (n-1)w`. -/
def cntS (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + cntS w n (x >>> w)

theorem cntS_le (w n x : ℕ) : cntS w n x ≤ n := by
  induction n generalizing x with
  | zero => simp [cntS]
  | succ n ih =>
    have := ih (x >>> w)
    have := Nat.mod_lt x (show 0 < 2 by norm_num)
    rw [cntS]
    omega

/-- The repunit in base `2 ^ w` with `n` digits. -/
def rep (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * rep w n + 1

theorem land_rep_succ (w : ℕ) (hw : 0 < w) (x r : ℕ) :
    x &&& (2 ^ w * r + 1) = 2 ^ w * ((x >>> w) &&& r) + x % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2 : x % 2 < 2 ^ w := by
    have := Nat.mod_lt x (show 0 < 2 by norm_num)
    omega
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hi : i < w
  · simp only [hi, if_true]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]
    · have e1 : Nat.testBit 1 i = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      have e2 : (x % 2).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have := Nat.mod_lt x (show 0 < 2 by norm_num)
        have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hpos
        omega
      rw [e1, e2, Bool.and_false]
  · simp only [hi, if_false, Nat.testBit_and, Nat.testBit_shiftRight]
    rw [show w + (i - w) = i by omega]

theorem land_rep_mod (w : ℕ) (hw : 0 < w) (n x : ℕ) (hn : n < 2 ^ w - 1) :
    (x &&& rep w n) % (2 ^ w - 1) = cntS w n x := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by have := Nat.one_le_two_pow (n := w); omega⟩
  have hM' : 2 ^ w - 1 = M := by omega
  have key : ∀ n x, (x &&& rep w n) % M = cntS w n x % M := by
    intro n
    induction n with
    | zero => intro x; simp [rep, cntS]
    | succ n ih =>
      intro x
      rw [rep, land_rep_succ w hw, cntS, hM]
      have e : (M + 1) * ((x >>> w) &&& rep w n) + x % 2 =
          M * ((x >>> w) &&& rep w n) + (((x >>> w) &&& rep w n) + x % 2) := by ring
      rw [e, Nat.mul_add_mod, Nat.add_mod, ih (x >>> w), ← Nat.add_mod, Nat.add_comm]
  rw [hM', key, Nat.mod_eq_of_lt]
  have := cntS_le w n x
  omega

/-- The fast popcount: `r` residues, `R` the repunit. -/
def fp (w R : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, x => (x &&& R) % (2 ^ w - 1) + fp w R r (x >>> 1)

theorem fp_eq (w : ℕ) (hw : 0 < w) (n : ℕ) (hn : n < 2 ^ w - 1) (r x : ℕ) :
    fp w (rep w n) r x = ∑ t ∈ Finset.range r, cntS w n (x >>> t) := by
  induction r generalizing x with
  | zero => simp [fp]
  | succ r ih =>
    rw [fp, ih, Finset.sum_range_succ', land_rep_mod w hw n x hn]
    simp only [Nat.shiftRight_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, Nat.add_comm]

theorem sum_cntS (w n x : ℕ) :
    ∑ t ∈ Finset.range w, cntS w n (x >>> t) = pcS (w * n) x := by
  induction n generalizing x with
  | zero => simp [cntS, pcS]
  | succ n ih =>
    simp only [cntS]
    rw [Finset.sum_add_distrib, show w * (n + 1) = w + w * n by ring, pcS_add, ← ih (x >>> w),
      pcS_eq_sum w x]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm]

theorem rep_eq (w : ℕ) (hw : 0 < w) (n : ℕ) : rep w n = (2 ^ (w * n) - 1) / (2 ^ w - 1) := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by have := Nat.one_le_two_pow (n := w); omega⟩
  have hMpos : 0 < M := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    omega
  have key : ∀ n, rep w n * M + 1 = (M + 1) ^ n := by
    intro n
    induction n with
    | zero => simp [rep]
    | succ n ih => rw [rep, pow_succ, ← ih, hM]; ring
  rw [pow_mul, hM, show M + 1 - 1 = M by omega, ← key n, Nat.add_sub_cancel]
  exact (Nat.mul_div_cancel _ hMpos).symm

/-- **Fast popcount, soundness.** With `R = (2^(w*n) - 1) / (2^w - 1)` and `n < 2^w - 1`,
`fp w R w x` is the number of set bits of `x` below `w * n`. -/
theorem fp_spec (w n : ℕ) (hw : 0 < w) (hn : n < 2 ^ w - 1) (x : ℕ) :
    fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w x =
      Nat.count (fun i => x.testBit i = true) (w * n) := by
  rw [← rep_eq w hw, fp_eq w hw n hn, sum_cntS, pcS_eq_count]

/-- Primes plus marked composites fill `[2, X)`. -/
theorem count_prime_add_marked (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (X : ℕ)
    (hX : X ≤ N) :
    Nat.count Nat.Prime X + Nat.count (fun i => (cm N L).testBit i = true) X + min X 2 = X := by
  have h' := h
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  have hL := h'.1.2
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  induction X with
  | zero => simp
  | succ X ih =>
    have ih' := ih (by omega)
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h2 : 2 ≤ X
    · have hs := sieve_spec N B L h X h2 (by omega)
      by_cases hb : (cm N L).testBit X = true
      · have hnp : ¬ X.Prime := fun hp => by rw [hs.2 hp] at hb; cases hb
        simp only [hb, hnp, if_true, if_false]
        omega
      · have hb' : (cm N L).testBit X = false := by simpa using hb
        have hp : X.Prime := hs.1 hb'
        simp only [hb', hp, if_true, Bool.false_eq_true, if_false]
        omega
    · have hnp : ¬ X.Prime := fun hp => h2 hp.two_le
      have hb : ¬ (cm N L).testBit X = true := by
        intro hb
        obtain ⟨p, hp, h1, -, -⟩ := (cm_testBit N L hpos X).1 hb
        have := (hL p hp).1
        omega
      have hb' : (cm N L).testBit X = false := by simpa using hb
      simp only [hb', hnp, Bool.false_eq_true, if_false]
      omega

/-- **Prime counting in about `3 * w` big operations after the sieve.** -/
theorem primeCounting'_fast (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (hX : w * n ≤ N) (h2 : 2 ≤ w * n) :
    Nat.primeCounting' (w * n) + 2 +
      (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = w * n := by
  rw [withVal_eq, fp_spec w n hw hn]
  have := count_prime_add_marked N B L h (w * n) hX
  rw [Nat.primeCounting']
  omega

/-- The same with the kernel-computed popcount `v` passed in, so that no tactic has to
traverse the big mask term: use `(by decide +kernel)` for `hv`. -/
theorem primeCounting'_fast' (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (hX : w * n ≤ N) (h2 : 2 ≤ w * n) (v : ℕ)
    (hv : (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = v) :
    Nat.primeCounting' (w * n) + 2 + v = w * n :=
  hv ▸ primeCounting'_fast N B L h w n hw hn hX h2

/-- Ready-to-use form: all numerals are explicit arguments, so neither the elaborator nor the
kernel has to compare `primeCounting' (w * n)` with `primeCounting' X` by unfolding.
Use `(by norm_num)` for the side goals and `(by decide +kernel)` for `hv`. -/
theorem primeCounting'_val (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (v r X : ℕ) (hXe : w * n = X) (hX : X ≤ N) (h2 : 2 ≤ X)
    (hv : (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = v)
    (hr : r + 2 + v = X) : Nat.primeCounting' X = r := by
  subst hXe
  have := primeCounting'_fast' N B L h w n hw hn hX h2 v hv
  omega


end KT

/-! Segmented version of the KT sieve: each segment `[a, a + S)` is sieved with small
numbers (`S` bits), so that every segment is a separate kernel check. -/
namespace SegPi

open KT

def first (a p : ℕ) : ℕ := max (p * p) ((a + p - 1) / p * p)

theorem first_spec (a p : ℕ) (hp : 0 < p) :
    p ∣ first a p ∧ a ≤ first a p ∧ p * p ≤ first a p ∧
      ∀ m, p ∣ m → a ≤ m → p * p ≤ m → first a p ≤ m := by
  have hd := Nat.div_add_mod (a + p - 1) p
  have hr := Nat.mod_lt (a + p - 1) hp
  set c := (a + p - 1) / p
  set r := (a + p - 1) % p
  have hcp : c * p = p * c := Nat.mul_comm _ _
  refine ⟨?_, ?_, le_max_left _ _, ?_⟩
  · rcases le_total (p * p) (c * p) with h | h
    · rw [first, max_eq_right h]; exact Dvd.intro_left _ rfl
    · rw [first, max_eq_left h]; exact Dvd.intro _ rfl
  · have : a ≤ c * p := by rw [hcp]; omega
    exact le_trans this (le_max_right (p * p) (c * p))
  · intro m hm ham hpm
    obtain ⟨k, rfl⟩ := hm
    apply max_le hpm
    have : c ≤ k := by
      by_contra hck
      push_neg at hck
      have : p * (k + 1) ≤ p * c := Nat.mul_le_mul_left p hck
      rw [Nat.mul_succ] at this
      omega
    rw [hcp]; exact Nat.mul_le_mul_left p this

def smask (a S p : ℕ) : ℕ := if S ≤ first a p - a then 0 else dbl p (pj S p) <<< (first a p - a)

theorem smask_testBit (a S p i : ℕ) (hp : 0 < p) (hS : S ≤ p * 2 ^ pj S p) (hi : i < S) :
    (smask a S p).testBit i = decide (p ∣ a + i ∧ p * p ≤ a + i) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := first_spec a p hp
  unfold smask
  split_ifs with hbig
  · rw [Nat.zero_testBit]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega
  rw [Nat.testBit_shiftLeft, dbl_testBit p hp]
  by_cases hs : first a p - a ≤ i
  · have e : a + i = first a p + (i - (first a p - a)) := by omega
    have hiff : p ∣ a + i ↔ p ∣ i - (first a p - a) := by
      rw [e]; exact (Nat.dvd_add_right hf1)
    simp only [ge_iff_le, hs, decide_true, Bool.true_and]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨hiff.2 h1, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨hiff.1 h1, by omega⟩
  · have hs' : ¬ (i ≥ first a p - a) := by omega
    simp only [hs', decide_false, Bool.false_and]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega

def cmS (a S : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => smask a S p ||| cmS a S L

def segOK (S : ℕ) (L : List ℕ) : Bool :=
  L.all (fun p => decide (2 ≤ p) && decide (S ≤ p * 2 ^ pj S p))

theorem cmS_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S) :
    (cmS a S L).testBit i = decide (∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  induction L with
  | nil => simp [cmS]
  | cons p L ih =>
    simp only [segOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h2, hS⟩, hL⟩ := hL
    rw [cmS, Nat.testBit_or, smask_testBit a S p i (by omega) hS hi, ih hL]
    simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or]

def low (a : ℕ) : ℕ := if a = 0 then 2 ^ 2 - 1 else 0

def segBits (a S : ℕ) (L : List ℕ) : ℕ := (2 ^ S - 1) ^^^ ((cmS a S L ||| low a) &&& (2 ^ S - 1))

theorem segBits_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S)
    (ha : a = 0 ∨ 2 ≤ a) :
    (segBits a S L).testBit i = decide (2 ≤ a + i ∧ ¬ ∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  rw [segBits, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    cmS_testBit a S i L hL hi]
  have hlow : (low a).testBit i = decide (a = 0 ∧ i < 2) := by
    unfold low
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one]; simp [h]
    · simp [h]
  rw [hlow]
  have h2 : (2 ≤ a + i) ↔ ¬ (a = 0 ∧ i < 2) := by omega
  simp only [hi, decide_true, Bool.and_true, Bool.true_xor]
  have key : ∀ (X Y : Prop) [Decidable X] [Decidable Y], (2 ≤ a + i ↔ ¬Y) →
      (!(decide X || decide Y)) = decide (2 ≤ a + i ∧ ¬X) := by
    intro X Y _ _ h
    by_cases hX : X <;> by_cases hY : Y <;> simp [hX, hY, h]
  exact key _ _ h2

theorem prime_iff (L : List ℕ) (B n : ℕ) (hL2 : ∀ p ∈ L, 2 ≤ p)
    (hLc : ∀ p, p.Prime → p ≤ B → p ∈ L) (hn : n < (B + 1) ^ 2) :
    n.Prime ↔ (2 ≤ n ∧ ¬ ∃ p ∈ L, p ∣ n ∧ p * p ≤ n) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨p, hpL, hpd, hpp⟩
    have := hL2 p hpL
    rcases hp.eq_one_or_self_of_dvd p hpd with h | h
    · omega
    · subst h; nlinarith
  · rintro ⟨h2, hno⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hqB : n.minFac ≤ B := by
      by_contra h
      push_neg at h
      have : (B + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact hno ⟨n.minFac, hLc _ hq hqB, Nat.minFac_dvd n, by nlinarith⟩

/-- The list `L` is complete for the primes up to `B`, certified by one small segment. -/
def listOK (S0 B : ℕ) (L : List ℕ) : Bool :=
  segOK S0 L && decide (B < S0) &&
    ((List.range (B + 1)).filter (fun d => (segBits 0 S0 L).testBit d) == L)

theorem listOK_spec (S0 B : ℕ) (L : List ℕ) (h : listOK S0 B L = true) :
    (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L := by
  simp only [listOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hok, hB⟩, heq⟩ := h
  have hL2 : ∀ p ∈ L, 2 ≤ p := by
    intro p hp
    simp only [segOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (hok p hp).1
  refine ⟨hL2, fun p hp hpB => ?_⟩
  rw [← heq, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [segBits_testBit 0 S0 p L hok (by omega) (Or.inl rfl)]
  simp only [zero_add, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rintro ⟨q, hqL, hqd, hqq⟩
  have := hL2 q hqL
  rcases hp.eq_one_or_self_of_dvd q hqd with h | h
  · omega
  · subst h; nlinarith [hp.two_le]

theorem seg_step (a S n B : ℕ) (L : List ℕ) (A c : ℕ)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hok : segOK S L = true) (hS : S = 32 * n) (hn : n < 2 ^ 32 - 1)
    (hB : a + S ≤ (B + 1) ^ 2) (ha : a = 0 ∨ 2 ≤ a)
    (hA : Nat.count Nat.Prime a = A)
    (hc : fp 32 ((2 ^ (32 * n) - 1) / (2 ^ 32 - 1)) 32 (segBits a S L) = c) :
    Nat.count Nat.Prime (a + S) = A + c := by
  rw [Nat.count_add, hA, ← hc, fp_spec 32 n (by norm_num) hn, ← hS]
  have h := count_congr (fun k => (a + k).Prime) (fun i => (segBits a S L).testBit i = true) S
    (fun i hi => by
      rw [segBits_testBit a S i L hok hi ha, decide_eq_true_eq]
      exact prime_iff L B (a + i) hlist.1 hlist.2 (by omega))
  rw [h]

end SegPi


namespace GB

open SegPi

def orShift (M D : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: Ps => (M >>> (D - p)) ||| orShift M D Ps

theorem orShift_testBit (M D j : ℕ) (Ps : List ℕ) :
    (orShift M D Ps).testBit j = decide (∃ p ∈ Ps, M.testBit (j + (D - p)) = true) := by
  induction Ps with
  | nil => simp [orShift]
  | cons p Ps ih =>
    rw [orShift, Nat.testBit_or, ih, Nat.testBit_shiftRight]
    by_cases h : M.testBit (D - p + j) = true <;> simp [h, Nat.add_comm]

def emask : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + 4 * emask h

theorem emask_eq (h : ℕ) : emask h * 3 + 1 = 4 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [emask, pow_succ]; omega

theorem emask_eq' (h : ℕ) : emask h = (4 ^ h - 1) / 3 := by
  have := emask_eq h; omega

theorem emask_testBit (h : ℕ) : ∀ j, (emask h).testBit j = decide (j % 2 = 0 ∧ j < 2 * h) := by
  induction h with
  | zero => intro j; simp [emask]
  | succ h ih =>
    intro j
    rw [emask]
    rcases j with _ | _ | j
    · have : (1 + 4 * emask h) % 2 = 1 := by omega
      simp [Nat.testBit_zero, this]
    · have : (1 + 4 * emask h) / 2 % 2 = 0 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, this]
    · have e : (1 + 4 * emask h) / 2 / 2 = emask h := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e, ih j]
      simp only [decide_eq_decide]
      omega

def gbChk (A D S : ℕ) (Ps L : List ℕ) : Bool :=
  ((4 ^ (S / 2) - 1) / 3 &&&
    ((2 ^ S - 1) ^^^ (orShift (segBits (A - D) (S + D) L) D Ps &&& (2 ^ S - 1)))) == 0

theorem gb_seg (A D S B : ℕ) (Ps L : List ℕ)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hok : segOK (S + D) L = true) (hA : D + 2 ≤ A) (hAe : A % 2 = 0) (hSe : S % 2 = 0)
    (hB : A + S ≤ (B + 1) ^ 2) (hPs : ∀ p ∈ Ps, p ≤ D)
    (hchk : gbChk A D S Ps L = true) :
    ∀ e, A ≤ e → e < A + S → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := by
  intro e he1 he2 he3
  have hj : e - A < S := by omega
  set j := e - A with hjdef
  have hc := congrArg (fun z => z.testBit j) (beq_iff_eq.1 hchk)
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj, decide_true,
    Nat.zero_testBit] at hc
  rw [← emask_eq', emask_testBit] at hc
  have hje : j % 2 = 0 ∧ j < 2 * (S / 2) := by omega
  rw [decide_eq_true hje] at hc
  cases hb : (orShift (segBits (A - D) (S + D) L) D Ps).testBit j with
  | false => rw [hb] at hc; simp at hc
  | true =>
  rw [orShift_testBit, decide_eq_true_eq] at hb
  obtain ⟨p, hp, hbit⟩ := hb
  refine ⟨p, hp, ?_⟩
  have hpD := hPs p hp
  have hi : j + (D - p) < S + D := by omega
  rw [segBits_testBit (A - D) (S + D) _ L hok hi (Or.inr (by omega)), decide_eq_true_eq] at hbit
  have e2 : A - D + (j + (D - p)) = e - p := by omega
  rw [e2] at hbit
  exact (prime_iff L B (e - p) hlist.1 hlist.2 (by omega)).2 hbit

end GB


namespace A230

open SegPi KT

/-- Start of the marked progression for the divisor `l` of `3 i + 8`. -/
def sfirst (l : ℕ) : ℕ :=
  let inv3 := if l % 3 = 1 then (2 * l + 1) / 3 else (l + 1) / 3
  let r := (l - 8 % l) % l * inv3 % l
  let t0 := (l * l + 2 - 8) / 3
  t0 + (r + l - t0 % l) % l

def pOK (l : ℕ) : Bool :=
  decide (2 ≤ l) && (decide (l % 3 = 0) ||
    (decide (l ∣ 3 * sfirst l + 8) && decide (l * l ≤ 3 * sfirst l + 8) &&
      decide (3 * sfirst l + 8 < l * l + 3 * l)))

def pmask (W l : ℕ) : ℕ :=
  if l % 3 = 0 then 0 else if W ≤ sfirst l then 0 else dbl l (pj W l) <<< sfirst l

theorem pmask_testBit (W l i : ℕ) (hl : pOK l = true) (hW : W ≤ l * 2 ^ pj W l) (hi : i < W)
    (h : l ∣ 3 * i + 8 ∧ l * l ≤ 3 * i + 8) : (pmask W l).testBit i = true := by
  simp only [pOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨h2, hl⟩ := hl
  have hl3 : l % 3 ≠ 0 := by
    intro h3
    have : 3 ∣ 3 * i + 8 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) h.1
    omega
  rcases hl with hl | ⟨⟨hd, hsq⟩, hmin⟩
  · exact absurd hl hl3
  set s := sfirst l
  have hcop : Nat.Coprime l 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have key : ∀ x y, x ≤ y → l ∣ 3 * x + 8 → l ∣ 3 * y + 8 → l ∣ y - x := by
    intro x y hxy hx hy
    have : l ∣ 3 * (y - x) := by
      have e : 3 * y + 8 = (3 * x + 8) + 3 * (y - x) := by omega
      rw [e] at hy
      exact (Nat.dvd_add_right hx).1 hy
    exact hcop.dvd_of_dvd_mul_left this
  have hsi : s ≤ i := by
    by_contra hlt
    push_neg at hlt
    have h1 := key i s hlt.le h.1 hd
    have h2 : l ≤ s - i := Nat.le_of_dvd (by omega) h1
    have : 3 * i + 8 < l * l := by
      have : 3 * l ≤ 3 * (s - i) := by omega
      omega
    omega
  have hWs : ¬ W ≤ s := by omega
  unfold pmask
  rw [if_neg hl3, if_neg hWs, Nat.testBit_shiftLeft, dbl_testBit l (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hsi, key s i hsi hd h.1, by omega⟩

def cmP (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | l :: L => pmask W l ||| cmP W L

def pOKs (W : ℕ) (L : List ℕ) : Bool := L.all (fun l => pOK l && decide (W ≤ l * 2 ^ pj W l))

theorem cmP_testBit (W i : ℕ) (L : List ℕ) (hL : pOKs W L = true) (hi : i < W)
    (h : ∃ l ∈ L, l ∣ 3 * i + 8 ∧ l * l ≤ 3 * i + 8) : (cmP W L).testBit i = true := by
  induction L with
  | nil => simp at h
  | cons l L ih =>
    simp only [pOKs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h1, h2⟩, h3⟩ := hL
    rw [cmP, Nat.testBit_or]
    simp only [List.mem_cons, exists_eq_or_imp] at h
    rcases h with h | h
    · rw [pmask_testBit W l i h1 h2 hi h]; rfl
    · rw [ih h3 h]; simp

/-- Bits `i < W` with `3 i + 8` prime. -/
def qmask (W : ℕ) (L : List ℕ) : ℕ := (2 ^ W - 1) ^^^ (cmP W L &&& (2 ^ W - 1))

theorem qmask_prime (W B i : ℕ) (L : List ℕ) (hL : pOKs W L = true)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hB : 3 * W + 8 ≤ (B + 1) ^ 2) (hi : i < W) (hq : (qmask W L).testBit i = true) :
    (3 * i + 8).Prime := by
  rw [prime_iff L B _ hlist.1 hlist.2 (lt_of_lt_of_le (by omega) hB)]
  refine ⟨by omega, ?_⟩
  intro hex
  have := cmP_testBit W i L hL hi hex
  simp only [qmask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi,
    decide_true, this, Bool.and_true, Bool.true_xor, Bool.not_true] at hq
  exact Bool.false_ne_true hq

def amask (W : ℕ) (L : List ℕ) : ℕ :=
  segBits 0 (W + 32) L &&& (segBits 0 (W + 32) L >>> 6) &&& qmask W L

theorem amask_spec (W B i : ℕ) (L : List ℕ) (hL : pOKs W L = true)
    (hok : segOK (W + 32) L = true)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hB : 3 * W + 8 ≤ (B + 1) ^ 2) (hW : 12 ≤ W) (hi : i < W)
    (ha : (amask W L).testBit i = true) :
    i.Prime ∧ (i + 6).Prime ∧ (3 * i + 8).Prime := by
  simp only [amask, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  have pr : ∀ x, x < W + 32 → (segBits 0 (W + 32) L).testBit x = true → x.Prime := by
    intro x hx hb
    rw [segBits_testBit 0 (W + 32) x L hok hx (Or.inl rfl), decide_eq_true_eq, zero_add] at hb
    exact (prime_iff L B x hlist.1 hlist.2 (lt_of_lt_of_le (by omega) hB)).2 hb
  have h2' : (segBits 0 (W + 32) L).testBit (i + 6) = true := by
    rw [Nat.add_comm i 6]; exact h2
  exact ⟨pr i (by omega) h1, pr (i + 6) (by omega) h2', qmask_prime W B i L hL hlist hB hi h3⟩

/-- Shifted unions. -/
def orL (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: Bs => (M <<< b) ||| orL M Bs

theorem orL_testBit (M i : ℕ) (Bs : List ℕ) (h : (orL M Bs).testBit i = true) :
    ∃ b ∈ Bs, b ≤ i ∧ M.testBit (i - b) = true := by
  induction Bs with
  | nil => simp [orL] at h
  | cons b Bs ih =>
    rw [orL, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨b, by simp, h.1, h.2⟩
    · obtain ⟨c, hc, h1, h2⟩ := ih h
      exact ⟨c, by simp [hc], h1, h2⟩

end A230

namespace A230F

open SegPi A230

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

def Bs : List ℕ := [5, 7, 11, 13, 17, 31, 41, 47, 53, 61, 73, 83, 101, 103, 131, 151, 157, 167, 193, 223, 251, 263, 271, 277, 307, 311, 347, 367, 433, 563, 571, 593, 601, 613, 641, 647, 677, 733, 823, 857, 977, 1097, 1117, 1217, 1223, 1231, 1291, 1301, 1361, 1427, 1447, 1481, 1483, 1543, 1621, 1693, 1741, 1861, 1901, 1973, 1993, 2063, 2083, 2237, 2287, 2371, 2393, 2441, 2677, 2687, 2693, 2713, 2897, 3083, 3163, 3181, 3253, 3307, 3461, 3527, 3533, 3541, 3617, 3797, 3847, 3923, 4001, 4021, 4051, 4073, 4211, 4441, 4561, 4591, 4597, 4723, 4787, 4793, 4871, 4903, 4987, 5003, 5107, 5393, 5407, 5431, 5437, 5471, 5641, 5821, 6037, 6047, 6263, 6317, 6563, 6703, 6823, 6971, 6977, 6991, 7103, 7187, 7213, 7577, 7643, 7717, 7817, 7867, 7873, 7927, 8081, 8117, 8363, 8461, 8641, 8663, 8747, 8831, 8861, 8887, 8923, 9001, 9181, 9203, 9337, 9391, 9433, 9467, 9533, 9733, 10163, 10267, 10337, 10457, 10903, 10987, 11113, 11171, 11273, 11311, 11437, 11483, 11497, 11777, 11833, 11981, 12043, 12157, 12197, 12451, 12547, 12613, 12653, 12953, 13037, 13103, 13121, 13171, 13411, 13451, 13613, 13681, 13691, 13723, 13873, 13907, 14143, 14153, 14243, 14551, 14627, 14717, 14731, 14747, 14753, 14923, 15187, 15193, 15271, 15601, 15727, 15733, 15767, 15791, 15803, 15817, 15901, 16057, 16063, 16091, 16097, 16223, 16267, 16481, 16693, 16741, 16981, 16987, 17021, 17041, 17093, 17321, 17483, 17573, 17707, 17903, 17923, 17981, 18121, 18143, 18743, 18787, 18913, 19081, 19267, 19381, 19421, 19457, 19477, 19501, 19681, 19813, 19913, 19991, 20023, 20177, 20341, 20543, 20873, 21017, 21101, 21221, 21277, 21481, 21523, 21557, 21767, 21991, 22123, 22147, 22153, 22271, 22391, 22447, 22567, 22721, 22853, 22901, 22937, 23623, 23663, 23747, 23911, 24023, 24071, 24373, 24527, 24671, 24841, 24917, 25183, 25457, 25583, 25633, 25913, 25997, 26113, 26177, 26261, 26393, 26417, 26431, 26627, 26681, 26711, 26723, 26947, 27011, 27277, 27431]

theorem lok : listOK 2528 2509 L = true := by decide +kernel

theorem hl : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ 2509 → p ∈ L := listOK_spec _ _ _ lok

theorem hpok : pOKs 2097152 L = true := by decide +kernel

theorem hok : segOK (2097152 + 32) L = true := by decide +kernel

theorem hok2 : segOK 4194368 L = true := by decide +kernel

def Am : ℕ := amask 2097152 L

def Pb : ℕ := segBits 0 4194368 L

def Sm : ℕ := orL Am Bs &&& (Pb >>> 9)

def Tm : ℕ := orL Sm Bs

theorem hBs : Bs.all (fun b => decide (b < 2097152) && Am.testBit b) = true := by decide +kernel

theorem hchk : ((((4 ^ (1048576 - 7) - 1) / 3) <<< 15) &&& (Tm ^^^ (2 ^ 2097152 - 1)) == 0) = true := by decide +kernel

end A230F

open OMA.S_oeis_a230219 A230 in
theorem A230.extract (Am Pb : ℕ) (Bs : List ℕ)
    (hA : ∀ i, i < 2097152 → Am.testBit i = true → InA230217 i)
    (hP : ∀ x, x < 4194368 → Pb.testBit x = true → x.Prime) (n : ℕ) (hn : n < 1048576)
    (hT : (orL (orL Am Bs &&& (Pb >>> 9)) Bs).testBit (2 * n + 1) = true) :
    ∃ a b c, a < 2097152 ∧ InA230217 a ∧ b ∈ Bs ∧ c ∈ Bs ∧ (a + b + 9).Prime ∧
      a + b + c = 2 * n + 1 := by
  have hy := orL_testBit (orL Am Bs &&& (Pb >>> 9)) (2 * n + 1) Bs hT
  obtain ⟨c, hc, hc1, hS⟩ := hy
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hS
  obtain ⟨hO, hP0⟩ := hS
  have hz := orL_testBit Am (2 * n + 1 - c) Bs hO
  obtain ⟨b, hb, hb1, ha⟩ := hz
  have hpr : (2 * n + 1 - c + 9).Prime := by
    rw [Nat.add_comm]; exact hP _ (by omega) hP0
  refine ⟨2 * n + 1 - c - b, b, c, by omega, hA _ (by omega) ha, hb, hc, ?_, by omega⟩
  rw [show 2 * n + 1 - c - b + b = 2 * n + 1 - c by omega]; exact hpr

open Finset OMA.S_oeis_a230219 A230 in
open scoped Pointwise in
theorem A230.memAdd (A : Finset ℕ) (P : ℕ → Prop) {inst : DecidablePred P} (a b c m : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hp : P (a + b)) (he : a + b + c = m) :
    m ∈ (@Finset.filter ℕ P inst (A + A)) + A :=
  Finset.mem_add.2 ⟨a + b, Finset.mem_filter.2 ⟨Finset.mem_add.2 ⟨a, ha, b, hb, rfl⟩, hp⟩, c, hc, he⟩

open Finset OMA.S_oeis_a230219 A230 SegPi in
open scoped Classical Pointwise in
theorem A230.cover (W : ℕ) (hW : W = 2097152) (Am Pb : ℕ) (Bs : List ℕ)
    (hA : ∀ i, i < 2097152 → Am.testBit i = true → InA230217 i)
    (hB : ∀ b ∈ Bs, b < 2097152 ∧ Am.testBit b = true)
    (hP : ∀ x, x < 4194368 → Pb.testBit x = true → x.Prime)
    (hT : ∀ n, 6 < n → n < 1048576 → (orL (orL Am Bs &&& (Pb >>> 9)) Bs).testBit (2 * n + 1) = true) :
    OMA.R_oeis_a230219_R1.H1 := by
  refine ⟨(Finset.range W).filter (fun p => InA230217 p), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨by rw [hW] at hp; norm_num; exact hp.1, hp.2⟩
  · intro n h6 hn
    have hn' : n < 1048576 := by norm_num at hn; exact hn
    have hmem : ∀ x, x < 2097152 → InA230217 x →
        x ∈ (Finset.range W).filter (fun p => InA230217 p) := by
      intro x h1 h2
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h2⟩
    exact Exists.elim (A230.extract Am Pb Bs hA hP n hn' (hT n h6 hn')) fun a hx =>
      Exists.elim hx fun b hx => Exists.elim hx fun c hx =>
        A230.memAdd _ _ a b c _ (hmem a hx.1 hx.2.1)
          (hmem b (hB b hx.2.2.1).1 (hA b (hB b hx.2.2.1).1 (hB b hx.2.2.1).2))
          (hmem c (hB c hx.2.2.2.1).1 (hA c (hB c hx.2.2.2.1).1 (hB c hx.2.2.2.1).2))
          hx.2.2.2.2.1 hx.2.2.2.2.2

open A230F A230 SegPi in
theorem OMA.solution : OMA.R_oeis_a230219_R1.H1 := by
  apply A230.cover 2097152 rfl Am Pb Bs
  · intro i hi hb
    exact amask_spec 2097152 2509 i L hpok hok hl (by norm_num) (by norm_num) hi hb
  · intro b hb
    have := List.all_eq_true.1 hBs b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · intro x hx hb
    unfold Pb at hb
    rw [segBits_testBit 0 4194368 x L hok2 hx (Or.inl rfl), decide_eq_true_eq, zero_add] at hb
    exact (prime_iff L 2509 x hl.1 hl.2 (by omega)).2 hb
  · intro n h6 hn
    have := congrArg (fun z => z.testBit (2 * n + 1)) (beq_iff_eq.1 hchk)
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft, Nat.zero_testBit] at this
    rw [← GB.emask_eq', GB.emask_testBit] at this
    have e1 : 2 * n + 1 ≥ 15 := by omega
    have e2 : ((2 * n + 1 - 15) % 2 = 0 ∧ 2 * n + 1 - 15 < 2 * (1048576 - 7)) := by omega
    have e3 : 2 * n + 1 < 2097152 := by omega
    simp only [e1, e2, e3, decide_true, Bool.true_and, Bool.true_xor] at this
    have h' : Tm.testBit (2 * n + 1) = true := by simpa using this
    unfold Tm Sm at h'
    exact h'
