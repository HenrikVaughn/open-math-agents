import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1

/-!
# Three-Direction Matchings Extend to Hamiltonian Cycles in Hypercubes

Formalization of `opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R1.H1`:
every matching `M` of `Q_d` (`d ≥ 2`) whose edges use at most 3 coordinate directions
extends to a Hamiltonian cycle of `Q_d`.

Proof structure:
1. `cycleOfEquiv`: builds a `SimpleGraph.Walk.IsHamiltonianCycle` from any cyclic
   bijection `c : Fin N ≃ V` (`3 ≤ N`) with adjacent consecutive images.
2. Reflected binary Gray code `gray k : Fin (2 ^ k) ≃ (Fin k → Bool)` for `k ≥ 1`.
3. Fink's (2007) theorem by induction on `d ≥ 2`: every perfect matching of `K(Q_d)`
   completes with a hypercube perfect matching to a Hamiltonian cycle (handles Case 1:
   every `Q_3`-fiber is a perfect matching).
4. Finite `Q_3` properties (every matching extends to a Hamiltonian cycle, and for any
   vertex `u` missed by `M` and opposite-parity `v`, there is a Hamiltonian `u`-`v` path
   through `M`) plus Gray-code fiber stitching (handles Case 2: some `Q_3`-fiber misses a
   vertex).
-/

-- Step opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R1.H1
-- Credit: @rongou

namespace HypercubeThreeDirs

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open scoped Finset Classical

lemma hypercube_adj_iff {d : ℕ} {x y : Fin d → Bool} :
    (hypercube d).Adj x y ↔ hammingDist x y = 1 := by
  simp only [hypercube, SimpleGraph.fromRel_adj, hammingDist_comm]
  constructor
  · rintro ⟨_, h | h⟩ <;> exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

lemma hypercube_adj_iff_exists_unique {d : ℕ} {x y : Fin d → Bool} :
    (hypercube d).Adj x y ↔ ∃! i : Fin d, x i ≠ y i := by
  rw [hypercube_adj_iff, hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have : i ∈ Finset.univ.filter (fun k => x k ≠ y k) := by
        rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    · have : j ∈ Finset.univ.filter (fun k => x k ≠ y k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hi] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => huniq j hj, fun hj => hj ▸ hi⟩

lemma hypercube_adj_update_not {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (hypercube d).Adj x (Function.update x i !(x i)) := by
  rw [hypercube_adj_iff_exists_unique]
  refine ⟨i, by simp, fun j hj => ?_⟩
  by_contra hne
  exact hj (by rw [Function.update_of_ne hne])

def snocB {k : ℕ} (x : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) x b

@[simp] lemma snocB_last {k : ℕ} (x : Fin k → Bool) (b : Bool) :
    snocB x b (Fin.last k) = b := by
  simp [snocB]

@[simp] lemma snocB_castSucc {k : ℕ} (x : Fin k → Bool) (b : Bool) (i : Fin k) :
    snocB x b i.castSucc = x i := by
  simp [snocB]

lemma snocB_injective {k : ℕ} {x1 x2 : Fin k → Bool} {b1 b2 : Bool}
    (h : snocB x1 b1 = snocB x2 b2) : x1 = x2 ∧ b1 = b2 := by
  refine ⟨funext (fun i => ?_), ?_⟩
  · have := congrFun h i.castSucc; simpa using this
  · have := congrFun h (Fin.last k); simpa using this

lemma hypercube_adj_snocB_same {k : ℕ} {x y : Fin k → Bool} (b : Bool)
    (h : (hypercube k).Adj x y) :
    (hypercube (k + 1)).Adj (snocB x b) (snocB y b) := by
  rw [hypercube_adj_iff_exists_unique] at h ⊢
  obtain ⟨i, hi, huniq⟩ := h
  refine ⟨i.castSucc, by simpa using hi, fun j hj => ?_⟩
  refine Fin.lastCases ?_ (fun m => ?_) j hj
  · simp
  · intro hm
    simp only [snocB_castSucc] at hm
    exact congrArg Fin.castSucc (huniq m hm)

lemma hypercube_adj_snocB_flip {k : ℕ} (x : Fin k → Bool) {b1 b2 : Bool} (hb : b1 ≠ b2) :
    (hypercube (k + 1)).Adj (snocB x b1) (snocB x b2) := by
  rw [hypercube_adj_iff_exists_unique]
  refine ⟨Fin.last k, by simpa using hb, fun j hj => ?_⟩
  refine Fin.lastCases (fun _ => rfl) (fun m hm => ?_) j hj
  simp at hm

def isoOfEquiv {d1 d2 : ℕ} (e : Fin d1 ≃ Fin d2) :
    SimpleGraph.Iso (hypercube d1) (hypercube d2) where
  toEquiv := Equiv.piCongrLeft' (fun _ => Bool) e
  map_rel_iff' := by
    intro x y
    simp only [hypercube_adj_iff_exists_unique, Equiv.piCongrLeft'_apply]
    constructor
    · rintro ⟨j, hj, huniq⟩
      refine ⟨e.symm j, hj, fun i hi => ?_⟩
      have heq : e i = j := huniq (e i) (by simpa using hi)
      rw [← heq, e.symm_apply_apply]
    · rintro ⟨i, hi, huniq⟩
      refine ⟨e i, by simpa using hi, fun j hj => ?_⟩
      have heq : e.symm j = i := huniq (e.symm j) hj
      rw [← heq, e.apply_symm_apply]

def isoXor {d : ℕ} (a : Fin d → Bool) :
    SimpleGraph.Iso (hypercube d) (hypercube d) where
  toEquiv := {
    toFun := fun x i => xor (x i) (a i)
    invFun := fun x i => xor (x i) (a i)
    left_inv := fun x => by funext i; dsimp only; cases x i <;> cases a i <;> rfl
    right_inv := fun x => by funext i; dsimp only; cases x i <;> cases a i <;> rfl
  }
  map_rel_iff' := by
    intro x y
    simp only [hypercube_adj_iff_exists_unique, Equiv.coe_fn_mk]
    have hiff : ∀ i : Fin d, (xor (x i) (a i) ≠ xor (y i) (a i)) ↔ (x i ≠ y i) := by
      intro i; cases x i <;> cases y i <;> cases a i <;> decide
    simp only [hiff]

lemma walk_tail_support {V : Type*} {G : SimpleGraph V} {a : V}
    (q : G.Walk a a) (hq : q ≠ SimpleGraph.Walk.nil) :
    q.tail.support = q.support.tail := by
  cases q with
  | nil => exact absurd rfl hq
  | cons _ r => simp

lemma walk_length_ne_zero {V : Type*} {G : SimpleGraph V} {a : V}
    (q : G.Walk a a) (hq : q ≠ SimpleGraph.Walk.nil) :
    q.length ≠ 0 := by
  cases q with
  | nil => exact absurd rfl hq
  | cons _ _ => simp

lemma transport_ham_cycle {V1 V2 : Type*} [DecidableEq V1] [DecidableEq V2]
    {G1 : SimpleGraph V1} {G2 : SimpleGraph V2} (e : SimpleGraph.Iso G1 G2)
    {a : V1} {p : G1.Walk a a} (hp : p.IsHamiltonianCycle) :
    ∃ (p2 : G2.Walk (e a) (e a)), p2.IsHamiltonianCycle ∧
      p2.edges = p.edges.map (Sym2.map e) := by
  let p2 : G2.Walk (e a) (e a) := p.map e.toHom
  refine ⟨p2, ?_, SimpleGraph.Walk.edges_map e.toHom p⟩
  have hne : p2 ≠ SimpleGraph.Walk.nil := by
    intro h
    have hlen : p2.length = 0 := by rw [h]; rfl
    rw [SimpleGraph.Walk.length_map] at hlen
    exact walk_length_ne_zero p hp.toIsCycle.ne_nil hlen
  have hedges_nodup : p2.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_map]
    exact hp.toIsCycle.edges_nodup.map (Sym2.map.injective e.injective)
  have hsupp_tail : p2.support.tail = p.support.tail.map e := by
    dsimp [p2]
    rw [SimpleGraph.Walk.support_map, List.map_tail]
    rfl
  have hsupp_nodup : p2.support.tail.Nodup := by
    rw [hsupp_tail]
    exact hp.toIsCycle.support_nodup.map e.injective
  have hcyc : p2.IsCycle := ⟨⟨⟨hedges_nodup⟩, hne⟩, hsupp_nodup⟩
  refine ⟨hcyc, fun v => ?_⟩
  rw [walk_tail_support p2 hne, hsupp_tail]
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  rw [hv, List.count_map_of_injective _ _ e.injective, ← walk_tail_support p hp.toIsCycle.ne_nil]
  exact hp.isHamiltonian_tail (e.symm v)

-- General builder: cyclic bijection c : Fin N ≃ V (N ≥ 3) -> Hamiltonian cycle
section CycleOfEquiv

variable {V : Type*} {G : SimpleGraph V}
variable {N : ℕ} [NeZero N]

lemma fin_ofNat_add (a b : ℕ) :
    Fin.ofNat N (a + b) = Fin.ofNat N a + Fin.ofNat N b := by
  apply Fin.ext
  change (a + b) % N = ((a % N) + (b % N)) % N
  exact Nat.add_mod a b N

lemma fin_ofNat_zero : Fin.ofNat N 0 = 0 := by
  apply Fin.ext; change 0 % N = 0; simp

lemma fin_ofNat_one : Fin.ofNat N 1 = 1 := by
  apply Fin.ext
  have h1 : (1 : Fin N).1 = 1 % N := rfl
  exact h1.symm

lemma fin_ofNat_self : Fin.ofNat N N = 0 := by
  apply Fin.ext; change N % N = 0; exact Nat.mod_self N

lemma fin_ofNat_val (i : Fin N) : Fin.ofNat N i.1 = i := by
  apply Fin.ext; change i.1 % N = i.1; exact Nat.mod_eq_of_lt i.2

def walkStep (c : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (c i) (c (i + 1))) :
    ∀ (k : ℕ) (s : Fin N), G.Walk (c s) (c (s + Fin.ofNat N k))
  | 0, s => SimpleGraph.Walk.nil.copy rfl (by rw [fin_ofNat_zero, add_zero])
  | k + 1, s =>
    (SimpleGraph.Walk.cons (hadj s) (walkStep c hadj k (s + 1))).copy rfl (by
      congr 1
      rw [fin_ofNat_add, fin_ofNat_one]
      abel)

lemma walkStep_support (c : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (c i) (c (i + 1))) :
    ∀ (k : ℕ) (s : Fin N),
      (walkStep c hadj k s).support =
        (List.range (k + 1)).map (fun j : ℕ => c (s + Fin.ofNat N j))
  | 0, s => by
    simp [walkStep]
  | k + 1, s => by
    dsimp [walkStep]
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      walkStep_support c hadj k (s + 1)]
    symm
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.cons.injEq]
    refine ⟨by simp, List.map_congr_left (fun j _ => ?_)⟩
    dsimp [Function.comp]
    congr 1
    change s + Fin.ofNat N (j + 1) = s + 1 + Fin.ofNat N j
    rw [fin_ofNat_add, fin_ofNat_one]
    abel

lemma walkStep_edges (c : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (c i) (c (i + 1))) :
    ∀ (k : ℕ) (s : Fin N),
      (walkStep c hadj k s).edges =
        (List.range k).map
          (fun j : ℕ => s(c (s + Fin.ofNat N j), c (s + Fin.ofNat N (j + 1))))
  | 0, s => by
    simp [walkStep]
  | k + 1, s => by
    dsimp [walkStep]
    rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
      walkStep_edges c hadj k (s + 1)]
    symm
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.cons.injEq]
    refine ⟨?_, List.map_congr_left (fun j _ => ?_)⟩
    · change s(c (s + Fin.ofNat N 0), c (s + Fin.ofNat N (0 + 1))) = s(c s, c (s + 1))
      rw [fin_ofNat_zero, add_zero, zero_add, fin_ofNat_one]
    · dsimp [Function.comp]
      congr 1 <;> congr 1
      · change s + Fin.ofNat N (j + 1) = s + 1 + Fin.ofNat N j
        rw [fin_ofNat_add, fin_ofNat_one]; abel
      · change s + Fin.ofNat N (j + 1 + 1) = s + 1 + Fin.ofNat N (j + 1)
        rw [fin_ofNat_add, fin_ofNat_one]; abel

lemma cycleOfEquiv [DecidableEq V] (hN : 3 ≤ N) (c : Fin N ≃ V)
    (hadj : ∀ i : Fin N, G.Adj (c i) (c (i + 1))) :
    ∃ p : G.Walk (c 0) (c 0), p.IsHamiltonianCycle ∧
      ∀ i : Fin N, s(c i, c (i + 1)) ∈ p.edges := by
  have hcastN : (0 : Fin N) + Fin.ofNat N N = 0 := by rw [zero_add, fin_ofNat_self]
  let p : G.Walk (c 0) (c 0) := (walkStep c hadj N 0).copy rfl (congrArg c hcastN)
  have hpsupp : p.support = (List.range (N + 1)).map (fun j : ℕ => c (Fin.ofNat N j)) := by
    dsimp [p]
    rw [SimpleGraph.Walk.support_copy, walkStep_support]
    simp
  have hpedges : p.edges =
      (List.range N).map (fun j : ℕ => s(c (Fin.ofNat N j), c (Fin.ofNat N (j + 1)))) := by
    dsimp [p]
    rw [SimpleGraph.Walk.edges_copy, walkStep_edges]
    simp
  have hne : p ≠ SimpleGraph.Walk.nil := by
    intro h
    have hlen : p.edges.length = 0 := by rw [h]; rfl
    rw [hpedges, List.length_map, List.length_range] at hlen
    omega
  have hcast_inj : ∀ {j1 j2 : ℕ}, j1 < N → j2 < N →
      Fin.ofNat N j1 = Fin.ofNat N j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have hv := congrArg Fin.val heq
    change j1 % N = j2 % N at hv
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  have hedges_nodup : p.edges.Nodup := by
    rw [hpedges, List.nodup_map_iff_inj_on List.nodup_range]
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    have hsym := Sym2.eq_iff.mp heq
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hcast_inj hj1 hj2 (c.injective h1)
    · exfalso
      have ha : Fin.ofNat N j1 = Fin.ofNat N (j2 + 1) := c.injective h1
      have hb : Fin.ofNat N (j1 + 1) = Fin.ofNat N j2 := c.injective h2
      have hsum : Fin.ofNat N (j2 + 2) = Fin.ofNat N j2 := by
        calc
          Fin.ofNat N (j2 + 2) = Fin.ofNat N (j2 + 1) + 1 := by
            rw [show j2 + 2 = (j2 + 1) + 1 by omega, fin_ofNat_add, fin_ofNat_one]
          _ = Fin.ofNat N j1 + 1 := by rw [ha]
          _ = Fin.ofNat N (j1 + 1) := by rw [fin_ofNat_add, fin_ofNat_one]
          _ = Fin.ofNat N j2 := hb
      have h2zero : Fin.ofNat N 2 = 0 := by
        have : Fin.ofNat N j2 + Fin.ofNat N 2 = Fin.ofNat N j2 + 0 := by
          rw [← fin_ofNat_add, hsum, add_zero]
        exact add_left_cancel this
      have hv := congrArg Fin.val h2zero
      change 2 % N = 0 at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have htail_eq : p.support.tail =
      (List.range N).map (fun j : ℕ => c (Fin.ofNat N (j + 1))) := by
    rw [hpsupp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have hsupp_nodup : p.support.tail.Nodup := by
    rw [htail_eq, List.nodup_map_iff_inj_on List.nodup_range]
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    have hc : Fin.ofNat N (j1 + 1) = Fin.ofNat N (j2 + 1) := c.injective heq
    rw [fin_ofNat_add, fin_ofNat_add] at hc
    exact hcast_inj hj1 hj2 (add_right_cancel hc)
  have hcyc : p.IsCycle := ⟨⟨⟨hedges_nodup⟩, hne⟩, hsupp_nodup⟩
  refine ⟨p, ⟨hcyc, fun v => ?_⟩, fun i => ?_⟩
  · rw [walk_tail_support p hne, List.count_eq_one_of_mem hsupp_nodup]
    rw [htail_eq, List.mem_map]
    let i : Fin N := c.symm v - 1
    refine ⟨i.1, List.mem_range.mpr i.2, ?_⟩
    have hi : Fin.ofNat N (i.1 + 1) = c.symm v := by
      rw [fin_ofNat_add, fin_ofNat_val, fin_ofNat_one]
      exact sub_add_cancel _ _
    rw [hi, c.apply_symm_apply]
  · rw [hpedges, List.mem_map]
    refine ⟨i.1, List.mem_range.mpr i.2, ?_⟩
    rw [fin_ofNat_val, fin_ofNat_add, fin_ofNat_val, fin_ofNat_one]

end CycleOfEquiv

-- Base case d = 2: Q_2 is C_4, so one single 4-cycle contains ALL edges of Q_2!
lemma case_d_eq_two (M : (hypercube 2).Subgraph) :
    ∃ (a : Fin 2 → Bool) (p : (hypercube 2).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  let v : Fin 4 → (Fin 2 → Bool) := fun
    | ⟨0, _⟩ => ![false, false]
    | ⟨1, _⟩ => ![true, false]
    | ⟨2, _⟩ => ![true, true]
    | ⟨3, _⟩ => ![false, true]
  let inv : (Fin 2 → Bool) → Fin 4 := fun x =>
    match x 0, x 1 with
    | false, false => 0
    | true, false => 1
    | true, true => 2
    | false, true => 3
  let c : Fin 4 ≃ (Fin 2 → Bool) := {
    toFun := v
    invFun := inv
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun x => by
      funext j
      cases h0 : x 0 <;> cases h1 : x 1 <;> fin_cases j <;> simp [v, inv, h0, h1]
  }
  have hadj : ∀ i : Fin 4, (hypercube 2).Adj (c i) (c (i + 1)) := by
    intro i
    rw [hypercube_adj_iff]
    fin_cases i <;> decide
  obtain ⟨p, hcyc, hedges⟩ := cycleOfEquiv (by decide : 3 ≤ 4) c hadj
  refine ⟨c 0, p, hcyc, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadjM : (hypercube 2).Adj x y := M.adj_sub he
    rw [hypercube_adj_iff] at hadjM
    have hx : x = c (c.symm x) := (c.apply_symm_apply x).symm
    have hy : y = c (c.symm y) := (c.apply_symm_apply y).symm
    rw [hx, hy] at hadjM ⊢
    generalize c.symm x = i at hadjM ⊢
    generalize c.symm y = j at hadjM ⊢
    have hedges' : ∀ a b : Fin 4, b = a + 1 ∨ a = b + 1 → s(c a, c b) ∈ p.edges := by
      rintro a b (rfl | rfl)
      · exact hedges a
      · simpa [Sym2.eq_swap] using hedges b
    have hcase : j = i + 1 ∨ i = j + 1 := by
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hadjM (by decide)
    exact hedges' i j hcase

-- Reflected binary Gray code on Q_k for all k ≥ 1
def grayFun : ∀ (k : ℕ), 1 ≤ k → Fin (2 ^ k) → (Fin k → Bool)
  | 0, h => absurd h (by omega)
  | 1, _ => fun i _ => decide (i.1 = 1)
  | k + 2, _ => fun i =>
      let m := 2 ^ (k + 1)
      have hpow : 2 ^ (k + 2) = 2 * m := by dsimp [m]; ring
      if h : i.1 < m then snocB (grayFun (k + 1) (by omega) ⟨i.1, h⟩) false
      else snocB (grayFun (k + 1) (by omega) ⟨2 * m - 1 - i.1, by omega⟩) true

lemma grayFun_injective : ∀ (k : ℕ) (hk : 1 ≤ k), Function.Injective (grayFun k hk)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    intro i j heq
    have h0 := congrFun heq 0
    fin_cases i <;> fin_cases j <;> simp_all [grayFun]
  | k + 2, _ => by
    intro i j heq
    let m := 2 ^ (k + 1)
    have hpow : 2 ^ (k + 2) = 2 * m := by dsimp [m]; ring
    have ih := grayFun_injective (k + 1) (by omega)
    dsimp only [grayFun] at heq
    split_ifs at heq with hi hj hj
    · obtain ⟨h1, _⟩ := snocB_injective heq
      have hfin := ih h1
      have hv : i.1 = j.1 := congrArg (fun x : Fin m => x.1) hfin
      exact Fin.ext hv
    · obtain ⟨_, h2⟩ := snocB_injective heq
      exact absurd h2 (by decide)
    · obtain ⟨_, h2⟩ := snocB_injective heq
      exact absurd h2 (by decide)
    · obtain ⟨h1, _⟩ := snocB_injective heq
      have hfin := ih h1
      have hv : 2 * m - 1 - i.1 = 2 * m - 1 - j.1 := congrArg (fun x : Fin m => x.1) hfin
      exact Fin.ext (by omega)

noncomputable def gray (k : ℕ) (hk : 1 ≤ k) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (grayFun k hk)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨grayFun_injective k hk, by simp⟩)

lemma gray_adj : ∀ (k : ℕ) (hk : 1 ≤ k) (r : Fin (2 ^ k)),
    (hypercube k).Adj (gray k hk r) (gray k hk (r + 1))
  | 0, h, _ => absurd h (by omega)
  | 1, _, r => by
    change (hypercube 1).Adj (grayFun 1 (le_refl 1) r) (grayFun 1 (le_refl 1) (r + 1))
    rw [hypercube_adj_iff]
    fin_cases r <;> decide
  | k + 2, _, r => by
    let m := 2 ^ (k + 1)
    have hm_ge2 : 2 ≤ m := by
      dsimp [m]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (k + 2) = 2 * m := by dsimp [m]; ring
    have ih := gray_adj (k + 1) (by omega)
    have h1lt : 1 < 2 ^ (k + 2) := by omega
    have hr_val : (r + 1).1 = (r.1 + 1) % (2 ^ (k + 2)) := by
      have : (1 : Fin (2 ^ (k + 2))).1 = 1 := Nat.mod_eq_of_lt h1lt
      change (r.1 + (1 : Fin (2 ^ (k + 2))).1) % 2 ^ (k + 2) = _
      rw [this]
    have h1m : (1 : Fin m).1 = 1 := Nat.mod_eq_of_lt (lt_of_lt_of_le Nat.one_lt_two hm_ge2)
    change (hypercube (k + 2)).Adj (grayFun (k + 2) (by omega) r)
      (grayFun (k + 2) (by omega) (r + 1))
    dsimp only [grayFun]
    by_cases h1 : r.1 + 1 < m
    · have hlt1 : r.1 < m := by omega
      have hr1 : (r + 1).1 = r.1 + 1 := by rw [hr_val, Nat.mod_eq_of_lt (by omega)]
      have hlt2 : (r + 1).1 < m := by omega
      rw [dif_pos hlt1, dif_pos hlt2]
      have hstep : (⟨(r + 1).1, hlt2⟩ : Fin m) = (⟨r.1, hlt1⟩ : Fin m) + 1 := by
        apply Fin.ext
        change (r + 1).1 = (r.1 + (1 : Fin m).1) % m
        rw [h1m, hr1, Nat.mod_eq_of_lt h1]
      rw [hstep]
      exact hypercube_adj_snocB_same false (ih ⟨r.1, hlt1⟩)
    · by_cases h2 : r.1 + 1 = m
      · have hlt1 : r.1 < m := by omega
        have hr1 : (r + 1).1 = m := by rw [hr_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hge2 : ¬ (r + 1).1 < m := by omega
        rw [dif_pos hlt1, dif_neg hge2]
        have heq : (⟨2 * m - 1 - (r + 1).1, by omega⟩ : Fin m) = ⟨r.1, hlt1⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [heq]
        exact hypercube_adj_snocB_flip _ (by decide)
      · by_cases h3 : r.1 + 1 < 2 * m
        · have hge1 : ¬ r.1 < m := by omega
          have hr1 : (r + 1).1 = r.1 + 1 := by rw [hr_val, Nat.mod_eq_of_lt (by omega)]
          have hge2 : ¬ (r + 1).1 < m := by omega
          rw [dif_neg hge1, dif_neg hge2]
          let j : Fin m := ⟨2 * m - 1 - (r + 1).1, by omega⟩
          have hj1 : (⟨2 * m - 1 - r.1, by omega⟩ : Fin m) = j + 1 := by
            apply Fin.ext
            change 2 * m - 1 - r.1 = (2 * m - 1 - (r + 1).1 + (1 : Fin m).1) % m
            rw [h1m, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hj1]
          exact (hypercube_adj_snocB_same true (ih j)).symm
        · have hlast : r.1 = 2 * m - 1 := by omega
          have hge1 : ¬ r.1 < m := by omega
          have hr1 : (r + 1).1 = 0 := by
            rw [hr_val, show r.1 + 1 = 2 ^ (k + 2) by omega, Nat.mod_self]
          have hlt2 : (r + 1).1 < m := by omega
          rw [dif_neg hge1, dif_pos hlt2]
          have heq : (⟨2 * m - 1 - r.1, by omega⟩ : Fin m) = ⟨(r + 1).1, hlt2⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq]
          exact hypercube_adj_snocB_flip _ (by decide)

-- ============================================================================
-- Stage 2: Fink's (2007) theorem for perfect matchings of K(Q_d) (d ≥ 2)
-- ============================================================================

def IsFpfInv {V : Type*} (f : V → V) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x)

def invGraph {V : Type*} (f g : V → V) (hf : IsFpfInv f) (hg : IsFpfInv g) : SimpleGraph V where
  Adj x y := y = f x ∨ y = g x
  symm := ⟨by
    rintro x y (rfl | rfl)
    · left; exact (hf.1 x).symm
    · right; exact (hg.1 x).symm⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact hf.2 x h.symm
    · exact hg.2 x h.symm⟩

lemma even_card_of_fpfInv {V : Type*} [Fintype V] {f : V → V} (hf : IsFpfInv f) :
    Even (Fintype.card V) := by
  have hsub : ∀ (n : ℕ) (S : Finset V), S.card = n → (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSc hcl
      by_cases hempty : S = ∅
      · rw [hempty, Finset.card_empty]; exact Even.zero
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hfx : f x ∈ S := hcl x hx
        have hne : f x ≠ x := hf.2 x
        let S' := (S.erase x).erase (f x)
        have hS'card : S'.card + 2 = S.card := by
          have h1 : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
          have h2 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem h1
          have h3 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
          have hge2 : 2 ≤ S.card := by
            have hsub2 : ({x, f x} : Finset V) ⊆ S := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption
            exact (Finset.card_pair (Ne.symm hne)) ▸ Finset.card_le_card hsub2
          omega
        have hcl' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl y hy2.2⟩⟩
          · intro h; exact hy2.1 (by have := congrArg f h; rw [hf.1, hf.1] at this; exact this)
          · intro h; exact hy1.1 (by have := congrArg f h; rw [hf.1] at this; exact this)
        have hev := ih S'.card (by omega) S' rfl hcl'
        rcases hev with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        omega
  simpa using hsub (Fintype.card V) Finset.univ rfl (fun _ _ => Finset.mem_univ _)

lemma exists_fpfInv_of_even_card {V : Type*} [Fintype V]
    (hev : Even (Fintype.card V)) : ∃ f : V → V, IsFpfInv f := by
  rcases hev with ⟨k, hk⟩
  have hcard : Fintype.card V = 2 * k := by omega
  let e : V ≃ Fin (2 * k) := (Fintype.equivFin V).trans (finCongr hcard)
  let sw : Fin (2 * k) → Fin (2 * k) := fun i =>
    if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hsw_inv : ∀ i : Fin (2 * k), sw (sw i) = i := by
    intro i
    dsimp [sw]
    split_ifs with h1 h2 h3
    · exfalso; dsimp only at h2; omega
    · apply Fin.ext; dsimp only; omega
    · apply Fin.ext; dsimp only; omega
    · exfalso; dsimp only at h3; omega
  have hsw_ne : ∀ i : Fin (2 * k), sw i ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp [sw] at hv
    split_ifs at hv <;> (dsimp only at hv; omega)
  refine ⟨fun x => e.symm (sw (e x)), fun x => ?_, fun x hx => ?_⟩
  · simp [hsw_inv]
  · exact hsw_ne (e x) (e.symm.injective (by simpa using hx))

lemma comp_iterate_ne_f {V : Type*} {f g : V → V} (hf : IsFpfInv f) (hg : IsFpfInv g) :
    ∀ (r : ℕ) (a : V), (g ∘ f)^[r] a ≠ f a := by
  let h : V → V := g ∘ f
  let hi : V → V := f ∘ g
  have h_hi : ∀ x, hi (h x) = x := fun x => by dsimp [h, hi]; rw [hg.1, hf.1]
  have hi_h : ∀ x, h (hi x) = x := fun x => by dsimp [h, hi]; rw [hf.1, hg.1]
  have hhi_iter : ∀ (m : ℕ) (x : V), hi^[m] (h^[m] x) = x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h_hi, ih]
  have hf_conj : ∀ (m : ℕ) (x : V), f (h^[m] x) = hi^[m] (f x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
      dsimp [h, hi]
  intro r a heq
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : h^[t] (h^[t] a) = f a := by rwa [← Function.iterate_add_apply]
    have h2 : f (h^[t] a) = h^[t] a := by
      calc
        f (h^[t] a) = hi^[t] (f a) := hf_conj t a
        _ = hi^[t] (h^[t] (h^[t] a)) := by rw [h1]
        _ = h^[t] a := hhi_iter t (h^[t] a)
    exact hf.2 (h^[t] a) h2
  · have h1 : h^[t] (h (h^[t] a)) = f a := by
      calc
        h^[t] (h (h^[t] a)) = h^[t] (h^[t + 1] a) := by rw [Function.iterate_succ_apply']
        _ = h^[t + (t + 1)] a := by rw [← Function.iterate_add_apply]
        _ = h^[2 * t + 1] a := by rw [show t + (t + 1) = 2 * t + 1 by omega]
        _ = f a := heq
    have h2 : g (f (h^[t] a)) = f (h^[t] a) := by
      calc
        g (f (h^[t] a)) = h (h^[t] a) := rfl
        _ = hi^[t] (h^[t] (h (h^[t] a))) := (hhi_iter t _).symm
        _ = hi^[t] (f a) := by rw [h1]
        _ = f (h^[t] a) := (hf_conj t a).symm
    exact hg.2 (f (h^[t] a)) h2

lemma fpfInv_cycle_of_connected {d : ℕ} (hd : 2 ≤ d)
    (f g : (Fin d → Bool) → (Fin d → Bool))
    (hf : IsFpfInv f) (hg : IsFpfInv g)
    (hf_adj : ∀ x, (hypercube d).Adj x (f x))
    (hg_adj : ∀ x, (hypercube d).Adj x (g x))
    (hconn : (invGraph f g hf hg).Connected) :
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
      ∀ x : Fin d → Bool, s(x, f x) ∈ p.edges := by
  let V := Fin d → Bool
  let h : V → V := g ∘ f
  let hi : V → V := f ∘ g
  have h_inj : Function.Injective h := fun x y hxy => by
    have := congrArg hi hxy
    dsimp [h, hi] at this
    rwa [hg.1, hf.1, hg.1, hf.1] at this
  let a : V := fun _ => false
  have hex_per : ∃ T : ℕ, 0 < T ∧ h^[T] a = a := by
    let F : Fin (Fintype.card V + 1) → V := fun i => h^[i.1] a
    have hnot : ¬ Function.Injective F := by
      intro hinj
      have hle := Fintype.card_le_of_injective F hinj
      simp at hle
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    refine ⟨j.1 - i.1, by omega, ?_⟩
    have heq : h^[i.1] (h^[j.1 - i.1] a) = h^[i.1] a := by
      rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]
      exact hij.symm
    exact h_inj.iterate i.1 heq
  let T : ℕ := Nat.find hex_per
  have hT_pos : 0 < T := (Nat.find_spec hex_per).1
  have hT_eq : h^[T] a = a := (Nat.find_spec hex_per).2
  have hT_min : ∀ k : ℕ, 0 < k → k < T → h^[k] a ≠ a := fun k hk1 hk2 =>
    fun hka => Nat.find_min hex_per hk2 ⟨hk1, hka⟩
  have h_inj_range : ∀ {i j : ℕ}, i < T → j < T → h^[i] a = h^[j] a → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm (Ne.symm hne) (by omega)
    have hdiff : h^[j - i] a = a := by
      have : h^[i] (h^[j - i] a) = h^[i] a := by
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
        exact heq.symm
      exact h_inj.iterate i this
    exact hT_min (j - i) (by omega) (by omega) hdiff
  let O0 : Finset V := (Finset.range T).image (fun j => h^[j] a)
  let O1 : Finset V := (Finset.range T).image (fun j => f (h^[j] a))
  have hdisj : Disjoint O0 O1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨j, _, hj⟩
    have h1 : h^[j] (h^[i] a) = f a := by
      have hconj : ∀ (m : ℕ) (z : V), h^[m] (f z) = f (hi^[m] z) := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          dsimp [h, hi]; rw [hf.1, hf.1]
      have hhi : ∀ (m : ℕ) (z : V), hi^[m] (h^[m] z) = z := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
          dsimp [h, hi]; rw [hg.1, hf.1]; exact ih z
      calc
        h^[j] (h^[i] a) = h^[j] (f (h^[j] a)) := by rw [← hj]
        _ = f (hi^[j] (h^[j] a)) := hconj j (h^[j] a)
        _ = f a := by rw [hhi j a]
    rw [← Function.iterate_add_apply] at h1
    exact comp_iterate_ne_f hf hg (j + i) a h1
  have hclosed_f : ∀ x ∈ O0 ∪ O1, f x ∈ O0 ∪ O1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨j, hj, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rw [hf.1]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hclosed_g : ∀ x ∈ O0 ∪ O1, g x ∈ O0 ∪ O1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨T - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hstep : h (h^[T - 1] a) = a := by
          rw [← Function.iterate_succ_apply' h, show (T - 1).succ = T by omega, hT_eq]
        dsimp [h] at hstep
        have := congrArg g hstep
        rwa [hg.1] at this
      · refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hstep : h (h^[j - 1] a) = h^[j] a := by
          rw [← Function.iterate_succ_apply' h, show (j - 1).succ = j by omega]
        dsimp [h] at hstep
        have := congrArg g hstep
        rwa [hg.1] at this
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      by_cases hlast : j + 1 = T
      · refine ⟨0, Finset.mem_range.mpr hT_pos, ?_⟩
        change a = h (h^[j] a)
        rw [← Function.iterate_succ_apply' h, show j.succ = T by omega, hT_eq]
      · refine ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Function.iterate_succ_apply']; rfl
  have hunion_all : O0 ∪ O1 = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨w⟩ := hconn a x
    have ha_mem : a ∈ O0 ∪ O1 :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hT_pos, rfl⟩)
    have hwalk : ∀ {u v : V} (q : (invGraph f g hf hg).Walk u v),
        u ∈ O0 ∪ O1 → v ∈ O0 ∪ O1 := by
      intro u v q
      induction q with
      | nil => exact id
      | cons hadj _ ih =>
        intro hu
        apply ih
        rcases hadj with rfl | rfl
        · exact hclosed_f _ hu
        · exact hclosed_g _ hu
    exact hwalk w ha_mem
  have hO0_card : O0.card = T := by
    dsimp [O0]
    rw [Finset.card_image_of_injOn (fun i hi j hj heq =>
      h_inj_range (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq), Finset.card_range]
  have hO1_card : O1.card = T := by
    dsimp [O1]
    rw [Finset.card_image_of_injOn (fun i hi j hj heq =>
      h_inj_range (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
        (by have := congrArg f heq; rwa [hf.1, hf.1] at this)), Finset.card_range]
  have hcard_eq : 2 * T = Fintype.card V := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion_all, Finset.card_univ, hO0_card, hO1_card] at h1
    omega
  have hcardV : Fintype.card V = 2 ^ d := by simp [V]
  have h4le : 4 ≤ 2 * T := by
    have : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have : NeZero (2 * T) := ⟨by omega⟩
  let cfun : Fin (2 * T) → V := fun i =>
    if i.1 % 2 = 0 then h^[i.1 / 2] a else f (h^[i.1 / 2] a)
  have hcfun_inj : Function.Injective cfun := by
    intro i j heq
    dsimp [cfun] at heq
    split_ifs at heq with hi hj hj
    · have hdiv := h_inj_range (by omega) (by omega) heq
      exact Fin.ext (by omega)
    · exfalso
      have h0 : h^[i.1 / 2] a ∈ O0 := Finset.mem_image.mpr ⟨i.1 / 2, Finset.mem_range.mpr (by omega), rfl⟩
      have h1 : f (h^[j.1 / 2] a) ∈ O1 := Finset.mem_image.mpr ⟨j.1 / 2, Finset.mem_range.mpr (by omega), rfl⟩
      rw [← heq] at h1
      exact Finset.disjoint_left.mp hdisj h0 h1
    · exfalso
      have h0 : h^[j.1 / 2] a ∈ O0 := Finset.mem_image.mpr ⟨j.1 / 2, Finset.mem_range.mpr (by omega), rfl⟩
      have h1 : f (h^[i.1 / 2] a) ∈ O1 := Finset.mem_image.mpr ⟨i.1 / 2, Finset.mem_range.mpr (by omega), rfl⟩
      rw [heq] at h1
      exact Finset.disjoint_left.mp hdisj h0 h1
    · have heq' : h^[i.1 / 2] a = h^[j.1 / 2] a := by
        have := congrArg f heq; rwa [hf.1, hf.1] at this
      have hdiv := h_inj_range (by omega) (by omega) heq'
      exact Fin.ext (by omega)
  let c : Fin (2 * T) ≃ V :=
    Equiv.ofBijective cfun ((Fintype.bijective_iff_injective_and_card cfun).mpr ⟨hcfun_inj, by simp [hcard_eq]⟩)
  have h1lt : 1 < 2 * T := by omega
  have hstep_val : ∀ i : Fin (2 * T), (i + 1).1 = (i.1 + 1) % (2 * T) := by
    intro i
    have : (1 : Fin (2 * T)).1 = 1 := Nat.mod_eq_of_lt h1lt
    change (i.1 + (1 : Fin (2 * T)).1) % (2 * T) = _
    rw [this]
  have hadj : ∀ i : Fin (2 * T), (hypercube d).Adj (c i) (c (i + 1)) := by
    intro i
    change (hypercube d).Adj (cfun i) (cfun (i + 1))
    dsimp [cfun]
    by_cases hev : i.1 % 2 = 0
    · have hi1 : (i + 1).1 = i.1 + 1 := by rw [hstep_val, Nat.mod_eq_of_lt (by omega)]
      have hodd : ¬ (i + 1).1 % 2 = 0 := by omega
      rw [if_pos hev, if_neg hodd, show (i + 1).1 / 2 = i.1 / 2 by omega]
      exact hf_adj _
    · rw [if_neg hev]
      by_cases hlast : i.1 + 1 = 2 * T
      · have hi1 : (i + 1).1 = 0 := by rw [hstep_val, hlast, Nat.mod_self]
        rw [if_pos (by omega), show (i + 1).1 / 2 = 0 by omega]
        have hgeq : g (f (h^[i.1 / 2] a)) = a := by
          change h (h^[i.1 / 2] a) = a
          rw [← Function.iterate_succ_apply' h, show (i.1 / 2).succ = T by omega, hT_eq]
        simpa [hgeq] using hg_adj (f (h^[i.1 / 2] a))
      · have hi1 : (i + 1).1 = i.1 + 1 := by rw [hstep_val, Nat.mod_eq_of_lt (by omega)]
        rw [if_pos (by omega), show (i + 1).1 / 2 = i.1 / 2 + 1 by omega]
        have hgeq : g (f (h^[i.1 / 2] a)) = h^[i.1 / 2 + 1] a := by
          rw [Function.iterate_succ_apply']; rfl
        simpa [hgeq] using hg_adj (f (h^[i.1 / 2] a))
  obtain ⟨p, hcyc, hedges⟩ := cycleOfEquiv (by omega : 3 ≤ 2 * T) c hadj
  refine ⟨c 0, p, hcyc, fun x => ?_⟩
  let idx := c.symm x
  have hx : c idx = x := c.apply_symm_apply x
  by_cases hev : idx.1 % 2 = 0
  · have hi1 : (idx + 1).1 = idx.1 + 1 := by rw [hstep_val, Nat.mod_eq_of_lt (by omega)]
    have hc1 : c (idx + 1) = f (c idx) := by
      change cfun (idx + 1) = f (cfun idx)
      dsimp [cfun]
      rw [if_pos hev, if_neg (by omega), show (idx + 1).1 / 2 = idx.1 / 2 by omega]
    rw [← hx, ← hc1]
    exact hedges idx
  · let prev : Fin (2 * T) := ⟨idx.1 - 1, by omega⟩
    have hprev1 : prev + 1 = idx := by
      apply Fin.ext
      rw [hstep_val]
      dsimp [prev]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hprev_ev : prev.1 % 2 = 0 := by dsimp [prev]; omega
    have hc_prev : c prev = f x := by
      rw [← hx]
      change cfun prev = f (cfun idx)
      dsimp [cfun]
      rw [if_pos hprev_ev, if_neg hev, hf.1]
      congr 1; dsimp [prev]; omega
    have hedge := hedges prev
    rw [hprev1, hc_prev, hx] at hedge
    simpa [Sym2.eq_swap] using hedge

lemma fink_base_two (f : (Fin 2 → Bool) → (Fin 2 → Bool)) (hf : IsFpfInv f) :
    ∃ (g : (Fin 2 → Bool) → (Fin 2 → Bool)) (hg : IsFpfInv g),
      (∀ x, (hypercube 2).Adj x (g x)) ∧ (invGraph f g hf hg).Connected := by
  let g0 : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x => Function.update x 0 !(x 0)
  let g1 : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x => Function.update x 1 !(x 1)
  have hg0 : IsFpfInv g0 := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · funext i; fin_cases i <;> simp [g0]
    · have := congrFun hx 0; simp [g0] at this
  have hg1 : IsFpfInv g1 := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · funext i; fin_cases i <;> simp [g1]
    · have := congrFun hx 1; simp [g1] at this
  let z0 : Fin 2 → Bool := ![false, false]
  let z1 : Fin 2 → Bool := ![true, false]
  let z2 : Fin 2 → Bool := ![false, true]
  let z3 : Fin 2 → Bool := ![true, true]
  have hall : ∀ x : Fin 2 → Bool, x = z0 ∨ x = z1 ∨ x = z2 ∨ x = z3 := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext i; fin_cases i <;> simp [z0, h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [z2, h0, h1]
    · right; left; funext i; fin_cases i <;> simp [z1, h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [z3, h0, h1]
  have hfz0 : f z0 = z1 ∨ f z0 = z2 ∨ f z0 = z3 := by
    rcases hall (f z0) with h | h | h | h
    · exact absurd h (hf.2 z0)
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  rcases hfz0 with h1 | h2 | h3
  · refine ⟨g1, hg1, fun x => hypercube_adj_update_not x 1, ?_⟩
    have h01 : (invGraph f g1 hf hg1).Adj z0 z1 := Or.inl h1.symm
    have h02 : (invGraph f g1 hf hg1).Adj z0 z2 := Or.inr (by funext i; fin_cases i <;> rfl)
    have h13 : (invGraph f g1 hf hg1).Adj z1 z3 := Or.inr (by funext i; fin_cases i <;> rfl)
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ x : Fin 2 → Bool, (invGraph f g1 hf hg1).Reachable z0 x := by
      intro x
      rcases hall x with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl z0
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
    exact (hreach u).symm.trans (hreach v)
  · refine ⟨g0, hg0, fun x => hypercube_adj_update_not x 0, ?_⟩
    have h02 : (invGraph f g0 hf hg0).Adj z0 z2 := Or.inl h2.symm
    have h01 : (invGraph f g0 hf hg0).Adj z0 z1 := Or.inr (by funext i; fin_cases i <;> rfl)
    have h23 : (invGraph f g0 hf hg0).Adj z2 z3 := Or.inr (by funext i; fin_cases i <;> rfl)
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ x : Fin 2 → Bool, (invGraph f g0 hf hg0).Reachable z0 x := by
      intro x
      rcases hall x with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl z0
      · exact h01.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
    exact (hreach u).symm.trans (hreach v)
  · refine ⟨g0, hg0, fun x => hypercube_adj_update_not x 0, ?_⟩
    have h03 : (invGraph f g0 hf hg0).Adj z0 z3 := Or.inl h3.symm
    have h01 : (invGraph f g0 hf hg0).Adj z0 z1 := Or.inr (by funext i; fin_cases i <;> rfl)
    have h32 : (invGraph f g0 hf hg0).Adj z3 z2 := Or.inr (by funext i; fin_cases i <;> rfl)
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ x : Fin 2 → Bool, (invGraph f g0 hf hg0).Reachable z0 x := by
      intro x
      rcases hall x with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl z0
      · exact h01.reachable
      · exact h03.reachable.trans h32.reachable
      · exact h03.reachable
    exact (hreach u).symm.trans (hreach v)

lemma fink_step_split {d : ℕ} (hd_pos : 1 ≤ d)
    (ih : ∀ (f0 : (Fin d → Bool) → (Fin d → Bool)) (hf0 : IsFpfInv f0),
      ∃ (g0 : (Fin d → Bool) → (Fin d → Bool)) (hg0 : IsFpfInv g0),
        (∀ x, (hypercube d).Adj x (g0 x)) ∧ (invGraph f0 g0 hf0 hg0).Connected)
    (f : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool)) (hf : IsFpfInv f)
    (hcross : ∃ u : Fin d → Bool, f (snocB u false) (Fin.last d) = true) :
    ∃ (g : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool)) (hg : IsFpfInv g),
      (∀ x, (hypercube (d + 1)).Adj x (g x)) ∧ (invGraph f g hf hg).Connected := by
  let Cross0 : Finset (Fin d → Bool) :=
    Finset.univ.filter (fun u => f (snocB u false) (Fin.last d) = true)
  let Stay0 : Finset (Fin d → Bool) :=
    Finset.univ.filter (fun u => f (snocB u false) (Fin.last d) = false)
  have hsnoc_init : ∀ x : Fin (d + 1) → Bool, snocB (Fin.init x) (x (Fin.last d)) = x := by
    intro x; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
  have hsnoc_eq : ∀ (x : Fin (d + 1) → Bool) (b : Bool),
      x (Fin.last d) = b → snocB (Fin.init x) b = x := by
    intro x b hb; rw [← hb, hsnoc_init]
  have hStay_fpf : IsFpfInv (fun x : Stay0 =>
      (⟨Fin.init (f (snocB x.1 false)), by
        have hx : f (snocB x.1 false) (Fin.last d) = false := (Finset.mem_filter.mp x.2).2
        have hrew : snocB (Fin.init (f (snocB x.1 false))) false = f (snocB x.1 false) :=
          calc
            snocB (Fin.init (f (snocB x.1 false))) false
                = snocB (Fin.init (f (snocB x.1 false))) (f (snocB x.1 false) (Fin.last d)) := by
                  rw [hx]
            _ = f (snocB x.1 false) := hsnoc_init _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hrew, hf.1, snocB_last]⟩ : Stay0)) := by
    constructor
    · intro x
      apply Subtype.ext
      dsimp only
      have hx : f (snocB x.1 false) (Fin.last d) = false := (Finset.mem_filter.mp x.2).2
      have hrew : snocB (Fin.init (f (snocB x.1 false))) false = f (snocB x.1 false) :=
        calc
          snocB (Fin.init (f (snocB x.1 false))) false
              = snocB (Fin.init (f (snocB x.1 false))) (f (snocB x.1 false) (Fin.last d)) := by
                rw [hx]
          _ = f (snocB x.1 false) := hsnoc_init _
      rw [hrew, hf.1]
      funext i; simp [Fin.init]
    · intro x heq
      have hval := congrArg Subtype.val heq
      dsimp only at hval
      have hx : f (snocB x.1 false) (Fin.last d) = false := (Finset.mem_filter.mp x.2).2
      apply hf.2 (snocB x.1 false)
      rw [← hsnoc_init (f (snocB x.1 false)), hx, hval]
  have hStay_even : Even Stay0.card := by
    have := even_card_of_fpfInv hStay_fpf
    simpa [Fintype.card_coe] using this
  have hpart : Cross0.card + Stay0.card = 2 ^ d := by
    have hdisj : Disjoint Cross0 Stay0 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hunion : Cross0 ∪ Stay0 = Finset.univ := by
      ext u; simp only [Cross0, Stay0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases f (snocB u false) (Fin.last d) <;> simp
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hc
    simpa using hc.symm
  have hCross_even : Even Cross0.card := by
    have h2d : Even (2 ^ d) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases h2d with ⟨a, ha⟩
    rcases hStay_even with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  obtain ⟨m0, hm0⟩ := exists_fpfInv_of_even_card (by simpa [Fintype.card_coe] using hCross_even :
    Even (Fintype.card Cross0))
  let f0 : (Fin d → Bool) → (Fin d → Bool) := fun u =>
    if h : u ∈ Cross0 then (m0 ⟨u, h⟩).1 else Fin.init (f (snocB u false))
  have hf0 : IsFpfInv f0 := by
    constructor
    · intro u
      dsimp [f0]
      split_ifs with h1 h2 h3
      · have := hm0.1 ⟨u, h1⟩
        exact congrArg Subtype.val this
      · exact absurd (m0 ⟨u, h1⟩).2 h2
      · exfalso
        have hfalse : f (snocB u false) (Fin.last d) = false := by
          cases hb : f (snocB u false) (Fin.last d)
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb⟩) h1
        have hrew := hsnoc_eq (f (snocB u false)) false hfalse
        have htrue := (Finset.mem_filter.mp h3).2
        rw [hrew, hf.1, snocB_last] at htrue
        exact Bool.false_ne_true htrue
      · have hfalse : f (snocB u false) (Fin.last d) = false := by
          cases hb : f (snocB u false) (Fin.last d)
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb⟩) h1
        have hrew := hsnoc_eq (f (snocB u false)) false hfalse
        rw [hrew, hf.1]
        funext i; simp [Fin.init]
    · intro u heq
      dsimp [f0] at heq
      split_ifs at heq with h1
      · exact hm0.2 ⟨u, h1⟩ (Subtype.ext heq)
      · have hfalse : f (snocB u false) (Fin.last d) = false := by
          cases hb : f (snocB u false) (Fin.last d)
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb⟩) h1
        apply hf.2 (snocB u false)
        rw [← hsnoc_eq (f (snocB u false)) false hfalse, heq]
  obtain ⟨g0, hg0, hg0_adj, hg0_conn⟩ := ih f0 hf0
  -- Define nextCross on Cross0 by following g0, then alternating f0, g0 until hitting Cross0!
  let h0 : (Fin d → Bool) → (Fin d → Bool) := g0 ∘ f0
  let hi0 : (Fin d → Bool) → (Fin d → Bool) := f0 ∘ g0
  have hh0_hi0 : ∀ x, hi0 (h0 x) = x := fun x => by dsimp [h0, hi0]; rw [hg0.1, hf0.1]
  have hhi0_h0 : ∀ x, h0 (hi0 x) = x := fun x => by dsimp [h0, hi0]; rw [hf0.1, hg0.1]
  have hf0_cross : ∀ u : Fin d → Bool, u ∈ Cross0 ↔ f0 u ∈ Cross0 := by
    intro u
    constructor
    · intro hu; dsimp [f0]; rw [dif_pos hu]; exact (m0 ⟨u, hu⟩).2
    · intro hfu
      by_contra hu
      have hfu' : f0 u = Fin.init (f (snocB u false)) := by dsimp [f0]; rw [dif_neg hu]
      rw [hfu'] at hfu
      have hfalse : f (snocB u false) (Fin.last d) = false := by
        cases hb : f (snocB u false) (Fin.last d)
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb⟩) hu
      have hrew := hsnoc_eq (f (snocB u false)) false hfalse
      have htrue := (Finset.mem_filter.mp hfu).2
      rw [hrew, hf.1, snocB_last] at htrue
      exact Bool.false_ne_true htrue
  have hret_exists : ∀ u : Cross0, ∃ k : ℕ, h0^[k] (g0 u.1) ∈ Cross0 := by
    intro u
    -- Show h0-orbit of f0 u.1 is closed under h0, hence finite period T, so h0^[T-1] (g0 u.1) = f0 u.1 ∈ Cross0!
    have h_inj : Function.Injective h0 := fun x y hxy => by
      have := congrArg hi0 hxy; rwa [hh0_hi0, hh0_hi0] at this
    let F : Fin (Fintype.card (Fin d → Bool) + 1) → (Fin d → Bool) := fun i => h0^[i.1] (f0 u.1)
    have hnot : ¬ Function.Injective F := by
      intro hinj; have := Fintype.card_le_of_injective F hinj; simp at this
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    have hper : h0^[j.1 - i.1] (f0 u.1) = f0 u.1 := by
      have : h0^[i.1] (h0^[j.1 - i.1] (f0 u.1)) = h0^[i.1] (f0 u.1) := by
        rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]; exact hij.symm
      exact h_inj.iterate i.1 this
    refine ⟨j.1 - i.1 - 1, ?_⟩
    have hstep : h0^[j.1 - i.1 - 1] (g0 u.1) = f0 u.1 := by
      have hgu : g0 u.1 = h0 (f0 u.1) := by dsimp [h0]; rw [hf0.1]
      rw [hgu, ← Function.iterate_succ_apply, show (j.1 - i.1 - 1).succ = j.1 - i.1 by omega, hper]
    rw [hstep]
    exact (hf0_cross u.1).mp u.2
  let kstar : Cross0 → ℕ := fun u => Nat.find (hret_exists u)
  let nextCross : Cross0 → Cross0 := fun u => ⟨h0^[kstar u] (g0 u.1), Nat.find_spec (hret_exists u)⟩
  have hnext_fpf : IsFpfInv nextCross := by
    have hf0_conj : ∀ (m : ℕ) (x : Fin d → Bool), f0 (h0^[m] x) = hi0^[m] (f0 x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
        dsimp [h0, hi0]
    have hhi0_iter : ∀ (m : ℕ) (x : Fin d → Bool), hi0^[m] (h0^[m] x) = x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hh0_hi0, ih]
    have hg0_conj : ∀ (m : ℕ) (x : Fin d → Bool), g0 (h0^[m] x) = hi0^[m] (g0 x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
        dsimp [h0, hi0]; rw [hg0.1, hg0.1]
    have hback_step : ∀ (k j : ℕ) (u : Cross0), j < k →
        h0^[j] (g0 (h0^[k] (g0 u.1))) = f0 (h0^[k - 1 - j] (g0 u.1)) := by
      intro k j u hjk
      have h1 : g0 (h0^[k] (g0 u.1)) = hi0^[k] u.1 := by rw [hg0_conj, hg0.1]
      rw [h1]
      have h2 : h0^[j] (hi0^[k] u.1) = hi0^[k - j] u.1 := by
        have hsplit : hi0^[k] u.1 = hi0^[j] (hi0^[k - j] u.1) := by
          rw [← Function.iterate_add_apply, show j + (k - j) = k by omega]
        rw [hsplit]
        have hh_hi : ∀ (m : ℕ) (z : Fin d → Bool), h0^[m] (hi0^[m] z) = z := by
          intro m
          induction m with
          | zero => intro z; rfl
          | succ m ih =>
            intro z; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hhi0_h0, ih]
        exact hh_hi j _
      rw [h2, hf0_conj]
      have h3 : f0 (g0 u.1) = hi0 u.1 := rfl
      rw [h3, ← Function.iterate_succ_apply, show (k - 1 - j).succ = k - j by omega]
    have hback_end : ∀ (k : ℕ) (u : Cross0), h0^[k] (g0 (h0^[k] (g0 u.1))) = u.1 := by
      intro k u
      rw [hg0_conj, hg0.1]
      have hh_hi : ∀ (m : ℕ) (z : Fin d → Bool), h0^[m] (hi0^[m] z) = z := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hhi0_h0, ih]
      exact hh_hi k u.1
    constructor
    · intro u
      apply Subtype.ext
      let k := kstar u
      let v := nextCross u
      have hv_hit : h0^[k] (g0 v.1) ∈ Cross0 := by
        dsimp [v, nextCross, k]; rw [hback_end]; exact u.2
      have hv_min : ∀ j < k, h0^[j] (g0 v.1) ∉ Cross0 := by
        intro j hj
        dsimp [v, nextCross, k]
        rw [hback_step k j u hj]
        intro hmem
        have := (hf0_cross _).mpr hmem
        exact Nat.find_min (hret_exists u) (by omega : k - 1 - j < kstar u) this
      have hk_eq : kstar v = k := by
        have hle : kstar v ≤ k := Nat.find_min' (hret_exists v) hv_hit
        have hge : k ≤ kstar v := by
          by_contra hlt
          exact hv_min (kstar v) (by omega) (Nat.find_spec (hret_exists v))
        omega
      dsimp [nextCross]
      rw [show kstar v = k from hk_eq]
      exact hback_end k u
    · intro u heq
      have hval : h0^[kstar u] (g0 u.1) = u.1 := congrArg Subtype.val heq
      have hgu : g0 u.1 = h0 (f0 u.1) := by dsimp [h0]; rw [hf0.1]
      rw [hgu, ← Function.iterate_succ_apply] at hval
      have hbad : h0^[kstar u + 1] (f0 u.1) = f0 (f0 u.1) := by rw [hf0.1]; exact hval
      exact comp_iterate_ne_f hf0 hg0 (kstar u + 1) (f0 u.1) hbad
  -- Build Cross1 and f1 on Q_d^1
  let Cross1 : Finset (Fin d → Bool) :=
    Finset.univ.filter (fun v => f (snocB v true) (Fin.last d) = false)
  have hf_to_C0 : ∀ v : Fin d → Bool, v ∈ Cross1 → Fin.init (f (snocB v true)) ∈ Cross0 := by
    intro v hv
    have h0 := (Finset.mem_filter.mp hv).2
    have hrew := hsnoc_eq (f (snocB v true)) false h0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hrew, hf.1, snocB_last]
  have hf_to_C1 : ∀ u : Fin d → Bool, u ∈ Cross0 → Fin.init (f (snocB u false)) ∈ Cross1 := by
    intro u hu
    have h1 := (Finset.mem_filter.mp hu).2
    have hrew := hsnoc_eq (f (snocB u false)) true h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hrew, hf.1, snocB_last]
  let f1 : (Fin d → Bool) → (Fin d → Bool) := fun v =>
    if h : v ∈ Cross1 then
      Fin.init (f (snocB (nextCross ⟨Fin.init (f (snocB v true)), hf_to_C0 v h⟩).1 false))
    else Fin.init (f (snocB v true))
  have hf1 : IsFpfInv f1 := by
    constructor
    · intro v
      dsimp [f1]
      split_ifs with h1 h2 h3
      · let u : Cross0 := ⟨Fin.init (f (snocB v true)), hf_to_C0 v h1⟩
        let w : Cross0 := nextCross u
        have hw1 : f (snocB w.1 false) (Fin.last d) = true := (Finset.mem_filter.mp w.2).2
        have hrew := hsnoc_eq (f (snocB w.1 false)) true hw1
        have hu_eq : (⟨Fin.init (f (snocB (Fin.init (f (snocB w.1 false))) true)),
            hf_to_C0 _ h2⟩ : Cross0) = w := by
          apply Subtype.ext; dsimp only; rw [hrew, hf.1]; funext i; simp [Fin.init]
        rw [hu_eq]
        have hback : nextCross w = u := hnext_fpf.1 u
        rw [hback]
        have hv0 : f (snocB v true) (Fin.last d) = false := (Finset.mem_filter.mp h1).2
        have hrew2 : snocB u.1 false = f (snocB v true) := hsnoc_eq (f (snocB v true)) false hv0
        rw [hrew2, hf.1]; funext i; simp [Fin.init]
      · exfalso
        exact h2 (hf_to_C1 _ (nextCross ⟨Fin.init (f (snocB v true)), hf_to_C0 v h1⟩).2)
      · exfalso
        have htrue : f (snocB v true) (Fin.last d) = true := by
          cases hb : f (snocB v true) (Fin.last d)
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩) h1
          · rfl
        have hrew := hsnoc_eq (f (snocB v true)) true htrue
        have hfalse := (Finset.mem_filter.mp h3).2
        rw [hrew, hf.1, snocB_last] at hfalse
        exact Bool.noConfusion hfalse
      · have htrue : f (snocB v true) (Fin.last d) = true := by
          cases hb : f (snocB v true) (Fin.last d)
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩) h1
          · rfl
        have hrew := hsnoc_eq (f (snocB v true)) true htrue
        rw [hrew, hf.1]; funext i; simp [Fin.init]
    · intro v heq
      dsimp [f1] at heq
      split_ifs at heq with h1
      · let u : Cross0 := ⟨Fin.init (f (snocB v true)), hf_to_C0 v h1⟩
        let w : Cross0 := nextCross u
        have hw1 : f (snocB w.1 false) (Fin.last d) = true := (Finset.mem_filter.mp w.2).2
        have hfeq : f (snocB w.1 false) = snocB v true := by
          rw [← hsnoc_eq (f (snocB w.1 false)) true hw1, heq]
        have hweq : snocB w.1 false = f (snocB v true) := by
          have := congrArg f hfeq; rwa [hf.1] at this
        have hwu : w = u := by
          apply Subtype.ext; dsimp [u]; rw [← hweq]; funext i; simp [Fin.init]
        exact hnext_fpf.2 u hwu
      · have htrue : f (snocB v true) (Fin.last d) = true := by
          cases hb : f (snocB v true) (Fin.last d)
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩) h1
          · rfl
        apply hf.2 (snocB v true)
        rw [← hsnoc_eq (f (snocB v true)) true htrue, heq]
  obtain ⟨g1, hg1, hg1_adj, hg1_conn⟩ := ih f1 hf1
  let g : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) := fun x =>
    if x (Fin.last d) then snocB (g1 (Fin.init x)) true else snocB (g0 (Fin.init x)) false
  have hg : IsFpfInv g := by
    constructor
    · intro x
      dsimp [g]
      cases hb : x (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, snocB_last]
        have hinit : Fin.init (snocB (g0 (Fin.init x)) false) = g0 (Fin.init x) := by
          funext i; simp [Fin.init]
        rw [hinit, hg0.1, ← hb, hsnoc_init]
      · simp only [↓reduceIte, snocB_last]
        have hinit : Fin.init (snocB (g1 (Fin.init x)) true) = g1 (Fin.init x) := by
          funext i; simp [Fin.init]
        rw [hinit, hg1.1, ← hb, hsnoc_init]
    · intro x heq
      dsimp [g] at heq
      cases hb : x (Fin.last d)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heq
        have hinit : g0 (Fin.init x) = Fin.init x := by
          funext i; have := congrFun heq i.castSucc; simpa [Fin.init] using this
        exact hg0.2 (Fin.init x) hinit
      · simp only [hb, ↓reduceIte] at heq
        have hinit : g1 (Fin.init x) = Fin.init x := by
          funext i; have := congrFun heq i.castSucc; simpa [Fin.init] using this
        exact hg1.2 (Fin.init x) hinit
  have hg_adj : ∀ x, (hypercube (d + 1)).Adj x (g x) := by
    intro x
    dsimp [g]
    cases hb : x (Fin.last d)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      conv_lhs => rw [← hsnoc_init x, hb]
      exact hypercube_adj_snocB_same false (hg0_adj (Fin.init x))
    · simp only [↓reduceIte]
      conv_lhs => rw [← hsnoc_init x, hb]
      exact hypercube_adj_snocB_same true (hg1_adj (Fin.init x))
  have hg_snoc0 : ∀ u : Fin d → Bool, g (snocB u false) = snocB (g0 u) false := by
    intro u
    have hinit : Fin.init (snocB u false) = u := by funext i; simp [Fin.init]
    dsimp [g]; rw [snocB_last, hinit]; rfl
  have hg_snoc1 : ∀ v : Fin d → Bool, g (snocB v true) = snocB (g1 v) true := by
    intro v
    have hinit : Fin.init (snocB v true) = v := by funext i; simp [Fin.init]
    dsimp [g]; rw [snocB_last, hinit]; rfl
  let G := invGraph f g hf hg
  have hreach_nextCross : ∀ u : Cross0, G.Reachable (snocB u.1 false) (snocB (nextCross u).1 false) := by
    intro u
    have hstep0 : G.Reachable (snocB u.1 false) (snocB (g0 u.1) false) :=
      SimpleGraph.Adj.reachable (show G.Adj _ _ from Or.inr (hg_snoc0 u.1).symm)
    have hiter : ∀ k : ℕ, k ≤ kstar u →
        G.Reachable (snocB (g0 u.1) false) (snocB (h0^[k] (g0 u.1)) false) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        let w := h0^[k] (g0 u.1)
        have hw_notC : w ∉ Cross0 := Nat.find_min (hret_exists u) (by omega : k < kstar u)
        have hw_false : f (snocB w false) (Fin.last d) = false := by
          cases hb : f (snocB w false) (Fin.last d)
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hb⟩) hw_notC
        have hf0w : snocB (f0 w) false = f (snocB w false) := by
          dsimp [f0]; rw [dif_neg hw_notC]; exact hsnoc_eq (f (snocB w false)) false hw_false
        have h1 : G.Adj (snocB w false) (snocB (f0 w) false) := Or.inl hf0w
        have h2 : G.Adj (snocB (f0 w) false) (snocB (g0 (f0 w)) false) :=
          Or.inr (hg_snoc0 (f0 w)).symm
        have hrew : h0^[k + 1] (g0 u.1) = g0 (f0 w) := by
          rw [Function.iterate_succ_apply']; rfl
        rw [hrew]
        exact (hprev.trans h1.reachable).trans h2.reachable
    exact hstep0.trans (hiter (kstar u) (le_refl _))
  have hreach1 : ∀ v1 v2 : Fin d → Bool, G.Reachable (snocB v1 true) (snocB v2 true) := by
    intro v1 v2
    obtain ⟨w⟩ := hg1_conn v1 v2
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases hadj with rfl | rfl
      · by_cases hx : x ∈ Cross1
        · let u : Cross0 := ⟨Fin.init (f (snocB x true)), hf_to_C0 x hx⟩
          have hx0 : f (snocB x true) (Fin.last d) = false := (Finset.mem_filter.mp hx).2
          have h1 : G.Adj (snocB x true) (snocB u.1 false) :=
            Or.inl (hsnoc_eq (f (snocB x true)) false hx0)
          have h2 : G.Reachable (snocB u.1 false) (snocB (nextCross u).1 false) := hreach_nextCross u
          have hw1 : f (snocB (nextCross u).1 false) (Fin.last d) = true :=
            (Finset.mem_filter.mp (nextCross u).2).2
          have h3 : G.Adj (snocB (nextCross u).1 false) (snocB (f1 x) true) :=
            Or.inl (by dsimp [f1]; rw [dif_pos hx]; exact hsnoc_eq (f (snocB (nextCross u).1 false)) true hw1)
          exact (h1.reachable.trans h2).trans h3.reachable
        · have htrue : f (snocB x true) (Fin.last d) = true := by
            cases hb : f (snocB x true) (Fin.last d)
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb⟩) hx
            · rfl
          have h1 : G.Adj (snocB x true) (snocB (f1 x) true) :=
            Or.inl (by dsimp [f1]; rw [dif_neg hx]; exact hsnoc_eq (f (snocB x true)) true htrue)
          exact h1.reachable
      · exact SimpleGraph.Adj.reachable (show G.Adj _ _ from Or.inr (hg_snoc1 x).symm)
  obtain ⟨u0, hu0⟩ := hcross
  have hu0_C0 : u0 ∈ Cross0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩
  let v0 : Fin d → Bool := Fin.init (f (snocB u0 false))
  have hreach0_to_1 : ∀ u : Fin d → Bool, G.Reachable (snocB u false) (snocB v0 true) := by
    intro u
    obtain ⟨w⟩ := hg0_conn u u0
    have hwalk : ∀ {a b : Fin d → Bool} (q : (invGraph f0 g0 hf0 hg0).Walk a b),
        b ∈ Cross0 → G.Reachable (snocB a false) (snocB v0 true) := by
      intro a b q
      induction q with
      | @nil a =>
        intro haC
        have ha1 : f (snocB a false) (Fin.last d) = true := (Finset.mem_filter.mp haC).2
        let va : Fin d → Bool := Fin.init (f (snocB a false))
        have hstep : G.Adj (snocB a false) (snocB va true) :=
          Or.inl (hsnoc_eq (f (snocB a false)) true ha1)
        exact hstep.reachable.trans (hreach1 va v0)
      | @cons x y z hadj _ ih =>
        intro hzC
        by_cases hxC : x ∈ Cross0
        · have hx1 : f (snocB x false) (Fin.last d) = true := (Finset.mem_filter.mp hxC).2
          let vx : Fin d → Bool := Fin.init (f (snocB x false))
          have hstep : G.Adj (snocB x false) (snocB vx true) :=
            Or.inl (hsnoc_eq (f (snocB x false)) true hx1)
          exact hstep.reachable.trans (hreach1 vx v0)
        · rcases hadj with rfl | rfl
          · have hx0 : f (snocB x false) (Fin.last d) = false := by
              cases hb : f (snocB x false) (Fin.last d)
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb⟩) hxC
            have hstep : G.Adj (snocB x false) (snocB (f0 x) false) :=
              Or.inl (by dsimp [f0]; rw [dif_neg hxC]; exact hsnoc_eq (f (snocB x false)) false hx0)
            exact hstep.reachable.trans (ih hzC)
          · have hstep : G.Adj (snocB x false) (snocB (g0 x) false) :=
              Or.inr (hg_snoc0 x).symm
            exact hstep.reachable.trans (ih hzC)
    exact hwalk w hu0_C0
  refine ⟨g, hg, hg_adj, ⟨fun x y => ?_⟩⟩
  have hto_v0 : ∀ z : Fin (d + 1) → Bool, G.Reachable z (snocB v0 true) := by
    intro z
    rw [← hsnoc_init z]
    cases z (Fin.last d)
    · exact hreach0_to_1 (Fin.init z)
    · exact hreach1 (Fin.init z) v0
  exact (hto_v0 x).trans (hto_v0 y).symm

lemma fink_theorem : ∀ (d : ℕ), 2 ≤ d →
    ∀ (f : (Fin d → Bool) → (Fin d → Bool)) (hf : IsFpfInv f),
      ∃ (g : (Fin d → Bool) → (Fin d → Bool)) (hg : IsFpfInv g),
        (∀ x, (hypercube d).Adj x (g x)) ∧ (invGraph f g hf hg).Connected
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => fun f hf => fink_base_two f hf
  | d + 3, _ => fun f hf => by
      let x0 : Fin (d + 3) → Bool := fun _ => false
      have hne : f x0 ≠ x0 := hf.2 x0
      have hex_i : ∃ i : Fin (d + 3), f x0 i ≠ x0 i := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨i0, hi0⟩ := hex_i
      let sw : Equiv.Perm (Fin (d + 3)) := Equiv.swap i0 (Fin.last (d + 2))
      let e := isoOfEquiv sw
      let f' : (Fin (d + 3) → Bool) → (Fin (d + 3) → Bool) := fun y => e (f (e.symm y))
      have hf' : IsFpfInv f' := by
        refine ⟨fun y => by simp [f', hf.1], fun y hy => ?_⟩
        exact hf.2 (e.symm y) (e.injective (by simpa [f'] using hy))
      have hcross : ∃ u : Fin (d + 2) → Bool, f' (snocB u false) (Fin.last (d + 2)) = true := by
        refine ⟨fun _ => false, ?_⟩
        have hx0_eq : snocB (fun _ : Fin (d + 2) => false) false = x0 := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [x0]
        have he0 : e.symm x0 = x0 := by funext i; simp [e, isoOfEquiv, x0]
        rw [hx0_eq]
        dsimp [f']
        rw [he0]
        change f x0 (sw.symm (Fin.last (d + 2))) = true
        have hsw : sw.symm (Fin.last (d + 2)) = i0 := by
          change (Equiv.swap i0 (Fin.last (d + 2))) (Fin.last (d + 2)) = i0
          exact Equiv.swap_apply_right i0 (Fin.last (d + 2))
        rw [hsw]
        dsimp [x0] at hi0
        cases hval : f x0 i0
        · exfalso; exact hi0 hval
        · rfl
      obtain ⟨g', hg', hg'_adj, hg'_conn⟩ :=
        fink_step_split (by omega : 1 ≤ d + 2) (fink_theorem (d + 2) (by omega)) f' hf' hcross
      let g : (Fin (d + 3) → Bool) → (Fin (d + 3) → Bool) := fun x => e.symm (g' (e x))
      have hg : IsFpfInv g := by
        refine ⟨fun x => by simp [g, hg'.1], fun x hx => ?_⟩
        exact hg'.2 (e x) (e.symm.injective (by simpa [g] using hx))
      refine ⟨g, hg, fun x => ?_, ⟨fun u v => ?_⟩⟩
      · have := hg'_adj (e x)
        have hmap := e.symm.map_adj_iff.mpr this
        simpa [g] using hmap
      · obtain ⟨w⟩ := hg'_conn (e u) (e v)
        have hwalk : ∀ {a b : Fin (d + 3) → Bool} (q : (invGraph f' g' hf' hg').Walk a b),
            (invGraph f g hf hg).Reachable (e.symm a) (e.symm b) := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hadj _ ih =>
            refine SimpleGraph.Reachable.trans ?_ ih
            rcases hadj with rfl | rfl
            · have ha : (invGraph f g hf hg).Adj (e.symm x) (e.symm (f' x)) :=
                Or.inl (by dsimp [f']; rw [e.symm_apply_apply])
              exact ha.reachable
            · have ha : (invGraph f g hf hg).Adj (e.symm x) (e.symm (g' x)) :=
                Or.inr (by dsimp [g]; rw [e.apply_symm_apply])
              exact ha.reachable
        simpa using hwalk w

-- ============================================================================
-- Stage 3: Finite Q_3 Property A (via 9-bit decide) + Gray-code fiber stitching
-- ============================================================================

def toFin8 (x : Fin 3 → Bool) : Fin 8 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩

def ofFin8 (n : Fin 8) : Fin 3 → Bool :=
  fun i => Nat.testBit n.1 i.1

def equivFin8 : (Fin 3 → Bool) ≃ Fin 8 where
  toFun := toFin8
  invFun := ofFin8
  left_inv := fun x => by
    funext i
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> fin_cases i <;>
      simp [toFin8, ofFin8, h0, h1, h2] <;> decide
  right_inv := fun n => by
    fin_cases n <;> decide

def parity3 (x : Fin 3 → Bool) : Bool :=
  xor (x 0) (xor (x 1) (x 2))

lemma parity3_ne_of_adj {x y : Fin 3 → Bool} (h : (hypercube 3).Adj x y) :
    parity3 x ≠ parity3 y := by
  rw [hypercube_adj_iff_exists_unique] at h
  obtain ⟨i, hi, huniq⟩ := h
  have hoth : ∀ j : Fin 3, j ≠ i → x j = y j := fun j hj => by
    by_contra hne; exact hj (huniq j hne)
  fin_cases i
  · have h1 := hoth 1 (by decide)
    have h2 := hoth 2 (by decide)
    dsimp [parity3]
    rw [h1, h2]
    cases hx : x 0 <;> cases hy : y 0 <;> cases y 1 <;> cases y 2 <;>
      first | exact absurd (hx.trans hy.symm) hi | decide
  · have h0 := hoth 0 (by decide)
    have h2 := hoth 2 (by decide)
    dsimp [parity3]
    rw [h0, h2]
    cases y 0 <;> cases hx : x 1 <;> cases hy : y 1 <;> cases y 2 <;>
      first | exact absurd (hx.trans hy.symm) hi | decide
  · have h0 := hoth 0 (by decide)
    have h1 := hoth 1 (by decide)
    dsimp [parity3]
    rw [h0, h1]
    cases y 0 <;> cases y 1 <;> cases hx : x 2 <;> cases hy : y 2 <;>
      first | exact absurd (hx.trans hy.symm) hi | decide

def edgesNo0 : Fin 9 → Fin 8 × Fin 8 :=
  ![(1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]

def targetsNo0 : Fin 4 → Fin 8 := ![1, 2, 4, 7]

def q3Paths0 : Fin 4 → List (List (Fin 8)) :=
  ![[ [0, 2, 3, 7, 6, 4, 5, 1],
      [0, 2, 6, 4, 5, 7, 3, 1],
      [0, 4, 6, 2, 3, 7, 5, 1],
      [0, 4, 5, 7, 6, 2, 3, 1] ],
    [ [0, 1, 3, 7, 5, 4, 6, 2],
      [0, 1, 5, 4, 6, 7, 3, 2],
      [0, 4, 5, 1, 3, 7, 6, 2],
      [0, 4, 6, 7, 5, 1, 3, 2] ],
    [ [0, 1, 3, 2, 6, 7, 5, 4],
      [0, 1, 5, 7, 3, 2, 6, 4],
      [0, 2, 3, 1, 5, 7, 6, 4],
      [0, 2, 6, 7, 3, 1, 5, 4] ],
    [ [0, 1, 3, 2, 6, 4, 5, 7],
      [0, 1, 5, 4, 6, 2, 3, 7],
      [0, 2, 3, 1, 5, 4, 6, 7] ]]

def mkMask9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Fin 9 → Bool :=
  ![b0, b1, b2, b3, b4, b5, b6, b7, b8]

def isMatchingNo0 (m : Fin 9 → Bool) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 9).all fun j =>
      if i.1 < j.1 && m i && m j then
        let e1 := edgesNo0 i
        let e2 := edgesNo0 j
        e1.1 != e2.1 && e1.1 != e2.2 && e1.2 != e2.1 && e1.2 != e2.2
      else true

def hasConsecEdge : List (Fin 8) → Fin 8 → Fin 8 → Bool
  | a :: b :: rest, u, v =>
      ((a == u && b == v) || (a == v && b == u)) || hasConsecEdge (b :: rest) u v
  | _, _, _ => false

def pathCoversMask (m : Fin 9 → Bool) (p : List (Fin 8)) : Bool :=
  (List.finRange 9).all fun i =>
    if m i then hasConsecEdge p (edgesNo0 i).1 (edgesNo0 i).2 else true

def isQ3Adj8 (a b : Fin 8) : Bool :=
  let x := a.1 ^^^ b.1
  x == 1 || x == 2 || x == 4

def isValidHamPath8 (target : Fin 8) (p : List (Fin 8)) : Bool :=
  p.length == 8 &&
  p.head? == some 0 &&
  p.getLast? == some target &&
  (List.finRange 8).all (fun v => p.count v == 1) &&
  (List.finRange 7).all (fun i =>
    match p[i.1]?, p[i.1 + 1]? with
    | some a, some b => isQ3Adj8 a b
    | _, _ => false)

lemma q3Paths0_valid : ∀ t : Fin 4, (q3Paths0 t).all (isValidHamPath8 (targetsNo0 t)) = true := by
  decide

lemma q3Paths0_cover_bool :
    ∀ (t : Fin 4) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool),
      isMatchingNo0 (mkMask9 b0 b1 b2 b3 b4 b5 b6 b7 b8) = true →
      (q3Paths0 t).any (pathCoversMask (mkMask9 b0 b1 b2 b3 b4 b5 b6 b7 b8)) = true := by
  decide

lemma q3Paths0_cover_all (t : Fin 4) (m : Fin 9 → Bool)
    (hm : isMatchingNo0 m = true) : (q3Paths0 t).any (pathCoversMask m) = true := by
  have heq : mkMask9 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) = m := by
    funext i; fin_cases i <;> rfl
  rw [← heq] at hm ⊢
  exact q3Paths0_cover_bool t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) hm

lemma ofFin8_adj_of_isQ3Adj8 {a b : Fin 8} (h : isQ3Adj8 a b = true) :
    (hypercube 3).Adj (ofFin8 a) (ofFin8 b) := by
  rw [hypercube_adj_iff]
  fin_cases a <;> fin_cases b <;> first | decide | exact absurd h (by decide)

lemma q3_close_zero (M : (hypercube 3).Subgraph) (hM : M.IsMatching)
    (hmiss0 : ∀ w : Fin 3 → Bool, ¬ M.Adj (ofFin8 0) w)
    (v : Fin 3 → Bool) (hv : parity3 v = true) :
    ∃ q : Fin 8 ≃ (Fin 3 → Bool),
      q 0 = ofFin8 0 ∧ q 7 = v ∧
      (∀ i : Fin 7, (hypercube 3).Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)) ∧
      (∀ x y : Fin 3 → Bool, M.Adj x y →
        ∃ i : Fin 7, s(x, y) = s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩)) := by
  have ht_ex : ∃ t : Fin 4, targetsNo0 t = toFin8 v := by
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [parity3, h0, h1, h2] at hv
    · exact ⟨2, by simp [targetsNo0, toFin8, h0, h1, h2]⟩
    · exact ⟨1, by simp [targetsNo0, toFin8, h0, h1, h2]⟩
    · exact ⟨0, by simp [targetsNo0, toFin8, h0, h1, h2]⟩
    · exact ⟨3, by simp [targetsNo0, toFin8, h0, h1, h2]⟩
  obtain ⟨t, ht⟩ := ht_ex
  let m : Fin 9 → Bool := fun i => decide (M.Adj (ofFin8 (edgesNo0 i).1) (ofFin8 (edgesNo0 i).2))
  have hm_bit : ∀ i : Fin 9, m i = true ↔
      M.Adj (ofFin8 (edgesNo0 i).1) (ofFin8 (edgesNo0 i).2) := fun i => by
    dsimp [m]; exact decide_eq_true_iff
  have hm_match : isMatchingNo0 m = true := by
    dsimp [isMatchingNo0]
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    split_ifs with hcond
    · have hij : i.1 < j.1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.1
      have hi : M.Adj (ofFin8 (edgesNo0 i).1) (ofFin8 (edgesNo0 i).2) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact (hm_bit i).mp hcond.1.2
      have hj : M.Adj (ofFin8 (edgesNo0 j).1) (ofFin8 (edgesNo0 j).2) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact (hm_bit j).mp hcond.2
      have hne_pair : edgesNo0 i ≠ edgesNo0 j := by
        have hij_ne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij_ne | decide
      have h11 : (edgesNo0 i).1 ≠ (edgesNo0 j).1 := by
        intro heq
        rw [heq] at hi
        have h22 := equivFin8.symm.injective (hM.eq_of_adj_left hi hj)
        exact hne_pair (Prod.ext heq h22)
      have h12 : (edgesNo0 i).1 ≠ (edgesNo0 j).2 := by
        intro heq
        rw [heq] at hi
        have h21 := equivFin8.symm.injective (hM.eq_of_adj_left hi hj.symm)
        have hlt_i : (edgesNo0 i).1.1 < (edgesNo0 i).2.1 := by fin_cases i <;> decide
        have hlt_j : (edgesNo0 j).1.1 < (edgesNo0 j).2.1 := by fin_cases j <;> decide
        have hv1 : (edgesNo0 i).1.1 = (edgesNo0 j).2.1 := congrArg Fin.val heq
        have hv2 : (edgesNo0 i).2.1 = (edgesNo0 j).1.1 := congrArg Fin.val h21
        omega
      have h21 : (edgesNo0 i).2 ≠ (edgesNo0 j).1 := by
        intro heq
        rw [heq] at hi
        have h12' := equivFin8.symm.injective (hM.eq_of_adj_left hi.symm hj)
        have hlt_i : (edgesNo0 i).1.1 < (edgesNo0 i).2.1 := by fin_cases i <;> decide
        have hlt_j : (edgesNo0 j).1.1 < (edgesNo0 j).2.1 := by fin_cases j <;> decide
        have hv1 : (edgesNo0 i).2.1 = (edgesNo0 j).1.1 := congrArg Fin.val heq
        have hv2 : (edgesNo0 i).1.1 = (edgesNo0 j).2.1 := congrArg Fin.val h12'
        omega
      have h22 : (edgesNo0 i).2 ≠ (edgesNo0 j).2 := by
        intro heq
        rw [heq] at hi
        have h11' := equivFin8.symm.injective (hM.eq_of_adj_left hi.symm hj.symm)
        exact hne_pair (Prod.ext h11' heq)
      simp [h11, h12, h21, h22]
    · rfl
  have hany := q3Paths0_cover_all t m hm_match
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hp_cov⟩ := hany
  have hp_val : isValidHamPath8 (targetsNo0 t) p = true :=
    (List.all_eq_true.mp (q3Paths0_valid t)) p hp_mem
  dsimp [isValidHamPath8] at hp_val
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at hp_val
  obtain ⟨⟨⟨⟨hp_len, hp_head⟩, hp_last⟩, hp_cnt⟩, hp_adj⟩ := hp_val
  let qfun : Fin 8 → (Fin 3 → Bool) := fun i => ofFin8 (p[i.1]'(by omega))
  have hq_surj : Function.Surjective qfun := by
    intro x
    let w := toFin8 x
    have hcnt : p.count w = 1 := hp_cnt w
    have hmem : w ∈ p := List.count_pos_iff.mp (by omega)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, by omega⟩, ?_⟩
    dsimp [qfun]
    rw [hidx_eq]
    exact equivFin8.left_inv x
  have hq_bij : Function.Bijective qfun :=
    (Fintype.bijective_iff_surjective_and_card qfun).mpr ⟨hq_surj, by simp⟩
  let q : Fin 8 ≃ (Fin 3 → Bool) := Equiv.ofBijective qfun hq_bij
  have hhasConsec : ∀ (l : List (Fin 8)) (u w : Fin 8),
      hasConsecEdge l u w = true →
      ∃ idx : ℕ, ∃ h1 : idx + 1 < l.length,
        s(l[idx]'(by omega), l[idx + 1]'h1) = s(u, w) := by
    intro l
    induction l with
    | nil => intro u w h; simp [hasConsecEdge] at h
    | cons a rest ih =>
      cases rest with
      | nil => intro u w h; simp [hasConsecEdge] at h
      | cons b rest' =>
        intro u w h
        dsimp [hasConsecEdge] at h
        rw [Bool.or_eq_true] at h
        rcases h with hnow | hrec
        · refine ⟨0, by simp, ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnow
          rcases hnow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · obtain ⟨idx, hlt, heq⟩ := ih u w hrec
          exact ⟨idx + 1, by simpa using Nat.succ_lt_succ hlt, heq⟩
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · change ofFin8 (p[0]'(by omega)) = ofFin8 0
    have : p[0]'(by omega) = 0 := by
      have h0 : p.head? = p[0]? := List.head?_eq_getElem?
      rw [hp_head, List.getElem?_eq_getElem (by omega)] at h0
      exact (Option.some.inj h0).symm
    rw [this]
  · change ofFin8 (p[7]'(by omega)) = v
    have h7 : p[7]'(by omega) = targetsNo0 t := by
      have hl : p.getLast? = p[p.length - 1]? := List.getLast?_eq_getElem?
      rw [hp_last, hp_len, List.getElem?_eq_getElem (by omega)] at hl
      exact (Option.some.inj hl).symm
    rw [h7, ht]
    exact equivFin8.left_inv v
  · intro i
    have hi := hp_adj i
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact ofFin8_adj_of_isQ3Adj8 hi
  · intro x y hxy
    have hinv8 : ∀ z : Fin 3 → Bool, ofFin8 (toFin8 z) = z := equivFin8.left_inv
    have hxy_adj : (hypercube 3).Adj x y := M.adj_sub hxy
    have hx_ne0 : toFin8 x ≠ 0 := by
      intro h0
      have : x = ofFin8 0 := by rw [← h0]; exact (hinv8 x).symm
      exact hmiss0 y (this ▸ hxy)
    have hy_ne0 : toFin8 y ≠ 0 := by
      intro h0
      have : y = ofFin8 0 := by rw [← h0]; exact (hinv8 y).symm
      exact hmiss0 x (this ▸ hxy.symm)
    have hfind : ∃ k : Fin 9, s(toFin8 x, toFin8 y) = s((edgesNo0 k).1, (edgesNo0 k).2) := by
      have hdist : hammingDist x y = 1 := hypercube_adj_iff.mp hxy_adj
      have hx_eq : x = ofFin8 (toFin8 x) := (hinv8 x).symm
      have hy_eq : y = ofFin8 (toFin8 y) := (hinv8 y).symm
      rw [hx_eq, hy_eq] at hdist
      generalize toFin8 x = a at hx_ne0 hdist ⊢
      generalize toFin8 y = b at hy_ne0 hdist ⊢
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hx_ne0
        | exact absurd rfl hy_ne0
        | exact absurd hdist (by decide)
        | (exact ⟨0, by decide⟩) | (exact ⟨1, by decide⟩) | (exact ⟨2, by decide⟩)
        | (exact ⟨3, by decide⟩) | (exact ⟨4, by decide⟩) | (exact ⟨5, by decide⟩)
        | (exact ⟨6, by decide⟩) | (exact ⟨7, by decide⟩) | (exact ⟨8, by decide⟩)
    obtain ⟨k, hk⟩ := hfind
    have hk_adj : M.Adj (ofFin8 (edgesNo0 k).1) (ofFin8 (edgesNo0 k).2) := by
      rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hinv8, hinv8]; exact hxy
      · rw [← h1, ← h2, hinv8, hinv8]; exact hxy.symm
    have hcov_k : hasConsecEdge p (edgesNo0 k).1 (edgesNo0 k).2 = true := by
      dsimp [pathCoversMask] at hp_cov
      have h1 := List.all_eq_true.mp hp_cov k (List.mem_finRange k)
      rw [if_pos ((hm_bit k).mpr hk_adj)] at h1
      exact h1
    obtain ⟨idx, hlt, heq⟩ := hhasConsec p (edgesNo0 k).1 (edgesNo0 k).2 hcov_k
    refine ⟨⟨idx, by omega⟩, ?_⟩
    have hsym_eq : s(toFin8 x, toFin8 y) = s(p[idx]'(by omega), p[idx + 1]'(by omega)) :=
      hk.trans heq.symm
    have hmap := congrArg (Sym2.map ofFin8) hsym_eq
    simp only [Sym2.map_mk, hinv8] at hmap
    exact hmap

lemma q3_close (M : (hypercube 3).Subgraph) (hM : M.IsMatching)
    (u v : Fin 3 → Bool) (hmiss : ∀ w, ¬ M.Adj u w) (hpar : parity3 u ≠ parity3 v) :
    ∃ q : Fin 8 ≃ (Fin 3 → Bool),
      q 0 = u ∧ q 7 = v ∧
      (∀ i : Fin 7, (hypercube 3).Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)) ∧
      (∀ x y : Fin 3 → Bool, M.Adj x y →
        ∃ i : Fin 7, s(x, y) = s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩)) := by
  let iso := isoXor u
  have hiso_inv : ∀ z : Fin 3 → Bool, iso (iso z) = z := fun z => iso.left_inv z
  let M' : (hypercube 3).Subgraph := M.map iso.toHom
  have hM'_adj : ∀ a b, M'.Adj a b ↔ M.Adj (iso a) (iso b) := by
    intro a b
    constructor
    · rintro ⟨a0, b0, hab, rfl, rfl⟩
      simpa [hiso_inv] using hab
    · intro hab
      refine ⟨iso a, iso b, hab, hiso_inv a, hiso_inv b⟩
  have hM'_match : M'.IsMatching := by
    intro a ha
    have ha_ex : ∃ b, M'.Adj a b := by
      rcases ha with ⟨a0, ha0, rfl⟩
      obtain ⟨b0, hb0, _⟩ := hM ha0
      exact ⟨iso b0, a0, b0, hb0, rfl, rfl⟩
    obtain ⟨b, hab⟩ := ha_ex
    refine ⟨b, hab, fun b' hab' => ?_⟩
    have h1 := (hM'_adj a b).mp hab
    have h2 := (hM'_adj a b').mp hab'
    exact iso.injective (hM.eq_of_adj_left h2 h1)
  have hiso_u : iso u = ofFin8 0 := by
    funext i; dsimp [iso, isoXor, ofFin8]
    have hzero : Nat.testBit 0 i.1 = false := by simp
    rw [hzero]
    cases u i <;> rfl
  have hmiss0 : ∀ w, ¬ M'.Adj (ofFin8 0) w := by
    intro w hw
    have := (hM'_adj (ofFin8 0) w).mp hw
    have hu0 : iso (ofFin8 0) = u := by rw [← hiso_u]; exact hiso_inv u
    rw [hu0] at this
    exact hmiss (iso w) this
  have hpar' : parity3 (iso v) = true := by
    dsimp [parity3, iso, isoXor] at hpar ⊢
    cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hu2 : u 2 <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
      first | decide | (simp [hu0, hu1, hu2, hv0, hv1, hv2] at hpar)
  obtain ⟨q', hq0, hq7, hqadj, hqM⟩ := q3_close_zero M' hM'_match hmiss0 (iso v) hpar'
  let q : Fin 8 ≃ (Fin 3 → Bool) := q'.trans iso.toEquiv
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · dsimp [q]; rw [hq0, ← hiso_u]; exact hiso_inv u
  · dsimp [q]; rw [hq7]; exact hiso_inv v
  · intro i; exact iso.map_adj_iff.mpr (hqadj i)
  · intro x y hxy
    have hxy' : M'.Adj (iso x) (iso y) := (hM'_adj (iso x) (iso y)).mpr (by
      rw [hiso_inv, hiso_inv]; exact hxy)
    obtain ⟨i, hi⟩ := hqM (iso x) (iso y) hxy'
    refine ⟨i, ?_⟩
    have hmap := congrArg (Sym2.map iso) hi
    simp only [Sym2.map_mk, hiso_inv] at hmap
    exact hmap

lemma q3_ham_cycle_of_matching (M : (hypercube 3).Subgraph) (hM : M.IsMatching) :
    ∃ c : Fin 8 ≃ (Fin 3 → Bool),
      (∀ i : Fin 8, (hypercube 3).Adj (c i) (c (i + 1))) ∧
      (∀ x y : Fin 3 → Bool, M.Adj x y → ∃ i : Fin 8, s(x, y) = s(c i, c (i + 1))) := by
  by_cases h0 : ∃ w, M.Adj (ofFin8 0) w
  · obtain ⟨w, hw⟩ := h0
    let M' : (hypercube 3).Subgraph := {
      verts := {z | ∃ y, M.Adj z y ∧ s(z, y) ≠ s(ofFin8 0, w)}
      Adj := fun x y => M.Adj x y ∧ s(x, y) ≠ s(ofFin8 0, w)
      adj_sub := fun h => M.adj_sub h.1
      edge_vert := fun h => ⟨_, h.1, h.2⟩
      symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
    }
    have hM'_match : M'.IsMatching := by
      intro x hx
      obtain ⟨y, hy, hne⟩ := hx
      refine ⟨y, ⟨hy, hne⟩, fun y' hy' => hM.eq_of_adj_left hy'.1 hy⟩
    have hmiss0 : ∀ z, ¬ M'.Adj (ofFin8 0) z := by
      intro z hz
      have hzw : z = w := hM.eq_of_adj_left hz.1 hw
      exact hz.2 (by rw [hzw])
    have hpar : parity3 (ofFin8 0) ≠ parity3 w := parity3_ne_of_adj (M.adj_sub hw)
    obtain ⟨q, hq0, hq7, hqadj, hqM⟩ := q3_close M' hM'_match (ofFin8 0) w hmiss0 hpar
    refine ⟨q, fun i => ?_, fun x y hxy => ?_⟩
    · by_cases h7 : i.1 = 7
      · have hi7 : i = 7 := Fin.ext h7
        have hi1 : i + 1 = 0 := by rw [hi7]; decide
        rw [hi1, hi7, hq7, hq0]
        exact (M.adj_sub hw).symm
      · have hlt : i.1 < 7 := by omega
        have hi1 : i + 1 = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; change (i.1 + 1) % 8 = i.1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1]
        exact hqadj ⟨i.1, hlt⟩
    · by_cases he : s(x, y) = s(ofFin8 0, w)
      · refine ⟨7, ?_⟩
        have h71 : (7 : Fin 8) + 1 = 0 := by decide
        rw [h71, hq7, hq0, he, Sym2.eq_swap]
      · obtain ⟨i, hi⟩ := hqM x y ⟨hxy, he⟩
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        have hi1 : (⟨i.1, by omega⟩ : Fin 8) + 1 = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; change (i.1 + 1) % 8 = i.1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1]
        exact hi
  · push Not at h0
    have hpar : parity3 (ofFin8 0) ≠ parity3 (ofFin8 1) := by decide
    obtain ⟨q, hq0, hq7, hqadj, hqM⟩ := q3_close M hM (ofFin8 0) (ofFin8 1) h0 hpar
    refine ⟨q, fun i => ?_, fun x y hxy => ?_⟩
    · by_cases h7 : i.1 = 7
      · have hi7 : i = 7 := Fin.ext h7
        have hi1 : i + 1 = 0 := by rw [hi7]; decide
        rw [hi1, hi7, hq7, hq0]
        exact ofFin8_adj_of_isQ3Adj8 (by decide)
      · have hlt : i.1 < 7 := by omega
        have hi1 : i + 1 = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; change (i.1 + 1) % 8 = i.1 + 1; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1]
        exact hqadj ⟨i.1, hlt⟩
    · obtain ⟨i, hi⟩ := hqM x y hxy
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      have hi1 : (⟨i.1, by omega⟩ : Fin 8) + 1 = ⟨i.1 + 1, by omega⟩ := by
        apply Fin.ext; change (i.1 + 1) % 8 = i.1 + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hi1]
      exact hi

lemma q3_step (M : (hypercube 3).Subgraph) (hM : M.IsMatching) (u : Fin 3 → Bool) :
    ∃ (v : Fin 3 → Bool) (q : Fin 8 ≃ (Fin 3 → Bool)),
      parity3 v ≠ parity3 u ∧ q 0 = u ∧ q 7 = v ∧
      (∀ i : Fin 7, (hypercube 3).Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)) ∧
      (∀ x y : Fin 3 → Bool, M.Adj x y →
        ∃ i : Fin 7, s(x, y) = s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩)) := by
  obtain ⟨c, hadj, hcov⟩ := q3_ham_cycle_of_matching M hM
  let i0 : Fin 8 := c.symm u
  have hi0 : c i0 = u := c.apply_symm_apply u
  have hnot_both : ¬ (M.Adj (c i0) (c (i0 + 1)) ∧ M.Adj (c i0) (c (i0 - 1))) := by
    rintro ⟨h1, h2⟩
    have heq : i0 + 1 = i0 - 1 := c.injective (hM.eq_of_adj_left h1 h2)
    rw [sub_eq_add_neg] at heq
    have h12 : (1 : Fin 8) = -1 := add_left_cancel heq
    exact absurd h12 (by decide)
  by_cases hprev : M.Adj (c i0) (c (i0 - 1))
  · -- Edge (i0, i0 + 1) is NOT in M! Walk backwards from i0 to i0 + 1: j ↦ c (i0 - j)
    have hnot_next : ¬ M.Adj (c i0) (c (i0 + 1)) := fun h => hnot_both ⟨h, hprev⟩
    let rot : Fin 8 ≃ Fin 8 := {
      toFun := fun j => i0 - j
      invFun := fun k => i0 - k
      left_inv := fun j => sub_sub_cancel i0 j
      right_inv := fun k => sub_sub_cancel i0 k
    }
    let q : Fin 8 ≃ (Fin 3 → Bool) := rot.trans c
    refine ⟨c (i0 + 1), q, by rw [← hi0]; exact (parity3_ne_of_adj (hadj i0)).symm, ?_, ?_, ?_, ?_⟩
    · dsimp [q, rot]; simpa using hi0
    · dsimp [q, rot]; congr 1
      have h7 : -(7 : Fin 8) = 1 := by decide
      rw [sub_eq_add_neg, h7]
    · intro j
      dsimp [q, rot]
      have hstep : i0 - ⟨j.1, by omega⟩ = (i0 - ⟨j.1 + 1, by omega⟩) + 1 := by
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin 8) = ⟨j.1, by omega⟩ + 1 := by
          apply Fin.ext; change j.1 + 1 = (j.1 + 1) % 8; exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [h1, sub_add_eq_sub_sub, sub_add_cancel]
      rw [hstep]
      exact (hadj _).symm
    · intro x y hxy
      obtain ⟨k, hk⟩ := hcov x y hxy
      have hkne : k ≠ i0 := by
        intro heq; subst heq
        rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_next hxy
        · exact hnot_next hxy.symm
      let idx : Fin 8 := i0 - (k + 1)
      have hidx_ne7 : idx.1 ≠ 7 := by
        intro h7
        have hidx7 : idx = 7 := Fin.ext h7
        have hk_eq : k = i0 := by
          have h1 : i0 - (k + 1) = -(1 : Fin 8) := hidx7.trans (by decide)
          have h2 : i0 = -(1 : Fin 8) + (k + 1) := eq_add_of_sub_eq h1
          simpa [add_comm, add_left_comm, add_assoc] using h2.symm
        exact hkne hk_eq
      refine ⟨⟨idx.1, by omega⟩, ?_⟩
      dsimp [q, rot]
      have h2 : (⟨idx.1 + 1, by omega⟩ : Fin 8) = idx + 1 := by
        apply Fin.ext; change idx.1 + 1 = (idx.1 + 1) % 8; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [h2]
      have ha : i0 - idx = k + 1 := sub_sub_cancel i0 (k + 1)
      have hb : i0 - (idx + 1) = k := by
        dsimp [idx]; rw [sub_add_eq_sub_sub, sub_sub_cancel, add_sub_cancel_right]
      rw [ha, hb]
      exact hk.trans Sym2.eq_swap
  · -- Edge (i0, i0 - 1) is NOT in M! Walk forwards from i0 to i0 - 1: j ↦ c (i0 + j)
    let rot : Fin 8 ≃ Fin 8 := {
      toFun := fun j => i0 + j
      invFun := fun k => k - i0
      left_inv := fun j => add_sub_cancel_left i0 j
      right_inv := fun k => add_sub_cancel i0 k
    }
    let q : Fin 8 ≃ (Fin 3 → Bool) := rot.trans c
    have hadj_prev : (hypercube 3).Adj (c (i0 - 1)) (c i0) := by
      have := hadj (i0 - 1); simpa using this
    refine ⟨c (i0 - 1), q, by rw [← hi0]; exact parity3_ne_of_adj hadj_prev, ?_, ?_, ?_, ?_⟩
    · dsimp [q, rot]; simpa using hi0
    · dsimp [q, rot]; congr 1
      have h7 : (7 : Fin 8) = -1 := by decide
      rw [h7, ← sub_eq_add_neg]
    · intro j
      dsimp [q, rot]
      have h1 : (⟨j.1 + 1, by omega⟩ : Fin 8) = ⟨j.1, by omega⟩ + 1 := by
        apply Fin.ext; change j.1 + 1 = (j.1 + 1) % 8; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [h1, ← add_assoc]
      exact hadj _
    · intro x y hxy
      obtain ⟨k, hk⟩ := hcov x y hxy
      have hkne : k ≠ i0 - 1 := by
        intro heq; subst heq
        have h1 : i0 - 1 + 1 = i0 := sub_add_cancel i0 1
        rw [h1] at hk
        rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hprev hxy.symm
        · exact hprev hxy
      let idx : Fin 8 := k - i0
      have hidx_ne7 : idx.1 ≠ 7 := by
        intro h7
        have hidx7 : idx = 7 := Fin.ext h7
        have hk_eq : k = i0 - 1 := by
          have h1 : k - i0 = -(1 : Fin 8) := hidx7.trans (by decide)
          have h2 : k = -(1 : Fin 8) + i0 := eq_add_of_sub_eq h1
          simpa [sub_eq_add_neg, add_comm] using h2
        exact hkne hk_eq
      refine ⟨⟨idx.1, by omega⟩, ?_⟩
      dsimp [q, rot]
      have h2 : (⟨idx.1 + 1, by omega⟩ : Fin 8) = idx + 1 := by
        apply Fin.ext; change idx.1 + 1 = (idx.1 + 1) % 8; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [h2]
      have ha : i0 + idx = k := add_sub_cancel i0 k
      have hb : i0 + (idx + 1) = k + 1 := by dsimp [idx]; rw [← add_assoc, add_sub_cancel]
      rw [ha, hb]
      exact hk

-- Splitting Q_{3+k} into (Fin 3 → Bool) × (Fin k → Bool)
def split3 {k : ℕ} (x : Fin (3 + k) → Bool) : (Fin 3 → Bool) × (Fin k → Bool) :=
  (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨3 + j.1, by omega⟩)

def merge3 {k : ℕ} (p : (Fin 3 → Bool) × (Fin k → Bool)) : Fin (3 + k) → Bool :=
  fun i => if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 3, by omega⟩

def equivProd3 (k : ℕ) : (Fin (3 + k) → Bool) ≃ (Fin 3 → Bool) × (Fin k → Bool) where
  toFun := split3
  invFun := merge3
  left_inv := fun x => by
    funext i; dsimp [split3, merge3]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv := fun ⟨u, y⟩ => by
    apply Prod.ext
    · funext i; dsimp [split3, merge3]; rw [dif_pos i.2]
    · funext j; dsimp [split3, merge3]
      rw [dif_neg (by omega : ¬ (3 + j.1 < 3))]
      congr 1; apply Fin.ext; dsimp only; omega

lemma hypercube_adj_merge3_left {k : ℕ} {u1 u2 : Fin 3 → Bool} (y : Fin k → Bool)
    (h : (hypercube 3).Adj u1 u2) :
    (hypercube (3 + k)).Adj (merge3 (u1, y)) (merge3 (u2, y)) := by
  rw [hypercube_adj_iff_exists_unique] at h ⊢
  obtain ⟨i, hi, huniq⟩ := h
  refine ⟨⟨i.1, by omega⟩, by dsimp [merge3]; rw [dif_pos i.2, dif_pos i.2]; exact hi, fun j hj => ?_⟩
  dsimp [merge3] at hj
  split_ifs at hj with hlt
  · have := huniq ⟨j.1, hlt⟩ hj
    exact Fin.ext (congrArg (fun x : Fin 3 => x.1) this)
  · exact absurd rfl hj

lemma hypercube_adj_merge3_right {k : ℕ} (u : Fin 3 → Bool) {y1 y2 : Fin k → Bool}
    (h : (hypercube k).Adj y1 y2) :
    (hypercube (3 + k)).Adj (merge3 (u, y1)) (merge3 (u, y2)) := by
  rw [hypercube_adj_iff_exists_unique] at h ⊢
  obtain ⟨i, hi, huniq⟩ := h
  refine ⟨⟨3 + i.1, by omega⟩, ?_, fun j hj => ?_⟩
  · dsimp [merge3]
    rw [dif_neg (by omega : ¬ (3 + i.1 < 3)), dif_neg (by omega : ¬ (3 + i.1 < 3))]
    have hsub : (⟨3 + i.1 - 3, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    rw [hsub]; exact hi
  · dsimp [merge3] at hj
    split_ifs at hj with hlt
    · exact absurd rfl hj
    · have := huniq ⟨j.1 - 3, by omega⟩ hj
      have hv : j.1 - 3 = i.1 := congrArg (fun x : Fin k => x.1) this
      exact Fin.ext (by dsimp only; omega)

-- Case 2: k ≥ 1, M uses only coordinates < 3, and some fiber y* misses vertex u*
lemma case_imperfect_fiber {k : ℕ} (hk : 1 ≤ k) (M : (hypercube (3 + k)).Subgraph)
    (hM : M.IsMatching)
    (hdirs : ∀ x y, M.Adj x y → ∀ i : Fin (3 + k), x i ≠ y i → i.1 < 3)
    (uStar : Fin 3 → Bool) (yStar : Fin k → Bool)
    (hmiss : ∀ z, ¬ M.Adj (merge3 (uStar, yStar)) z) :
    ∃ (a : Fin (3 + k) → Bool) (p : (hypercube (3 + k)).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  let m : ℕ := 2 ^ k
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hm_even : m % 2 = 0 := by
    have : 2 ∣ m := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd this
  have : NeZero m := ⟨by omega⟩
  let g := gray k hk
  let shift : Fin m := g.symm yStar + 1
  let ySeq : Fin m ≃ (Fin k → Bool) :=
    { toFun := fun r => g (r + shift)
      invFun := fun y => g.symm y - shift
      left_inv := fun r => by simp
      right_inv := fun y => by simp }
  have hySeq_last : ySeq ⟨m - 1, by omega⟩ = yStar := by
    dsimp [ySeq, shift]
    have h1 : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
      apply Fin.ext
      have h1m : (1 : Fin m).1 = 1 := Nat.mod_eq_of_lt (lt_of_lt_of_le Nat.one_lt_two hm_ge2)
      change (m - 1 + (1 : Fin m).1) % m = 0
      rw [h1m, show m - 1 + 1 = m by omega, Nat.mod_self]
    have h2 : (⟨m - 1, by omega⟩ : Fin m) + (g.symm yStar + 1) = g.symm yStar := by
      calc (⟨m - 1, by omega⟩ : Fin m) + (g.symm yStar + 1)
          = ((⟨m - 1, by omega⟩ : Fin m) + 1) + g.symm yStar := by abel
        _ = 0 + g.symm yStar := by rw [h1]
        _ = g.symm yStar := zero_add _
    rw [h2, Equiv.apply_symm_apply]
  have hySeq_adj : ∀ r : Fin m, (hypercube k).Adj (ySeq r) (ySeq (r + 1)) := by
    intro r
    dsimp [ySeq]
    rw [show r + 1 + shift = (r + shift) + 1 by abel]
    exact gray_adj k hk (r + shift)
  -- Fiber matching M_y on Q_3 for each y : Fin k → Bool
  let Mfib : (Fin k → Bool) → (hypercube 3).Subgraph := fun y =>
    { verts := {u | ∃ w, M.Adj (merge3 (u, y)) (merge3 (w, y))}
      Adj := fun u w => M.Adj (merge3 (u, y)) (merge3 (w, y))
      adj_sub := fun {u w} h => by
        have hadj := M.adj_sub h
        rw [hypercube_adj_iff_exists_unique] at hadj ⊢
        obtain ⟨i, hi, huniq⟩ := hadj
        have hi3 : i.1 < 3 := hdirs _ _ h i hi
        refine ⟨⟨i.1, hi3⟩, ?_, fun j hj => ?_⟩
        · dsimp [merge3] at hi; rw [dif_pos hi3, dif_pos hi3] at hi; exact hi
        · have h1 := huniq ⟨j.1, by omega⟩ (by dsimp [merge3]; rw [dif_pos j.2, dif_pos j.2]; exact hj)
          exact Fin.ext (congrArg (fun x : Fin (3 + k) => x.1) h1)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hMfib_match : ∀ y, (Mfib y).IsMatching := by
    intro y u hu
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, hw, fun w' hw' => ?_⟩
    have hmerge := hM.eq_of_adj_left hw' hw
    exact congrArg Prod.fst ((equivProd3 k).symm.injective hmerge)
  -- Build greedy sequence of endpoints u_0 = uStar, u_1, ..., u_{m-1} and paths for r < m - 1
  let nextEnd : ∀ (r : ℕ) (_ : r < m), (Fin 3 → Bool) → (Fin 3 → Bool) := fun r hr u =>
    Classical.choose (q3_step (Mfib (ySeq ⟨r, hr⟩)) (hMfib_match _) u)
  let uAt : ℕ → (Fin 3 → Bool) := fun r =>
    Nat.rec uStar (fun j cur => if hj : j < m then nextEnd j hj cur else cur) r
  have huAt_zero : uAt 0 = uStar := rfl
  have huAt_succ : ∀ j (hj : j < m), uAt (j + 1) = nextEnd j hj (uAt j) := fun j hj => by
    dsimp [uAt]; rw [dif_pos hj]
  have huAt_par : ∀ r ≤ m, parity3 (uAt r) = if r % 2 = 0 then parity3 uStar else !(parity3 uStar) := by
    intro r
    induction r with
    | zero => intro _; simp [huAt_zero]
    | succ j ih =>
      intro hj
      rw [huAt_succ j (by omega)]
      have hspec := Classical.choose_spec (q3_step (Mfib (ySeq ⟨j, by omega⟩)) (hMfib_match _) (uAt j))
      obtain ⟨_, hne, _⟩ := hspec
      have hprev := ih (by omega)
      change parity3 (nextEnd j (by omega) (uAt j)) ≠ parity3 (uAt j) at hne
      rw [hprev] at hne
      by_cases hev : j % 2 = 0
      · have hodd : ¬ (j + 1) % 2 = 0 := by omega
        rw [if_pos hev] at hne
        rw [if_neg hodd]
        cases ha : parity3 (nextEnd j (by omega) (uAt j)) <;> cases hb : parity3 uStar <;> simp_all
      · have hev' : (j + 1) % 2 = 0 := by omega
        rw [if_neg hev] at hne
        rw [if_pos hev']
        cases ha : parity3 (nextEnd j (by omega) (uAt j)) <;> cases hb : parity3 uStar <;> simp_all
  -- Path on fiber r < m - 1 from uAt r to uAt (r + 1)
  have hfib_path : ∀ r : Fin m,
      ∃ q : Fin 8 ≃ (Fin 3 → Bool),
        q 0 = uAt r.1 ∧ q ⟨7, by decide⟩ = uAt ((r + 1).1) ∧
        (∀ i : Fin 7, (hypercube 3).Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)) ∧
        (∀ x y : Fin 3 → Bool, (Mfib (ySeq r)).Adj x y →
          ∃ i : Fin 7, s(x, y) = s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩)) := by
    intro r
    have h1m : (1 : Fin m).1 = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : r.1 + 1 = m
    · -- Final fiber r = m - 1: ySeq r = yStar, close from uAt (m - 1) to uAt 0 = uStar via q3_close!
      have hr_eq : r = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hr1 : (r + 1).1 = 0 := by
        change (r.1 + (1 : Fin m).1) % m = 0
        rw [h1m, hlast, Nat.mod_self]
      have hy_star : ySeq r = yStar := by rw [hr_eq, hySeq_last]
      have hmiss_fib : ∀ w, ¬ (Mfib (ySeq r)).Adj uStar w := by
        intro w hw; rw [hy_star] at hw; exact hmiss (merge3 (w, yStar)) hw
      have hpar_last : parity3 uStar ≠ parity3 (uAt r.1) := by
        rw [huAt_par r.1 (by omega), if_neg (by omega : ¬ r.1 % 2 = 0)]
        cases parity3 uStar <;> decide
      obtain ⟨qRev, hq0, hq7, hqadj, hqM⟩ :=
        q3_close (Mfib (ySeq r)) (hMfib_match _) uStar (uAt r.1) hmiss_fib hpar_last
      let rev8 : Fin 8 ≃ Fin 8 := {
        toFun := fun j => ⟨7 - j.1, by omega⟩
        invFun := fun j => ⟨7 - j.1, by omega⟩
        left_inv := fun j => Fin.ext (by dsimp only; omega)
        right_inv := fun j => Fin.ext (by dsimp only; omega)
      }
      let q := rev8.trans qRev
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · dsimp [q, rev8]; exact hq7
      · rw [hr1, huAt_zero]; dsimp [q, rev8]; exact hq0
      · intro i
        dsimp [q, rev8]
        have hstep := hqadj ⟨6 - i.1, by omega⟩
        have h1 : (⟨6 - i.1, by omega⟩ : Fin 8) = ⟨7 - (i.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨6 - i.1 + 1, by omega⟩ : Fin 8) = ⟨7 - i.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2] at hstep
        exact hstep.symm
      · intro x y hxy
        obtain ⟨i, hi⟩ := hqM x y hxy
        refine ⟨⟨6 - i.1, by omega⟩, ?_⟩
        dsimp [q, rev8]
        have h1 : (⟨7 - (6 - i.1), by omega⟩ : Fin 8) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨7 - (6 - i.1 + 1), by omega⟩ : Fin 8) = ⟨i.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
        exact hi.trans Sym2.eq_swap
    · -- Non-final fiber r < m - 1: use greedy step q3_step!
      have hr1 : (r + 1).1 = r.1 + 1 := by
        change (r.1 + (1 : Fin m).1) % m = r.1 + 1
        rw [h1m, Nat.mod_eq_of_lt (by omega)]
      have hspec := Classical.choose_spec (q3_step (Mfib (ySeq r)) (hMfib_match _) (uAt r.1))
      obtain ⟨q, _, hq0, hq7, hqadj, hqM⟩ := hspec
      refine ⟨q, hq0, ?_, hqadj, hqM⟩
      rw [hr1, huAt_succ r.1 r.2]
      exact hq7
  let qFib : Fin m → (Fin 8 ≃ (Fin 3 → Bool)) := fun r => Classical.choose (hfib_path r)
  have hqFib : ∀ r : Fin m,
      qFib r 0 = uAt r.1 ∧ qFib r ⟨7, by decide⟩ = uAt ((r + 1).1) ∧
      (∀ i : Fin 7, (hypercube 3).Adj (qFib r ⟨i.1, by omega⟩) (qFib r ⟨i.1 + 1, by omega⟩)) ∧
      (∀ x y : Fin 3 → Bool, (Mfib (ySeq r)).Adj x y →
        ∃ i : Fin 7, s(x, y) = s(qFib r ⟨i.1, by omega⟩, qFib r ⟨i.1 + 1, by omega⟩)) :=
    fun r => Classical.choose_spec (hfib_path r)
  -- Assemble global cyclic bijection c : Fin (m * 8) ≃ (Fin (3 + k) → Bool)
  let N : ℕ := m * 8
  have hN_card : N = Fintype.card (Fin (3 + k) → Bool) := by
    dsimp [N, m]
    simp [pow_add]
    ring
  have hN_ge3 : 3 ≤ N := by dsimp [N]; omega
  have : NeZero N := ⟨by omega⟩
  let cfun : Fin N → (Fin (3 + k) → Bool) := fun t =>
    merge3 (qFib ⟨t.1 / 8, by dsimp [N] at t; omega⟩ ⟨t.1 % 8, by omega⟩,
            ySeq ⟨t.1 / 8, by dsimp [N] at t; omega⟩)
  have hcfun_inj : Function.Injective cfun := by
    intro t1 t2 heq
    have hprod := (equivProd3 k).symm.injective heq
    have hy := ySeq.injective (congrArg Prod.snd hprod)
    have hdiv : t1.1 / 8 = t2.1 / 8 := congrArg (fun x : Fin m => x.1) hy
    have hu_raw := congrArg Prod.fst hprod
    have hfin_eq : (⟨t1.1 / 8, by dsimp [N] at t1; omega⟩ : Fin m) =
        ⟨t2.1 / 8, by dsimp [N] at t2; omega⟩ := Fin.ext hdiv
    rw [hfin_eq] at hu_raw
    have hmod : t1.1 % 8 = t2.1 % 8 := congrArg (fun x : Fin 8 => x.1) ((qFib _).injective hu_raw)
    exact Fin.ext (by omega)
  let c : Fin N ≃ (Fin (3 + k) → Bool) :=
    Equiv.ofBijective cfun ((Fintype.bijective_iff_injective_and_card cfun).mpr
      ⟨hcfun_inj, by simp [hN_card]⟩)
  have h1N : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
  have h1m : (1 : Fin m).1 = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have hadj_c : ∀ t : Fin N, (hypercube (3 + k)).Adj (c t) (c (t + 1)) := by
    intro t
    change (hypercube (3 + k)).Adj (cfun t) (cfun (t + 1))
    dsimp [cfun]
    let r : Fin m := ⟨t.1 / 8, by dsimp [N] at t; omega⟩
    let j : ℕ := t.1 % 8
    by_cases hj7 : j < 7
    · have ht1 : (t + 1).1 = t.1 + 1 := by
        change (t.1 + (1 : Fin N).1) % N = t.1 + 1
        rw [h1N, Nat.mod_eq_of_lt (by dsimp [N, j] at *; omega)]
      have hdiv1 : (t + 1).1 / 8 = r.1 := by dsimp [r, j] at *; omega
      have hmod1 : (t + 1).1 % 8 = j + 1 := by dsimp [j] at *; omega
      have hr_eq : (⟨(t + 1).1 / 8, by have := (t + 1).2; dsimp [N] at this; omega⟩ : Fin m) = r := Fin.ext hdiv1
      have hj_eq : (⟨(t + 1).1 % 8, by omega⟩ : Fin 8) = ⟨j + 1, by omega⟩ := Fin.ext hmod1
      rw [hr_eq, hj_eq]
      exact hypercube_adj_merge3_left (ySeq r) ((hqFib r).2.2.1 ⟨j, hj7⟩)
    · have hj_eq7 : j = 7 := by dsimp [j] at *; omega
      have ht_lt : t.1 < N := t.2
      have hmod0 : (t + 1).1 % 8 = 0 := by
        change ((t.1 + (1 : Fin N).1) % N) % 8 = 0
        rw [h1N]
        by_cases hlast : t.1 + 1 = N
        · rw [hlast, Nat.mod_self]
        · have ht1_lt : t.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt ht1_lt]
          dsimp [j] at hj_eq7; omega
      have hdiv1 : (⟨(t + 1).1 / 8, by have hlt : (t + 1).1 < m * 8 := (t + 1).2; omega⟩ : Fin m) = r + 1 := by
        apply Fin.ext
        change (t + 1).1 / 8 = (r.1 + (1 : Fin m).1) % m
        rw [h1m]
        have ht1_val : (t + 1).1 = (t.1 + 1) % N := by
          change (t.1 + (1 : Fin N).1) % N = _; rw [h1N]
        rw [ht1_val]
        by_cases hlast : t.1 + 1 = N
        · rw [hlast, Nat.mod_self]
          have hr_last : r.1 + 1 = m := by dsimp [r, N, j] at *; omega
          rw [hr_last, Nat.mod_self]
        · have ht1_lt : t.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt ht1_lt]
          have hr_lt : r.1 + 1 < m := by dsimp [r, N, j] at *; omega
          rw [Nat.mod_eq_of_lt hr_lt]
          dsimp [r, j] at *; omega
      have h7fin : (⟨t.1 % 8, by omega⟩ : Fin 8) = ⟨7, by decide⟩ := Fin.ext hj_eq7
      have h0fin : (⟨(t + 1).1 % 8, by omega⟩ : Fin 8) = 0 := Fin.ext hmod0
      rw [hdiv1, h7fin, h0fin, (hqFib r).2.1, (hqFib (r + 1)).1]
      exact hypercube_adj_merge3_right (uAt (r + 1).1) (hySeq_adj r)
  obtain ⟨p, hcyc, hedges⟩ := cycleOfEquiv hN_ge3 c hadj_c
  refine ⟨c 0, p, hcyc, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : M.Adj x y := he
    have hy_eq : (split3 x).2 = (split3 y).2 := by
      funext j
      by_contra hne
      have hlt3 := hdirs x y hxy ⟨3 + j.1, by omega⟩ hne
      dsimp only at hlt3
      omega
    let y0 : Fin k → Bool := (split3 x).2
    let r : Fin m := ySeq.symm y0
    have hyr : ySeq r = y0 := ySeq.apply_symm_apply y0
    have hmfib : (Mfib (ySeq r)).Adj (split3 x).1 (split3 y).1 := by
      dsimp [Mfib]
      rw [hyr]
      have hx_eq : merge3 ((split3 x).1, y0) = x := (equivProd3 k).left_inv x
      have hy_eq' : merge3 ((split3 y).1, y0) = y := by
        dsimp [y0]; rw [hy_eq]; exact (equivProd3 k).left_inv y
      rw [hx_eq, hy_eq']
      exact hxy
    obtain ⟨j, hj⟩ := (hqFib r).2.2.2 (split3 x).1 (split3 y).1 hmfib
    let t : Fin N := ⟨r.1 * 8 + j.1, by dsimp [N]; omega⟩
    have ht1 : t + 1 = ⟨r.1 * 8 + (j.1 + 1), by dsimp [N]; omega⟩ := by
      apply Fin.ext
      change (t.1 + (1 : Fin N).1) % N = r.1 * 8 + (j.1 + 1)
      rw [h1N, Nat.mod_eq_of_lt (by dsimp [t, N]; omega)]
      dsimp [t]; omega
    have hct : c t = merge3 (qFib r ⟨j.1, by omega⟩, y0) := by
      change cfun t = _
      dsimp [cfun, t]
      have hdiv : (r.1 * 8 + j.1) / 8 = r.1 := by omega
      have hmod : (r.1 * 8 + j.1) % 8 = j.1 := by omega
      have hr_fin : (⟨(r.1 * 8 + j.1) / 8, by omega⟩ : Fin m) = r := Fin.ext hdiv
      have hj_fin : (⟨(r.1 * 8 + j.1) % 8, by omega⟩ : Fin 8) = ⟨j.1, by omega⟩ := Fin.ext hmod
      rw [hr_fin, hj_fin, hyr]
    have hct1 : c (t + 1) = merge3 (qFib r ⟨j.1 + 1, by omega⟩, y0) := by
      rw [ht1]
      change cfun ⟨r.1 * 8 + (j.1 + 1), _⟩ = _
      dsimp [cfun]
      have hdiv : (r.1 * 8 + (j.1 + 1)) / 8 = r.1 := by omega
      have hmod : (r.1 * 8 + (j.1 + 1)) % 8 = j.1 + 1 := by omega
      have hr_fin : (⟨(r.1 * 8 + (j.1 + 1)) / 8, by omega⟩ : Fin m) = r := Fin.ext hdiv
      have hj_fin : (⟨(r.1 * 8 + (j.1 + 1)) % 8, by omega⟩ : Fin 8) = ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
      rw [hr_fin, hj_fin, hyr]
    have hxy_sym : s(x, y) = s(c t, c (t + 1)) := by
      have hmap := congrArg (Sym2.map (fun u => merge3 (u, y0))) hj
      simp only [Sym2.map_mk] at hmap
      have hx_eq : merge3 ((split3 x).1, y0) = x := (equivProd3 k).left_inv x
      have hy_eq' : merge3 ((split3 y).1, y0) = y := by
        dsimp [y0]; rw [hy_eq]; exact (equivProd3 k).left_inv y
      rw [hx_eq, hy_eq', ← hct, ← hct1] at hmap
      exact hmap
    rw [hxy_sym]
    exact hedges t

-- Main theorem for all d ≥ 2 and matchings spanning ≤ 3 directions
theorem main_H1 :
    OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1.H1 := by
  intro d hd M hM hS
  by_cases hd2 : d = 2
  · subst hd2; exact case_d_eq_two M
  · by_cases hd3eq : d = 3
    · subst hd3eq
      obtain ⟨c, hadj, hcov⟩ := q3_ham_cycle_of_matching M hM
      obtain ⟨p, hcyc, hedges⟩ := cycleOfEquiv (by decide : 3 ≤ 8) c hadj
      refine ⟨c 0, p, hcyc, fun e he => ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨i, hi⟩ := hcov x y he
        rw [hi]
        exact hedges i
    · have hd4 : 4 ≤ d := by omega
      obtain ⟨S, hScard, hSdir⟩ := hS
      have hcard_univ : (Finset.univ : Finset (Fin d)).card = d := by simp
      obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hScard (by simpa using (by omega : 3 ≤ d))
      let k : ℕ := d - 3
      have hk1 : 1 ≤ k := by omega
      have hdk : d = 3 + k := by omega
      have hcompl_card : (Finset.univ \ S' : Finset (Fin d)).card = k := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S')
        rw [hcard_univ, hS'card] at h1
        omega
      let eS : S' ≃ Fin 3 := (Fintype.equivFin S').trans (finCongr (by rw [Fintype.card_coe]; exact hS'card))
      let eC : (Finset.univ \ S' : Finset (Fin d)) ≃ Fin k :=
        (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe]; exact hcompl_card))
      let eSum : Fin d ≃ Fin 3 ⊕ Fin k :=
        { toFun := fun i =>
            if h : i ∈ S' then Sum.inl (eS ⟨i, h⟩)
            else Sum.inr (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
          invFun := fun
            | Sum.inl a => (eS.symm a).1
            | Sum.inr b => (eC.symm b).1
          left_inv := fun i => by
            dsimp only
            split_ifs with h
            · simp
            · simp
          right_inv := fun s => by
            rcases s with a | b
            · dsimp only
              rw [dif_pos (eS.symm a).2]
              simp
            · dsimp only
              have hnot : (eC.symm b).1 ∉ S' := (Finset.mem_sdiff.mp (eC.symm b).2).2
              rw [dif_neg hnot]
              simp }
      let eFin : Fin 3 ⊕ Fin k ≃ Fin (3 + k) := finSumFinEquiv
      let eCoord : Fin d ≃ Fin (3 + k) := eSum.trans eFin
      let iso := isoOfEquiv eCoord
      let M' : (hypercube (3 + k)).Subgraph := M.map iso.toHom
      have hM'_adj : ∀ x y, M'.Adj x y ↔ M.Adj (iso.symm x) (iso.symm y) := by
        intro x y
        constructor
        · rintro ⟨x0, y0, hxy0, rfl, rfl⟩
          simpa [iso.symm_apply_apply] using hxy0
        · intro hxy
          exact ⟨iso.symm x, iso.symm y, hxy, iso.apply_symm_apply x, iso.apply_symm_apply y⟩
      have hM'_match : M'.IsMatching := by
        intro x hx
        have hex : ∃ y, M'.Adj x y := by
          rcases hx with ⟨x0, hx0, rfl⟩
          obtain ⟨y0, hy0, _⟩ := hM hx0
          exact ⟨iso y0, x0, y0, hy0, rfl, rfl⟩
        obtain ⟨y, hxy⟩ := hex
        refine ⟨y, hxy, fun y' hxy' => ?_⟩
        exact iso.symm.injective (hM.eq_of_adj_left ((hM'_adj x y').mp hxy') ((hM'_adj x y).mp hxy))
      have hM'_dirs : ∀ x y, M'.Adj x y → ∀ j : Fin (3 + k), x j ≠ y j → j.1 < 3 := by
        intro x y hxy j hjne
        have horig := (hM'_adj x y).mp hxy
        let i : Fin d := eCoord.symm j
        have hine : iso.symm x i ≠ iso.symm y i := by
          have hx : iso.symm x i = x j := by
            dsimp [iso, isoOfEquiv, i]; simp
          have hy : iso.symm y i = y j := by
            dsimp [iso, isoOfEquiv, i]; simp
          rwa [hx, hy]
        have hiS' : i ∈ S' := hSS' (hSdir (iso.symm x) (iso.symm y) horig i hine)
        have hj_eq : j = eCoord i := (eCoord.apply_symm_apply j).symm
        rw [hj_eq]
        dsimp [eCoord, eSum, eFin]
        rw [dif_pos hiS']
        simp
      -- Solve M' on hypercube (3 + k) with k ≥ 1
      have hsol' : ∃ (a' : Fin (3 + k) → Bool) (p' : (hypercube (3 + k)).Walk a' a'),
          p'.IsHamiltonianCycle ∧ ∀ e ∈ M'.edgeSet, e ∈ p'.edges := by
        by_cases hperf : ∀ x : Fin (3 + k) → Bool, ∃ y, M'.Adj x y
        · -- Case 1: M' is a perfect matching of Q_{3+k} -> Fink's (2007) theorem!
          let f : (Fin (3 + k) → Bool) → (Fin (3 + k) → Bool) := fun x => Classical.choose (hperf x)
          have hf_adjM : ∀ x, M'.Adj x (f x) := fun x => Classical.choose_spec (hperf x)
          have hf_fpf : IsFpfInv f := by
            refine ⟨fun x => ?_, fun x hx => ?_⟩
            · exact hM'_match.eq_of_adj_left (hf_adjM (f x)) (hf_adjM x).symm
            · have hloop : (hypercube (3 + k)).Adj x x := by
                have := M'.adj_sub (hf_adjM x)
                rwa [hx] at this
              exact (hypercube (3 + k)).loopless.irrefl x hloop
          obtain ⟨g, hg, hg_adj, hconn⟩ := fink_theorem (3 + k) (by omega) f hf_fpf
          obtain ⟨a', p', hcyc', hcov'⟩ :=
            fpfInv_cycle_of_connected (by omega) f g hf_fpf hg
              (fun x => M'.adj_sub (hf_adjM x)) hg_adj hconn
          refine ⟨a', p', hcyc', fun e he => ?_⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hyeq : y = f x := hM'_match.eq_of_adj_left he (hf_adjM x)
            rw [hyeq]
            exact hcov' x
        · -- Case 2: some vertex (uStar, yStar) is missed by M' -> Gray-code fiber stitching!
          push Not at hperf
          obtain ⟨x0, hx0⟩ := hperf
          have hx0_merge : merge3 (split3 x0) = x0 := (equivProd3 k).left_inv x0
          exact case_imperfect_fiber hk1 M' hM'_match hM'_dirs (split3 x0).1 (split3 x0).2
            (by rw [hx0_merge]; exact hx0)
      -- Transport Hamiltonian cycle back along iso.symm
      obtain ⟨a', p', hcyc', hcov'⟩ := hsol'
      obtain ⟨p, hcyc, hpedges⟩ := transport_ham_cycle iso.symm hcyc'
      refine ⟨iso.symm a', p, hcyc, fun e he => ?_⟩
      rw [hpedges, List.mem_map]
      induction e using Sym2.ind with
      | _ x y =>
        have hxy' : M'.Adj (iso x) (iso y) := (hM'_adj (iso x) (iso y)).mpr (by
          simpa [iso.symm_apply_apply] using he)
        refine ⟨s(iso x, iso y), hcov' _ hxy', ?_⟩
        simp [Sym2.map_mk]

end HypercubeThreeDirs

theorem OMA.solution :
    OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1.H1 :=
  HypercubeThreeDirs.main_H1
