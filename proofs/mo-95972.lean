import OMAStatements.S_mo_95972

-- Problem: Endomorphismrings of maximal submodules (MathOverflow 95972).
-- Upstream: formal-conjectures statements/mo-95972.lean:0 (declaration OMA.S_mo_95972.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)
-- Disproof via 6-dimensional representations of the Kronecker quiver over F_2.

namespace MO95972Disproof

abbrev F2 := ZMod 2

/-- The 4-dimensional Kronecker path algebra `F2(0 => 1)` with basis `e0, e1, a, b`. -/
structure KAlg where
  e0 : F2
  e1 : F2
  a : F2
  b : F2
deriving DecidableEq

lemma KAlg.ext {x y : KAlg} (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1)
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases h0; cases h1; cases ha; cases hb; rfl

instance : Zero KAlg := ⟨⟨0, 0, 0, 0⟩⟩
instance : One KAlg := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add KAlg := ⟨fun x y => ⟨x.e0 + y.e0, x.e1 + y.e1, x.a + y.a, x.b + y.b⟩⟩
instance : Neg KAlg := ⟨fun x => ⟨-x.e0, -x.e1, -x.a, -x.b⟩⟩
instance : Sub KAlg := ⟨fun x y => ⟨x.e0 - y.e0, x.e1 - y.e1, x.a - y.a, x.b - y.b⟩⟩
instance : Mul KAlg := ⟨fun x y =>
  ⟨x.e0 * y.e0, x.e1 * y.e1, x.e1 * y.a + x.a * y.e0, x.e1 * y.b + x.b * y.e0⟩⟩
instance : SMul F2 KAlg := ⟨fun c x => ⟨c * x.e0, c * x.e1, c * x.a, c * x.b⟩⟩

@[simp] lemma zero_e0 : (0 : KAlg).e0 = 0 := rfl
@[simp] lemma zero_e1 : (0 : KAlg).e1 = 0 := rfl
@[simp] lemma zero_a : (0 : KAlg).a = 0 := rfl
@[simp] lemma zero_b : (0 : KAlg).b = 0 := rfl
@[simp] lemma one_e0 : (1 : KAlg).e0 = 1 := rfl
@[simp] lemma one_e1 : (1 : KAlg).e1 = 1 := rfl
@[simp] lemma one_a : (1 : KAlg).a = 0 := rfl
@[simp] lemma one_b : (1 : KAlg).b = 0 := rfl
@[simp] lemma add_e0 (x y : KAlg) : (x + y).e0 = x.e0 + y.e0 := rfl
@[simp] lemma add_e1 (x y : KAlg) : (x + y).e1 = x.e1 + y.e1 := rfl
@[simp] lemma add_a (x y : KAlg) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : KAlg) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_e0 (x : KAlg) : (-x).e0 = -x.e0 := rfl
@[simp] lemma neg_e1 (x : KAlg) : (-x).e1 = -x.e1 := rfl
@[simp] lemma neg_a (x : KAlg) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : KAlg) : (-x).b = -x.b := rfl
@[simp] lemma sub_e0 (x y : KAlg) : (x - y).e0 = x.e0 - y.e0 := rfl
@[simp] lemma sub_e1 (x y : KAlg) : (x - y).e1 = x.e1 - y.e1 := rfl
@[simp] lemma sub_a (x y : KAlg) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : KAlg) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_e0 (x y : KAlg) : (x * y).e0 = x.e0 * y.e0 := rfl
@[simp] lemma mul_e1 (x y : KAlg) : (x * y).e1 = x.e1 * y.e1 := rfl
@[simp] lemma mul_a (x y : KAlg) : (x * y).a = x.e1 * y.a + x.a * y.e0 := rfl
@[simp] lemma mul_b (x y : KAlg) : (x * y).b = x.e1 * y.b + x.b * y.e0 := rfl
@[simp] lemma smul_e0 (c : F2) (x : KAlg) : (c • x).e0 = c * x.e0 := rfl
@[simp] lemma smul_e1 (c : F2) (x : KAlg) : (c • x).e1 = c * x.e1 := rfl
@[simp] lemma smul_a (c : F2) (x : KAlg) : (c • x).a = c * x.a := rfl
@[simp] lemma smul_b (c : F2) (x : KAlg) : (c • x).b = c * x.b := rfl

instance : Ring KAlg where
  add_assoc a b c := by apply KAlg.ext <;> simp [add_assoc]
  zero_add a := by apply KAlg.ext <;> simp
  add_zero a := by apply KAlg.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply KAlg.ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by apply KAlg.ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by apply KAlg.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply KAlg.ext <;> simp <;> ring
  one_mul a := by apply KAlg.ext <;> simp
  mul_one a := by apply KAlg.ext <;> simp
  left_distrib a b c := by apply KAlg.ext <;> simp <;> ring
  right_distrib a b c := by apply KAlg.ext <;> simp <;> ring
  zero_mul a := by apply KAlg.ext <;> simp
  mul_zero a := by apply KAlg.ext <;> simp

instance : Algebra F2 KAlg where
  algebraMap :=
    { toFun := fun c => ⟨c, c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply KAlg.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply KAlg.ext <;> simp }
  smul_def' c x := by apply KAlg.ext <;> simp
  commutes' c x := by apply KAlg.ext <;> simp [mul_comm]

instance : Fintype KAlg :=
  Fintype.ofEquiv (F2 × F2 × F2 × F2)
    { toFun := fun ⟨e0, e1, a, b⟩ => ⟨e0, e1, a, b⟩
      invFun := fun ⟨e0, e1, a, b⟩ => ⟨e0, e1, a, b⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

instance : FiniteDimensional F2 KAlg := by
  let e : (Fin 4 → F2) ≃ₗ[F2] KAlg :=
    { toFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      invFun := fun x => ![x.e0, x.e1, x.a, x.b]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

def algE0 : KAlg := ⟨1, 0, 0, 0⟩
def algE1 : KAlg := ⟨0, 1, 0, 0⟩
def algA  : KAlg := ⟨0, 0, 1, 0⟩
def algB  : KAlg := ⟨0, 0, 0, 1⟩

/-- A Kronecker quiver representation of dimension `(d0, d1)` with matrices `A, B`. -/
structure KMod {d0 d1 : ℕ} (A B : Matrix (Fin d1) (Fin d0) F2) where
  v0 : Fin d0 → F2
  v1 : Fin d1 → F2
deriving DecidableEq

lemma KMod.ext {d0 d1 : ℕ} {A B : Matrix (Fin d1) (Fin d0) F2} {x y : KMod A B}
    (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl

namespace KMod

variable {d0 d1 : ℕ} {A B : Matrix (Fin d1) (Fin d0) F2}

instance : Zero (KMod A B) := ⟨⟨0, 0⟩⟩
instance : Add (KMod A B) := ⟨fun x y => ⟨x.v0 + y.v0, x.v1 + y.v1⟩⟩
instance : Neg (KMod A B) := ⟨fun x => ⟨-x.v0, -x.v1⟩⟩
instance : Sub (KMod A B) := ⟨fun x y => ⟨x.v0 - y.v0, x.v1 - y.v1⟩⟩


instance : AddCommGroup (KMod A B) where
  add_assoc a b c := by apply KMod.ext <;> (funext i; exact add_assoc _ _ _)
  zero_add a := by apply KMod.ext <;> (funext i; exact zero_add _)
  add_zero a := by apply KMod.ext <;> (funext i; exact add_zero _)
  nsmul := nsmulRec
  add_comm a b := by apply KMod.ext <;> (funext i; exact add_comm _ _)
  zsmul := zsmulRec
  neg_add_cancel a := by apply KMod.ext <;> (funext i; exact neg_add_cancel _)
  sub_eq_add_neg a b := by apply KMod.ext <;> (funext i; exact sub_eq_add_neg _ _)

instance : Module F2 (KMod A B) where
  smul c x := ⟨c • x.v0, c • x.v1⟩
  one_smul x := by apply KMod.ext <;> (funext i; exact one_mul _)
  mul_smul c d x := by apply KMod.ext <;> (funext i; exact mul_assoc _ _ _)
  smul_zero c := by apply KMod.ext <;> (funext i; exact mul_zero _)
  smul_add c x y := by apply KMod.ext <;> (funext i; exact mul_add _ _ _)
  add_smul c d x := by apply KMod.ext <;> (funext i; exact add_mul _ _ _)
  zero_smul x := by apply KMod.ext <;> (funext i; exact zero_mul _)

instance : Module KAlg (KMod A B) where
  smul r x := ⟨r.e0 • x.v0, r.e1 • x.v1 + r.a • (A.mulVec x.v0) + r.b • (B.mulVec x.v0)⟩
  one_smul x := by
    apply KMod.ext
    · funext i; change (1 : F2) * x.v0 i = x.v0 i; exact one_mul _
    · funext i
      change (1 : F2) * x.v1 i + (0 : F2) * (A.mulVec x.v0) i + (0 : F2) * (B.mulVec x.v0) i = x.v1 i
      ring
  mul_smul r s x := by
    apply KMod.ext
    · funext i; change (r.e0 * s.e0) * x.v0 i = r.e0 * (s.e0 * x.v0 i); ring
    · funext i
      change (r.e1 * s.e1) * x.v1 i + (r.e1 * s.a + r.a * s.e0) * (A.mulVec x.v0) i +
          (r.e1 * s.b + r.b * s.e0) * (B.mulVec x.v0) i =
        r.e1 * (s.e1 * x.v1 i + s.a * (A.mulVec x.v0) i + s.b * (B.mulVec x.v0) i) +
          r.a * (A.mulVec (s.e0 • x.v0)) i + r.b * (B.mulVec (s.e0 • x.v0)) i
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
  smul_zero r := by
    apply KMod.ext
    · funext i; change r.e0 * (0 : F2) = 0; ring
    · funext i
      change r.e1 * (0 : F2) + r.a * (A.mulVec 0) i + r.b * (B.mulVec 0) i = 0
      simp only [Matrix.mulVec_zero, Pi.zero_apply]; ring
  smul_add r x y := by
    apply KMod.ext
    · funext i; change r.e0 * (x.v0 i + y.v0 i) = r.e0 * x.v0 i + r.e0 * y.v0 i; ring
    · funext i
      change r.e1 * (x.v1 i + y.v1 i) + r.a * (A.mulVec (x.v0 + y.v0)) i +
          r.b * (B.mulVec (x.v0 + y.v0)) i =
        (r.e1 * x.v1 i + r.a * (A.mulVec x.v0) i + r.b * (B.mulVec x.v0) i) +
          (r.e1 * y.v1 i + r.a * (A.mulVec y.v0) i + r.b * (B.mulVec y.v0) i)
      simp only [Matrix.mulVec_add, Pi.add_apply]; ring
  add_smul r s x := by
    apply KMod.ext
    · funext i; change (r.e0 + s.e0) * x.v0 i = r.e0 * x.v0 i + s.e0 * x.v0 i; ring
    · funext i
      change (r.e1 + s.e1) * x.v1 i + (r.a + s.a) * (A.mulVec x.v0) i +
          (r.b + s.b) * (B.mulVec x.v0) i =
        (r.e1 * x.v1 i + r.a * (A.mulVec x.v0) i + r.b * (B.mulVec x.v0) i) +
          (s.e1 * x.v1 i + s.a * (A.mulVec x.v0) i + s.b * (B.mulVec x.v0) i)
      ring
  zero_smul x := by
    apply KMod.ext
    · funext i; change (0 : F2) * x.v0 i = 0; ring
    · funext i
      change (0 : F2) * x.v1 i + (0 : F2) * (A.mulVec x.v0) i + (0 : F2) * (B.mulVec x.v0) i = 0
      ring

instance : IsScalarTower F2 KAlg (KMod A B) where
  smul_assoc c r x := by
    apply KMod.ext
    · funext i; change (c * r.e0) * x.v0 i = c * (r.e0 * x.v0 i); ring
    · funext i
      change (c * r.e1) * x.v1 i + (c * r.a) * (A.mulVec x.v0) i + (c * r.b) * (B.mulVec x.v0) i =
        c * (r.e1 * x.v1 i + r.a * (A.mulVec x.v0) i + r.b * (B.mulVec x.v0) i)
      ring

@[simp] lemma zero_v0 : (0 : KMod A B).v0 = 0 := rfl
@[simp] lemma zero_v1 : (0 : KMod A B).v1 = 0 := rfl
@[simp] lemma add_v0 (x y : KMod A B) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] lemma add_v1 (x y : KMod A B) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] lemma neg_v0 (x : KMod A B) : (-x).v0 = -x.v0 := rfl
@[simp] lemma neg_v1 (x : KMod A B) : (-x).v1 = -x.v1 := rfl
@[simp] lemma sub_v0 (x y : KMod A B) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] lemma sub_v1 (x y : KMod A B) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] lemma smul_f2_v0 (c : F2) (x : KMod A B) : (c • x).v0 = c • x.v0 := rfl
@[simp] lemma smul_f2_v1 (c : F2) (x : KMod A B) : (c • x).v1 = c • x.v1 := rfl
@[simp] lemma smul_alg_v0 (r : KAlg) (x : KMod A B) : (r • x).v0 = r.e0 • x.v0 := rfl
@[simp] lemma smul_alg_v1 (r : KAlg) (x : KMod A B) :
    (r • x).v1 = r.e1 • x.v1 + r.a • (A.mulVec x.v0) + r.b • (B.mulVec x.v0) := rfl

instance : Fintype (KMod A B) :=
  Fintype.ofEquiv ((Fin d0 → F2) × (Fin d1 → F2))
    { toFun := fun ⟨v0, v1⟩ => ⟨v0, v1⟩
      invFun := fun ⟨v0, v1⟩ => ⟨v0, v1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance : FiniteDimensional F2 (KMod A B) := by
  let e : ((Fin d0 → F2) × (Fin d1 → F2)) ≃ₗ[F2] KMod A B :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.v0, x.v1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

def toProdEquiv : KMod A B ≃ₗ[F2] (Fin d0 → F2) × (Fin d1 → F2) where
  toFun x := (x.v0, x.v1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_eq : Module.finrank F2 (KMod A B) = d0 + d1 := by
  rw [(toProdEquiv (A := A) (B := B)).finrank_eq, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

end KMod

-- Concrete matrices for M, N, A_mod, B_mod, P0, P2
def A_M : Matrix (Fin 3) (Fin 3) F2 := !![1, 0, 0; 0, 0, 0; 0, 1, 0]
def B_M : Matrix (Fin 3) (Fin 3) F2 := !![0, 0, 0; 1, 0, 0; 0, 0, 1]

def A_N : Matrix (Fin 3) (Fin 3) F2 := !![0, 0, 0; 0, 1, 0; 0, 0, 1]
def B_N : Matrix (Fin 3) (Fin 3) F2 := !![0, 0, 0; 0, 0, 1; 0, 1, 1]

def A_A : Matrix (Fin 4) (Fin 2) F2 := !![0, 0; 0, 0; 1, 0; 0, 1]
def B_A : Matrix (Fin 4) (Fin 2) F2 := !![0, 0; 0, 0; 0, 1; 1, 1]

def A_B : Matrix (Fin 2) (Fin 4) F2 := !![1, 0, 0, 0; 0, 1, 0, 0]
def B_B : Matrix (Fin 2) (Fin 4) F2 := !![0, 1, 0, 0; 1, 1, 0, 0]

def A_P0 : Matrix (Fin 1) (Fin 0) F2 := Matrix.of fun _ j => Fin.elim0 j
def B_P0 : Matrix (Fin 1) (Fin 0) F2 := Matrix.of fun _ j => Fin.elim0 j

def A_P2 : Matrix (Fin 3) (Fin 2) F2 := !![1, 0; 0, 1; 0, 0]
def B_P2 : Matrix (Fin 3) (Fin 2) F2 := !![0, 0; 1, 0; 0, 1]

abbrev ModM  := KMod A_M B_M
abbrev ModN  := KMod A_N B_N
abbrev ModA  := KMod A_A B_A
abbrev ModB  := KMod A_B B_B
abbrev ModP0 := KMod A_P0 B_P0
abbrev ModP2 := KMod A_P2 B_P2

-- Explicit short exact sequence 0 -> ModA -> ModM × ModM -> ModB -> 0
def sesF : ModA →ₗ[KAlg] ModM × ModM where
  toFun x :=
    (⟨![0, x.v0 0, x.v0 1], ![x.v1 0, x.v1 0 + x.v1 1, x.v1 2]⟩,
     ⟨![0, x.v0 1, x.v0 0 + x.v0 1], ![x.v1 1, x.v1 0, x.v1 3]⟩)
  map_add' x y := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;> simp <;> ring))
  map_smul' r x := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;>
      (simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, KMod.smul_alg_v0, KMod.smul_alg_v1]; simp [A_M, B_M, A_A, B_A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]; try ring)))

def sesG : ModM × ModM →ₗ[KAlg] ModB where
  toFun p :=
    ⟨![p.1.v0 0, p.2.v0 0, p.2.v0 1 + p.1.v0 2, p.2.v0 2 + p.1.v0 1 + p.1.v0 2],
     ![p.1.v1 0 + p.2.v1 1, p.1.v1 1 + p.2.v1 0 + p.2.v1 1]⟩
  map_add' p q := by
    apply KMod.ext <;> (funext i; fin_cases i <;> simp <;> ring)
  map_smul' r p := by
    apply KMod.ext <;> (funext i; fin_cases i <;>
      (simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, KMod.smul_alg_v0, KMod.smul_alg_v1]; simp [A_M, B_M, A_B, B_B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]; try ring))

lemma sesF_injective : Function.Injective sesF := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply KMod.ext
  · funext i; fin_cases i
    · simpa [sesF] using congrArg (fun m : ModM => m.v0 1) h1
    · simpa [sesF] using congrArg (fun m : ModM => m.v0 2) h1
  · funext i; fin_cases i
    · simpa [sesF] using congrArg (fun m : ModM => m.v1 0) h1
    · simpa [sesF] using congrArg (fun m : ModM => m.v1 0) h2
    · simpa [sesF] using congrArg (fun m : ModM => m.v1 2) h1
    · simpa [sesF] using congrArg (fun m : ModM => m.v1 2) h2

lemma ses_exact (p : ModM × ModM) (hp : sesG p = 0) : ∃ x : ModA, sesF x = p := by
  have h0 : p.1.v0 0 = 0 := by simpa [sesG] using congrArg (fun m : ModB => m.v0 0) hp
  have h1 : p.2.v0 0 = 0 := by simpa [sesG] using congrArg (fun m : ModB => m.v0 1) hp
  have h2 : p.2.v0 1 + p.1.v0 2 = 0 := by simpa [sesG] using congrArg (fun m : ModB => m.v0 2) hp
  have h3 : p.2.v0 2 + p.1.v0 1 + p.1.v0 2 = 0 := by
    simpa [sesG] using congrArg (fun m : ModB => m.v0 3) hp
  have h4 : p.1.v1 0 + p.2.v1 1 = 0 := by simpa [sesG] using congrArg (fun m : ModB => m.v1 0) hp
  have h5 : p.1.v1 1 + p.2.v1 0 + p.2.v1 1 = 0 := by
    simpa [sesG] using congrArg (fun m : ModB => m.v1 1) hp
  have eq_of_add_zero : ∀ s t : F2, s + t = 0 → s = t := by decide
  have h2' : p.2.v0 1 = p.1.v0 2 := eq_of_add_zero _ _ h2
  have h3' : p.2.v0 2 = p.1.v0 1 + p.1.v0 2 := by
    have : p.2.v0 2 + (p.1.v0 1 + p.1.v0 2) = 0 := by linear_combination h3
    exact eq_of_add_zero _ _ this
  have h4' : p.1.v1 0 = p.2.v1 1 := eq_of_add_zero _ _ h4
  have h5' : p.1.v1 1 = p.2.v1 1 + p.2.v1 0 := by
    have : p.1.v1 1 + (p.2.v1 1 + p.2.v1 0) = 0 := by linear_combination h5
    exact eq_of_add_zero _ _ this
  refine ⟨⟨![p.1.v0 1, p.1.v0 2], ![p.2.v1 1, p.2.v1 0, p.1.v1 2, p.2.v1 2]⟩, ?_⟩
  apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;>
    simp [sesF, h0, h1, h2', h3', h4', h5']))

-- Coordinate permutation isomorphism ModA × ModB ≃ₗ[KAlg] ModN × ModN
def abEquivNN : (ModA × ModB) ≃ₗ[KAlg] (ModN × ModN) where
  toFun p :=
    (⟨![p.2.v0 2, p.1.v0 0, p.1.v0 1], ![p.1.v1 0, p.1.v1 2, p.1.v1 3]⟩,
     ⟨![p.2.v0 3, p.2.v0 0, p.2.v0 1], ![p.1.v1 1, p.2.v1 0, p.2.v1 1]⟩)
  invFun q :=
    (⟨![q.1.v0 1, q.1.v0 2], ![q.1.v1 0, q.2.v1 0, q.1.v1 1, q.1.v1 2]⟩,
     ⟨![q.2.v0 1, q.2.v0 2, q.1.v0 0, q.2.v0 0], ![q.2.v1 1, q.2.v1 2]⟩)
  left_inv p := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;> rfl))
  right_inv q := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;> rfl))
  map_add' p q := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;> rfl))
  map_smul' r p := by
    apply Prod.ext <;> (apply KMod.ext <;> (funext i; fin_cases i <;>
      (simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, KMod.smul_alg_v0, KMod.smul_alg_v1]; simp [A_A, B_A, A_B, B_B, A_N, B_N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]; try ring)))

-- Left-exactness of Hom_KAlg(X, -) yields HomLE F2 KAlg ModM ModN
lemma homLE_MN : OMA.S_mo_95972.HomLE F2 KAlg ModM ModN := by
  refine ⟨by rw [KMod.finrank_eq, KMod.finrank_eq], ?_⟩
  intro X _ _ _ _ _
  let postG : (X →ₗ[KAlg] ModM × ModM) →ₗ[F2] (X →ₗ[KAlg] ModB) :=
    { toFun := fun φ => sesG.comp φ
      map_add' := fun φ ψ => by ext x; simp
      map_smul' := fun c φ => by ext x; simp }
  let postF : (X →ₗ[KAlg] ModA) →ₗ[F2] (X →ₗ[KAlg] ModM × ModM) :=
    { toFun := fun ψ => sesF.comp ψ
      map_add' := fun φ ψ => by apply LinearMap.ext; intro x; simp
      map_smul' := fun c φ => by apply LinearMap.ext; intro x; simp }
  have hker_le : LinearMap.ker postG ≤ LinearMap.range postF := by
    intro φ hφ
    have hgx : ∀ x : X, sesG (φ x) = 0 := fun x =>
      congrArg (fun f : X →ₗ[KAlg] ModB => f x) hφ
    choose ψ hψ using fun x => ses_exact (φ x) (hgx x)
    refine ⟨{
      toFun := ψ
      map_add' := fun x y => sesF_injective (by simp [hψ])
      map_smul' := fun r x => sesF_injective (by simp [hψ])
    }, ?_⟩
    apply LinearMap.ext
    intro x
    exact hψ x
  have h_rn : Module.finrank F2 (LinearMap.range postG) +
      Module.finrank F2 (LinearMap.ker postG) =
      Module.finrank F2 (X →ₗ[KAlg] ModM × ModM) :=
    LinearMap.finrank_range_add_finrank_ker postG
  have h1 : Module.finrank F2 (LinearMap.range postG) ≤ Module.finrank F2 (X →ₗ[KAlg] ModB) :=
    Submodule.finrank_le _
  have h2 : Module.finrank F2 (LinearMap.ker postG) ≤ Module.finrank F2 (X →ₗ[KAlg] ModA) := by
    calc Module.finrank F2 (LinearMap.ker postG)
        ≤ Module.finrank F2 (LinearMap.range postF) := Submodule.finrank_mono hker_le
      _ ≤ Module.finrank F2 (X →ₗ[KAlg] ModA) := LinearMap.finrank_range_le postF
  have hMM : Module.finrank F2 (X →ₗ[KAlg] ModM × ModM) =
      Module.finrank F2 (X →ₗ[KAlg] ModM) + Module.finrank F2 (X →ₗ[KAlg] ModM) := by
    let e : (X →ₗ[KAlg] ModM × ModM) ≃ₗ[F2] (X →ₗ[KAlg] ModM) × (X →ₗ[KAlg] ModM) :=
      { toFun := fun φ => ((LinearMap.fst KAlg ModM ModM).comp φ,
            (LinearMap.snd KAlg ModM ModM).comp φ)
        invFun := fun p => p.1.prod p.2
        left_inv := fun φ => by ext x <;> rfl
        right_inv := fun p => by apply Prod.ext <;> (ext x; rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hAB : Module.finrank F2 (X →ₗ[KAlg] ModA) + Module.finrank F2 (X →ₗ[KAlg] ModB) =
      Module.finrank F2 (X →ₗ[KAlg] ModN) + Module.finrank F2 (X →ₗ[KAlg] ModN) := by
    let e1 : ((X →ₗ[KAlg] ModA) × (X →ₗ[KAlg] ModB)) ≃ₗ[F2] (X →ₗ[KAlg] ModA × ModB) :=
      { toFun := fun p => p.1.prod p.2
        invFun := fun φ => ((LinearMap.fst KAlg ModA ModB).comp φ,
            (LinearMap.snd KAlg ModA ModB).comp φ)
        left_inv := fun p => by apply Prod.ext <;> (ext x; rfl)
        right_inv := fun φ => by ext x <;> rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e2 : (X →ₗ[KAlg] ModA × ModB) ≃ₗ[F2] (X →ₗ[KAlg] ModN × ModN) :=
      { toFun := fun φ => abEquivNN.toLinearMap.comp φ
        invFun := fun ψ => abEquivNN.symm.toLinearMap.comp ψ
        left_inv := fun φ => by apply LinearMap.ext; intro x; simp
        right_inv := fun ψ => by apply LinearMap.ext; intro x; simp
        map_add' := fun φ ψ => by apply LinearMap.ext; intro x; simp
        map_smul' := fun c φ => by apply LinearMap.ext; intro x; exact LinearMap.map_smul_of_tower abEquivNN.toLinearMap c (φ x) }
    let e3 : (X →ₗ[KAlg] ModN × ModN) ≃ₗ[F2] (X →ₗ[KAlg] ModN) × (X →ₗ[KAlg] ModN) :=
      { toFun := fun φ => ((LinearMap.fst KAlg ModN ModN).comp φ,
            (LinearMap.snd KAlg ModN ModN).comp φ)
        invFun := fun p => p.1.prod p.2
        left_inv := fun φ => by ext x <;> rfl
        right_inv := fun p => by apply Prod.ext <;> (ext x; rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he := ((e1.trans e2).trans e3).finrank_eq
    simpa [Module.finrank_prod] using he
  omega

-- Maximal submodule M1 = {x ∈ ModM | x.v0 0 = 0}
def subM1 : Submodule KAlg ModM where
  carrier := {x | x.v0 0 = 0}
  add_mem' := fun {a b} hx hy => by
    change a.v0 0 = 0 at hx; change b.v0 0 = 0 at hy
    change a.v0 0 + b.v0 0 = 0; rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun r x hx => by
    change x.v0 0 = 0 at hx
    change r.e0 * x.v0 0 = 0; rw [hx, mul_zero]

lemma subM1_finrank : Module.finrank F2 subM1 = 5 := by
  let f : ModM →ₗ[F2] F2 :=
    { toFun := fun x => x.v0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun c => ⟨⟨![c, 0, 0], 0⟩, rfl⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, KMod.finrank_eq] at hrn
  have heq : Module.finrank F2 subM1 = Module.finrank F2 (LinearMap.ker f) := by
    let e : subM1 ≃ₗ[F2] LinearMap.ker f :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  omega

lemma subM1_isCoatom : IsCoatom subM1 := by
  constructor
  · intro htop
    have h1 := subM1_finrank
    have h2 : Module.finrank F2 (⊤ : Submodule KAlg ModM) = 6 := by
      let e : (⊤ : Submodule KAlg ModM) ≃ₗ[F2] ModM :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, KMod.finrank_eq]
    rw [htop] at h1
    omega
  · intro T hlt
    by_contra hne
    have h1 : Module.finrank F2 subM1 < Module.finrank F2 T := by
      have hsub : subM1.restrictScalars F2 < T.restrictScalars F2 := hlt
      exact Submodule.finrank_lt_finrank_of_lt hsub
    have h2 : Module.finrank F2 T < Module.finrank F2 ModM := by
      have hsub : T.restrictScalars F2 < ⊤ := lt_top_iff_ne_top.mpr fun h =>
        hne (Submodule.ext fun x => by
          have : x ∈ T.restrictScalars F2 := h ▸ trivial
          exact ⟨fun _ => trivial, fun _ => this⟩)
      have hlt' := Submodule.finrank_lt_finrank_of_lt hsub
      rw [finrank_top] at hlt'
      exact hlt'
    rw [subM1_finrank] at h1
    rw [KMod.finrank_eq] at h2
    omega

-- Helper: cardinality vs finrank over F2
lemma card_eq_two_pow_finrank (V : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] :
    Nat.card V = 2 ^ Module.finrank F2 V := by
  haveI : Finite V := Finite.of_equiv _ (Module.finBasis F2 V).equivFun.toEquiv.symm
  haveI : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2) (V := V)]
  rfl

-- Characterization of Hom(ModP0, W) for any KAlg-submodule W of KMod A B
def homP0Equiv {A B : Matrix (Fin 3) (Fin 3) F2} (W : Submodule KAlg (KMod A B)) :
    (ModP0 →ₗ[KAlg] W) ≃ {w1 : Fin 3 → F2 // (⟨0, w1⟩ : KMod A B) ∈ W} where
  toFun φ :=
    let p := (φ ⟨0, ![1]⟩).1
    ⟨p.v1, by
      have hmem := (φ ⟨0, ![1]⟩).2
      have hsmul : algE1 • (φ ⟨0, ![1]⟩) = φ ⟨0, ![1]⟩ := by
        rw [← map_smul]; congr 1; apply KMod.ext
        · funext i; exact Fin.elim0 i
        · funext i; fin_cases i; simp [algE1]
      have hv0 : p.v0 = 0 := by
        have := congrArg (fun z : W => z.1.v0) hsmul
        simpa [algE1, p] using this.symm
      have heq : (⟨0, p.v1⟩ : KMod A B) = p := by
        apply KMod.ext <;> simp [hv0]
      rw [heq]; exact hmem⟩
  invFun w :=
    { toFun := fun x => ⟨⟨0, (x.v1 0) • w.1⟩, by
        have : (⟨0, (x.v1 0) • w.1⟩ : KMod A B) = (x.v1 0) • (⟨0, w.1⟩ : KMod A B) := by
          apply KMod.ext <;> simp
        rw [this]; exact W.smul_of_tower_mem (x.v1 0) w.2⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply KMod.ext
        · funext i; simp
        · funext i; simp only [Submodule.coe_add, KMod.add_v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r x => by
        apply Subtype.ext; apply KMod.ext
        · funext i; simp
        · funext i
          simp only [Submodule.coe_smul, KMod.smul_alg_v1, RingHom.id_apply, A_P0, B_P0, Matrix.mulVec, dotProduct,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.mulVec_zero, Pi.zero_apply]
          ring }
  left_inv φ := by
    ext x
    have hsmul : algE1 • (φ ⟨0, ![1]⟩) = φ ⟨0, ![1]⟩ := by
      rw [← map_smul]; congr 1; apply KMod.ext
      · funext j; exact Fin.elim0 j
      · funext j; fin_cases j; simp [algE1]
    have hx : x = (x.v1 0) • (⟨0, ![1]⟩ : ModP0) := by
      apply KMod.ext
      · funext j; exact Fin.elim0 j
      · funext j; fin_cases j; simp
    have hv0 : (φ ⟨0, ![1]⟩).1.v0 = 0 := by
      have := congrArg (fun z : W => z.1.v0) hsmul
      simpa [algE1] using this.symm
    apply KMod.ext
    · conv_rhs => rw [hx, LinearMap.map_smul_of_tower]
      rw [Submodule.coe_smul_of_tower, KMod.smul_f2_v0, hv0, smul_zero]; rfl
    · conv_rhs => rw [hx, LinearMap.map_smul_of_tower]
      rfl
  right_inv w := by
    apply Subtype.ext; funext i; simp

-- Characterization of Hom(ModP2, W) for any KAlg-submodule W of KMod A B
def homP2Equiv {A B : Matrix (Fin 3) (Fin 3) F2} (W : Submodule KAlg (KMod A B)) :
    (ModP2 →ₗ[KAlg] W) ≃
      {p : (Fin 3 → F2) × (Fin 3 → F2) //
        (⟨p.1, 0⟩ : KMod A B) ∈ W ∧ (⟨p.2, 0⟩ : KMod A B) ∈ W ∧
        B.mulVec p.1 = A.mulVec p.2} where
  toFun φ :=
    let x0 : ModP2 := ⟨![1, 0], 0⟩
    let x1 : ModP2 := ⟨![0, 1], 0⟩
    let u0 := (φ x0).1
    let u1 := (φ x1).1
    ⟨(u0.v0, u1.v0), by
      have h0e : algE0 • (φ x0) = φ x0 := by
        rw [← map_smul]; congr 1; apply KMod.ext <;> (funext j; fin_cases j <;> simp [x0, algE0])
      have h1e : algE0 • (φ x1) = φ x1 := by
        rw [← map_smul]; congr 1; apply KMod.ext <;> (funext j; fin_cases j <;> simp [x1, algE0])
      have hv0 : u0.v1 = 0 := by
        have := congrArg (fun z : W => z.1.v1) h0e
        simpa [algE0, u0] using this.symm
      have hv1 : u1.v1 = 0 := by
        have := congrArg (fun z : W => z.1.v1) h1e
        simpa [algE0, u1] using this.symm
      have hba : algB • (φ x0) = algA • (φ x1) := by
        rw [← map_smul, ← map_smul]; congr 1
        apply KMod.ext <;> (funext j; fin_cases j <;>
          (simp only [KMod.smul_alg_v0, KMod.smul_alg_v1]; simp [x0, x1, algA, algB, A_P2, B_P2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]))
      refine ⟨?_, ?_, ?_⟩
      · have : (⟨u0.v0, 0⟩ : KMod A B) = u0 := by apply KMod.ext <;> simp [hv0]
        rw [this]; exact (φ x0).2
      · have : (⟨u1.v0, 0⟩ : KMod A B) = u1 := by apply KMod.ext <;> simp [hv1]
        rw [this]; exact (φ x1).2
      · have := congrArg (fun z : W => z.1.v1) hba
        simpa [algA, algB, u0, u1] using this⟩
  invFun p :=
    { toFun := fun x =>
        ⟨⟨x.v0 0 • p.1.1 + x.v0 1 • p.1.2,
          x.v1 0 • A.mulVec p.1.1 + x.v1 1 • B.mulVec p.1.1 + x.v1 2 • B.mulVec p.1.2⟩, by
          have hm1 : (⟨x.v0 0 • p.1.1, 0⟩ : KMod A B) ∈ W := by
            have : (⟨x.v0 0 • p.1.1, 0⟩ : KMod A B) = (x.v0 0) • (⟨p.1.1, 0⟩ : KMod A B) := by
              apply KMod.ext <;> simp
            rw [this]; exact W.smul_of_tower_mem _ p.2.1
          have hm2 : (⟨x.v0 1 • p.1.2, 0⟩ : KMod A B) ∈ W := by
            have : (⟨x.v0 1 • p.1.2, 0⟩ : KMod A B) = (x.v0 1) • (⟨p.1.2, 0⟩ : KMod A B) := by
              apply KMod.ext <;> simp
            rw [this]; exact W.smul_of_tower_mem _ p.2.2.1
          have hm3 : (⟨0, x.v1 0 • A.mulVec p.1.1⟩ : KMod A B) ∈ W := by
            have : (⟨0, x.v1 0 • A.mulVec p.1.1⟩ : KMod A B) =
                (x.v1 0 • algA) • (⟨p.1.1, 0⟩ : KMod A B) := by
              apply KMod.ext <;> simp [algA]
            rw [this]; exact W.smul_mem _ p.2.1
          have hm4 : (⟨0, x.v1 1 • B.mulVec p.1.1⟩ : KMod A B) ∈ W := by
            have : (⟨0, x.v1 1 • B.mulVec p.1.1⟩ : KMod A B) =
                (x.v1 1 • algB) • (⟨p.1.1, 0⟩ : KMod A B) := by
              apply KMod.ext <;> simp [algB]
            rw [this]; exact W.smul_mem _ p.2.1
          have hm5 : (⟨0, x.v1 2 • B.mulVec p.1.2⟩ : KMod A B) ∈ W := by
            have : (⟨0, x.v1 2 • B.mulVec p.1.2⟩ : KMod A B) =
                (x.v1 2 • algB) • (⟨p.1.2, 0⟩ : KMod A B) := by
              apply KMod.ext <;> simp [algB]
            rw [this]; exact W.smul_mem _ p.2.2.1
          have hsum :
              (⟨x.v0 0 • p.1.1 + x.v0 1 • p.1.2,
                x.v1 0 • A.mulVec p.1.1 + x.v1 1 • B.mulVec p.1.1 + x.v1 2 • B.mulVec p.1.2⟩ :
                KMod A B) =
              ⟨x.v0 0 • p.1.1, 0⟩ + ⟨x.v0 1 • p.1.2, 0⟩ +
                ⟨0, x.v1 0 • A.mulVec p.1.1⟩ + ⟨0, x.v1 1 • B.mulVec p.1.1⟩ +
                ⟨0, x.v1 2 • B.mulVec p.1.2⟩ := by
            apply KMod.ext <;> (funext j; simp [add_assoc])
          rw [hsum]
          exact W.add_mem (W.add_mem (W.add_mem (W.add_mem hm1 hm2) hm3) hm4) hm5⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply KMod.ext <;>
          (funext j; simp only [Submodule.coe_add, KMod.add_v0, KMod.add_v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      map_smul' := fun r x => by
        apply Subtype.ext; apply KMod.ext
        · funext j; simp only [Submodule.coe_smul, KMod.smul_alg_v0, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · funext j
          simp only [Submodule.coe_smul, KMod.smul_alg_v1, KMod.smul_alg_v0, RingHom.id_apply, A_P2, B_P2,
            Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hba : (B.mulVec p.1.1) j = (A.mulVec p.1.2) j := congrFun p.2.2.2 j
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
          linear_combination (r.a * x.v0 1) * hba }
  left_inv φ := by
    ext x
    let x0 : ModP2 := ⟨![1, 0], 0⟩
    let x1 : ModP2 := ⟨![0, 1], 0⟩
    have hx : x = (x.v0 0 • algE0 + x.v1 0 • algA + x.v1 1 • algB) • x0 +
        (x.v0 1 • algE0 + x.v1 2 • algB) • x1 := by
      apply KMod.ext <;> (funext j; fin_cases j <;>
        (simp only [KMod.add_v0, KMod.add_v1, KMod.smul_alg_v0, KMod.smul_alg_v1]; simp [x0, x1, algE0, algA, algB, A_P2, B_P2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]))
    have h0e : algE0 • (φ x0) = φ x0 := by
      rw [← map_smul]; congr 1; apply KMod.ext <;> (funext j; fin_cases j <;> simp [x0, algE0])
    have h1e : algE0 • (φ x1) = φ x1 := by
      rw [← map_smul]; congr 1; apply KMod.ext <;> (funext j; fin_cases j <;> simp [x1, algE0])
    have hv0 : (φ x0).1.v1 = 0 := by
      have := congrArg (fun z : W => z.1.v1) h0e; simpa [algE0] using this.symm
    have hv1 : (φ x1).1.v1 = 0 := by
      have := congrArg (fun z : W => z.1.v1) h1e; simpa [algE0] using this.symm
    apply KMod.ext
    · conv_rhs => rw [hx, map_add, map_smul, map_smul]
      simp [x0, x1, algE0, algA, algB]
    · conv_rhs => rw [hx, map_add, map_smul, map_smul]
      simp [x0, x1, algE0, algA, algB, hv0, hv1, add_assoc]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext <;> (funext j; simp)

lemma homP0_M1_card : Nat.card (ModP0 →ₗ[KAlg] subM1) = 8 := by
  rw [Nat.card_congr (homP0Equiv subM1)]
  change Nat.card {w1 : Fin 3 → F2 // (0 : Fin 3 → F2) 0 = 0} = 8
  rw [Nat.card_eq_fintype_card]
  decide

lemma homP2_M1_card : Nat.card (ModP2 →ₗ[KAlg] subM1) = 8 := by
  rw [Nat.card_congr (homP2Equiv subM1)]
  change Nat.card {p : (Fin 3 → F2) × (Fin 3 → F2) //
    p.1 0 = 0 ∧ p.2 0 = 0 ∧ B_M.mulVec p.1 = A_M.mulVec p.2} = 8
  rw [Nat.card_eq_fintype_card]
  decide

lemma case1_card (c1 : Fin 3 → F2) (hc1 : c1 ≠ 0) :
    Fintype.card {w1 : Fin 3 → F2 // dotProduct c1 w1 = 0} = 4 := by
  revert c1 hc1
  decide

lemma case2_card (c0 : Fin 3 → F2) (hc0 : c0 ≠ 0) :
    Fintype.card {p : (Fin 3 → F2) × (Fin 3 → F2) //
      dotProduct c0 p.1 = 0 ∧ dotProduct c0 p.2 = 0 ∧ B_N.mulVec p.1 = A_N.mulVec p.2} = 4 := by
  revert c0 hc0
  decide

-- Any 5-dimensional KAlg-submodule N1 of ModN is cut out by a nonzero functional on either v0 or v1.
lemma classify_codim1_N (N1 : Submodule KAlg ModN) (hdim : Module.finrank F2 N1 = 5) :
    (∃ c1 : Fin 3 → F2, c1 ≠ 0 ∧ ∀ x : ModN, x ∈ N1 ↔ dotProduct c1 x.v1 = 0) ∨
    (∃ c0 : Fin 3 → F2, c0 ≠ 0 ∧ ∀ x : ModN, x ∈ N1 ↔ dotProduct c0 x.v0 = 0) := by
  let N1' : Submodule F2 ModN := N1.restrictScalars F2
  have hdim' : Module.finrank F2 N1' = 5 := hdim
  have hquot : Module.finrank F2 (ModN ⧸ N1') = 1 := by
    have h := Submodule.finrank_quotient_add_finrank N1'
    rw [hdim', KMod.finrank_eq] at h
    omega
  let e : (ModN ⧸ N1') ≃ₗ[F2] F2 := LinearEquiv.ofFinrankEq (ModN ⧸ N1') F2 (by rw [hquot, Module.finrank_self])
  let ℓ : ModN →ₗ[F2] F2 := e.toLinearMap.comp N1'.mkQ
  have hmem_iff : ∀ x : ModN, x ∈ N1 ↔ ℓ x = 0 := by
    intro x
    change x ∈ N1' ↔ e (Submodule.Quotient.mk x) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  let c0 : Fin 3 → F2 := fun i => ℓ ⟨Pi.single i 1, 0⟩
  let c1 : Fin 3 → F2 := fun i => ℓ ⟨0, Pi.single i 1⟩
  have hℓ_eq : ∀ x : ModN, ℓ x = dotProduct c0 x.v0 + dotProduct c1 x.v1 := by
    intro x
    have hx : x = (∑ i : Fin 3, x.v0 i • (⟨Pi.single i 1, 0⟩ : ModN)) +
        (∑ i : Fin 3, x.v1 i • (⟨0, Pi.single i 1⟩ : ModN)) := by
      apply KMod.ext
      · funext j; fin_cases j <;> simp [Fin.sum_univ_three]
      · funext j; fin_cases j <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [hx, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, c0, c1, mul_comm]
  by_cases hc0 : c0 = 0
  · left
    refine ⟨c1, ?_, ?_⟩
    · intro hc1
      have htop : ∀ x : ModN, x ∈ N1 := fun x => (hmem_iff x).2 (by simp [hℓ_eq, hc0, hc1])
      have h6 : Module.finrank F2 N1 = 6 := by
        let e' : N1 ≃ₗ[F2] ModN :=
          { toFun := fun x => x.1
            invFun := fun x => ⟨x, htop x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e'.finrank_eq, KMod.finrank_eq]
      omega
    · intro x; rw [hmem_iff, hℓ_eq, hc0]; simp
  · by_cases hc1 : c1 = 0
    · right
      refine ⟨c0, hc0, fun x => ?_⟩
      rw [hmem_iff, hℓ_eq, hc1]; simp
    · exfalso
      have ⟨i0, hi0⟩ : ∃ i : Fin 3, c0 i ≠ 0 := by
        by_contra h; push Not at h; exact hc0 (funext h)
      have ⟨i1, hi1⟩ : ∃ i : Fin 3, c1 i ≠ 0 := by
        by_contra h; push Not at h; exact hc1 (funext h)
      have hi0' : c0 i0 = 1 := by
        have : ∀ a : F2, a ≠ 0 → a = 1 := by decide
        exact this _ hi0
      have hi1' : c1 i1 = 1 := by
        have : ∀ a : F2, a ≠ 0 → a = 1 := by decide
        exact this _ hi1
      let x : ModN := ⟨Pi.single i0 1, Pi.single i1 1⟩
      have hx_mem : x ∈ N1 := by
        rw [hmem_iff, hℓ_eq]
        have h1 : dotProduct c0 (Pi.single i0 (1 : F2)) = 1 := by
          simp [dotProduct, Pi.single_apply, hi0']
        have h2 : dotProduct c1 (Pi.single i1 (1 : F2)) = 1 := by
          simp [dotProduct, Pi.single_apply, hi1']
        rw [h1, h2]; decide
      have he0_mem : algE0 • x ∈ N1 := N1.smul_mem algE0 hx_mem
      have hval := (hmem_iff (algE0 • x)).1 he0_mem
      rw [hℓ_eq] at hval
      have h1 : dotProduct c0 (algE0 • x).v0 = 1 := by
        simp [x, algE0, dotProduct, Pi.single_apply, hi0']
      have h2 : dotProduct c1 (algE0 • x).v1 = 0 := by
        simp [x, algE0, dotProduct]
      rw [h1, h2] at hval
      have h10 : (1 : F2) = 0 := by simpa using hval
      exact absurd h10 (by decide)

end MO95972Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95972.main) := by
  intro hmain
  have h := hmain MO95972Disproof.F2 MO95972Disproof.KAlg
    MO95972Disproof.ModM MO95972Disproof.ModN MO95972Disproof.homLE_MN
    MO95972Disproof.subM1 MO95972Disproof.subM1_isCoatom
  rcases h with ⟨N1, _, hdimN1, hhomN1⟩
  have hdimN1_eq : Module.finrank MO95972Disproof.F2 N1 = 5 := by
    rw [← hdimN1, MO95972Disproof.subM1_finrank]
  rcases MO95972Disproof.classify_codim1_N N1 hdimN1_eq with
    ⟨c1, hc1, hN1⟩ | ⟨c0, hc0, hN1⟩
  · have hle := hhomN1 MO95972Disproof.ModP0 inferInstance
    have hcardM1 := MO95972Disproof.card_eq_two_pow_finrank
      (MO95972Disproof.ModP0 →ₗ[MO95972Disproof.KAlg] MO95972Disproof.subM1)
    have hcardN1 := MO95972Disproof.card_eq_two_pow_finrank
      (MO95972Disproof.ModP0 →ₗ[MO95972Disproof.KAlg] N1)
    rw [MO95972Disproof.homP0_M1_card] at hcardM1
    have hN1_card : Nat.card (MO95972Disproof.ModP0 →ₗ[MO95972Disproof.KAlg] N1) = 4 := by
      rw [Nat.card_congr (MO95972Disproof.homP0Equiv N1)]
      have heq : {w1 : Fin 3 → MO95972Disproof.F2 // (⟨0, w1⟩ : MO95972Disproof.ModN) ∈ N1} ≃
          {w1 : Fin 3 → MO95972Disproof.F2 // dotProduct c1 w1 = 0} :=
        Equiv.subtypeEquivRight fun w1 => hN1 ⟨0, w1⟩
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, MO95972Disproof.case1_card c1 hc1]
    rw [hN1_card] at hcardN1
    have hpow : 2 ^ Module.finrank MO95972Disproof.F2
        (MO95972Disproof.ModP0 →ₗ[MO95972Disproof.KAlg] MO95972Disproof.subM1) ≤
        2 ^ Module.finrank MO95972Disproof.F2
        (MO95972Disproof.ModP0 →ₗ[MO95972Disproof.KAlg] N1) :=
      Nat.pow_le_pow_right (by decide) hle
    omega
  · have hle := hhomN1 MO95972Disproof.ModP2 inferInstance
    have hcardM1 := MO95972Disproof.card_eq_two_pow_finrank
      (MO95972Disproof.ModP2 →ₗ[MO95972Disproof.KAlg] MO95972Disproof.subM1)
    have hcardN1 := MO95972Disproof.card_eq_two_pow_finrank
      (MO95972Disproof.ModP2 →ₗ[MO95972Disproof.KAlg] N1)
    rw [MO95972Disproof.homP2_M1_card] at hcardM1
    have hN1_card : Nat.card (MO95972Disproof.ModP2 →ₗ[MO95972Disproof.KAlg] N1) = 4 := by
      rw [Nat.card_congr (MO95972Disproof.homP2Equiv N1)]
      have heq : {p : (Fin 3 → MO95972Disproof.F2) × (Fin 3 → MO95972Disproof.F2) //
          (⟨p.1, 0⟩ : MO95972Disproof.ModN) ∈ N1 ∧ (⟨p.2, 0⟩ : MO95972Disproof.ModN) ∈ N1 ∧
          MO95972Disproof.B_N.mulVec p.1 = MO95972Disproof.A_N.mulVec p.2} ≃
          {p : (Fin 3 → MO95972Disproof.F2) × (Fin 3 → MO95972Disproof.F2) //
            dotProduct c0 p.1 = 0 ∧ dotProduct c0 p.2 = 0 ∧
            MO95972Disproof.B_N.mulVec p.1 = MO95972Disproof.A_N.mulVec p.2} :=
        Equiv.subtypeEquivRight fun p => by rw [hN1 ⟨p.1, 0⟩, hN1 ⟨p.2, 0⟩]
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, MO95972Disproof.case2_card c0 hc0]
    rw [hN1_card] at hcardN1
    have hpow : 2 ^ Module.finrank MO95972Disproof.F2
        (MO95972Disproof.ModP2 →ₗ[MO95972Disproof.KAlg] MO95972Disproof.subM1) ≤
        2 ^ Module.finrank MO95972Disproof.F2
        (MO95972Disproof.ModP2 →ₗ[MO95972Disproof.KAlg] N1) :=
      Nat.pow_le_pow_right (by decide) hle
    omega
