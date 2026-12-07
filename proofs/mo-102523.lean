import OMAStatements.S_mo_102523
import Mathlib

open MvPolynomial

theorem OMA.van_zcl {k : Type*} [Field k] {m : ℕ} (S : Set (Fin m → k)) :
    OMA.S_mo_102523.van (OMA.S_mo_102523.zcl S) = OMA.S_mo_102523.van S := by
  apply le_antisymm
  · intro p hp
    simp only [OMA.S_mo_102523.van, Submodule.mem_iInf, RingHom.mem_ker] at hp ⊢
    intro y
    exact hp ⟨y.val, fun q hq => by
      simp only [OMA.S_mo_102523.van, Submodule.mem_iInf, RingHom.mem_ker] at hq
      exact hq y⟩
  · intro p hp
    simp only [OMA.S_mo_102523.van, Submodule.mem_iInf, RingHom.mem_ker]
    intro y
    exact y.2 p hp

theorem OMA.ker_eq {k : Type*} [Field k] {m : ℕ} {ι : Type*} (f : ι → Fin m → k) :
    RingHom.ker (MvPolynomial.aeval (R := k) (fun i (g : ι) => f g i)) =
      OMA.S_mo_102523.van (Set.range f) := by
  ext p
  have key : ∀ g, MvPolynomial.aeval (R := k) (fun i (g : ι) => f g i) p g = eval (f g) p := by
    intro g
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  simp only [RingHom.mem_ker, OMA.S_mo_102523.van, Submodule.mem_iInf]
  constructor
  · rintro h ⟨y, g, rfl⟩
    rw [← key]; simp [h]
  · intro h; funext g; rw [key]; exact h ⟨f g, g, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_102523.main := by
  intro k _ m G _ X _ x
  let f : G → Fin m → k := fun g => (g • x).val
  let φ := MvPolynomial.aeval (R := k) (fun i (g : G) => f g i)
  have hker : RingHom.ker φ = OMA.S_mo_102523.van (OMA.S_mo_102523.zcl (Set.range f)) := by
    rw [OMA.van_zcl]; exact OMA.ker_eq f
  have hrange : φ.range = Algebra.adjoin k (Set.range (fun i : Fin m => fun g : G => (g • x).val i)) :=
    (Algebra.adjoin_range_eq_range_aeval k _).symm
  refine ⟨(Ideal.quotientEquivAlgOfEq k hker.symm).trans ?_⟩
  refine (Ideal.quotientEquivAlgOfEq k (AlgHom.ker_rangeRestrict φ).symm).trans ?_
  refine (Ideal.quotientKerAlgEquivOfSurjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective).trans ?_
  exact Subalgebra.equivOfEq _ _ hrange
