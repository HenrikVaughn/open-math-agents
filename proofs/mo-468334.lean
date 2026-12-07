import OMAStatements.S_mo_468334
import Mathlib

universe u

open CategoryTheory CategoryTheory.Idempotents

namespace OMA.P_mo_468334

/-- Endomorphisms of the single object: `ZMod 2` under multiplication, lifted to universe `u`. -/
abbrev E : Type u := ULift.{u} (ZMod 2)

/-- The single object. -/
def Pt : Type u := PUnit.{u+1}

/-- The category with one object whose endomorphism monoid is `{1, 0}` (with `0` idempotent). -/
instance instCat : Category.{u} Pt.{u} where
  Hom _ _ := E.{u}
  id _ := (1 : E.{u})
  comp f g := (f : E.{u}) * (g : E.{u})
  id_comp f := one_mul (f : E.{u})
  comp_id f := mul_one (f : E.{u})
  assoc f g h := mul_assoc (f : E.{u}) (g : E.{u}) (h : E.{u})

/-- A fully faithful functor is pseudomonic. -/
theorem pseudomonic {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (hF : F.FullyFaithful) : OMA.S_mo_468334.Pseudomonic F := by
  intro X _ φ ψ
  have hW := hF.whiskeringRight X
  refine ⟨fun α β hαβ => hW.map_injective hαβ, fun β => ⟨hW.preimageIso (X := φ) (Y := ψ) β, ?_⟩⟩
  apply Iso.ext
  exact (hW.map_preimage β.hom).symm

/-- Precomposition with `toKaroubi` is fully faithful, so `toKaroubi` is pseudoepic. -/
theorem pseudoepic (C : Type u) [Category.{u} C] :
    OMA.S_mo_468334.Pseudoepic (toKaroubi C) := by
  intro X _ φ ψ
  have hW := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := X)
  refine ⟨fun α β hαβ => hW.map_injective hαβ, fun β => ⟨hW.preimageIso (X := φ) (Y := ψ) β, ?_⟩⟩
  apply Iso.ext
  exact (hW.map_preimage β.hom).symm

/-- The direct factor of the single object cut out by the idempotent `0`. -/
def P0 : Karoubi Pt.{u} where
  X := (PUnit.unit : PUnit.{u+1})
  p := (0 : E.{u})
  idem := mul_zero (0 : E.{u})

/-- A morphism of `Pt`, viewed as an element of `E`. -/
def toE {X Y : Pt.{u}} (f : X ⟶ Y) : E.{u} := f

theorem toE_comp {X Y Z : Pt.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : toE (f ≫ g) = toE f * toE g := rfl

theorem toE_id (X : Pt.{u}) : toE (𝟙 X) = 1 := rfl

theorem toE_P0 : toE P0.{u}.p = 0 := rfl

/-- `toKaroubi Pt` is not essentially surjective, hence not an equivalence. -/
theorem not_equiv : ¬ (toKaroubi Pt.{u}).IsEquivalence := by
  intro hE
  have e := (toKaroubi Pt.{u}).objObjPreimageIso P0
  have hinv : toE e.inv.f = 0 := by
    have h := congrArg toE e.inv.comm
    rw [toE_comp, toE_comp, toE_P0, zero_mul] at h
    exact h.symm
  have h2 : toE (Karoubi.Hom.f (e.hom ≫ e.inv)) =
      toE (Karoubi.Hom.f (𝟙 ((toKaroubi Pt.{u}).obj ((toKaroubi Pt.{u}).objPreimage P0)))) := by
    rw [e.hom_inv_id]
  rw [Karoubi.comp_f, toE_comp, hinv, mul_zero, Karoubi.id_f, toKaroubi_obj_p] at h2
  exact zero_ne_one (h2.trans (toE_id _))

end OMA.P_mo_468334

open OMA.P_mo_468334 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := by
  intro h
  exact not_equiv (h Pt (Karoubi Pt) (toKaroubi Pt) (pseudomonic _ (fullyFaithfulToKaroubi Pt))
    (pseudoepic Pt))
