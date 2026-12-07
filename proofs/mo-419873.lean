import OMAStatements.S_mo_419873
import Mathlib

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace OMA.S_mo_419873

universe u v w u' v'

section Proof

private noncomputable def isoConjLeft {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) (σ : G ≅ G) : F ≅ F :=
  α.symm ≪≫ Functor.isoWhiskerLeft e.functor σ ≪≫ α

private noncomputable def isoConjInv {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) (τ : F ≅ F) : G ≅ G :=
  let β : e.inverse ⋙ F ≅ G :=
    Functor.isoWhiskerLeft e.inverse α.symm ≪≫ (Functor.associator e.inverse e.functor G).symm ≪≫
      Functor.isoWhiskerRight e.counitIso G ≪≫ G.leftUnitor
  β.symm ≪≫ Functor.isoWhiskerLeft e.inverse τ ≪≫ β

private lemma isoConj_left {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) (σ : G ≅ G) :
    isoConjInv e α (isoConjLeft e α σ) = σ := by
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  dsimp [isoConjInv, isoConjLeft]
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Iso.hom_inv_id_app_assoc]
  have hnat : G.map (e.counitIso.hom.app Y) ≫ σ.hom.app Y =
      σ.hom.app (e.functor.obj (e.inverse.obj Y)) ≫ G.map (e.counitIso.hom.app Y) :=
    σ.hom.naturality (e.counitIso.hom.app Y)
  rw [← hnat, ← Functor.map_comp_assoc]
  simp

private lemma isoConj_right {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) (τ : F ≅ F) :
    isoConjLeft e α (isoConjInv e α τ) = τ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  dsimp [isoConjInv, isoConjLeft]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hnat2 : F.map (e.unitIso.inv.app X) ≫ τ.hom.app X =
      τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫ F.map (e.unitIso.inv.app X) :=
    τ.hom.naturality (e.unitIso.inv.app X)
  have htri : G.map (e.counitIso.inv.app (e.functor.obj X)) =
      G.map (e.functor.map (e.unitIso.hom.app X)) := by
    congr 1
    have h1 := e.functor_unitIso_comp X
    calc e.counitIso.inv.app (e.functor.obj X)
        = 𝟙 (e.functor.obj X) ≫ e.counitIso.inv.app (e.functor.obj X) :=
          (Category.id_comp _).symm
      _ = (e.functor.map (e.unitIso.hom.app X) ≫ e.counitIso.hom.app (e.functor.obj X)) ≫
          e.counitIso.inv.app (e.functor.obj X) := by rw [h1]
      _ = e.functor.map (e.unitIso.hom.app X) ≫
          (e.counitIso.hom.app (e.functor.obj X) ≫ e.counitIso.inv.app (e.functor.obj X)) :=
          Category.assoc _ _ _
      _ = e.functor.map (e.unitIso.hom.app X) := by
          rw [Iso.hom_inv_id_app]; exact Category.comp_id _
  have htri2 : G.map (e.counitIso.hom.app (e.functor.obj X)) =
      G.map (e.functor.map (e.unitIso.inv.app X)) := by
    congr 1
    have h1 := e.functor_unitIso_comp X
    calc e.counitIso.hom.app (e.functor.obj X)
        = (e.functor.map (e.unitIso.inv.app X) ≫ e.functor.map (e.unitIso.hom.app X)) ≫
          e.counitIso.hom.app (e.functor.obj X) := by
          rw [← Functor.map_comp]; simp
      _ = e.functor.map (e.unitIso.inv.app X) ≫
          (e.functor.map (e.unitIso.hom.app X) ≫ e.counitIso.hom.app (e.functor.obj X)) :=
          Category.assoc _ _ _
      _ = e.functor.map (e.unitIso.inv.app X) := by rw [h1]; exact Category.comp_id _
  rw [htri, htri2]
  have hα1 : G.map (e.functor.map (e.unitIso.hom.app X)) ≫
      α.hom.app (e.inverse.obj (e.functor.obj X)) =
      α.hom.app X ≫ F.map (e.unitIso.hom.app X) := α.hom.naturality (e.unitIso.hom.app X)
  have hα2 : α.inv.app (e.inverse.obj (e.functor.obj X)) ≫
      G.map (e.functor.map (e.unitIso.inv.app X)) =
      F.map (e.unitIso.inv.app X) ≫ α.inv.app X := (α.inv.naturality (e.unitIso.inv.app X)).symm
  calc α.inv.app X ≫ G.map (e.functor.map (e.unitIso.hom.app X)) ≫
        α.hom.app (e.inverse.obj (e.functor.obj X)) ≫
        τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫
        α.inv.app (e.inverse.obj (e.functor.obj X)) ≫
        G.map (e.functor.map (e.unitIso.inv.app X)) ≫ α.hom.app X
      = α.inv.app X ≫ (G.map (e.functor.map (e.unitIso.hom.app X)) ≫
          α.hom.app (e.inverse.obj (e.functor.obj X))) ≫
        τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫
        (α.inv.app (e.inverse.obj (e.functor.obj X)) ≫
          G.map (e.functor.map (e.unitIso.inv.app X))) ≫ α.hom.app X := by
        simp only [Category.assoc]
    _ = α.inv.app X ≫ (α.hom.app X ≫ F.map (e.unitIso.hom.app X)) ≫
        τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫
        (F.map (e.unitIso.inv.app X) ≫ α.inv.app X) ≫ α.hom.app X := by
        rw [hα1, hα2]
    _ = (α.inv.app X ≫ α.hom.app X) ≫ F.map (e.unitIso.hom.app X) ≫
        τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫ F.map (e.unitIso.inv.app X) ≫
        (α.inv.app X ≫ α.hom.app X) := by
        simp only [Category.assoc]
    _ = F.map (e.unitIso.hom.app X) ≫
        (τ.hom.app (e.inverse.obj (e.functor.obj X)) ≫ F.map (e.unitIso.inv.app X)) := by
        simp [Iso.inv_hom_id_app]
    _ = F.map (e.unitIso.hom.app X) ≫ F.map (e.unitIso.inv.app X) ≫ τ.hom.app X := by
        rw [← hnat2]
    _ = (F.map (e.unitIso.hom.app X) ≫ F.map (e.unitIso.inv.app X)) ≫ τ.hom.app X := by
        rw [Category.assoc]
    _ = τ.hom.app X := by
        rw [← Functor.map_comp]
        simp

private lemma isoConj_mul {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) (σ₁ σ₂ : G ≅ G) :
    isoConjLeft e α (σ₂ ≪≫ σ₁) = isoConjLeft e α σ₂ ≪≫ isoConjLeft e α σ₁ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  dsimp [isoConjLeft]
  simp [Category.assoc]

private noncomputable def autEquivOfEquiv
    (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D]
    [GaloisCategory C] [GaloisCategory D]
    (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w})
    [FiberFunctor F] [FiberFunctor G]
    (e : C ≌ D) (α : e.functor ⋙ G ≅ F) : Aut G ≃ₜ* Aut F := by
  let β : e.inverse ⋙ F ≅ G :=
    Functor.isoWhiskerLeft e.inverse α.symm ≪≫ (Functor.associator e.inverse e.functor G).symm ≪≫
      Functor.isoWhiskerRight e.counitIso G ≪≫ G.leftUnitor
  let toFun : Aut G → Aut F := fun σ => isoConjLeft e α σ
  let invFun : Aut F → Aut G := fun τ => isoConjInv e α τ
  have hcont_to : Continuous toFun := by
    rw [continuous_induced_rng]
    apply continuous_pi
    intro X
    let fX : Aut (G.obj (e.functor.obj X)) → Aut (F.obj X) := fun u =>
      (α.app X).symm ≪≫ Iso.mk u.hom u.inv u.hom_inv_id u.inv_hom_id ≪≫ α.app X
    have hcomp : (fun σ : Aut G => autEmbedding F (toFun σ) X) =
        fX ∘ (fun p : ∀ Y, Aut (G.obj Y) => p (e.functor.obj X)) ∘ autEmbedding G := by
      funext σ
      apply Iso.ext
      rfl
    dsimp only [Function.comp_def]
    rw [hcomp]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (e.functor.obj X)).comp continuous_induced_dom)
  have hcont_inv : Continuous invFun := by
    rw [continuous_induced_rng]
    apply continuous_pi
    intro Y
    let gY : Aut (F.obj (e.inverse.obj Y)) → Aut (G.obj Y) := fun u =>
      (β.app Y).symm ≪≫ Iso.mk u.hom u.inv u.hom_inv_id u.inv_hom_id ≪≫ β.app Y
    have hcomp : (fun τ : Aut F => autEmbedding G (invFun τ) Y) =
        gY ∘ (fun p : ∀ X, Aut (F.obj X) => p (e.inverse.obj Y)) ∘ autEmbedding F := by
      funext τ
      apply Iso.ext
      rfl
    dsimp only [Function.comp_def]
    rw [hcomp]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (e.inverse.obj Y)).comp continuous_induced_dom)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun σ => isoConj_left e α σ
      right_inv := fun τ => isoConj_right e α τ
      map_mul' := fun σ₁ σ₂ => isoConj_mul e α σ₁ σ₂
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

private theorem solution_aux :
    (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D]
      [GaloisCategory C] [GaloisCategory D] (F : C ⥤ FintypeCat.{w})
      (G : D ⥤ FintypeCat.{w}) [FiberFunctor F] [FiberFunctor G]
      (e : C ≌ D) (_ : e.functor ⋙ G ≅ F), Nonempty (Aut G ≃ₜ* Aut F)) ∧
    IsIso (ProfiniteGrp.toLimit (absoluteGroup ℚ)) := by
  refine ⟨fun C D _ _ _ _ F G _ _ e α => ⟨autEquivOfEquiv C D F G e α⟩, ?_⟩
  exact ProfiniteGrp.isIso_toLimit (absoluteGroup ℚ)

end Proof

end OMA.S_mo_419873

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := OMA.S_mo_419873.solution_aux
