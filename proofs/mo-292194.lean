import OMAStatements.S_mo_292194

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_292194.main := by
  classical
  intro X Y f hX _hY hproper _hproperf _hsurj hbirational hfinite htranslates
  obtain ⟨U, i, j, _hi, _hj, hdense, _hdensej, hji⟩ := hbirational
  have cancel {a b : X ⟶ X} (h : f ≫ a = f ≫ b) : a = b := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated X.hom ((Over.w a).trans (Over.w b).symm) i
    simpa only [Over.comp_left, ← Category.assoc, hji] using
      congrArg (fun m : Y ⟶ X => j ≫ m.left) h
  obtain ⟨t, ht⟩ := htranslates
  choose representative hmem hiso using ht
  let chosen (a : Aut X) := (hiso a).some
  let encode : Aut X → {b // b ∈ t} × Aut Y :=
    fun a => (⟨representative a, hmem a⟩, (Over.forget X).mapIso (chosen a))
  apply Finite.of_injective encode
  intro a b hab
  have hrep : representative a = representative b := congrArg (fun p => p.1.val) hab
  have hsource : (chosen a).hom.left = (chosen b).hom.left :=
    congrArg (fun p => p.2.hom) hab
  apply Iso.ext
  apply cancel
  calc
    f ≫ a.hom = (chosen a).hom.left ≫ (f ≫ (representative a).hom) :=
      (Over.w (chosen a).hom).symm
    _ = (chosen b).hom.left ≫ (f ≫ (representative b).hom) := by rw [hsource, hrep]
    _ = f ≫ b.hom := Over.w (chosen b).hom
