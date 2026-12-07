module

public import KeyTheorems.ChainVolume.ChainDeterminants.FirstArrowSums
public import KeyTheorems.ChainVolume.ChainDeterminants.TriangleLifts
public import KeyTheorems.Exchange.Squares.SquareLaw
public import MainProof.Data.FirstTriangleLift
public import MainProof.Data.GridTriangleCharacters
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.GridInterlacing
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.GridPathData

/-!
# The first arrow of the lower-bound grid

The residue matrix count and the joint harmonic factor normalize the
Siegel–Weil coset sum for the base forms of the grid.
-/

open AutomorphicForm ClassField CyclotomicTower NumberFields ThetaLift Weil

@[expose] public section

namespace AdmissibleData

variable {P : Parameters}

/-- The joint harmonic factor for the first arrow of the lower-bound grid. -/
noncomputable def firstGridArrowPeterssonFactor (D : AdmissibleData P) (i : ℕ) : ℂ :=
  SiegelWeil.jointHarmonicPeterssonFactor (D.gridSigns false i 0 0) (D.gridSpace i false 0 1)
    (D.gridWeight true i (D.GridIndex false 0 0))
    (D.gridWeight true i (D.GridIndex false 0 1))
    (D.gridParam false i 0 0) (D.gridParam false i 0 1)

/-- The number of matrices in the residue sum for the first arrow. -/
noncomputable def firstGridArrowMatrixCard (D : AdmissibleData P)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) : ℂ :=
  Fintype.card (D.GridIndex false 0 1 × D.GridIndex false 0 0 →
    (D.triangleModulus false ϑ).ResidueRing)

open ThetaLift UnitaryGroups NumberField ComplexConjugate Matrix Function DescentPair Rows
  LinearMap Space _root_.Exchange in
open scoped ComplexOrder NumberFields.HasFiniteType in
/-- The first arrow of the standard lower-bound grid pairs the base forms through a
Siegel–Weil coset sum. -/
lemma hasSum_firstGridArrow (D : AdmissibleData P) (i : ℕ) (hi : i < D.m)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
    (x : D.triangleBase false) (y : D.TargetForm) :
    HasSum (fun q ↦ firstGridArrowPeterssonFactor D i *
      (SiegelWeil.cosetTerm (Fintype.card (D.GridIndex false 0 1))
        (D.gridChar ϑ true i (D.GridIndex false 0 1))
        (D.triangleModulus false ϑ).places.conjClosureᶜ x.val y.val.val q /
        firstGridArrowMatrixCard D ϑ))
      (D.triangleGLCard false ϑ 0 *
        inner ℂ (D.triangleLift false ϑ i 0 (D.triangleRowIsometry false i x.val))
          (D.triangleLift false ϑ i 0 (D.triangleRowIsometry false i y.val.val))) := by
  obtain ⟨h_principal, h_std⟩ := D.triangleCornerLevel_bounds false ϑ
  obtain ⟨h_correspond, h_rank⟩ :=
    ThetaLift.firstGridArrow_paramsCorrespond_and_rank (offset := i) D.basisNumber false D.weight
      D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd (by omega)
      (D.triangle_downBlock_separation false (by omega))
      (by simpa only [D.card_rowIndex] using D.r_add_six_le_t)
  have h_edges := ThetaLift.isEdgeFamily_gridTriangle_right (n := 0) (offset := i) D.basisNumber false
    D.chiZero_hasWeight D.chiM_hasWeight (fun w : MFoldTwist D.E (D.M * D.N) D.m ↦ w.toTameChar)
    D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd (by omega)
    (D.triangle_downBlock_separation false (by omega))
  have h_arrow := h_edges.isArrow_lift (D.gridSpace i false 0 0) (D.gridSpace i false 0 1)
    (pointDatum (triangleModulus false ϑ).ResidueRing) ϑ
  have h_sum := ThetaLift.SiegelWeil.hasSum_pointDatum_of_alongNat
    (n := D.GridIndex false 0 0) (B := Fin D.t)
    (s := fun j ↦ D.gridSigns false j 0 0) (modulus := triangleModulus false ϑ)
    (fun j ↦ D.gridSpace j false 0 0) i (D.gridSpace i false 0 1)
    (fun j ↦ D.gridParam false j 0 0) (D.gridParam false i 0 1)
    (fun j ↦ ThetaLift.formNegEquiv (D.gridSpace j false 0 0) (D.gridParam false j 0 0))
    (fun j ↦ ThetaLift.formNegEquiv_formRep (D.gridSpace j false 0 0) (D.gridParam false j 0 0))
    (a := D.gridChar ϑ true (0 + i) (D.GridIndex false 0 0))
    (b := D.gridChar ϑ true (0 + i) (D.GridIndex false 0 1))
    h_correspond h_rank
    (.inr ((D.levelPlaces (triangleTwist ϑ false)).nonempty_levelModulus_places
      (D.triangleExponent false) true))
    (D.gridChar_tamePart_eq_one_off_triangleModulus false ϑ i)
    h_arrow h_principal h_std x.val y.val.val y.val.prop
  refine h_sum.congr_fun fun q ↦ ?_
  simp only [firstGridArrowPeterssonFactor, firstGridArrowMatrixCard, Nat.zero_add]
  rfl

end AdmissibleData
