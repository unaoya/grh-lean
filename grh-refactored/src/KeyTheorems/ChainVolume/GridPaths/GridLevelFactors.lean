module

public import AutomorphicTheory.ThetaLift.DescentPair.ChosenLevelCardinalities
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import AutomorphicTheory.ThetaLift.Chains.LiftNormalizationFactors
public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues
public import Representations.FiniteGL.FiniteRingCounts

/-!
# Residue level factors on grid paths

The twisting factors cancel in ratios between levels with the same chosen places.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields ThetaLift UnitaryGroups

@[expose] public section


open Exchange

open Rows

noncomputable section


open Matrix in
/-- The lower triangle group order is the residue-level factor times the first-column index. -/
lemma ThetaLift.card_GL_eq_triangleLevelFactor_mul_gridNodeResidueLevelIndex
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {M M₀ T T₀ N : Modulus E}
    (h : M.ideal ≤ N.ideal) (hT : M.ideal ≤ T.ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor hT))
    (h_ratio : (Fintype.card T₀.ResidueRing : ℂ) / Fintype.card M₀.ResidueRing =
      (Fintype.card T.ResidueRing : ℂ) / Fintype.card M.ResidueRing)
    (i : ℕ) :
    (Fintype.card (GL (ι (false, 0, i)) T.ResidueRing) : ℂ) =
      triangleLevelFactor T₀ M₀ (ι (false, 0, i)) *
        gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (false, 0, i) := by
  rw [triangleLevelFactor, h_ratio, gridNodeResidueLevelIndex,
    index_gridNodeResidueLevel_firstColumn (ι := ι) h, Nat.card_eq_fintype_card]
  let : IsLocalHom (Ideal.Quotient.factor hT) := h_local
  exact MatrixAlgebra.card_generalLinearGroup_eq_of_surjective_localRingHom
    (n := ι (false, 0, i)) (Ideal.Quotient.factor hT) (Ideal.Quotient.factor_surjective _)

end
