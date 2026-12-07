module

public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import AutomorphicTheory.ThetaLift.Chains.LiftNormalizationFactors
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Vacuum data on grid edges

An edge datum places the indicator of its residue matrix on the finite vacuum
for the homomorphism space between the two standard node spaces.

## Relation to the literature
Source: known.
-/

open ClassField NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- A scaled finite vacuum with the indicator of the matrix on the edge `e`. -/
noncomputable def gridEdgeVacuumDatum (𝔪 : Modulus E) (vacuum : ℂ)
    (S : GridEdgeTuple 𝔪.ResidueRing ι) (e : GridNode × GridNode) :
    ((stdSpace E (ι e.1)).hom (stdSpace E (ι e.2))).finitePart :=
  edgeVacuumScale vacuum (ι e.1) (ι e.2) •
    vacuumDatum (stdSpace E (ι e.1)) (stdSpace E (ι e.2)) 𝔪 (Pi.single (S e) 1)

/-- Integral finite points whose reductions are the node matrices take the datum with the
changed matrix on the edge to the original datum, scaled by the Weil pair character. -/
lemma pairWeilFinite_gridEdgeVacuumDatum (𝔪 : Modulus E) (vacuum : ℂ)
    (S : GridEdgeTuple 𝔪.ResidueRing ι) (e : GridNode × GridNode)
    (a b : AutChar E) (g : GridNodeFamily 𝔪.ResidueRing ι)
    (u : stdLevel E (ι e.1)) (u' : stdLevel E (ι e.2))
    (hu : g e.1 = 𝔪.reductionGL u) (hu' : g e.2 = 𝔪.reductionGL u') :
    pairWeilFinite (stdSpace E (ι e.1)) (stdSpace E (ι e.2)) a b (u.val, u'.val)
      (gridEdgeVacuumDatum 𝔪 vacuum (gridTupleAction g S) e) =
        pairChar (s := 1) (s' := 1) a b ((1, u.val), 1, u'.val) •
          gridEdgeVacuumDatum 𝔪 vacuum S e := by
  rw [gridEdgeVacuumDatum, gridEdgeVacuumDatum, map_smul, smul_comm]
  congr 1
  refine Subtype.ext ?_
  simp_rw [vacuumDatum, ← modDatum_vacVector]
  exact ThetaLift.Exchange.pairWeil_modDatum_single _ _ (by simp [gridTupleAction, hu, hu'])

end ThetaLift

end
