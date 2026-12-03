module

public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import AutomorphicTheory.Weil.DualPair.KernelLaws

/-!
# Vacuum data on grid edges

An edge datum places the indicator of its residue matrix on the finite vacuum
for the homomorphism space between the two standard node spaces.

## Relation to the literature
Source: known.
-/

open New.Data NumberFields UnitaryGroups Weil

@[expose] public section

namespace ThetaLift

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- A scaled finite vacuum with the indicator of the matrix on the edge `e`. -/
noncomputable def gridEdgeVacuumDatum (𝔪 : Modulus E) (vacuum : ℂ)
    (S : GridEdgeTuple 𝔪.ResidueRing ι) (e : GridNode × GridNode) :
    ((stdSpace E (ι e.1)).hom (stdSpace E (ι e.2))).finitePart :=
  edgeVacuumScale vacuum (ι e.1) (ι e.2) •
    vacuumDatum (stdSpace E (ι e.1)) (stdSpace E (ι e.2)) 𝔪 (Pi.single (S e) 1)

end ThetaLift

end
