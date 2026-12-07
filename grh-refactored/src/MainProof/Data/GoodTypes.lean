module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.ChosenPlaces
public import Representations.FiniteGL.Labels
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodTypes
public import MainProof.Data.Defs

/-!
# The good projection for the chosen residue groups

The group is the product of the general linear groups at the chosen places of the
two level primes. The good projector is the sum of the idempotents of the good types.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

open FiniteGL

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

section

open Fintype

variable {P : Parameters} (D : AdmissibleData P)

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w (`AdmissibleData.ChosenPlace`) above the
two level primes p₀ and p₁ (`D.levelPrime`), where 𝔽_w is the residue field at w and the r rows are
indexed by `AdmissibleData.RowIndex`. -/
abbrev chosenGL : Type :=
  AutomorphicForm.residueLinearGroup D.RowIndex (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

open scoped Classical in
/-- The finite set of families (c_w) of polynomials over the residue fields at the chosen places w
above p₀, p₁. For each p_i, the tuple of the c_w with w above p_i lies in `FiniteGL.goodTuples` for the
integer `CyclotomicTower.Parameters.q₂` at s and the rank r. -/
def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in
/-- The element e₀ of ℂ[𝖦]: the sum of the idempotents `FiniteGL.tupleIdem` over the families in
`AdmissibleData.goodTupleFamilies`. -/
def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i.fst, i.snd⟩))) :=
  ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end

end AdmissibleData

end
