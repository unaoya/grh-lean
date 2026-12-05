module

public import New.ThetaLift.LowerRow.RowChain

/-!
# Row-chain theta lift

The iterated lift on the row-chain spaces.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset LinearMap Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is `AutomorphicForm.blockParabolicLevel`
(trivial at the chosen places, block upper triangular at the twist places) with the character
`AutomorphicForm.blockParabolicResidueDetChar` formed from the tame characters on
the diagonal blocks. -/
abbrev Θ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    D.TargetForm →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm
      (blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
      (blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt (blockNumber D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x)))
      (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.TargetForm.subtype

end

end New.Data

end
