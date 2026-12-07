module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.ColumnLiftData
public import MainProof.Data.TerminalBranching
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-!
## Relation to the literature

Source: undetermined.

# The composite upper lift for the main proof

Translations of the vacuum specify the glued tensor for the paired lifts.
Restricting the terminal forms gives the composite upper lift used in the seesaw.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

section Translations

variable {P : Parameters} {D : AdmissibleData P}

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

/-- `translateDatum x j` translates the vacuum of `Hom(X_j, X_{j+1})`, scaled by
`P.vacuumScale D.towerExp ^ card (D.X (j + 1) × D.X j)`, by the finite Heisenberg operator of `x j`. -/
def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  ThetaLift.Seesaw.translatedScaledVacuum (fun i ↦ stdSpace D.E (D.X i)) (P.vacuumScale D.towerExp) j (x j)

end Translations

section GoodDatumDefs

open Seesaw Space

open scoped TensorProduct

variable {P : Parameters} {D : AdmissibleData P} (ϑ : ClassField.TameChar D.E (D.M * D.N))

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-- The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by
the restriction of forms from `X_m` to `Y_m`. -/
noncomputable def compositeLift
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  ThetaLift.restrictPairedTensorLift (D.liftKernel ϑ) D.m_eq_two_mul_varrho_add_two.symm
    D.restrictToY
    (ThetaLift.Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ) φ

end GoodDatumDefs

end AdmissibleData

end
