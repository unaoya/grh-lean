module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Chosen places and the product of residue group orders

The chosen places above each of the two primes have the same cardinality as the
infinite places. Their residue groups give the order bound used at the principal level.
-/

open Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E}




/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`AdmissibleData.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.r * D.t)
  deriving NeZero




/-! ### The residue characters, and size bounds -/



/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) := by
  have h_size : (D.r * D.t : ℝ) ^ 2 * D.f * log D.M ≤ exp (32 * D.logX) :=
    D.le_of_hasLogBound
  have h_log : log D.chosenGroupOrder ≤ (D.r * D.t : ℝ) ^ 2 * D.f * log D.M := by
    simpa only [AdmissibleData.chosenGroupOrder, AdmissibleData.M, Nat.cast_mul] using
      log_residueLinearGroupOrder_le_of_levelProduct D.levelPrime_isSplitPrimeProductNorm (D.r * D.t)
  exact hasLogUpper_of_le_of_nonneg (h_log.trans h_size) (log_natCast_nonneg _)

end AdmissibleData

end
