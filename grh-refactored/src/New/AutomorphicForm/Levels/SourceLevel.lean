module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import New.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.General.LastRowCongruence
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.YoungDiagram.Indices.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Indices.LiftRanks
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.AutomorphicForm.Levels.GluedLevel

/-!
# Levels of the source spaces

The level of `X_j` imposes the last-row congruence on the chosen level. It contains the principal level of `D.piM * D.piN` and is free at stage zero.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The level of stage j: elements of the chosen level `New.Data.chosenLevel` on X_j whose last row
is congruent to (0, …, 0, 1) modulo π. -/
def levelX : Subgroup (Gf D.E (D.X j)) :=
  lastRowCongruenceLevel D.chosenLevel D.piN

/-- The principal level of `D.piM * D.piN` on `D.X j` lies in the chosen level and has
the prescribed last row modulo `D.piN`. -/
lemma principalLevel_le_levelX : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j :=
  principalLevel_le_lastRowCongruenceLevel (D.principalLevel_le_chosenLevel (by simp))
    (dvd_mul_left ..)

/-- The level of stage j is a level: it lies in `UnitaryGroups.stdLevel` and is open. -/
instance isLevel_levelX {j : ℕ} : IsLevel (D.levelX j) :=
  isLevel_lastRowCongruenceLevel D.chosenLevel
    (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-- The level of stage 0 is free: for the group `Γ` of rational points and this level `K`, the
groups `Γ ∩ g K g⁻¹` are trivial. -/
lemma classAut_levelX_zero_eq_bot :
    ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.levelX 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, n])

end New.Data

end ColumnDefs

end

@[expose] public section

noncomputable section

namespace New.Data

open Grading Rows Gf

variable {P : Parameters} {D : Data P}

/-- The embedding `inclXFin` of the finite points of `U(X_k)` in those of `U(Y_k)` maps the level
`D.levelX k` into the level `D.chosenLevel`. -/
lemma inclXFin_mem_chosenLevel {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} {a : Gf D.E (D.X k)}
    (ha : a ∈ D.levelX k) : (D.gradingY k hk).inclXFin a ∈ D.chosenLevel := by
  -- The chosen places and their conjugates do not lie above `N`.
  have not_chosen {w : FinPlace D.E} (hw : w ∈ D.piNPlaces) :
      ¬D.IsChosen w ∧ ¬D.IsChosen (star w) :=
    D.not_isChosen_of_N_mem ((isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).natCast_level_mem w hw)
  have is_chosen (i : Σ i : Fin 2, D.ChosenPlace i) : D.IsChosen (D.chosenPlace i) := by
    obtain ⟨-, -, h_chosen, -⟩ := i
    exact h_chosen
  exact inclXFin_mem_levelOf _ (D.spansLattice_gradingY k hk) D.isSplitSquarefree_piNIdele ha.2
    (fun i hi ↦ (not_chosen hi).1 (is_chosen i))
    (fun i hi ↦ (not_chosen hi).2 (by simpa using is_chosen i)) ha.1

end New.Data

end
