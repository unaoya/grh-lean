module

public import New.AutomorphicForm.Levels.FoundationLevels
public import New.NumberTheory.Fields.ChosenPlaces.LiftChainChosenPlaces
public import New.Setting.LiftChainSizes
public import New.NumberTheory.Fields.SplitLevel.LiftChainSplitLevel
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.FoundationFieldSizes
public import New.Setting.Fields.SizesCore
public import New.NumberTheory.Fields.LevelAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.FoundationChosenPlaces
public import New.YoungDiagram.LabelsAndIndexTypesCore
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.FoundationSplitLevel
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.LiftRankIndices
public import New.NumberTheory.Fields.SplitLevel.SplitLevelFacts

/-!
# Levels of the source spaces

The level of `X_j` imposes the last-row congruence on the chosen level. It contains the principal level of `D.piM * D.piN` and is free at stage zero.
-/

@[expose] public section

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The level of stage j: elements of the chosen level `New.Data.chosenLevel` on X_j whose last row
is congruent to (0, …, 0, 1) modulo π. -/
def levelX : Subgroup (Gf D.E (D.X j)) :=
  D.chosenLevel (n := D.X j) ⊓
    (congruenceGL (Ô D.E ∙ algebraMap (NumberField.RingOfIntegers D.E) (𝔸f D.E) D.piN)
        Sum.inr).subgroupOf (U 1)

lemma principalLevel_le_levelX : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j := by
  -- Level `piM * π` lies in level `piM` and in level `π`; the latter constrains every row.
  intro g hg
  have hg_π : g ∈ principalLevel (D.X j) D.piN := principalLevel_le_of_dvd (dvd_mul_left ..) hg
  exact ⟨D.principalLevel_le_chosenLevel (by simp) hg, hg_π.imp_right (by simp)⟩

/-- The level of stage j is a level: it lies in `New.stdLevel` and is open. -/
instance isLevel_levelX {j : ℕ} : IsLevel (D.levelX j) where
  le := inf_le_of_left_le levelOf_le_stdLevel
  isOpen := isOpen_mono (D.principalLevel_le_levelX j) (isOpen_principalLevel (by simp))

/-- The level of stage 0 is free: for the group `Γ` of rational points and this level `K`, the
groups `Γ ∩ g K g⁻¹` are trivial. -/
lemma classAut_levelX_zero_eq_bot :
    ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.levelX 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, n])

end New.Data

end ColumnDefs

end
