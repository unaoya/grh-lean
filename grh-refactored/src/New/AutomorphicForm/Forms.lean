module

public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.YoungDiagram.TargetParameter
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import New.YoungDiagram.LiftIndicesAndLabels
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Principal, good, and target forms

The principal forms have trivial character at the chosen level. The good and target forms are images of the action of the idempotent `e₀`.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The forms on V of parameter ς (`New.Data.paramW` is 2ς) that are fixed by the principal level
`D.chosenLevel` at the chosen places above p₀, p₁, with trivial character. -/
abbrev PrincipalForm : Submodule ℂ (V.Form (FormKernel.ofHC D.paramW s)) :=
  V.levelFormSubmodule (FormKernel.ofHC D.paramW s) D.chosenLevel 1

/-- The principal form space uses the chosen level and the trivial character. -/
lemma principalForm_eq_levelSpace :
    D.PrincipalForm V = levelSpace (V.formRep (FormKernel.ofHC D.paramW s)) D.chosenLevel :=
  rfl

/-- The complex representation of 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w, on the forms on V of
principal level: an element acts through an integral lift with the given reductions. -/
def principalRep : Representation ℂ D.chosenGL (D.PrincipalForm V) :=
  levelRep (V.formRep (typeKernel D.paramW s)) 1 (MonoidHom.id D.chosenGL) (by simp)

/-- The good forms on `V` are the image of the idempotent `e₀` acting on `D.PrincipalForm V`.
The abbreviation retains the submodule operations of the image. -/
abbrev GoodForm : Submodule ℂ (D.PrincipalForm V) :=
  projectedLevelSpace (V.formRep (FormKernel.ofHC D.paramW s)) D.chosenLevel 1
    ((D.principalRep V).asAlgebraHom D.e₀)
    (D.isCentralProj_e₀.isIdempotentElem.map (D.principalRep V).asAlgebraHom)

/-- The target forms are `D.GoodForm (D.spaceY 0)`, the `e₀`-image on the principal forms of Y₀. -/
abbrev TargetForm : Submodule ℂ (D.PrincipalForm (D.spaceY 0)) := D.GoodForm (D.spaceY 0)

/-- The complex dimension of the space of target forms (`New.Data.TargetForm`), the good forms on
Y₀. -/
abbrev targetDim : ℕ := Module.finrank ℂ D.TargetForm

end New.Data

namespace New.Data

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

variable {s : D.RowIndex → ℤˣ}

/-- If at each infinite place `v` the doubled parameter `D.paramW v` (twice the target parameter)
has gap `D.gap` for the signs `s`, then the product kernel `typeKernel D.paramW s` is a cusp kernel
of order `D.halfGap`, half the gap. -/
theorem isCuspKernel_typeKernel_paramW [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] :
    IsCuspKernel D.halfGap (FormKernel.ofHC D.paramW s) := by
  -- `isCuspKernel_typeKernel` asks for the gap `500 r³ + halfGap`, and `500 r³ ≤ halfGap`.
  have h_size : 500 * D.r ^ 3 ≤ D.halfGap := D.nat_le_of_hasLogBound
  refine isCuspKernel_typeKernel fun v ↦ (hs v).mono ?_
  rw [gapThreshold, card_rowIndex, gap]
  omega

variable [∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] in
/-- If at each infinite place 2ς is a parameter of gap h for the signs s of V, the forms on V of
parameter ς and principal level at the chosen places make up a finite-dimensional space. -/
instance {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.PrincipalForm V) :=
  V.finite_levelSpace D.isCuspKernel_typeKernel_paramW ⟨levelOf D.chosenPlace ⊥, isOpen_levelOf⟩

end RowKernel

end New.Data

end
