module

public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.TargetParameter -- shake: keep
public import MainProof.Data.ChosenLevel
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import MainProof.Data.Size
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalForms

/-!
# Principal, good, and target forms

The principal forms have trivial character at the chosen level. The good and target forms are images of the action of the idempotent `e₀`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The forms on `V` fixed by `D.chosenLevel` with trivial character, using
`FormKernel.ofHC D.paramW s` for the parameter `D.paramW / 2` and signs `s`. -/
abbrev PrincipalForm : Submodule ℂ (V.Form (FormKernel.ofHC D.paramW s)) :=
  V.levelFormSubmodule (FormKernel.ofHC D.paramW s) D.chosenLevel 1

/-- The complex representation of 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w, on the forms on V of
principal level: an element acts through any integral lift with the given reductions, using
`V.formRep (typeKernel D.paramW s)`. -/
def principalRep : Representation ℂ D.chosenGL (D.PrincipalForm V) :=
  levelRep (V.formRep (typeKernel D.paramW s)) 1 (MonoidHom.id D.chosenGL) (by simp)

/-- The good forms on `V` are the image of the idempotent `e₀` acting on `D.PrincipalForm V`.
The abbreviation retains the submodule operations of the image. -/
abbrev GoodForm : Submodule ℂ (D.PrincipalForm V) :=
  projectedLevelSpace (V.formRep (FormKernel.ofHC D.paramW s)) D.chosenLevel 1
    ((D.principalRep V).asAlgebraHom D.e₀)
    ((show MatrixAlgebra.IsCentralProj D.e₀ from by
      classical
      exact FiniteGL.isCentralProj_sum_tupleIdem).isIdempotentElem.map (D.principalRep V).asAlgebraHom)

/-- The target forms are `D.GoodForm (D.spaceY 0)`, the `e₀`-image on the principal forms of Y₀. -/
abbrev TargetForm : Submodule ℂ (D.PrincipalForm (D.spaceY 0)) := D.GoodForm (D.spaceY 0)

end AdmissibleData

namespace AdmissibleData

section RowKernel

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) (v : D.Φ)

variable {s : D.RowIndex → ℤˣ}

/-- If at each infinite place `v` the doubled parameter `D.paramW v` (twice the target parameter)
has gap `D.gap` for the signs `s`, then the product kernel `typeKernel D.paramW s` is a cusp kernel
of order `D.halfGap`, half the gap. -/
theorem isCuspKernel_typeKernel_paramW [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] :
    IsCuspKernel D.halfGap (FormKernel.ofHC D.paramW s) :=
  AutomorphicForm.isCuspKernel_typeKernel_of_hasGap_two_mul D.paramW
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    hs

variable [∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] in
/-- If at each infinite place 2ς is a parameter of gap h for the signs s of V, the forms on V of
parameter ς and principal level at the chosen places make up a finite-dimensional space. -/
instance {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.PrincipalForm V) :=
  AutomorphicForm.finite_levelFormSubmodule_of_hasGap_two_mul (B := D.halfGap) V D.paramW
    ⟨levelOf (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥, isOpen_levelOf⟩
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (inferInstanceAs (∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap))

end RowKernel

end AdmissibleData

end
