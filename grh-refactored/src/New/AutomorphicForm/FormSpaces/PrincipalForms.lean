module

public import New.AutomorphicForm.FormSpaces.GoodTypes
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.YoungDiagram.Grids.TargetParameter -- shake: keep
public import New.AutomorphicForm.Levels.ChosenLevel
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
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Principal, good, and target forms

The principal forms have trivial character at the chosen level. The good and target forms are images of the action of the idempotent `e₀`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

/-- An order-`B` cusp kernel follows from gap `2 * B` when the rank contribution
to the gap threshold is at most `B`. -/
lemma isCuspKernel_typeKernel_of_hasGap_two_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {B : ℕ}
    (l : NumberField.InfinitePlace E → n → ℤ) (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B)) :
    IsCuspKernel B (typeKernel (E := E) l s) := by
  refine isCuspKernel_typeKernel fun v ↦ (h_gap v).mono ?_
  simp only [gapThreshold]
  omega

/-- For a parameter of sufficiently large gap, the space of forms of trivial
character at an open level is finite-dimensional. -/
lemma finite_levelFormSubmodule_of_hasGap_two_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {B : ℕ}
    (V : Space E n s) (l : NumberField.InfinitePlace E → n → ℤ)
    (K : OpenSubgroup (Gf E n)) (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B)) :
    Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) K.toSubgroup 1) :=
  V.finite_levelSpace (isCuspKernel_typeKernel_of_hasGap_two_mul l h_size h_gap) K

end AutomorphicForm

/-! ## Standard data -/

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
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
    (D.isCentralProj_e₀.isIdempotentElem.map (D.principalRep V).asAlgebraHom)

/-- The target forms are `D.GoodForm (D.spaceY 0)`, the `e₀`-image on the principal forms of Y₀. -/
abbrev TargetForm : Submodule ℂ (D.PrincipalForm (D.spaceY 0)) := D.GoodForm (D.spaceY 0)

/-- The complex dimension of the space of target forms (`New.Data.TargetForm`), the good forms on
Y₀. The abbreviation lets the dimension estimates apply directly to `Module.finrank`. -/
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

end New.Data

end
