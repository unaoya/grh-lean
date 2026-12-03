module

public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import New.ThetaLift.LowerRow.RowResidueLevel
public import New.AutomorphicForm.Spaces.Forms
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `DiscreteSeries.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `DiscreteSeries.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `ThetaLift.algForm_firstBlockLift`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `AutomorphicForm.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open FiniteGL

noncomputable section

section RowChain

open New Space LevelPlaces Matrix Fin Units

namespace New.Data

variable {P : Parameters} {D : Data P}

variable (D) in
/-- The joint harmonic of lift j + 1: the product over the infinite places of the chosen joint
harmonics for the parameters and signs of Y_j and Y_{j+1}. The splitting character on a space of
rank n has weight ⌊n/2⌋ − w_{j+1}(τ) at τ. -/
abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `New.Data.pointDatumY`. -/
abbrev datumY (ϑ : D.TameChar) (j : ℕ) : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

/-- For j < m the doubled parameters `New.Data.paramY` of Y_j and Y_(j+1), with their signs,
correspond (`ThetaLift.ParamsCorrespond`) for the weights `New.Data.gridWeight` of the characters of lift
j + 1. -/
lemma paramsCorrespond_paramY {j : ℕ} (hj : j < D.m) :
    ParamsCorrespond (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
      (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1)) :=
  -- The node `(0, j)` of the grid is the space `Y_j`, and lift `j + 1` is a step of the grid.
  D.paramsCorrespond_grid_succ_right false 0 0 j D.m.zero_le hj (.inl rfl)

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow (`ThetaLift.IsArrow`: a kernel
whose lifts take forms of the source type to forms of the target type) both ways: (a) from forms on
Y_j to forms on Y_(j+1), and (b) for the swapped Weil representation, from forms of the conjugate
type on Y_(j+1) to forms of the conjugate type on Y_j. -/
lemma isArrow_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    -- (a)
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) ∧
    -- (b)
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  -- The parameters of `Y_j` and `Y_(j+1)` correspond, so the joint harmonic is an edge; an edge
  -- tensored with a finite datum is an arrow both ways.
  (paramsCorrespond_paramY hj).isEdge_jointHarmonic.isArrow _ _ (pointDatumY ϑ j).prop

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow from forms on Y_j to forms
on Y_(j+1). -/
lemma isArrow_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j) (FormKernel.ofHC (D.paramY j) (D.signsY j))
      (FormKernel.ofHC (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).left

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow for the swapped Weil
representation, from forms of the conjugate type on Y_(j+1) to forms of the conjugate type on
Y_j. -/
lemma isArrow_swap_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).right

/-- Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `New.Data.datumY`,
multiplied by the index in K₀ of the level `New.Data.levelY`. -/
def liftY (ϑ : D.TameChar) (j : ℕ) : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  ThetaLift.formLiftWithLevelIndex (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
    (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (levelY ϑ j) (datumY ϑ j)

/-- Apply `liftY ϑ (j - 1) ∘ ⋯ ∘ liftY ϑ 0` to the underlying form of principal
level on `Y₀` to obtain the form on `Y_j`. For `j = 0` the composition is the identity. -/
def lowerChainUpTo (ϑ : D.TameChar) (j : ℕ) : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.PrincipalForm (D.spaceY 0)).subtype

/-- The map ι_μ for the twist ϑ: the composite of the m lifts from forms of principal level at the
chosen places on Y₀ to forms on Y_m, read as algebraic forms of weight λ°. The subscript μ stands
for the characters μ_j⁰ϑ^j = `D.chainChar ϑ j` (1 ≤ j ≤ m) of the lifts. -/
def lowerChain (ϑ : D.TameChar) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (toAlgForm (D.spaceY D.m) D.isHCParam_paramY).toLinearMap ∘ₗ lowerChainUpTo ϑ D.m

/-- Fix a tame character `ϑ` and assume that the datum of lift `j + 1` for `ϑ` is an arrow. Let `k`,
`k'` be integral finite points of `U(Y_(j+1))`, `U(Y_j)` with reductions `g`, `g'` at the level
places such that `g ι = ι g'` at each of them, for `ι` the matrix of the inclusion `Y_j → Y_(j+1)`.
Then the translate by `k` of the lift `liftY ϑ j z` of a form `z` is the lift of the translate of
`z` by `k'`, times the product over the level places of `ψ (det g) / ψ (det g')`, where
`ψ = chainTamePart ϑ j` is the tame part of the character of the lift. -/
lemma formRep_liftY (ϑ : D.TameChar) (j : ℕ)
    (h_arr : IsArrow (thetaKernelY ϑ j) (FormKernel.ofHC (D.paramY j) (D.signsY j))
      (FormKernel.ofHC (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j))
    {k : stdLevel D.E (D.Y (j + 1))} {k' : stdLevel D.E (D.Y j)}
    {g : (D.levelPlaces ϑ).ResidueGL (D.Y (j + 1))} {g' : (D.levelPlaces ϑ).ResidueGL (D.Y j)}
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val)
    (z : D.FormY j) :
    (D.spaceY (j + 1)).formRep (FormKernel.ofHC (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
        (liftY ϑ j z) =
      (D.levelPlaces ϑ).residueDetCharRatio
        (fun x ↦ chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)) g' g •
        liftY ϑ j ((D.spaceY j).formRep (FormKernel.ofHC (D.paramY j) (D.signsY j)) k'.val z) := by
  let c := (D.levelPlaces ϑ).residueDetCharRatio
    (fun x ↦ chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)) g' g
  -- Translation by `k` moves through the lift to `k'` on the form and `(k', k)` on the datum.
  have h_datum : (thetaKernelY ϑ j).ω ((1, k'.val), 1, k.val) (datumY ϑ j) = c • datumY ϑ j := by
    rw [datumY, pairWeil_integrated_fin, thetaKernelY_omega_pointDatumY_eq_smul ϑ j hk' hk h_incl,
      map_smul]
  simp only [liftY, LinearMap.smul_apply, map_smul, h_arr.formRep_formLift k'.val k.val, h_datum]
  exact smul_comm _ _ _

/-- The law of the chain ι_μ = `lowerChain ϑ` of the m lifts with characters μ_j⁰ϑ^j, for a tame
character ϑ with modulus Q. Let k ∈ K₀ on Y_m have reductions g = (g_w) at the level places w that
are block upper triangular at every w and have block 0 equal to s ∈ 𝖦 at the chosen places. Then
k·ι_μ(y) = c · ι_μ(s·y), where c is the product over all w and all l < m of the tame character
`chainTamePart ϑ l` of lift l + 1 at w, evaluated on the determinant of the diagonal block l + 1 of
g_w. -/
lemma algFormRep_lowerChain (ϑ : D.TameChar) (s : D.chosenGL) (y : D.PrincipalForm (D.spaceY 0))
    (k : stdLevel D.E (D.Y D.m)) (g : (D.levelPlaces ϑ).ResidueGL (D.Y D.m))
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber D.m))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val) :
    algFormRep D.columnsY (D.lastEntry D.m) k.val (lowerChain ϑ y) =
      blockParabolicDetChar (D.levelPlaces ϑ).placeAt (blockNumber D.m)
        (Fin.succ : Fin D.m → Fin (D.m + 1))
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
        ⟨g, (Subgroup.mem_pi Set.univ).2 fun x _ ↦ h_tri x⟩ •
        lowerChain ϑ (D.principalRep (D.spaceY 0) s y) := by
  have h_zero (k : stdLevel D.E D.RowIndex) (z : D.PrincipalForm (D.spaceY 0)) :
      (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)) k.val z.val =
        (D.principalRep (D.spaceY 0) (stdLevel.reduceFamily D.chosenPlace k) z).val :=
    (apply_liftResidue_eq
      (π := (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)))
      (χ := (1 : (⊥ : Subgroup D.chosenGL) →* ℂ)) z k rfl).symm
  have h_chain :=
    ThetaLift.compUpTo_apply_of_blockParabolic (R := D.RowIndex) (T := Fin D.t)
      (D.levelPlaces ϑ)
      (fun i ↦ (D.spaceY i).formRep (FormKernel.ofHC (D.paramY i) (D.signsY i)))
      (D.principalRep (D.spaceY 0)) (D.PrincipalForm (D.spaceY 0)).subtype (liftY ϑ)
      (fun i x ↦ chainTamePart ϑ i ((D.levelPlaces ϑ).placeAt x)) D.m h_zero
      (fun {i} hi {_ _ _ _} hk hk' h_incl z ↦
        formRep_liftY ϑ i (isArrow_thetaKernelY_datumY ϑ hi) hk hk' h_incl z)
      le_rfl s y k g hk h_tri h_first
  -- Pass from algebraic forms back to forms on `Y_m`; `toAlgForm` commutes with translation.
  let toAlg : D.FormY D.m ≃ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    (D.spaceY D.m).toAlgForm D.isHCParam_paramY
  rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply]
  calc algFormRep D.columnsY (D.lastEntry D.m) k.val (toAlg (lowerChainUpTo ϑ D.m y))
    _ = toAlg ((D.spaceY D.m).formRep (typeKernel (D.paramY D.m) (D.signsY D.m)) k.val
          (lowerChainUpTo ϑ D.m y)) :=
      (toAlgForm_formRep D.isHCParam_paramY k.val (lowerChainUpTo ϑ D.m y)).symm
    _ = _ := (congrArg toAlg h_chain).trans (map_smul toAlg _ _)

/-- The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m
(`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. -/
def lowerChainAtLevel (ϑ : D.TameChar) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ]
      LevelForm (D.levelPlaces ϑ) (lastResidueLevel ϑ) (lastLevelChar ϑ) D.columnsY
        (D.lastEntry D.m) :=
  ThetaLift.blockParabolicLevelLift (R := D.RowIndex) (T := Fin D.t)
    (D.levelPlaces ϑ) D.m (D.principalRep (D.spaceY 0)) (lowerChain ϑ)
    (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)) (lastLevelChar ϑ)
    (fun s y k g hk h_tri h_first ↦ by
      have h := algFormRep_lowerChain ϑ s y k g hk h_tri h_first
      rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply] at h
      exact h)
    (fun g ↦ by
      rw [lastLevelChar]
      erw [MonoidHom.comp_apply, AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply]
      rfl)

/-- Reading the level-valued algebraic lift as a function gives the analytic lift on `Y_m`. -/
lemma ofAlgForm_lowerChainAtLevel (ϑ : D.TameChar) (y : D.PrincipalForm (D.spaceY 0)) :
    ofAlgForm (D.paramY D.m) (D.signsY D.m) (D.lowerChainAtLevel ϑ y).val =
      D.lowerChainUpTo ϑ D.m y :=
  Space.ofAlgForm_toAlgForm D.isHCParam_paramY (D.lowerChainUpTo ϑ D.m y)

/-- For s in 𝖦, a chosen element of K₀ on Y_m reducing to diag(s, 1) at the chosen places above p₀,
p₁ and to 1 at Q. -/
def firstBlockLift (ϑ : D.TameChar) (s : D.chosenGL) :
    stdLevel D.E (BlockIndex D.RowIndex (Fin D.t) D.m) :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s)

end New.Data

end RowChain

end

@[expose] public section

noncomputable section

namespace New.Data

open MeasureTheory Function Finset MulAction Seesaw Space TensorChain

variable {P : Parameters} {D : Data P}

/-- The transposed lift, or descent, from `Y_{j+1}` to `Y_j`, times the index `[J° : J_ξ(Y_j)]`
that normalises the lift `liftY ϑ j`. -/
def transposedLiftY (ϑ : D.TameChar) (j : ℕ) : D.ConjFormY (j + 1) →ₗ[ℂ] D.ConjFormY j :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j).swap
    (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
    (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j)

/-- The descent as a theta integral. Let `ϑ` be a tame character, let `j < m`, and let `z` be a
conjugate form on `Y_(j+1)`. The descent of `z` at `g` is the index of the level `levelY ϑ j` in the
lattice stabiliser `stdLevel` of `Y_j`, times the integral over `h ∈ [G_(j+1)]` of `z h` times
`θ (ω (g, h) (datumY ϑ j))`. Here `datumY ϑ j` is the Schwartz function on `Hom(Y_j, Y_(j+1))` that
defines the lift, `θ` is the theta functional, `G_j = U(Y_j)`, and `ω` is the Weil representation of
`G_j × G_(j+1)` whose character on a space of rank `n` is `rankTwist` of `D.chainChar ϑ (j + 1)`:
this character of `U(1)`, formed from `ϑ ^ (j + 1)`, times `υ ^ ⌊n / 2⌋`, with `υ` the fixed
character `upsilonU1`. -/
lemma transposedLiftY_apply (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1))
    (g : UnitaryGroups.G D.E (D.signsY j)) :
    transposedLiftY ϑ j z g = stdLevelIndex (levelY ϑ j) *
      ∫ h : UnitaryGroups.G D.E (D.signsY (j + 1)),
        θ ((D.spaceY j).hom (D.spaceY (j + 1)))
          (twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) (g, h) (datumY ϑ j)) * z h
        ∂(D.spaceY (j + 1)).quotMeasure := by
  -- The datum is an arrow for the swapped kernel, so the transposed lift is a theta integral.
  have h_lift := congrFun ((isArrow_swap_thetaKernelY_datumY ϑ hj).coe_formLift z) g
  exact congrArg (fun c : ℂ ↦ (stdLevelIndex (levelY ϑ j) : ℂ) * c) h_lift

/-- Lift and descent are transposes of each other. Let `ϑ` be a tame character, which twists both
maps, let `j < m`, and let `f` be a form on `Y_j` and `z` a conjugate form on `Y_(j+1)`. Then the
integral over `[G_(j+1)]` of `z` times the lift `liftY ϑ j f` is the integral over `[G_j]` of the
descent `transposedLiftY ϑ j z` times `f`. Here `G_j` is the unitary group of `Y_j`. -/
lemma integral_mul_liftY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1))
    (f : D.FormY j) :
    ∫ h : UnitaryGroups.G D.E (D.signsY (j + 1)), z h * liftY ϑ j f h ∂(D.spaceY (j + 1)).quotMeasure =
      ∫ g : UnitaryGroups.G D.E (D.signsY j), transposedLiftY ϑ j z g * f g ∂(D.spaceY j).quotMeasure := by
  obtain ⟨h_up, h_down⟩ := isArrow_datumY ϑ hj
  exact h_up.integral_mul_smul_formLift_swap h_down (stdLevelIndex (levelY ϑ j) : ℂ) f z

/-- Let `ϑ` be a tame character and `u` an element of its level `levelY ϑ j`: an integral finite
adelic point of `G_j = U(Y_j)` that reduces to `1` at the chosen places and at the places of the
modulus `ϑ.Q`. Let `datumY ϑ j` be the Schwartz function on `Hom(Y_j, Y_(j+1))` that defines the
lift from `Y_j` to `Y_(j+1)`. In the Weil representation of `G_j × G_(j+1)` for this lift, with
characters given by `rankTwist` of `D.chainChar ϑ (j + 1)`, the pair of the point `(1, u)` of `G_j`,
with archimedean part `1` and finite part `u`, and the identity of `G_(j+1)` fixes this datum. -/
lemma twistedPairWeil_datumY_of_mem_levelY (ϑ : D.TameChar) {j : ℕ} {u : Gf D.E (D.Y j)}
    (hu : u ∈ levelY ϑ j) :
    twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1) (datumY ϑ j) =
      datumY ϑ j := by
  -- The finite part `pointDatumY` of the datum is fixed by `(u, 1)`; the other part is archimedean.
  have h_fin : twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1)
      (pointDatumY ϑ j).val = (pointDatumY ϑ j).val := by
    exact congrArg Subtype.val (liftWeilFin_pointDatumY ϑ j hu (one_mem _))
  calc
    _ = ((D.spaceY j).hom (D.spaceY (j + 1))).integrated (Fock.polyVector _ (D.harmonicY j))
        (twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1) (pointDatumY ϑ j).val) :=
      pairWeil_integrated_fin (k := u) (k' := 1) ..
    _ = datumY ϑ j := by rw [h_fin]

/-- Let `ϑ` be a tame character, `j < m` and `z` a conjugate form on `Y_(j+1)`. The descent
`transposedLiftY ϑ j z` is fixed by right translation by the level `levelY ϑ j` (`HasLevel`),
because the datum of the lift is. -/
lemma hasLevel_transposedLiftY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1)) :
    HasLevel (transposedLiftY ϑ j z) (levelY ϑ j) := by
  intro u hu g
  rw [transposedLiftY_apply ϑ hj, transposedLiftY_apply ϑ hj]
  congr with h
  conv_rhs => rw [← twistedPairWeil_datumY_of_mem_levelY ϑ hu, ← mul_apply_eq_comp,
    ← map_mul, Prod.mk_mul_mk, mul_one]

/-- For `j < m` every conjugate form on `Y_(j+1)` is rapidly decreasing. -/
lemma isRapid_conjFormY {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1)) :
    (D.spaceY (j + 1)).IsRapid z := by
  -- The rapid decrease does not depend on a twist, so it is read off from the arrow of the trivial
  -- twist, whose forms are rapidly decreasing on the source.
  obtain ⟨⟨-, h_rapid⟩, -⟩ := isArrow_swap_thetaKernelY_datumY (D := D) .one hj z
  exact h_rapid

end New.Data

end
