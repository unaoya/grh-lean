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
  `AutomorphicForm.blockParabolicLevel`, with the character
  `AutomorphicForm.blockParabolicResidueDetChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `ThetaLift.algForm_firstBlockLift`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `AutomorphicForm.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `SchurModule.branchingColumnCountsAt` and determinant exponent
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

namespace ThetaLift

open Space LevelPlaces Matrix NumberField

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
  (L : LevelPlaces E) (incl : n ↪ n')

/-- If the level residues of two integral finite points intertwine the inclusion, right
translation on the lift defined by the inclusion datum transfers to right translation on the
source, multiplied by the ratio of the tame determinant characters. -/
theorem formRep_formLift_inclusionPointDatum
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    (v : PairFock E s t) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} :
    let Φ := (S.hom T).integrated v (inclusionPointDatum S T (L.levelModulus 1) incl).val
    let K := pairThetaKer S T (rankTwist χ n) (rankTwist χ n')
    IsArrow K ε ε' Φ →
    ∀ {k : stdLevel E n} {k' : stdLevel E n'},
      (∀ i : L.ChosenIndex ⊕ L.TwistIndex,
        (stdLevel.reduceAt (L.placeAt i) k').val * inclMatrix (ResField (L.placeAt i)) incl =
          inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) →
      ∀ z : S.Form ε,
        T.formRep ε' k'.val (formLift K ε ε' Φ z) =
          L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
            (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k') •
            formLift K ε ε' Φ (S.formRep ε k.val z) := by
  dsimp only
  intro h_arr k k' h_incl z
  let c := L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
    (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k')
  let K := pairThetaKer S T (rankTwist χ n) (rankTwist χ n')
  let f := inclusionPointDatum S T (L.levelModulus 1) incl
  have h_finite : pairWeil S T (rankTwist χ n) (rankTwist χ n') ((1, k.val), 1, k'.val) f.val =
      c • f.val :=
    pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul S T L incl hχ h_tame h_incl
  have h_ω : K.ω ((1, k.val), 1, k'.val) ((S.hom T).integrated v f.val) =
      c • (S.hom T).integrated v f.val := by
    simp only [K, pairWeil_integrated_fin, h_finite, map_smul]
  exact h_arr.formRep_formLift_of_eq_smul h_ω z

/-- The inclusion datum's translation law also holds for a scalar multiple of its lift.
The product with the inclusion matrix is the submatrix of columns in the inclusion. -/
theorem formRep_smul_formLift_inclusionPointDatum
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    (v : PairFock E s t) (a : ℂ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} :
    let Φ := (S.hom T).integrated v (inclusionPointDatum S T (L.levelModulus 1) incl).val
    let K := pairThetaKer S T (rankTwist χ n) (rankTwist χ n')
    IsArrow K ε ε' Φ →
    ∀ {k : stdLevel E n} {k' : stdLevel E n'},
      (∀ i : L.ChosenIndex ⊕ L.TwistIndex,
        (stdLevel.reduceAt (L.placeAt i) k').val.submatrix id incl =
          inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) →
      ∀ z : S.Form ε,
        T.formRep ε' k'.val ((a • formLift K ε ε' Φ) z) =
          L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
            (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k') •
            (a • formLift K ε ε' Φ) (S.formRep ε k.val z) := by
  dsimp only
  intro h_arrow k k' h_incl z
  have h_transfer := formRep_formLift_inclusionPointDatum S T L incl hχ h_tame v h_arrow
    (k := k) (k' := k') (fun i ↦ by simpa only [mul_inclMatrix] using h_incl i) z
  simpa only [LinearMap.smul_apply, map_smul, smul_comm a] using
    congrArg (fun f ↦ a • f) h_transfer

/-- If the finite datum is fixed by a level on the first space, the scaled transposed lift
with any archimedean vector is of that level. -/
theorem hasLevel_smul_formLift_swap_of_fin_invariant
    (a b : AutChar E) (J : Subgroup (Gf E n)) (v : PairFock E s t) (f : 𝒮 (S.hom T))
    (h_fin : ∀ u ∈ J, pairWeil S T a b ((1, u), 1, 1) f = f)
    {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} (c : ℂ) :
    let Φ := (S.hom T).integrated v f
    let K := (pairThetaKer S T a b).swap
    IsArrow K ε' ε Φ → ∀ z : T.Form ε', HasLevel ((c • formLift K ε' ε Φ) z) J := by
  intro Φ K h_arr z u hu g
  have h_datum : pairWeil S T a b ((1, u), 1, 1) Φ = Φ := by
    simpa only [Φ, ← pairWeil_integrated_fin] using
      congrArg ((S.hom T).integrated v) (h_fin u hu)
  have h_apply (x : UnitaryGroups.G E s) :
      ((c • formLift K ε' ε Φ) z) x = c * lift K Φ z x :=
    congrArg (fun w : ℂ ↦ c * w) (congrFun (h_arr.coe_formLift z) x)
  rw [h_apply, h_apply, lift_mul_right]
  exact congrArg (fun w ↦ c * lift K w z g) h_datum

section BlockParabolic

open Fin

variable {E R T : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  {s : ∀ j, BlockIndex R T j → ℤˣ}
  (V : ∀ j, Space E (BlockIndex R T j) (s j))
  (l : ∀ j, InfinitePlace E → BlockIndex R T j → ℤ)

local notation "Forms" j => Space.Form (V j) (typeKernel (l j) (s j))

/-- The first-block action and the single-lift residue laws give the block-parabolic law for
the composite lift after reading its terminal value as an algebraic form. -/
theorem hasBlockParabolicLiftLaw_toAlgForm_compUpTo
    {X : Type*} [AddCommGroup X] [Module ℂ X] (S : LevelPlaces E) (m : ℕ) [(V m).IsStd]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} (hw : IsHCParam κ e (l m))
    (ρ₀ : Representation ℂ (S.ChosenGL R) X) (i₀ : X →ₗ[ℂ] (Forms 0))
    (L : ∀ j, (Forms j) →ₗ[ℂ] (Forms (j + 1)))
    (ψ : ∀ (_ : ℕ) (x : S.ChosenIndex ⊕ S.TwistIndex), MulChar (ResField (S.placeAt x)) ℂ)
    (h₀ : ∀ (k : stdLevel E R) (y : X), (V 0).formRep (typeKernel (l 0) (s 0)) k.val (i₀ y) =
      i₀ (ρ₀ (stdLevel.reduceFamily S.chosenPlace k) y))
    (h_succ : ∀ {j}, j < m → ∀ {k : stdLevel E (BlockIndex R T (j + 1))}
        {k' : stdLevel E (BlockIndex R T j)}
        {g : S.ResidueGL (BlockIndex R T (j + 1))} {g' : S.ResidueGL (BlockIndex R T j)},
      stdLevel.reduceFamily S.placeAt k = g → stdLevel.reduceFamily S.placeAt k' = g' →
      (∀ x : S.ChosenIndex ⊕ S.TwistIndex, (g x).val.submatrix id Sum.inl =
        inclMatrix (ResField (S.placeAt x)) Function.Embedding.inl * (g' x).val) →
      ∀ z : (Forms j), (V (j + 1)).formRep (typeKernel (l (j + 1)) (s (j + 1))) k.val (L j z) =
        (∏ x : S.ChosenIndex ⊕ S.TwistIndex, ψ j x (g x).val.det / ψ j x (g' x).val.det) •
          L j ((V j).formRep (typeKernel (l j) (s j)) k'.val z)) :
    HasBlockParabolicLiftLaw S m ρ₀
      ((toAlgForm (V m) hw).toLinearMap ∘ₗ (compUpTo L m ∘ₗ i₀)) (fun x j ↦ ψ j x) := by
  intro a y k g hk h_tri h_first
  let toAlg := toAlgForm (V m) hw
  let z := compUpTo L m (i₀ y)
  have h_chain := compUpTo_apply_of_blockParabolic S (fun j ↦ (V j).formRep (typeKernel (l j) (s j)))
    ρ₀ i₀ L ψ m h₀ h_succ le_rfl a y k g hk h_tri h_first
  exact (toAlgForm_formRep hw k.val z).symm.trans
    ((congrArg toAlg h_chain).trans (map_smul toAlg _ _))

end BlockParabolic

end ThetaLift

section RowChain

open New Space LevelPlaces Matrix Fin Units

namespace New.Data

variable {P : Parameters} {D : Data P}

variable (D) in
/-- The joint harmonic of lift j + 1: the product over the infinite places of the chosen joint
harmonics for the parameters and signs of Y_j and Y_{j+1}. The splitting character on a space of
rank n has weight ⌊n/2⌋ − w_{j+1}(τ) at τ. -/
abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic
    (fun τ ↦ gridWeightAt true (Fintype.card (D.Y j)) (D.liftWeight (j + 1) τ))
    (fun τ ↦ gridWeightAt true (Fintype.card (D.Y (j + 1))) (D.liftWeight (j + 1) τ))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `New.Data.pointDatumY`. -/
abbrev datumY (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :
    𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow (`ThetaLift.IsArrow`: a kernel
whose lifts take forms of the source type to forms of the target type) both ways: (a) from forms on
Y_j to forms on Y_(j+1), and (b) for the swapped Weil representation, from forms of the conjugate
type on Y_(j+1) to forms of the conjugate type on Y_j. -/
lemma isArrow_datumY (ϑ : ClassField.TameChar D.E (D.M * D.N)) {j : ℕ} (hj : j < D.m) :
    -- (a)
    IsArrow (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1))))
      (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) ∧
    -- (b)
    IsArrow (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1)))).swap
      (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) := by
  -- The step from `(0, j)` to `(0, j + 1)` gives an edge, hence an arrow in both directions.
  have h_params : ParamsCorrespond
      (fun τ ↦ gridWeightAt true (Fintype.card (D.Y j)) (D.liftWeight (j + 1) τ))
      (fun τ ↦ gridWeightAt true (Fintype.card (D.Y (j + 1))) (D.liftWeight (j + 1) τ))
      (D.paramY j) (D.paramY (j + 1))
      (D.signsY j) (D.signsY (j + 1)) :=
    D.paramsCorrespond_grid_succ_right false 0 0 j D.m.zero_le hj (.inl rfl)
  exact h_params.isEdge_jointHarmonic.isArrow _ _ (pointDatumY ϑ j).prop

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow from forms on Y_j to forms
on Y_(j+1). -/
lemma isArrow_thetaKernelY_datumY (ϑ : ClassField.TameChar D.E (D.M * D.N)) {j : ℕ} (hj : j < D.m) :
    IsArrow (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1))))
      (FormKernel.ofHC (D.paramY j) (D.signsY j))
      (FormKernel.ofHC (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).left

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow for the swapped Weil
representation, from forms of the conjugate type on Y_(j+1) to forms of the conjugate type on
Y_j. -/
lemma isArrow_swap_thetaKernelY_datumY (ϑ : ClassField.TameChar D.E (D.M * D.N))
    {j : ℕ} (hj : j < D.m) :
    IsArrow (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1)))).swap
      (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).right

/-- Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `New.Data.datumY`,
multiplied by the index in K₀ of the trivial residue level of `D.levelPlaces ϑ`. -/
def liftY (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :
    (D.spaceY j).Form (FormKernel.ofHC (D.paramY j) (D.signsY j)) →ₗ[ℂ]
      (D.spaceY (j + 1)).Form (FormKernel.ofHC (D.paramY (j + 1)) (D.signsY (j + 1))) :=
  ThetaLift.formLiftWithLevelIndex (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
    (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
    (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1))))
    (typeKernel (D.paramY j) (D.signsY j))
    (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) (datumY ϑ j)

/-- The map ι_μ for the twist ϑ: the composite of the m lifts from forms of principal level at the
chosen places on Y₀ to forms on Y_m, read as algebraic forms of weight λ°. The subscript μ stands
for the characters μ_j⁰ϑ^j = `ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ j` (1 ≤ j ≤ m) of the lifts. -/
def lowerChain (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  (toAlgForm (D.spaceY D.m) D.isHCParam_paramY).toLinearMap ∘ₗ
    (compUpTo (liftY ϑ) D.m ∘ₗ (D.PrincipalForm (D.spaceY 0)).subtype)

/-! ## Standard data -/

/-- The law of the chain ι_μ = `lowerChain ϑ` of the m lifts with characters μ_j⁰ϑ^j, for a tame
character ϑ with modulus Q. Let k ∈ K₀ on Y_m have reductions g = (g_w) at the level places w that
are block upper triangular at every w and have block 0 equal to s ∈ 𝖦 at the chosen places. Then
k·ι_μ(y) = c · ι_μ(s·y), where c is the product over all w and all l < m of the tame character
`chainTamePart ϑ l` of lift l + 1 at w, evaluated on the determinant of the diagonal block l + 1 of
g_w. -/
lemma algFormRep_lowerChain (ϑ : ClassField.TameChar D.E (D.M * D.N)) (s : D.chosenGL)
    (y : D.PrincipalForm (D.spaceY 0))
    (k : stdLevel D.E (D.Y D.m)) (g : (D.levelPlaces ϑ).ResidueGL (D.Y D.m))
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber D.m))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val) :
    algFormRep (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) k.val (lowerChain ϑ y) =
      blockParabolicDetChar (D.levelPlaces ϑ).placeAt (blockNumber D.m)
        (Fin.succ : Fin D.m → Fin (D.m + 1))
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
        ⟨g, (Subgroup.mem_pi Set.univ).2 fun x _ ↦ h_tri x⟩ •
        lowerChain ϑ (D.principalRep (D.spaceY 0) s y) := by
  have h_zero (k : stdLevel D.E (RowBasisIndex (D.n 0) D.m))
      (z : D.PrincipalForm (D.spaceY 0)) :
      (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)) k.val z.val =
        (D.principalRep (D.spaceY 0)
          (stdLevel.reduceFamily (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) k) z).val :=
    (apply_liftResidue_eq
      (π := (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)))
      (χ := (1 : (⊥ : Subgroup D.chosenGL) →* ℂ)) z k rfl).symm
  have h_law := ThetaLift.hasBlockParabolicLiftLaw_toAlgForm_compUpTo D.spaceY D.paramY
    (D.levelPlaces ϑ) D.m D.isHCParam_paramY (D.principalRep (D.spaceY 0))
    (D.PrincipalForm (D.spaceY 0)).subtype (liftY ϑ)
    (fun i x ↦ chainTamePart ϑ i ((D.levelPlaces ϑ).placeAt x)) h_zero
    (fun {i} hi {k k' _ _} hk hk' h_incl z ↦ by
      have h_transfer :=
        ThetaLift.formRep_smul_formLift_inclusionPointDatum (D.spaceY i) (D.spaceY (i + 1))
          (D.levelPlaces ϑ) Function.Embedding.inl
          (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
            (ϑ.pow (i + 1)) (i + 1))
          (fun w hw ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces (ϑ.pow (i + 1)) (i + 1) hw)
          (Fock.polyVector _ (D.harmonicY i))
          (stdLevelIndex (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥))
          (isArrow_thetaKernelY_datumY ϑ hi)
          (k := k') (k' := k) (fun x ↦ by
            have h_at := h_incl x
            rw [← hk, ← hk'] at h_at
            exact h_at) z
      simp only [hk, hk'] at h_transfer
      exact h_transfer)
  rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply]
  unfold lowerChain
  exact h_law s y k g hk h_tri h_first

/-- The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m
and the product of the tame characters on diagonal blocks. -/
def lowerChainAtLevel (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ]
      LevelForm (D.levelPlaces ϑ)
        (blockParabolicResidueLevel (D.levelPlaces ϑ).placeAt
          (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
        (blockParabolicResidueDetChar (D.levelPlaces ϑ).placeAt
          (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m) Fin.succ
          (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)))
        (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  ThetaLift.blockParabolicLevelLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
    (D.levelPlaces ϑ) D.m (D.principalRep (D.spaceY 0)) (lowerChain ϑ)
    (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
    (blockParabolicResidueDetChar (D.levelPlaces ϑ).placeAt
      (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m) Fin.succ
      (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)))
    (fun s y k g hk h_tri h_first ↦ by
      have h := algFormRep_lowerChain ϑ s y k g hk h_tri h_first
      rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply] at h
      exact h)
    (fun g ↦ blockParabolicResidueDetChar_apply _ _ _ _ g)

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
def transposedLiftY (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :
    (D.spaceY (j + 1)).Form (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1)))) →ₗ[ℂ]
      (D.spaceY j).Form (star (typeKernel (D.paramY j) (D.signsY j))) :=
  (stdLevelIndex (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) : ℂ) •
    formLift (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y j))
      (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)) (D.Y (j + 1)))).swap
      (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j)

/-- Lift and descent are transposes of each other. Let `ϑ` be a tame character, which twists both
maps, let `j < m`, and let `f` be a form on `Y_j` and `z` a conjugate form on `Y_(j+1)`. Then the
integral over `[G_(j+1)]` of `z` times the lift `liftY ϑ j f` is the integral over `[G_j]` of the
descent `transposedLiftY ϑ j z` times `f`. Here `G_j` is the unitary group of `Y_j`. -/
lemma integral_mul_liftY (ϑ : ClassField.TameChar D.E (D.M * D.N))
    {j : ℕ} (hj : j < D.m)
    (z : (D.spaceY (j + 1)).Form (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1)))))
    (f : (D.spaceY j).Form (FormKernel.ofHC (D.paramY j) (D.signsY j))) :
    ∫ h : UnitaryGroups.G D.E (D.signsY (j + 1)), z h * liftY ϑ j f h ∂(D.spaceY (j + 1)).quotMeasure =
      ∫ g : UnitaryGroups.G D.E (D.signsY j), transposedLiftY ϑ j z g * f g ∂(D.spaceY j).quotMeasure := by
  obtain ⟨h_up, h_down⟩ := isArrow_datumY ϑ hj
  exact h_up.integral_mul_smul_formLift_swap h_down
    (stdLevelIndex (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) : ℂ) f z

/-- Let `ϑ` be a tame character, `j < m` and `z` a conjugate form on `Y_(j+1)`. The descent
`transposedLiftY ϑ j z` is fixed by right translation by the trivial residue level of `D.levelPlaces ϑ`
(`HasLevel`), because the datum of the lift is. -/
lemma hasLevel_transposedLiftY (ϑ : ClassField.TameChar D.E (D.M * D.N))
    {j : ℕ} (hj : j < D.m)
    (z : (D.spaceY (j + 1)).Form (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))) :
    HasLevel (transposedLiftY ϑ j z) (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) := by
  exact ThetaLift.hasLevel_smul_formLift_swap_of_fin_invariant (D.spaceY j) (D.spaceY (j + 1)) _ _
    (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) (Fock.polyVector _ (D.harmonicY j))
    (pointDatumY ϑ j).val
    (fun u hu ↦ congrArg Subtype.val (liftWeilFin_pointDatumY ϑ j hu (one_mem _)))
    (stdLevelIndex (levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥) : ℂ)
    (isArrow_swap_thetaKernelY_datumY ϑ hj) z

/-- For `j < m` every conjugate form on `Y_(j+1)` is rapidly decreasing. -/
lemma isRapid_conjFormY {j : ℕ} (hj : j < D.m)
    (z : (D.spaceY (j + 1)).Form (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))) :
    (D.spaceY (j + 1)).IsRapid z := by
  -- The rapid decrease does not depend on a twist, so it is read off from the arrow of the trivial
  -- twist, whose forms are rapidly decreasing on the source.
  obtain ⟨⟨-, h_rapid⟩, -⟩ := isArrow_swap_thetaKernelY_datumY (D := D) .one hj z
  exact h_rapid

end New.Data

end
