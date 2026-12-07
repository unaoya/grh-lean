module

public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import KeyTheorems.ChainVolume.Chain.Moduli
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import KeyTheorems.ChainVolume.ChainDeterminants.FirstTriangleLift
public import KeyTheorems.ChainVolume.ChainDeterminants.TriangleLifts
public import AutomorphicTheory.ThetaLift.Chains.LastLevelIndex
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangles

/-!
# Norms along the chain of theta lifts and injectivity of ι_ϑ

The triangle laws for the lifts are proved in `GridTriangles`. Here the resulting Gram
identity gives injectivity. The lemma `compUpTo_eq_weightedChain_of_levelIndex`
shows that weighting the chain by principal-level indices gives the same result as weighting it by
the orders of residue general linear groups. Here J_M is the principal level at the chosen places
`FinPlace.ofAbovePrimeDividing`, and Q is the product of the places of the twist ϑ. The weighted
chain `MatrixAlgebra.Exchange.weightedChain` is the composite of the lifts `AdmissibleData.triangleLift`, the n-th
multiplied by N_n = `AdmissibleData.triangleGLCard` false ϑ n, an order of GL over a residue ring.

The node `(i, n)` of a triangle is the space of the interval `[i + 1, i + n]`: it has the stem and
the blocks `i + 1, …, i + n`. The nodes `(i, 0)` are the empty intervals; they carry the space at
`(0, 0)` negated `i` times. The lift `triangleLift` goes along a right pair and adds the last block.
The descent is the transposed lift `modTransposedLift` along a left pair and removes the first
block; it stands for the adjoint of the map that adds this block. The transposed lift along the
reversed pair adds the first block. The flag `z = false` selects
the chain Y₀, …, Y_m, and `z = true` the second chain, which is untwisted, has blocks of length
`t - 1` and starts from Y₀ plus a line.

## Main definitions and results

* `ThetaLift.Exchange.exists_inner_modTransposedLift_eq_of_isEdgeFamily` and
  `ThetaLift.Exchange.exists_adjoint_comm_of_edges`: the square laws and the moduli of their
  coefficients.

Notions from other files:
* `AdmissibleData.RowIndex`, `AdmissibleData.Y`: The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, a
  middle vector, and e*₁, …, e*_ϱ. The basis index set of Y_j: the block `RowIndex`, then j blocks
  of t indices each.
* `AdmissibleData.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `AdmissibleData.chosenLevel`, `AutomorphicForm.blockParabolicLevel`: The level J_M consists of the
  elements of K₀ = `UnitaryGroups.stdLevel` that are 1 modulo the chosen places
  `FinPlace.ofAbovePrimeDividing`. The level J_ϑ(Y_m) consists of the elements of J_M that are block upper
  triangular modulo Q.
* `AdmissibleData.triangleModulus`, `AdmissibleData.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.
* `AdmissibleData.HasAbsUpToSomeNormPower c f`: `‖c ϑ‖²` is `(f ϑ)²` times a constant, possibly zero, and a
  fixed integral power of the norm of Q.

## Relation to the literature

The chain of m theta lifts from U(Y_0) to the definite U(Y_m), mostly outside the range of Rallis's
formula, is injective at level J_M. On target forms its Gram form is that of a product of m Hecke
operators times a scalar whose modulus is a product of ratios of Hecke values. The norm and
injectivity of a single cuspidal theta lift, also below Weil's range, are known in the literature.
Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm
1.3), 2014; Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; He, Compositions of theta
correspondences, 2005.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil GoodTwists DiscreteSeries

@[expose] public section


open Selmer

open ThetaLift.Exchange

open Exchange

open ThetaLift.Rows

open Rows

open GoodTwists

open Exchange

open PoincareMap

noncomputable section

namespace MatrixAlgebra.Exchange

open ComplexInnerProductSpace

/-- `Function.Injective lift` if its squared norms agree, up to a nonzero scalar,
with those of the weighted chain on an isometrically included space. -/
lemma IsTriangle.injective_of_inner_eq_mul_weightedChain_of_isometry
    {I V W Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
    {m : ℕ} {w : I → ℕ → ℕ} [∀ (t : I) (n : ℕ), NeZero (w t n)]
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n} {j : ∀ i, W →ₗᵢ[ℂ] F i 0}
    (h_tri : IsTriangle m w a d j) {t : I} {i n : ℕ} (hi : i + n ≤ m)
    (incl : V →ₗᵢ[ℂ] W) (lift : V →ₗ[ℂ] Z) {c : ℂ} (hc : c ≠ 0)
    (h_gram : ∀ y, inner ℂ (lift y) (lift y) = c *
      inner ℂ (weightedChain w a t i n (j i (incl y))) (weightedChain w a t i n (j i (incl y)))) :
    Function.Injective lift := by
  refine (injective_iff_map_eq_zero lift).2 fun y hy ↦ ?_
  apply incl.injective
  rw [map_zero]
  refine h_tri.eq_zero_of_weightedChain_eq_zero (t := t) n i hi (incl y) ?_
  have h := h_gram y
  rw [hy, inner_zero_left] at h
  exact (inner_self_eq_zero (𝕜 := ℂ)).1 ((mul_eq_zero.1 h.symm).resolve_left hc)

end MatrixAlgebra.Exchange

namespace DiscreteSeries

open MatrixAlgebra Subgroup

/-- At two blocks the first-block opposite parabolic has the index of the upper triangular
block parabolic. -/
private lemma index_rangeParabolic_firstBlock_eq {S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] (R : Type) [CommRing R] :
    (rangeParabolic (R := R) (.inl : S ↪ BlockIndex S T 1)).index =
      (parabolic (R := R) (blockNumber (R := S) (T := T) 1)).index := by
  rw [index_rangeParabolic]
  congr 1
  exact ext fun _ ↦ forall₂_congr (by simp! [lt_iff_le_and_ne])

end DiscreteSeries

namespace AutomorphicForm.LevelPlaces

open Finset Fintype MatrixAlgebra Subgroup

/-- At the chosen places the reduction is the identity, and at the twist places it is block
upper triangular. The corresponding index is the product of these two families of local indices. -/
private lemma stdLevelIndex_blockParabolicLevel_eq_prod {E n B : Type}
    [Field E] [CMType E] [Fintype n] [DecidableEq n] [LinearOrder B]
    (places : LevelPlaces E) (block : n → B) :
    stdLevelIndex (blockParabolicLevel places.placeAt block) =
      (∏ i : places.ChosenIndex, Nat.card (GL n (ResField (places.chosenPlace i)))) *
        ∏ w : places.TwistIndex, (parabolic (R := ResField (places.twistPlace w)) block).index := by
  simp +instances [blockParabolicLevel, blockParabolicResidueLevel, relIndex_levelOf,
    Seesaw.index_pi_univ, placeAt, -Nat.card_eq_fintype_card]

/-- The general linear group modulo the product of the chosen and twist places has order
equal to the product of the orders over their residue fields. -/
private lemma card_GL_levelModulus_one_eq_prod {E : Type} [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] (places : LevelPlaces E) :
    card (GL n (places.levelModulus 1).ResidueRing) =
      (∏ i : places.ChosenIndex, Nat.card (GL n (ResField (places.chosenPlace i)))) *
        ∏ w : places.TwistIndex, Nat.card (GL n (ResField (places.twistPlace w))) := by
  simp +instances [card_GL_levelModulus, relIndex_levelOf, Nat.card_pi, placeAt,
    -Nat.card_eq_fintype_card, -Bool.cond_eq_ite]

end AutomorphicForm.LevelPlaces

namespace ThetaLift

open Finset Fintype Subgroup LevelPlaces

/-- The index at the last block parabolic level is the first-stage Gram factor
and the group orders of the initial and first stages, with a correction given
by the number of entries above the diagonal blocks. The chosen places agree
with those of the level without a twist. -/
lemma lastLevelIndex_eq_of_firstBlock {E R T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (O₀ O : DescentPair E R (R ⊕ T)) [IsEmpty O₀.TwistIndex] (m : ℕ)
    (e : O₀.ChosenIndex ≃ O.ChosenIndex)
    (h_places : ∀ i, O₀.chosenPlace i = O.chosenPlace (e i))
    (h₀ : O₀.incl = Function.Embedding.inl) (h : O.incl = Function.Embedding.inl) :
    (stdLevelIndex (blockParabolicLevel O.placeAt (blockNumber (R := R) (T := T) m)) : ℂ) =
      lastLevelIndexConstant O₀ m *
        (card (O.levelModulus 0).ResidueRing : ℂ) ^ lastLevelIndexExponent R T m *
        O.gramFactor ^ m * card (GL (BlockIndex R T m) (O.levelModulus 1).ResidueRing) /
        (card (GL R (O.levelModulus 1).ResidueRing) *
          (card (GL (R ⊕ T) (O.levelModulus 1).ResidueRing) : ℂ) ^ m) := by
  let κ (w : O.TwistIndex) := ResField (O.twistPlace w)
  have h_order (n : ℕ) (w : O.TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := R) (T := T) n)).index *
        (Nat.card (GL R (κ w)) * Nat.card (GL T (κ w)) ^ n *
          Nat.card (κ w) ^ parabolicEntryCount R T n) =
        Nat.card (GL (BlockIndex R T n) (κ w)) := by
    rw [← card_parabolic_blockNumber]
    exact index_mul_card _
  have h_chosen (N : Type) [Fintype N] [DecidableEq N] :
      (∏ i : O₀.ChosenIndex, Nat.card (GL N (ResField (O₀.chosenPlace i)))) =
        ∏ i : O.ChosenIndex, Nat.card (GL N (ResField (O.chosenPlace i))) :=
    Fintype.prod_equiv e _ _ (fun i ↦ by rw [h_places i])
  have h_stabilizer :
      (∏ i : O₀.ChosenIndex, (MulAction.stabilizer (GL (R ⊕ T) (ResField (O₀.chosenPlace i)))
        (inclMatrix (ResField (O₀.chosenPlace i)) (Function.Embedding.inl : R ↪ R ⊕ T)).col).index) =
      ∏ i : O.ChosenIndex, (MulAction.stabilizer (GL (R ⊕ T) (ResField (O.chosenPlace i)))
        (inclMatrix (ResField (O.chosenPlace i)) (Function.Embedding.inl : R ↪ R ⊕ T)).col).index :=
    Fintype.prod_equiv e _ _ (fun i ↦ by rw [h_places i])
  have h_first (w : O.TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := R) (T := T) 1)).index *
        (Nat.card (GL R (κ w)) * Nat.card (GL T (κ w)) *
          Nat.card (κ w) ^ parabolicEntryCount R T 1) =
        Nat.card (GL (R ⊕ T) (κ w)) := by
    simpa only [pow_one, BlockIndex] using h_order 1 w
  simp only [lastLevelIndexConstant, lastLevelIndexExponent_eq, ← Fintype.card_eq_nat_card]
  simp only [stdLevelIndex_blockParabolicLevel_eq_prod, card_GL_levelModulus_one_eq_prod]
  have h_empty : (univ : Finset O₀.TwistIndex) = ∅ :=
    univ_eq_empty_iff.2 inferInstance
  let := Prop.linearOrder
  simp +instances [κ, h_empty, index_rangeParabolic_firstBlock_eq, ← h_first, ← h_order m,
    DescentPair.gramFactor, DescentPair.levelGroup, DescentPair.rankDiff, h₀, h, descentResidueLevel,
    card_levelModulus_residueRing, card_ResField, relIndex_levelOf, Nat.card_pi,
    Seesaw.index_pi_univ, h_chosen, h_stabilizer, div_pow, prod_eq_zero_iff, zpow_sub₀,
    zpow_mul, prod_pow, -Nat.card_eq_fintype_card, prod_mul_distrib]
  field_simp [prod_eq_zero_iff, NeZero.ne, index_ne_zero_of_finite]
  ring!

/-- Weighting the steps by their principal-level indices gives the same chain
as weighting them by the orders of the residue general linear groups. -/
lemma compUpTo_eq_weightedChain_of_levelIndex
    {E : Type} [Field E] [CMType E] (places : LevelPlaces E)
    (R : ℕ → Type) [∀ k, Fintype (R k)] [∀ k, DecidableEq (R k)]
    {F : ℕ → ℕ → Type} [∀ i k, NormedAddCommGroup (F i k)] [∀ i k, InnerProductSpace ℂ (F i k)]
    (a : ∀ i k, F i k →ₗ[ℂ] F i (k + 1)) (i n : ℕ) :
    compUpTo (fun k ↦ (stdLevelIndex (levelOf (n := R k) places.placeAt ⊥) : ℂ) • a i k) n =
      weightedChain (fun (_ : Unit) k ↦ card (GL (R k) (places.levelModulus 1).ResidueRing))
        (fun _ ↦ a) () i n := by
  simp only [weightedChain, card_GL_levelModulus]

end ThetaLift

namespace AutomorphicForm.LevelPlaces

open SchurModule UnitaryGroups

/-- Passing from analytic forms to their algebraic realizations at a residue
level multiplies their inner product by the level index and the Weyl dimension. -/
lemma LevelForm.inner_eq_mul_inner_of_toAlgForm_eq
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) [V.IsStd]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ} {φ ψ : S.LevelForm H χ κ e}
    {f g : V.Form (FormKernel.ofWeight V κ e h_param)}
    (hf : V.toAlgForm h_param f = φ.val) (hg : V.toAlgForm h_param g = ψ.val) :
    inner ℂ φ ψ = stdLevelIndex (levelOf S.placeAt H) * Fintype.card (WeylIndex n κ) * inner ℂ f g := by
  rw [LevelForm.inner_eq_petersson V h_param φ ψ, ← hf, ← hg,
    Space.ofAlgForm_toAlgForm h_param, Space.ofAlgForm_toAlgForm h_param, Space.inner_eq_petersson]

end AutomorphicForm.LevelPlaces

attribute [-simp] Bool.cond_eq_ite

end
