module

public import MainProof.Data.DescentPairOfData

public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import Representations.DiscreteSeries.HarishChandra.BasisOrder
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.KernelSeparationBounds
public import KeyTheorems.Exchange.DefiniteSpace.CarrierCharacters
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import MainProof.Data.ExchangeModuli
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import MainProof.Data.ColumnLiftData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import MainProof.Data.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import MainProof.Data.Sizes.ScaleAndTowerBounds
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
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData

/-!
# AdmissibleData for the comparison operator

Index choices, carrier forms, and character data used in the lower-bound comparison.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

noncomputable section

namespace AdmissibleData

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : AdmissibleData P)

instance : NeZero D.m := .of_gt D.ten_thousand_le_m

/-! ### Index sets and the numbering of the basis -/

/-! ### Choices of classes and rows -/

variable {D} (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : D.LiftIndex)

/-! ### Characters, padding, the polynomial and the functions `𝖥_i` -/

/-- The j-th descent pair `AdmissibleData.descentPair` at the trivial character: the data of the lift from
W_j to I_{r+t}, with a `numbering` of the basis vectors of W_j and the numbers `colsPlus τ h`,
`colsMinus τ h` of columns of height h of two partitions μ⁺, μ⁻ at each infinite place τ. -/
abbrev untwistedDescentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) :=
  D.descentPair ClassField.TameChar.one j

/-- The splitting character contributes `firstFactorCharExp` to the weight and has trivial tame
part, so the tame part of the first-factor character is that of the lift. -/
instance firstFactorChar_hasWeight :
    (firstFactorChar (D.liftChar ϑ j) D.t D.k j).HasWeight (fun τ : D.Φ ↦ firstFactorCharExp D.t D.k j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) := by
  simpa only [← D.liftWeight_add 0, Nat.zero_add] using
    Exchange.firstFactorChar_liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap D.t D.k j ϑ

/-- The function `𝖥_i(g)` on `U(W_j)`, for a choice `i`: a matrix `Λ = i.1` modulo `ϖ²`, and a class
and rows `i.2`. It is the integral, for the measure `UnitaryGroups.Space.quotMeasure` on the unitary group
of the space `S` of signature `(2m, m)` modulo its rational points, of the carrier
`ThetaLift.Rows.carrierForm` times the theta kernel of `S` and `W′ = W_j ⊕ padding ⊕ W♭`, taken at
`(g, 1, h♭)` with `h♭` the representative of the class. The characters are `υ^m` and
`carrierChar D.chiZero D.m D.t D.k D.gap j = ν♭ υ^m`, so the kernel is that with standard characters divided by `ν♭` on `U(S)`.
The finite datum is the additive character `traceChar Λ` of the matrices modulo `ϖ²`. The
polynomial is `P = Exchange.paddedMinorProd` on the padded `W_j` times the product of determinants
`P♭ = SchurModule.pairedDetProd` on `W♭`, which pairs the chosen rows of `UnitaryGroups.Space.classBasisRows` with the
variables in the positive columns.
-/
abbrev traceDatumCarrierPeriod (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ :=
  Exchange.carrierTracePeriodAtChoice (D.spaceW j) D.m j D.k (D.posRank j) D.reducedHalfGap
    (indexOfNumber D.basisNumber (D.k_pos.trans_le D.k_le_r))
    (fun τ h ↦ (untwistedDescentPair j).colsPlus τ h)
    (carrierChar D.chiZero D.m D.t D.k D.gap j) (D.untwistedModulus 2) bases i g

end AdmissibleData

/-! ## Determinant count and character exponent at each infinite place -/

/-- Let `D` be admissible data, `1 ≤ j ≤ m` and `τ` an infinite place. The `j`-th lift goes from the
unitary group of `W_j`, of rank `r`, to the definite unitary group of rank `r + t`; its character
has weight `-κ_j` at `τ`, with `κ_j = D.liftWeight j τ`. The set `DetIndex j τ` has one element for
each column of the partition `μ⁺` that belongs to the plus signs of `W_j` at `τ`, so its cardinality
is the largest part `μ₁⁺`. Then `μ₁⁺ + firstFactorCharExp D.t D.k j = κ_j`, where
`firstFactorCharExp D.t D.k j = j + ⌊(t + k - 1) / 2⌋` with `t = D.t = 5 r` and `k = D.k = r + 1 - m`. -/
lemma AdmissibleData.card_detIndex_add_firstFactorCharExp {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex)
    (τ : D.Φ) : Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) + firstFactorCharExp D.t D.k j = D.liftWeight j τ := by
  exact Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
    (weight := D.weight τ) D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap

/-- At each infinite place, the first-factor character has weight minus the number of
determinant factors contributed by the positive columns. -/
lemma AdmissibleData.firstFactorChar_weight_eq_neg_card_detIndex {P : Parameters} {D : AdmissibleData P}
    (j : D.LiftIndex) (τ : D.Φ) :
    (firstFactorCharExp D.t D.k j : ℤ) - D.liftWeight j τ = -(Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) : ℤ) := by
  exact Exchange.firstFactorCharExp_sub_liftWeightAt_eq_neg_card_detIndex
    (weight := D.weight τ) D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap

namespace AdmissibleData

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`AdmissibleData.signsW` and whose doubled parameter is `AdmissibleData.paramW`; here `1 ≤ j ≤ m`.
-/

section SeparationWeights

open Fintype Int

variable {P : Parameters} (D : AdmissibleData P)

variable {D} (j : D.LiftIndex) (τ : D.Φ)

/-- The order `orderW j` puts positive vectors first and reverses
`D.basisNumber` within each sign of `W_j`. -/
abbrev orderW (c : D.RowIndex) : ℤ :=
  positiveFirstOrder (D.signsW j) (signedBasisNumber (D.signsW j) D.basisNumber) c

/-- The weight u of the conjugates of good forms: the highest weight of the lowest K-type
(`DiscreteSeries.HCParam.lowestKType`) of the parameter with the signs of W_j and the negated doubled parameter
−`AdmissibleData.paramW` at τ. -/
abbrev conjHolomorphicWeight : HCParam (D.signsW j) :=
  (toHCParam (D.signsW j) (-D.paramW τ)).lowestKType

/-- The weight u° on W_j of the kernel of the pair (W_j, V°), a `ThetaLift.staircaseWeight`. Its diagram
in the negative letters is μ⁻ = `(untwistedDescentPair j).colsMinus τ`, that of the j-th descent
pair at τ. Its shift is j − ⌊m/2⌋. -/
abbrev kernelWeight : D.RowIndex → ℤ :=
  staircaseWeight (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (D.signsW j) (untwistedDescentPair j).numbering
    (Pi.single (-1) ((untwistedDescentPair j).colsMinus τ)) (-(D.m / 2 - j))

variable (D) in
/-- The number `t = D.t` is five times the rank `r` of `W_j`. -/
lemma t_eq_five_mul_r : D.t = 5 * D.r := rfl

/-- Let `D` be admissible data, `1 ≤ j ≤ m`, `τ` an infinite place and `W_j` the hermitian space
with signs `D.signsW j`. The weight `conjHolomorphicWeight j τ` on the basis of `W_j`, the highest
weight of the lowest `K`-type for the parameter `-D.paramW τ`, is the sum of two staircase weights.
Here `staircaseWeight n s o k γ` takes at a vector `c` the value `γ - N` if `s c = 1` and
`γ + card n + N` if `s c = -1`, with `N` the sum of `k (s c) i` over `o c < i < card n`. In both
weights `o` is the `numbering` of the vectors within each sign by `untwistedDescentPair j`, the data
of the lift from `W_j` to the definite space of rank `r + t`. The first has `n = (FirstFactorIndex D.RowIndex D.m j)`
of cardinality `r + 9 m + 1`, the column counts `colsPlus τ` in sign `+1`, none in sign `-1`, and
`γ = D.liftWeight j τ - firstFactorCharExp D.t D.k j`. The second, `kernelWeight j τ`, has
`n = D.SecondFactorIndex`, the column counts `colsMinus τ` in sign `-1` and `γ = j - ⌊m / 2⌋`. -/
lemma conjHolomorphicWeight_eq_add_kernelWeight {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex)
    (τ : D.Φ) :
    conjHolomorphicWeight j τ =
      staircaseWeight (FirstFactorIndex D.RowIndex D.m j) (D.signsW j) (untwistedDescentPair j).numbering
          (Pi.single 1 ((untwistedDescentPair j).colsPlus τ))
          (-(firstFactorCharExp D.t D.k j + -D.liftWeight j τ)) +
        kernelWeight j τ := by
  have h_size : D.r + 9 * D.m + 1 ≤ D.t := by
    have h_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
    have := D.k_le_r
    have := D.t_eq_five_mul_r
    omega
  refine Exchange.lowestKType_eq_add_staircaseWeight_of_factorRanks
    (D.fitsParams_descentPair .one j) τ D.card_rowIndex j.2.2 D.m_even D.r_add_one h_size ?_ ?_
  · intro h hh
    rw [D.descentPair_colsPlus, SchurModule.positiveColumnCounts_apply]
    grind
  · intro h hh
    rw [D.descentPair_colsMinus, SchurModule.negativeColumnCounts_apply]
    grind

/-- The entries of the weight `conjHolomorphicWeight j τ` are at most `5 b` in modulus, with
`b = D.b`. -/
lemma abs_conjHolomorphicWeight_le (c : D.RowIndex) :
    |(conjHolomorphicWeight j τ c : ℝ)| ≤ 5 * D.b := by
  have h_weight : D.liftWeight D.m τ ≤ 2 * D.b :=
    D.liftWeight_le_two_mul_b (by omega) τ
  have h_param := DiscreteSeries.abs_lowestKType_neg_paramWAt_le (sign := D.signsW j)
    (weight := D.weight τ) (halfGap := D.halfGap) D.basisNumber D.r_add_one
    (by have := D.k_add_t_add_one_le_halfGap; omega) c
  have h_parameter : D.paramW τ = paramWAt D.basisNumber (targetParameterAt D.k (D.weight τ) D.halfGap) := rfl
  have h_bound : |conjHolomorphicWeight j τ c| ≤ (2 * D.liftWeight D.m τ + 2 * D.r : ℕ) := by
    simpa only [conjHolomorphicWeight, h_parameter, liftWeight] using h_param
  grw [← cast_abs, h_bound]
  push_cast
  linarith [(D.le_of_hasLogBound : (2 * D.r : ℝ) ≤ D.b)]

/-- For `1 ≤ j ≤ m` and an infinite place `τ`, the weight `kernelWeight j τ` on the basis of `W_j`
is `K`-dominant for the order `orderW j`. That is, on basis vectors of one sign `D.signsW j`, it
decreases weakly along this order. -/
lemma isKDominant_kernelWeight : IsKDominant (D.signsW j) (orderW j) (kernelWeight j τ) := by
  exact ThetaLift.isKDominant_staircaseWeight (n := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)
    (D.signsW j) (untwistedDescentPair j).numbering _ _

/-- Let `1 ≤ j ≤ m`, let `τ` be an infinite place and `D.signsW j` the signs of the basis vectors of
the hermitian space `W_j`. The weight `conjHolomorphicWeight j τ` is `K`-dominant for the order
`orderW j`, which lists the basis vectors by decreasing `D.basisNumber` within each sign: it
decreases weakly along this order on vectors of one sign. -/
lemma isKDominant_conjHolomorphicWeight {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex) (τ : D.Φ) :
    IsKDominant (D.signsW j) (orderW j) (conjHolomorphicWeight j τ) := by
  rw [conjHolomorphicWeight_eq_add_kernelWeight]
  exact ThetaLift.isKDominant_add_staircaseWeight (n := FirstFactorIndex D.RowIndex D.m j)
    (n' := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)
    (D.signsW j) (untwistedDescentPair j).numbering _ _ _ _

/-- The row space `W_j` has `D.m - j` negative signs. -/
private lemma negCount_signsW :
    negCount (D.signsW j) = D.m - j :=
  DiscreteSeries.negCount_signsWAt_of_rank_add_one
    D.basisNumber D.r_add_one j.2.1 j.2.2

/-- The negative column count at `negCount (D.signsW j)` is at least the kernel gap. -/
private lemma holomorphicKernelGap_le_colsMinus :
    holomorphicKernelGap D.f D.t ≤
      negativeColumnCounts (targetParameterAt D.k (D.weight τ) D.halfGap)
        (-(D.liftWeight j τ : ℤ) - (D.t : ℤ) / 2) D.r (negCount (D.signsW j)) := by
  rw [negCount_signsW]
  have h_gap : holomorphicKernelGap D.f D.t + D.t ≤ D.halfGap := by
    rw [holomorphicKernelGap, kernelSeparationExponent_eq]
    exact D.nat_le_of_hasLogBound
  exact Exchange.lowerBound_negativeColumns_at_targetCut
    D.k_pos j.2.1 j.2.2 D.r_add_one D.t_odd.pos h_gap

/-- The second factor rank exceeds `negCount (D.signsW j)`. -/
private lemma negCount_lt_secondFactorRank :
    negCount (D.signsW j) <
      card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) := by
  rw [negCount_signsW]
  rw [card_sum, Fintype.card_fin, D.card_rowIndex]
  have h_base : D.m - (j : ℕ) < D.r := by
    have h_rank := D.r_add_one
    have h_k := D.k_pos
    have h_j : 0 < (j : ℕ) := j.2.1
    have h_jm : (j : ℕ) ≤ D.m := j.2.2
    omega
  exact h_base.trans_le (Nat.le_add_right _ _)

/-- Every entry of the weight `kernelWeight j τ` at an index of sign `-1` in `D.signsW j` exceeds
every entry at an index of sign `+1` by at least `300 * kernelSeparationExponent D.f D.t`. -/
lemma hasHolGap_kernelWeight : HasHolGap (D.signsW j) (kernelWeight j τ) (holomorphicKernelGap D.f D.t) := by
  exact (D.fitsParams_descentPair .one j).hasHolGap_staircaseWeight_of_colsMinus_ge τ
    (N := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) _
    (holomorphicKernelGap_le_colsMinus j τ) (negCount_lt_secondFactorRank j)

/-- Every entry of the weight `conjHolomorphicWeight j τ` at a vector of sign `-1` exceeds every
entry at a vector of sign `+1` by at least `300 n_*`. Here `n_* = kernelSeparationExponent D.f D.t = 2 f t ^ 3`, with
`f = D.f` the number of infinite places of `D.E` and `t = D.t = 5 r` for the rank `r` of `W_j`. -/
lemma hasHolGap_conjHolomorphicWeight {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex) (τ : D.Φ) :
    HasHolGap (D.signsW j) (conjHolomorphicWeight j τ) (holomorphicKernelGap D.f D.t) := by
  have h_size : D.r + 9 * D.m + 1 ≤ D.t := by
    have h_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
    have := D.k_le_r
    have := D.t_eq_five_mul_r
    omega
  refine Exchange.hasHolGap_lowestKType_of_colsMinus_ge
    (D.fitsParams_descentPair .one j) τ D.card_rowIndex j.2.2 D.m_even D.r_add_one h_size
    (negCount_lt_secondFactorRank j) (holomorphicKernelGap_le_colsMinus j τ) ?_ ?_
  · intro h hh
    rw [D.descentPair_colsPlus, SchurModule.positiveColumnCounts_apply]
    grind
  · intro h hh
    rw [D.descentPair_colsMinus, SchurModule.negativeColumnCounts_apply]
    grind


variable {j}

/-- The order `orderW j` on the basis of `W_j` has distinct values and puts every vector of sign
`+1` before every vector of sign `−1` (`IsPosFirstOrder`). -/
lemma isPosFirstOrder_orderW : IsPosFirstOrder (D.signsW j) (orderW j) := by
  exact DiscreteSeries.isPosFirstOrder_positiveFirstOrder _ _ fun _ _ h_sign h_number ↦
    signedBasisNumber_eq_inj_of_sign_eq D.basisNumber h_sign h_number

/-- If two basis vectors of W_j have the same sign under `AdmissibleData.signsW` and the first comes
before the second in `AdmissibleData.orderW`, then the doubled row parameter `AdmissibleData.paramW` at τ is
smaller at the first. -/
lemma paramW_lt_of_orderW_lt (a b : D.RowIndex) (h_sign : D.signsW j a = D.signsW j b)
    (h_order : orderW j a < orderW j b) : D.paramW τ a < D.paramW τ b := by
  exact (paramWAt_lt_iff D.basisNumber (D.targetParameter_strictAnti (τ := τ))).2
    ((positiveFirstOrder_signedBasisNumber_lt_iff D.basisNumber h_sign).1 h_order)

end SeparationWeights

end AdmissibleData

end
