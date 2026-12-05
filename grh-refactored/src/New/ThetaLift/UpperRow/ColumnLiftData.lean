module

public import New.NumberTheory.Twists.LiftCharacters
public import AutomorphicTheory.ThetaLift.Chains.Gluing
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.AutomorphicForm.Spaces.LiftTowerGrading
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
public import New.YoungDiagram.Indices.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothRestriction
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData

/-!
# Column data and restrictions for chains of theta lifts

Finite translations define the column data for a double lift. The restriction to `Y_m` is linear, and the glued and expanded chain data describe its value on source forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace SchurModule

open Matrix Fintype

/-- The exponent of the scalar block at `τ`: the number of columns of heights below the rank
that lose a box at `τ`, plus the determinant exponent. -/
def branchingScalarExponent {Φ : Type} [Fintype Φ] (rank : Φ → ℕ) (γ : Φ → ℕ → ℕ)
    (e : Φ → ℤ) (τ : Φ) : ℤ :=
  diagramWeight rank γ (τ, 0) + e τ

/-- An integral matrix that intertwines the two Weyl modules with the scalar block action,
has squared norm bounded by `bound`, and spans the unitary intertwiners. -/
structure IsBranchingMap
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n N : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    [∀ τ, Fintype (N τ)] [∀ τ, DecidableEq (N τ)]
    (ι : ∀ τ, n τ ⊕ Unit ≃ N τ)
    (κ κ₀ γ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ)
    (br : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℤ) (bound : ℝ) : Prop where
  /-- The action of a block matrix on the larger module goes through the smaller module,
  multiplied by its scalar block raised to the branching exponent. -/
  mul_weylRep (R : Type) [Field R] [CharZero R]
      (g : (τ : Φ) → GL (n τ) R) (s : Φ → Rˣ) (x : (τ : Φ) → GL (N τ) R)
      (hx : ∀ τ, (x τ).val =
        GL.blockScalar ι (fun τ ↦ (g τ).val) (fun τ ↦ (s τ).val) τ) :
    br.map (Int.cast : ℤ → R) * weylRep κ e x =
      (∏ τ : Φ, s τ ^ branchingScalarExponent (rankAt N) γ e τ) •
        (weylRep κ₀ e₀ g * br.map (Int.cast : ℤ → R))
  /-- The bound on the squared operator norm of the branching matrix. -/
  weylNormSq_le (ξ : WeylIndexFamily N κ → ℂ) :
    weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ bound * weylNormSq ξ
  /-- The maps equivariant for the unitary block group are multiples of this matrix. -/
  spans : SpansBranchingMaps ι e₀ e (br.map (Int.cast : ℤ → ℂ))

open Finset in
/-- Bound the total number of boxes in tall columns using an upper bound on the heights
and an upper bound on the number of columns at each height. -/
lemma sum_tallColumn_boxes_le {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ}
    {rank : Φ → ℕ} {q N C : ℕ} (h_rank : ∀ τ, rank τ ≤ N)
    (h_columns : ∀ τ h, q ≤ h → κ τ h ≤ C) :
    (∑ τ : Φ, ∑ h ∈ Ico q (rank τ), h * κ τ h) ≤ ∑ _ : Φ, N * (N * C) := by
  refine sum_le_sum fun τ _ ↦ ?_
  refine (sum_le_card_nsmul _ _ (N * C) fun h hh ↦ ?_).trans ?_
  · obtain ⟨h_lo, h_hi⟩ := mem_Ico.1 hh
    exact Nat.mul_le_mul (h_hi.le.trans (h_rank τ)) (h_columns τ h h_lo)
  · have h_heights : #(Ico q (rank τ)) ≤ N := by
      rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (h_rank τ)
    exact Nat.mul_le_mul_right _ h_heights

open Finset in
/-- Interlacing column data give an integral branching map with squared operator norm at most
`exp (6 L log L)` when `L` bounds the boxes in the retained tall columns. -/
lemma isBranchingMap_branchingMatrix
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n N : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    [∀ τ, Fintype (N τ)] [∀ τ, DecidableEq (N τ)]
    (ι : ∀ τ, n τ ⊕ Unit ≃ N τ)
    {κ γ κ' : Φ → ℕ → ℕ} (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (hκ : γ + κ' = κ)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0) (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    (L : ℕ) (h_boxes : ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L) :
    IsBranchingMap ι κ κ₀ γ e e₀ (branchingMatrix ι κ₀ q hκ)
      (Real.exp (6 * (L : ℝ) * Real.log L)) := by
  obtain ⟨h_equivariant, h_norm, h_span⟩ := branchingMatrix_spec ι κ₀ q e e₀ hκ hκ₀ hq he₀
  refine ⟨h_equivariant, fun ξ ↦ (h_norm L h_boxes ξ).trans ?_, h_span⟩
  refine mul_le_mul_of_nonneg_right ?_ (weylNormSq_nonneg ξ)
  apply Real.le_exp_of_log_le
  simp only [Real.log_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end SchurModule

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The bound `card D.Φ * (D.n D.m)^2 * D.gap` for the number of boxes in the tall columns of
the final diagram. The sum in the definition assigns the same bound to each infinite place. -/
def tallColumnBoxBound : ℕ := ∑ _ : D.Φ, D.n D.m * (D.n D.m * D.gap)

/-- The branching norm exponent `6 l log l`, where `l` bounds the number of tall-column boxes. -/
noncomputable def branchingLogNormSqBound : ℝ :=
  6 * (D.tallColumnBoxBound : ℝ) * Real.log D.tallColumnBoxBound

local notation "sourceColumns" =>
  columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)

local notation "keptColumns" => keptColumnsAt D.k D.t D.halfGap

/-- The properties of a branching map between the standard final column and row weights. -/
abbrev IsBranchingMap
    (br : Matrix (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt sourceColumns keptColumns))
      (WeylIndex (D.X D.m) sourceColumns) ℤ) (bound : ℝ) : Prop :=
  SchurModule.IsBranchingMap (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    sourceColumns (branchingColumnCountsAt sourceColumns keptColumns)
    (sourceColumns - (fun _ ↦ keptColumns)) (D.lastEntry D.m) (D.lastEntry D.m) br bound

variable {D} in
/-- The bound on the squared operator norm of the standard branching matrix. -/
lemma IsBranchingMap.weylNormSq_le
    {br : Matrix (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt sourceColumns keptColumns))
      (WeylIndex (D.X D.m) sourceColumns) ℤ} {bound : ℝ}
    (h : D.IsBranchingMap br bound) (ξ : WeylIndex (D.X D.m) sourceColumns → ℂ) :
    weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ bound * weylNormSq ξ :=
  SchurModule.IsBranchingMap.weylNormSq_le h ξ

/-- The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. -/
def branching :
    Matrix (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m)
      (branchingColumnCountsAt sourceColumns keptColumns)) (WeylIndex (D.X D.m) sourceColumns) ℤ :=
  branchingMatrix (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt sourceColumns keptColumns) D.k
    (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)

/-! ## Standard data -/

/-- The branching map is equivariant for block matrices, satisfies the norm bound, and spans
the unitary intertwiners. -/
lemma isBranchingMap_branching :
    D.IsBranchingMap D.branching (Real.exp D.branchingLogNormSqBound) := by
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ + keptColumns (card (RowStageIndex (D.n 0) D.t D.m D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  refine SchurModule.isBranchingMap_branchingMatrix
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt sourceColumns keptColumns) D.k (D.lastEntry D.m)
    (D.lastEntry D.m) (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last D.tallColumnBoxBound
    (SchurModule.sum_tallColumn_boxes_le
      (fun _ ↦ by simpa only [rankAt, card_Y_m] using Nat.sub_le (D.n D.m) 1)
      (fun τ _ hu ↦ D.columnsY_le τ hu))

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group on Y_m to that on X_m,
relabelling along `New.Data.lastIndexEquiv`. -/
def borderU :
    U (1 : Matrix (RowStageIndex (D.n 0) D.t D.m D.m) (RowStageIndex (D.n 0) D.t D.m D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (Equiv.refl Unit))).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f D.E))))

/-- The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. -/
def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) sourceColumns (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt sourceColumns keptColumns) (D.lastEntry D.m) :=
  let ε := D.lastIndexEquiv.sumCongr (Equiv.refl Unit)
  let β : U (stdSpace D.E (RowStageIndex (D.n 0) D.t D.m D.m)).J →*
      U (stdSpace D.E (D.InitIndex D.m ⊕ Unit)).J :=
    (U.block (R := D.E) ε).comp (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit D.E)))
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^ (-branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ))) •
    AutomorphicForm.SmoothForm.restrictAlong D.borderU β (D.branching.map (↑)).mulVecLin
      (by
        refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
        simp [U.sum]
        fun_prop)
      (fun γ ↦ AutomorphicForm.block_embFin ε γ)
      (by
        intro γ v
        have h_last (τ : D.Φ) :
            D.lastEntry D.m τ = D.lastEntry D.m τ +
              keptColumnsAt D.k D.t D.halfGap (Fintype.card (RowStageIndex (D.n 0) D.t D.m D.m)) := by
          rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
        have h_branch := SchurModule.branchingMatrix_spec
          (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
          (branchingColumnCountsAt sourceColumns keptColumns) D.k (D.lastEntry D.m) (D.lastEntry D.m)
          (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)
          (fun _ _ _ ↦ rfl) (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
        simp only [stdSpace_weightRep_apply, mulVecLin_apply, mulVec_mulVec, branching]
        rw [h_branch.1 _ _ 1, Finset.prod_eq_one, one_smul]
        · simp
        · intro τ
          let γ₀ : U (1 : Matrix (RowStageIndex (D.n 0) D.t D.m D.m) (RowStageIndex (D.n 0) D.t D.m D.m) D.E) := γ
          have h_block : (β γ).val = (U.block ε (γ₀, 1)).val := rfl
          rw [h_block]
          simp [ε, γ₀, ← ext_iff, GL.blockScalar])

end New.Data

end ColumnDefs

namespace New.Data

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)

/-- The column numbers `(columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))` and determinant exponents `D.lastEntry j` form a lift weight
(`IsLiftWeight`) from `X_j = D.X j` to `X_{j+1}` along the exponent ⌊n_{j+1} / 2⌋ - κ_{j+1}. That
is, n_j < n_{j+1}, and no column has a height strictly between n_j and n_{j+1}. Also,
`D.lastEntry j τ` is this exponent plus the number of columns of height n_j at `τ`. -/
lemma isLiftWeight_columnCount (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.lastEntry j) := by
  have h_rank : Fintype.card (D.X j) < Fintype.card (D.X (j + 1)) := by grind [card_X, columnStageRank_succ]
  refine ⟨fun τ ↦ ⟨h_rank.le, fun u hu ↦ columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k) D.t D.gap (D.liftWeight 1 τ) (firstRowExcessAt D.aPlaces D.a τ) j ?_⟩, h_rank,
    funext fun τ ↦ ?_⟩
  · simpa only [rankAt, card_X] using hu
  · rw [lastEntry_eq, card_X, card_X, Int.natCast_ediv, Nat.cast_ofNat]

/-- The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
and X_{j+1}. -/
abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

/-- The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part
(`New.Data.TameChar`). It goes from forms on X_j to forms on X_{j+1}, and its level on X_j is
`D.levelX j`. Its two characters are the twists `Weil.rankTwist`, by the ranks of X_j and X_{j+1}, of
`D.chainChar ϑ (j + 1)`, the product of `D.untwistedLiftChar (j + 1)` and ϑ^{j+1}. Derivatives are
scaled by π_M times the period `P.jetScale D.towerExp`, where π_M is the conjugate of the integer
`D.piMBar` of K of norm `D.M`. -/
@[simps! -isSimp ω]
def liftKernel :
    Kernel (D.X j) (D.X (j + 1)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j)
      (D.homX j).finitePart :=
  -- Both characters are twists of `chainChar ϑ (j + 1)`, whose weight is
  -- `-D.liftWeight (j + 1)`; the twist by the rank `n_j` raises this weight to `lastEntry (j + 1)`.
  thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
    (((D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist
      (n := D.X j)).of_weight_eq (by grind [lastEntry, lastWeightEntryAt, card_X]))
    (D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist (D.levelX j)

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The j-th datum of the tuple x: the normalised vacuum `CyclotomicTower.Parameters.intVacuum` of Hom(X_j,
X_{j+1}) translated by the finite Heisenberg operator of x_j. -/
def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j) ⟨P.intVacuum (homX j), SMulMemClass.smul_mem _ (by simp)⟩

end LiftKernelDefs

section GoodDatumDefs

open Seesaw Space

open scoped TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : ClassField.TameChar D.E (D.M * D.N))

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-- `Ψ` is a chain datum for the tame character `ϑ` of weight 0 whose tame part is supported
on the finite set `ϑ.Q`. Let `q` be the product of their norms and `M` the
principal level `D.M`. The translations in the support of `Ψ` vanish at the places prime to `M q`
and lie in `Seesaw.weightedChainTranslations`; the values of `Ψ` are integral away from `q`, with
denominator `1`; if `ϑ.Q` is empty, then `∑ x, |σ (Ψ x)| ≤ bound` for every automorphism
`σ` of `ℂ`; and the glued tensor is jointly invariant. -/
structure IsChainDatum (Ψ : D.Translations →₀ ℂ) (bound : ℝ) : Prop extends IsAdmissibleCoeffs
    (Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) ∩
      Seesaw.translationsSupportedOn D.X
      {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
    ϑ.normQ 1 (ϑ.Q = ∅) bound Ψ where
  /-- The glued tensor is jointly invariant. -/
  isInvariant : IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
    (ThetaLift.Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ)

/-- The translations in the support of a chain datum for `ϑ` are admissible for the norm of its
set `Q` of places: times the conjugate of `D.piM` they are integral away from that norm. -/
lemma IsChainDatum.mem_admissibleTranslations
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) {x : D.Translations} (hx : x ∈ Ψ.support) :
    x ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) :=
  Set.inter_subset_left (hΨ.support_subset x hx)

/-- The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by
the restriction of forms from `X_m` to `Y_m`. -/
noncomputable def compositeLift
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  D.restrictToY
    (LinearEquiv.cast (R := ℂ) (M := fun j ↦ D.FormX j) D.m_eq_two_mul_varrho_add_two.symm
      (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
        (ThetaLift.Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
          (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N)
          (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ)))

/-- A weak chain datum: the coefficients `Ψ` of a jointly invariant sum of translates of the
integral vacuum. The conditions are those of a chain datum, but there is no gluing, the translations
need not vanish anywhere and may have denominators above `N`, and the coefficient norm is at most
`bound` if `ϑ.Q` is empty. -/
structure IsWeakChainDatum (Ψ : D.Translations →₀ ℂ) (bound : ℝ) : Prop extends
    IsAdmissibleCoeffs
      (Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
      ϑ.normQ 1 (ϑ.Q = ∅)
      bound Ψ where
  /-- The tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j` is jointly invariant. -/
  isJointlyInvariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
    (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum

end GoodDatumDefs

end New.Data

end
