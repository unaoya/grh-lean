module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import Representations.FiniteGL.Labels
public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodTypes
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import AutomorphicTheory.AutomorphicForm.General.LastRowCongruence
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.General.GluedLevel
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.TwistedLevelLattice
public import NumberTheory.ProductFormula.CoordinateMinors
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalForms
public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import AutomorphicTheory.AutomorphicForm.Spaces.Forms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.Sizes.Weights
public import AutomorphicTheory.AutomorphicForm.General.TraceTupleIdempotent
public import Foundations.LinearAlgebra.TraceEigenspaceProjection
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
import AutomorphicTheory.AutomorphicForm.SourceForms.SplitDivisorScaling
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationDimensions
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality

/-! # LevelsAndForms -/

/-! ## レベルと有限群 𝖦 -/

section ChosenResidueGroupOrders

open Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E}

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`AdmissibleData.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.r * D.t)
  deriving NeZero

/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) := by
  have h_size : (D.r * D.t : ℝ) ^ 2 * D.f * log D.M ≤ exp (32 * D.logX) :=
    D.le_of_hasLogBound
  have h_log : log D.chosenGroupOrder ≤ (D.r * D.t : ℝ) ^ 2 * D.f * log D.M := by
    simpa only [AdmissibleData.chosenGroupOrder, AdmissibleData.M, Nat.cast_mul] using
      log_residueLinearGroupOrder_le_of_levelProduct D.levelPrime_isSplitPrimeProductNorm (D.r * D.t)
  exact hasLogUpper_of_le_of_nonneg (h_log.trans h_size) (log_natCast_nonneg _)

end AdmissibleData

end
end

end ChosenResidueGroupOrders

section GoodTypes

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

open FiniteGL

noncomputable section

namespace AdmissibleData

section

open Fintype

variable {P : Parameters} (D : AdmissibleData P)

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w (`AdmissibleData.ChosenPlace`) above the
two level primes p₀ and p₁ (`D.levelPrime`), where 𝔽_w is the residue field at w and the r rows are
indexed by `AdmissibleData.RowIndex`. -/
abbrev chosenGL : Type :=
  AutomorphicForm.residueLinearGroup D.RowIndex (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

open scoped Classical in
/-- The finite set of families (c_w) of polynomials over the residue fields at the chosen places w
above p₀, p₁. For each p_i, the tuple of the c_w with w above p_i lies in `FiniteGL.goodTuples` for the
integer `CyclotomicTower.Parameters.q₂` at s and the rank r. -/
def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in
/-- The element e₀ of ℂ[𝖦]: the sum of the idempotents `FiniteGL.tupleIdem` over the families in
`AdmissibleData.goodTupleFamilies`. -/
def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i.fst, i.snd⟩))) :=
  ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end

end AdmissibleData

end
end

end GoodTypes

section ChosenLevel

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The elements of the finite adelic unitary group on the index set `n` that are integral and
reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`. -/
abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥

variable {K : Subgroup (Gf D.E n)}

/-- If n has at most `2 * D.n D.m` elements, every subgroup K of `AdmissibleData.chosenLevel` is
sufficiently small: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel)
    (hn : Fintype.card n ≤ 2 * D.n D.m) : ∀ g : Gf D.E n, classAut stdRatPoints K g = ⊥ := by
  intro g
  have h_rank : Fintype.card n ≤ 4 * D.n D.m := hn.trans (by omega)
  exact AutomorphicForm.classAut_eq_bot_of_le_levelOf_twoPrimeDivisors D.levelPrime 0
    (D.levelPrime_modEq_one 0)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime D.levelPrime_injective 0)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt
      D.nat_lt_of_hasLogBound) hK g

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `AdmissibleData.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  have h_rank₄ : Fintype.card n ≤ 4 * D.n D.m := hn.trans (by omega)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact AutomorphicForm.card_classAut_dvd_residueLinearGroupOrder_of_twoPrimeDivisors
    D.levelPrime 0 (D.levelPrime_modEq_one 0)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime D.levelPrime_injective 0)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank₄) 2).trans_lt D.nat_lt_of_hasLogBound)
    (hn.trans h_rank) hK g

end AdmissibleData

end
end

end ChosenLevel

section GoodCentralProjection

open CyclotomicTower

@[expose] public section

namespace AdmissibleData

/-- The element `e₀` is a central idempotent of the chosen finite group algebra. -/
theorem isCentralProj_e₀ {P : Parameters} (D : AdmissibleData P) :
    MatrixAlgebra.IsCentralProj D.e₀ := by
  classical
  exact FiniteGL.isCentralProj_sum_tupleIdem

end AdmissibleData
end

end GoodCentralProjection

section GoodTupleLabels

open CyclotomicTower FiniteGL Fintype NumberFields

@[expose] public section

namespace AdmissibleData

open scoped Classical in
/-- The labels of a good family restricted to one level prime form a good tuple. -/
theorem goodTupleFamily_mem_goodTuples {P : Parameters} (D : AdmissibleData P)
    {c : (i : (k : Fin 2) × D.ChosenPlace k) → Polynomial
      (ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime i))}
    (hc : c ∈ D.goodTupleFamilies) (k : Fin 2) :
    (fun w : D.ChosenPlace k ↦ c ⟨k, w⟩) ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies] at hc
  exact (mem_piFinset_map_piCurry_symm
    (A := fun i w ↦ Polynomial (ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime ⟨i, w⟩)))
    (fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)) (c := c)).1 hc k

end AdmissibleData
end

end GoodTupleLabels

section SourceLevel

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) {w : FinPlace D.E}

/-- The level of stage j: elements of the chosen level `AdmissibleData.chosenLevel` on X_j whose last row
is congruent to (0, …, 0, 1) modulo π. -/
def levelX : Subgroup (Gf D.E (D.X j)) :=
  lastRowCongruenceLevel D.chosenLevel D.piN

/-- The level of stage j is a level: it lies in `UnitaryGroups.stdLevel` and is open. -/
instance isLevel_levelX {j : ℕ} : IsLevel (D.levelX j) :=
  isLevel_lastRowCongruenceLevel D.chosenLevel
    (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-- The level of stage 0 is free: for the group `Γ` of rational points and this level `K`, the
groups `Γ ∩ g K g⁻¹` are trivial. -/
lemma classAut_levelX_zero_eq_bot :
    ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.levelX 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, n_apply])

end AdmissibleData

end ColumnDefs

end
end

end SourceLevel

section TerminalResidueLevel

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open ProductFormula

noncomputable section

namespace AdmissibleData

open LevelPlaces.LevelForm

variable {P : Parameters} {D : AdmissibleData P}

/-- `classAut stdRatPoints K g = ⊥` at the terminal block parabolic level `K` for `ϑ`.
Elements of `K` reduce to `1` at the chosen places and to block upper triangular matrices at
the places of `Q`. The stabiliser of `gK` is `Γ ∩ gKg⁻¹` for `Γ = stdRatPoints`. -/
lemma classAut_lastResidueLevel_eq_bot (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (blockParabolicLevel (D.levelPlaces ϑ).placeAt
      (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m)) g = ⊥ := by
  have h_top : Fintype.card (D.Y D.m) ≤ D.n D.m := by
    simpa only [AdmissibleData.Y, D.n_apply D.m, D.n_apply 0, Nat.zero_mul, Nat.add_zero] using
      (DiscreteSeries.card_rowStageIndex_le (t := D.t) D.k_pos D.two_le_m D.m_even le_rfl)
  have h_card : Fintype.card (D.Y D.m) ≤ 2 * D.n D.m := by omega
  refine D.classAut_eq_bot_of_le_chosenLevel ?_ h_card g
  exact (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one fun _ hg i ↦
    (AutomorphicForm.mem_blockParabolicResidueLevel.1 hg).1 i

end AdmissibleData

end
end

end TerminalResidueLevel

/-! ## 主レベルの形式・良い形式 -/

section PrincipalForms

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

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
    (D.isCentralProj_e₀.isIdempotentElem.map (D.principalRep V).asAlgebraHom)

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
end

end PrincipalForms

section Forms

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Exchange Finset Fintype Nat

variable {P : Parameters} (D : AdmissibleData P)

/-- Smooth algebraic forms on `X_j` of weight (`D.liftColumnCounts`, `D.lastEntry j`). -/
abbrev FormX (j : ℕ) : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.liftColumnCounts → ℂ) :=
  AlgForm (D.X j) D.liftColumnCounts (D.lastEntry j)

end AdmissibleData

end
end

end Forms

section TargetFormDimension

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries NumberFields UnitaryGroups

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Module

variable {P : Parameters} (D : AdmissibleData P)

/-- The complex dimension of the space of target forms (`AdmissibleData.TargetForm`), the good forms on
Y₀. The abbreviation lets the dimension estimates apply directly to `Module.finrank`. -/
abbrev targetDim : ℕ := Module.finrank ℂ D.TargetForm

/-- For `1 ≤ j ≤ m` the good forms on `W_j = D.spaceW j` have dimension `D.targetDim`, which is the
dimension of the good forms on `Y_0 = D.spaceY 0`: the identity has the same trace on both. -/
theorem targetDim_eq_finrank_goodForm_spaceW (j : D.LiftIndex) :
    D.targetDim = finrank ℂ (D.GoodForm (D.spaceW j)) := by
  classical
  exact AutomorphicForm.finrank_goodTupleFamilies_grid_eq_rowStage
    (C := D.ChosenPlace) (t := D.t) (B := D.halfGap) (j := (j : ℕ))
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.f_even D.nat_le_of_hasLogBound
    D.basisNumber D.weight D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (fun v ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v))
    (fun v ↦ (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j v))
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    (D.spaceY 0) (D.spaceW j) (P.q₂ D.towerExp) (0 : Fin 2)

end AdmissibleData

end
end

end TargetFormDimension

/-! ## 源の形式 -/

section SourceFormSpace

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The source forms on `X₀`, fixed by the initial level `D.levelX 0`. -/
abbrev SourceForm :=
  levelSpace (algFormRep D.liftColumnCounts (D.lastEntry 0)) (D.levelX 0) 1

end AdmissibleData

end ColumnDefs

end
end

end SourceFormSpace

section IntegralSourceForms

open AutomorphicForm CyclotomicTower NumberFields

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

section

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev IntegralSourceForm : Submodule embValRing D.SourceForm :=
  (IntegralFormAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

end

end AdmissibleData

end
end

end IntegralSourceForms

/-! ## 分岐した源の形式 -/

section RamificationProjection

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section

open NumberField Matrix Finset Fintype Submodule Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace AdmissibleData

open Representation Module Valued Subgroup

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : AdmissibleData P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  AutomorphicForm.inf_supportedOn_le_levelOf_twoPrimeDivisors D.levelPrime
    D.N_modEq_one_conductor
    D.levelPrime_modEq_one (fun _ ↦ D.nat_lt_of_hasLogBound) D.piM_mul_star hS

open scoped Classical in
/-- The least natural representative modulo `D.N` with full multiplicative order at `w`. -/
noncomputable abbrev scalingResidue {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : ℕ :=
  leastFullOrderResidue w.val D.N D.N_prime (by
    rw [Fintype.card_eq_nat_card, card_ResField]
    exact (isSplitLevel_placesDividingLevelGenerator
      D.N_modEq_one_conductor
      D.piN_mul_star).q_eq w w.property)

open scoped Classical in
/-- The fixed residue is less than `D.N`, is nonzero at `w`, and generates the residue-field
unit group. -/
lemma scalingResidue_spec {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.scalingResidue w < D.N ∧ (D.scalingResidue w : ResField w.val) ≠ 0 ∧
      orderOf (D.scalingResidue w : ResField w.val) = Nat.card (ResField w.val)ˣ := by
  exact AutomorphicForm.find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    D.N_modEq_one_conductor
    D.piN_mul_star (mem_placesDividingLevelGenerator.1 w.property)

/-- The norm-one idele from the local unit given by the least residue of full order at `w`.
Its values off `w` and its conjugate are one. -/
def scalingGenerator {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  divStar (locIdele w (localUnitOfNatResidueNeZero w.val (D.scalingResidue w)
    (D.scalingResidue_spec w).2.1))

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
private lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := ι) w.val
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : AdmissibleData P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel := by
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator D.N_modEq_one_conductor D.piN_mul_star
  exact D.inf_supportedOn_le_chosenLevel (by simp [h_split.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : AdmissibleData P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first
`N - 1` powers of the central action of `D.scalingGenerator w`. The factors commute because
they are images of elements of the commutative group algebra. -/
def ramifiedSourceProjection {P : Parameters} (D : AdmissibleData P) : Module.End ℂ D.SourceForm :=
  cyclicAverageComplementProduct D.centralRep.asAlgebraHom
    (fun w : D.piNPlaces ↦ MonoidAlgebra.of ℂ _ (D.scalingGenerator w))
    (fun _ ↦ D.N - 1)

/-- The product `∏ w, (1 - q_w)` projects onto the common kernel of the cyclic sums. -/
private lemma ramifiedSourceProjection_isProj {P : Parameters} (D : AdmissibleData P) :
    LinearMap.IsProj (⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
      D.centralRep (D.scalingGenerator w) ^ i)) D.ramifiedSourceProjection := by
  have h_mod := D.N_modEq_one_conductor
  exact AutomorphicForm.isProj_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- The projection `q = D.ramifiedSourceProjection` satisfies `q * q = q`. -/
private lemma ramifiedSourceProjection_isIdempotentElem {P : Parameters} (D : AdmissibleData P) :
    IsIdempotentElem D.ramifiedSourceProjection :=
  (ramifiedSourceProjection_isProj D).isIdempotentElem

/-- The ramified source forms, cut out in the level `D.levelX 0` by the projection
`∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. -/
def RamifiedSourceForm {P : Parameters} (D : AdmissibleData P) : Submodule ℂ D.SourceForm :=
  projectedLevelSpace (algFormRep D.liftColumnCounts (D.lastEntry 0)) (D.levelX 0) 1
    D.ramifiedSourceProjection (by exact ramifiedSourceProjection_isIdempotentElem D)

/-- The ramified source forms are exactly the vectors killed by every cyclic sum at `w ∣ π`. -/
lemma ramifiedSourceForm_eq_iInf_ker {P : Parameters} (D : AdmissibleData P) :
    D.RamifiedSourceForm =
      ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
        D.centralRep (D.scalingGenerator w) ^ i) :=
  (ramifiedSourceProjection_isProj D).range

end AdmissibleData

end

end
end

end RamificationProjection

section SourceForms

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Finset MatrixAlgebra Module
  NumberField NumberFields ProductFormula SchurModule Subgroup UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open IsTopologicalGroup

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : AdmissibleData P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForm_eq_range {P : Parameters} (D : AdmissibleData P) :
    D.RamifiedSourceForm = (D.ramifyingOp univ).range := by
  have h_mod := D.N_modEq_one_conductor
  exact AutomorphicForm.range_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele_eq_range
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- The threshold for a short spanning family of ramified source forms. The factor `4 ^ D.f`
pays for the difference operators of the ramifying projection. -/
abbrev shortSpanningThreshold {P : Parameters} (D : AdmissibleData P) : ℝ :=
  ramifiedShortSpanningBound D.E (D.X 0) (D.q₁ * P.d) D.f (D.k * D.f + D.f * D.a)

section

variable {P : Parameters} (D : AdmissibleData P)

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). -/
abbrev integralRamified : Set D.RamifiedSourceForm :=
  AutomorphicForm.integralFormsAtEveryPlace D.SourceForm D.RamifiedSourceForm

end

end AdmissibleData

end
end

end SourceForms

section SourceScaling

open AutomorphicForm CyclotomicTower NumberFields UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open NumberField Representation Module Valued Subgroup

/-- The scaling generator is integral and has component `1` at every place
other than `w` and its conjugate. -/
lemma isScalingAt_scalingGenerator {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    AutomorphicForm.IsScalingAt w.val (D.scalingGenerator w) :=
  divStar_locIdele_mem_Ô_and_eq_one w.val _

/-- On `D.SourceForm` at stage zero, the central action of `scalingGenerator w` has
`(N - 1)`-th power equal to the identity. -/
lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  dsimp only [centralRep, scalingGenerator]
  apply AutomorphicForm.algFormCentralRep_divStar_locIdele_pow_eq_one
    (κ := D.liftColumnCounts) (e := D.lastEntry 0) (N := D.N)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- Since `D.N` is prime, `D.N - 1` is nonzero in the complex numbers. -/
lemma cast_N_sub_one_ne_zero {P : Parameters} (D : AdmissibleData P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

end AdmissibleData

end
end

end SourceScaling
