module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import Representations.DiscreteSeries.HarishChandra.BasisOrder
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.KernelSeparationBounds
public import KeyTheorems.Exchange.DefiniteSpace.CarrierCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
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
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData

/-! # Ranks -/

/-! ## 持ち上げの数・階数・ずれ（m, r, k, t, ϱ, gap） -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- The target rank is a positive power of three. -/
lemma exists_r_eq_three_pow_succ : ∃ e : ℕ, D.r = 3 ^ (e + 1) :=
  ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec.symm⟩

/-- The rank `r` is odd, since it is a power of `3`. -/
lemma r_odd : Odd D.r := by
  rw [← D.ternaryPowerIndex_spec]
  exact Odd.pow (by decide)
attribute [grind! .] r_odd
/-- The rank `m` is even, since it is a power of `2` with positive exponent. -/
lemma m_even : Even D.m := by
  rw [← D.binaryPowerIndex_spec.1]
  simp [parity_simps]
attribute [grind! .] m_even

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

end

public meta section

end

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D

end

/-- The number `m` of lifts lies between `x^(1/2)` and `2 x^(1/2)`. -/
instance : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) :=
  .of_mem_Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) D.m_mem
    (by cases u <;> grind [D.scale_inequalities])

/-- The rank `r` lies between `x⁵` and `3 x⁵`. -/
instance : HasLogBound D u D.r (5 * D.logX + (if u then 3 else 0)) :=
  .of_mem_Icc (exp (5 * D.logX)) (3 * exp (5 * D.logX)) D.r_mem
    (by cases u <;> grind [D.scale_inequalities])

/-- A positive power of two is at least two. -/
lemma two_le_m : 2 ≤ D.m := by
  rw [← D.binaryPowerIndex_spec.1]
  exact Nat.le_self_pow (Nat.succ_ne_zero _) 2

private lemma three_le_r : 3 ≤ D.r := by
  rw [← D.ternaryPowerIndex_spec]
  exact Nat.le_self_pow (Nat.succ_ne_zero _) 3

private lemma logX_ge_constantBound : 100 * (1e12 * P.constantBound) ≤ D.logX :=
  (mul_le_mul_of_nonneg_left D.constantBound_le (by norm_num)).trans D.mul_log_logB_le_logX

/-- The rank `m` is at least `10000` by the lower end of the interval for `m`. -/
lemma ten_thousand_le_m : 10000 ≤ D.m := by
  have h_exp : (10000 : ℝ) ≤ exp (D.logX / 2) := by
    linarith [D.logX_ge_constantBound, (le_constantBound (P := P)).1, add_one_le_exp (D.logX / 2)]
  exact_mod_cast h_exp.trans D.m_mem.1

private lemma mul_m_le_r_of_le_exp (C : ℕ) (hC : 2 * (C : ℝ) ≤ exp (9 * D.logX / 2)) :
    C * D.m ≤ D.r := by
  exact_mod_cast (calc (C : ℝ) * D.m
      ≤ C * (2 * exp (D.logX / 2)) :=
        mul_le_mul_of_nonneg_left D.m_mem.2 C.cast_nonneg
    _ = (2 * C) * exp (D.logX / 2) := by ring
    _ ≤ exp (9 * D.logX / 2) * exp (D.logX / 2) :=
        mul_le_mul_of_nonneg_right hC (exp_pos _).le
    _ = exp (5 * D.logX) := by
        rw [← exp_add]
        congr 1
        ring
    _ ≤ D.r := D.r_mem.1)

private lemma m_le_r : D.m ≤ D.r := by
  by_cases hm : D.m ≤ 3
  · exact hm.trans D.three_le_r
  have hm' : (4 : ℝ) ≤ D.m := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hm))
  have h_exp : 2 ≤ exp (D.logX / 2) := by linarith [D.m_mem.2]
  have h_log : 0 ≤ D.logX / 2 := exp_le_exp.1 (by simpa using one_le_two.trans h_exp)
  have h_le : exp (D.logX / 2) ≤ exp (9 * D.logX / 2) := exp_le_exp.2 (by linarith)
  simpa using D.mul_m_le_r_of_le_exp 1 (by simpa using h_exp.trans h_le)

/-- `r + 1 = k + m`, as the subtraction in `k = r + 1 - m` is exact. -/
@[grind! .]
lemma r_add_one : D.r + 1 = D.k + D.m := by
  exact (Nat.sub_add_cancel (D.m_le_r.trans (Nat.le_succ _))).symm

/-- The rank `k = r + 1 - m` is at most the rank `r`. -/
lemma k_le_r : D.k ≤ D.r := by
  have hm := D.two_le_m
  rw [AdmissibleData.TowerRanks.k]
  omega
attribute [grind! .] k_le_r
/-- The rank `k` lies between `e⁻² x⁵` and `e³ x⁵`. -/
instance : HasLogBound D u D.k (5 * D.logX + (if u then 3 else -2)) := by
  -- `k = r + 1 - m` lies between `r / 2` and `r`, since `1 ≤ m ≤ r / 2`
  have m_le : D.m ≤ (D.r / 2 : ℝ) := D.le_of_hasLogBound
  have h_mem : (D.k : ℝ) ∈ Set.Icc (D.r / 2 : ℝ) D.r := by
    grind [ten_thousand_le_m, AdmissibleData.TowerRanks.k, cast_sub, one_le_cast]
  exact .of_mem_Icc (D.r / 2) D.r h_mem (by cases u <;> grind [D.scale_inequalities])

/-- The number `t = 5 r` lies between `x⁵` and `e⁸ x⁵`. -/
instance : HasLogBound D u D.t (5 * D.logX + (if u then 8 else 0)) := by
  rw [AdmissibleData.TowerRanks.t]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The last rank `n m = k + m (t + 1)` lies between `x^{5.5}` and `e^{12} x^{5.5}`. -/
instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + (if u then 12 else 0)) := by
  rw [AdmissibleData.TowerRanks.n_apply]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The half-gap `halfGap = r ^ 8` lies between `x⁴⁰` and `e²⁵ x⁴⁰`. -/
instance : HasLogBound D u D.halfGap (40 * D.logX + (if u then 25 else 0)) := by
  rw [AdmissibleData.TowerRanks.halfGap]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The gap `Δ = 2 r ^ 8` lies between `x⁴⁰` and `e²⁷ x⁴⁰`. -/
instance : HasLogBound D u D.gap (40 * D.logX + (if u then 27 else 0)) := by
  rw [AdmissibleData.TowerRanks.gap]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The rank `k = r + 1 - m` is at least `100 m`, for the number `m` of lifts. -/
lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := by
  have h_exp : 2 * (101 : ℝ) ≤ exp (9 * D.logX / 2) := by
    linarith [D.logX_ge_constantBound, (le_constantBound (P := P)).1, add_one_le_exp (9 * D.logX / 2)]
  have hr := D.mul_m_le_r_of_le_exp 101 (by simpa using h_exp)
  rw [AdmissibleData.TowerRanks.k]
  omega
attribute [grind! .] hundred_mul_m_le_k
/-- The rank `k = r + 1 - m` is positive. -/
@[simp]
lemma k_pos : 0 < D.k := by
  exact Nat.sub_pos_iff_lt.2 (Nat.lt_succ_of_le D.m_le_r)
attribute [grind! .] k_pos
/-- The ranks `n j = k + j (t + 1)` increase with `j`. -/
lemma n_mono : Monotone D.n := fun _ _ hij ↦
  Nat.add_le_add_left (Nat.mul_le_mul_right (D.t + 1) hij) D.k

/-- `k = r + 1 - m` is even, as `r` is odd and `m` is even. -/
lemma k_even : Even D.k := (D.r_odd.add_odd (by decide : Odd (1 : ℕ))).tsub D.m_even
attribute [grind! .] k_even

/-- `t = 5 r` is odd, as `r` is. -/
lemma t_odd : Odd D.t := (by decide : Odd (5 : ℕ)).mul D.r_odd
attribute [grind! .] t_odd
/-- `r + 6 ≤ t`, as `t = 5 r` and `r` is a positive power of `3`. -/
lemma r_add_six_le_t : D.r + 6 ≤ D.t := by
  have hr := D.three_le_r
  rw [AdmissibleData.TowerRanks.t]
  omega

/-- The number `k + t + 1` is at most the half-gap `halfGap = r ^ 8`. -/
lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := by
  have hr := D.three_le_r
  have hk := D.k_le_r
  calc
    D.k + D.t + 1 ≤ 9 * D.r := by
      rw [AdmissibleData.TowerRanks.t]
      omega
    _ ≤ D.r ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 2)
    _ ≤ D.halfGap := Nat.pow_le_pow_right (by omega) (by decide)
attribute [grind! .] k_add_t_add_one_le_halfGap

end AdmissibleData

end
end

end Magnitudes

section LiftIndices

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

variable (j : ℕ)

/-- The number ϱ = ⌊m/2⌋ − 1 of hyperbolic planes of Y₀, where m is the number of lifts. -/
abbrev ϱ : ℕ := DiscreteSeries.rowHyperbolicRank D.m

/-- The number of lifts satisfies m = 2ϱ + 2, where ϱ = `AdmissibleData.ϱ` is ⌊m/2⌋ − 1 truncated at
zero; so m is even and at least 2. -/
@[grind! .]
lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by
  have hm := D.two_le_m
  have he := Nat.even_iff.1 D.m_even
  simp only [ϱ, DiscreteSeries.rowHyperbolicRank]
  omega

end AdmissibleData
end

end LiftIndices

section ComparisonData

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

end AdmissibleData

end
end

end ComparisonData
