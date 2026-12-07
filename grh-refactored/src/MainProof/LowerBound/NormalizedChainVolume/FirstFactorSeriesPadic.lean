module

public import KeyTheorems.ChainVolume.ComparisonOperators.ArchimedeanLogBounds
import AutomorphicTheory.ThetaLift.Kernels.DefiniteKernelSize
import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorDegreeBounds
import KeyTheorems.ChainVolume.CarrierForms.FirstFactorLocalBounds
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonGluingData
public import MainProof.LowerBound.NormalizedChainVolume.FirstFactorKernelBounds
public import MainProof.LowerBound.NormalizedChainVolume.FirstFactorSeriesWeights
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData

/-! # Finite-place bound for the first-factor series -/

open AutomorphicForm ClassField CyclotomicTower NumberFields Weil

@[expose] public section

open Exchange ThetaLift.Rows

namespace AdmissibleData

open Finset Matrix NumberField UnitaryGroups

variable {P : Parameters} {D : AdmissibleData P}

/-- The first-factor series has Weyl gauge at most one at a prime coprime to the twist conductor. -/
theorem weylGauge_firstFactor_le_one
    (bases : Exchange.ShortRowBases D.m D.piM)
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases)
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N))
    (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
    (h : Gf D.E (Exchange.FirstFactorIndex D.RowIndex D.m j))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    AutomorphicForm.weylGauge (untwistedDescentPair j).colsPlus 0 h
      (AdmissibleData.firstFactor (bases := bases) j ϑ i h) ≤ 1 := by
  have hδ : D.M ^ 2 ≠ 0 := pow_ne_zero _ (NeZero.ne D.M)
  rcases i with ⟨u, i⟩
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let Y : Matrix (Exchange.FlatIndex D.m) (Exchange.FlatIndex D.m) D.E :=
    UnitaryGroups.Space.classBasisRows bases i.1
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal :=
    LevelPlaces.mul_twistNorm_mem_levelModulus_of_splitPrimeProductNorm
      D.levelPrime D.levelPrime_isSplitPrimeProductNorm
      ϑ.toTameChar.Q (D.levelPlaces ϑ.toTameChar).apart 2
  have h_basis : MatrixAlgebra.IsIntMatrix (Ô D.E)
      (((i.classRep⁻¹ : Gf D.E (Exchange.FlatIndex D.m)) :
        Matrix (Exchange.FlatIndex D.m) (Exchange.FlatIndex D.m) (𝔸f D.E)) *
        Yᵀ.map (algebraMap D.E (𝔸f D.E))) := by
    simpa [Y, UnitaryGroups.Space.classBasisRows, Exchange.RowChoice.classRep] using (h_bases i.1).1
  let reduce := ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ)
  let χ := ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar
  let ν := Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j
  let order := Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
    (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  have hχ := ClassField.AutChar.twistedPower_hasWeight D.chiM_hasWeight j ϑ.toTameChar
  have h_bound := Exchange.leftSideSeriesScale_weylGauge_le_one
    (P := P) (s := D.towerExp) (δ := D.M ^ 2) (n := D.RowIndex)
    (k := D.k) (t := D.t) (halfGap := D.halfGap)
    D.chosenGroupOrder 𝔪 (D.untwistedModulus 2) reduce ν χ
    D.weight (Exchange.RowChoice.rows i) order u i.classRep Y h
    hp hδ h𝔪
    (card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl)
    (card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl)
    h_basis (ψν := D.liftTamePart ϑ j) hχ
    D.k_pos j.property.1 D.t_odd
    (j.property.2.trans (Nat.le_mul_of_pos_left D.m (by decide)))
    (posRank_lt_card_firstFactorIndex j)
  simp only [← firstFactorSeries_colsPlus_eq j] at h_bound
  exact h_bound (firstFactorChar_hasWeight_neg_detIndex j ϑ)

end AdmissibleData
