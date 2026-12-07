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

/-! # Archimedean bound for the first-factor series -/

open AutomorphicForm ClassField CyclotomicTower NumberFields Weil

@[expose] public section

open Exchange ThetaLift.Rows

namespace AdmissibleData

open Finset Matrix NumberField UnitaryGroups

variable {P : Parameters} {D : AdmissibleData P}

/-- If the twist has empty support, each conjugate of the first-factor series
has squared Weyl norm bounded by the standard archimedean factor. -/
theorem weylNormSq_firstFactor_le_exp_carrierArchLogBound
    (bases : Exchange.ShortRowBases D.m D.piM)
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases)
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N))
    (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
    (h : Gf D.E (Exchange.FirstFactorIndex D.RowIndex D.m j))
    (hQ : ϑ.Q = ∅) (φ : ℂ ≃+* ℂ) :
    SchurModule.weylNormSq (φ ∘ AdmissibleData.firstFactor (bases := bases) j ϑ i h) ≤
      Real.exp (ThetaLift.carrierArchLogBound D.f D.m D.b D.logB) := by
  let q : ℕ := Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount :
      ∑ τ : D.Φ, Fintype.card (Exchange.DetIndex
        (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  let n := stackedMinorDegree j
  have hn := (stackedMinorDegree_le j).trans (Nat.mul_le_mul_left _ h_detCount)
  have H_pos := stackedMinorDenominator_pos j
  have H_le := stackedMinorDenominator_le j
  have h_denominator_cast : (((n ^ n) ^ 3 : ℕ) : ℤ) = ((n : ℤ) ^ n) ^ 3 := by
    simp only [Nat.cast_pow]
  have h_hook : stackedMinorDenominator j ≤ (((n ^ n) ^ 3 : ℕ) : ℤ) :=
    H_le.trans_eq h_denominator_cast.symm
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  have hδ : D.M ^ 2 ≠ 0 := pow_ne_zero _ (NeZero.ne D.M)
  rcases i with ⟨u, i⟩
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let Y : Matrix (Exchange.FlatIndex D.m) (Exchange.FlatIndex D.m) D.E :=
    UnitaryGroups.Space.classBasisRows bases i.1
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal :=
    LevelPlaces.mul_twistNorm_mem_levelModulus_of_splitPrimeProductNorm
      D.levelPrime D.levelPrime_isSplitPrimeProductNorm
      ϑ.toTameChar.Q (D.levelPlaces ϑ.toTameChar).apart 2
  have h_trivial (hQ : ϑ.Q = ∅) : ↑(D.M ^ 2) ∈ 𝔪.ideal := by
    have h_level : ϑ.normQ = 1 := by simp [hQ]
    simpa only [h_level, one_mul] using h𝔪
  have h_stage := j.property.2
  have h_width : (j : ℕ) + Fintype.card (Exchange.AddedIndex D.m j) ≤ 12 * D.m + 1 := by
    simp only [Exchange.AddedIndex, Exchange.FlatIndex, Exchange.CarrierIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
  let reduce := ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ)
  let χ := ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar
  let ν := Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j
  let order := Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
    (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  have hχ := ClassField.AutChar.twistedPower_hasWeight D.chiM_hasWeight j ϑ.toTameChar
  have h_bound := Exchange.leftSideSeriesScale_weylNormSq_le_of_degree_and_denominator
    (P := P) (s := D.towerExp) (δ := D.M ^ 2) (n := D.RowIndex)
    (k := D.k) (t := D.t) (halfGap := D.halfGap) (width := 12 * D.m + 1)
    D.chosenGroupOrder 𝔪 (D.untwistedModulus 2) reduce ν χ
    D.weight (Exchange.RowChoice.rows i) order u i.classRep Y h
    φ (Real.exp (ThetaLift.carrierArchLogBound D.f D.m D.b D.logB)) D.M ((n ^ n) ^ 3) q
    (ρ := (D.M : ℝ) ^ 4) (C := (D.M : ℝ) ^ 9)
    (X₀ := D.x₁) (X₁ := D.x₁) (X₂ := D.x₁)
    hδ (ψν := D.liftTamePart ϑ j) hχ
    D.k_pos j.property.1 D.t_odd
    (j.property.2.trans (Nat.le_mul_of_pos_left D.m (by decide)))
    (posRank_lt_card_firstFactorIndex j)
    (by simp [one_le_pow₀, NeZero.one_le]) D.le_of_hasLogBound
    (firstFactorRowCount_mul_radius_sq_le j) h_width
    (fun σ τ a b ↦ ((h_bases i.1).2 (.comp σ (Φ τ)) b a).trans
      (by simpa [Y, UnitaryGroups.Space.classBasisRows] using D.le_of_hasLogBound))
    (isKernelPolydiscRadius_M_sq (Nat.zero_le _))
    (ThetaLift.Rows.M_pow_mul_card_mul_exp_le hm h_carrier (Nat.zero_le _) Submodule.mem_top
      D.le_of_hasLogBound)
    (ThetaLift.Rows.M_pow_mul_card_mul_exp_le hj h_first (Nat.zero_le _) (h_trivial hQ)
      D.le_of_hasLogBound)
  simp only [← firstFactorSeries_colsPlus_eq j] at h_bound
  refine h_bound hn_le_M h_hook
    (fun d hd ↦ isKernelPolydiscRadius_M_sq hd)
    (fun d hd ↦ ThetaLift.Rows.M_pow_mul_card_mul_exp_le h_added h_first hd (h_trivial hQ)
      D.le_of_hasLogBound)
    (firstFactorChar_hasWeight_neg_detIndex j ϑ) h_detCount ?_
  simpa only [Nat.cast_pow, Int.cast_pow, Int.cast_natCast] using!
    firstFactorSize_sq_le_exp rfl hn hn_le_M
      (H_pos.trans_le H_le) (le_refl (((n : ℤ) ^ n) ^ 3)) φ

end AdmissibleData
