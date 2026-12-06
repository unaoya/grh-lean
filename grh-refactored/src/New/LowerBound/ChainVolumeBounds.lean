module

public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import KeyTheorems.ChainVolume.ChainVolumeLogBounds
public import MainProof.Data.TerminalResidueLevel
public import KeyTheorems.ChainVolume.SingleLiftVolumeReciprocal
public import KeyTheorems.ChainVolume.HeckeValues.HeckeValueFactors
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.TwistRatioBounds
public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import NumberTheory.ClassField.NumberTheory.Twists.TwistPowers
public import AutomorphicTheory.ThetaLift.SingleLifts.LiftHeckePolynomials
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.PrincipalForms
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import New.Setting.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.Setting.Sizes.ScaleAndTowerBounds
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.LowerBound.SpanningAuxiliaryForms.Parameters
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.ThetaLift.SingleLifts.ChainGoodLifts
public import KeyTheorems.ChainVolume.Chain.Moduli
public import MainProof.Data.RowChainLift
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import MainProof.Data.PrimeLossBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError
public import KeyTheorems.ChainVolume.ChainVolumeReciprocal
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionLogBounds
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation

/-!
# Normalization and bounds for the volume of a lift chain

The chain reciprocal is defined from the comparison operators, the vacuum point,
and the modulus exponent. Its product with the chain volume is invariant under
twisting. The archimedean and primewise estimates give explicit logarithmic bounds.

## Relation to the literature

Source: undetermined. The bounds combine the comparison operator with the
normalized Rallis determinants.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section

namespace ThetaLift

open Finset

/-- At a place prime to the twist modulus, pointwise bounds for the quotient critical pairs
bound the inverse chain factor. The pair for distance `j - i` is evaluated at the corresponding
power of the twist. -/
private lemma norm_padic_inv_chainNormQRatioFactor_le
    {E : Type} [Field E] [CMType E] (ι : PrimePadicIso) {m t levelModulus : ℕ}
    (e : ℤ) (ϑ : MFoldTwist E levelModulus m) {M : Set (FinPlace E)} (χ : ℕ → AutChar E)
    {weightUpper : ℝ} (pairs : Set.Icc 1 m → ClassField.CriticalPair E M t weightUpper)
    {b : ℝ} (hQ : (ι.prime : ℕ).Coprime ϑ.normQ)
    (h_char : ∀ n i, (pairs n).character = χ (i + n.val) / χ i)
    (h_z : ∀ n, (pairs n).z = t)
    (h_point : ∀ n, ∀ k ∈ Icc 1 t,
      ‖ι.iso (((pairs n).lowerPoint k).ratio (ϑ.powTwist n).toTameChar 1)⁻¹‖ ≤ Real.exp b) :
    ‖ι.iso (chainNormQRatioFactor m t e ϑ.toAutChar M ϑ.Q χ : ℂ)⁻¹‖ ≤
      Real.exp (chainRatioScalarLogBound m t b) := by
  let s := (Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m
  have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι s ϑ.toAutChar
    (fun ij ↦ χ ij.2 / χ ij.1) M ϑ.Q (fun ij ↦ ij.2 - ij.1) (fun _ ↦ t) e
    (fun _ _ ↦ b) hQ fun ij hij k hk ↦ by
      obtain ⟨h_lt, h_le⟩ := mem_Ioc.1 (mem_sigma.1 hij).2
      let n : Set.Icc 1 m := ⟨ij.2 - ij.1, Nat.sub_pos_of_lt h_lt, (Nat.sub_le _ _).trans h_le⟩
      have h_index : ij.1 + n.val = ij.2 := Nat.add_sub_of_le h_lt.le
      have h_eval : k ∈ Set.Icc 1 (pairs n).z := by
        rw [h_z n]
        exact mem_Icc.1 hk
      exact (pairs n).norm_padic_inv_lValueNormRatio_le_of_lowerPoint ι ϑ n h_eval
        ((h_char n ij.1).trans (congrArg (fun j ↦ χ j / χ ij.1) h_index)) (h_point n k hk)
  simpa only [chainNormQRatioFactor, chainRatioScalarLogBound, s, prod_sigma',
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, New.Data.card_sigma_Ioc] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- A projection denominator and bounds at the main and ramified critical pairs
bound the normalized reciprocal of a lift at a prime outside the twist modulus. -/
private lemma norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
    {E r n X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    (ι : PrimePadicIso) (O : DescentPair E r n) (u : X →ₗ[ℂ] O.FormV)
    (T : End ℂ O.FormV) {M : Set (FinPlace E)} {levelModulus pointUpper : ℕ}
    {weightUpper : ℝ} (ϑ : Twist E levelModulus) {m k : ℕ} (hm : Even m) (hk : Even k)
    (pairs : Option ℤˣ → ClassField.CriticalPair E M pointUpper weightUpper)
    (G : ↥(heckeMainIndices m k) → ℂ) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {β a b : ℝ}
    (hQ : (ι.prime : ℕ).Coprime ϑ.normQ) (h_inj : Function.Injective u)
    (h_clears : ∃ Λ : End ℂ u.range, ThetaLift.Selmer.ClearsProjectionAt ι.iso O e₀ u.range β Λ)
    (h_integral : ∀ z : u.range, (z : O.FormV) ∈ IntegralForm ι.place → T z ∈ IntegralForm ι.place)
    (h_orth : ∀ z : u.range, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (T z))
    (h_main : ∀ i, ‖ι.iso (G i)‖ ≤ Real.exp a)
    (h_lower : ∀ j ∈ lowerExchangeRatioIndices m,
      ‖ι.iso (((pairs j.1).lowerPoint j.2).ratio ϑ.toTameChar (j.1.getD 1))⁻¹‖ ≤ Real.exp b) :
    ‖ι.iso (normalizedLiftVolumeReciprocal u T ϑ.toAutChar M ϑ.Q
      (LiftHeckeFactors.ofSignedCriticalPairs pairs G (lowerExchangeRatioIndices m)))‖ ≤
      Real.exp (finrank ℂ X * (Fintype.card r * β + (k * a + 10 * m * b))) := by
  obtain ⟨Λ, hΛ⟩ := h_clears
  have h_det := O.norm_padic_det_compressToRange_le u T ι.iso hΛ h_integral h_orth
  rw [finrank_range_of_inj h_inj] at h_det
  have h_hecke := ClassField.CriticalPair.norm_padic_normalizedHeckeValueReciprocal_le
    m k hm hk pairs ι ϑ hQ h_main h_lower
  have h := MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le ι.iso u T _ h_det h_hecke
  rw [normalizedLiftVolumeReciprocal, LiftHeckeFactors.ofSignedCriticalPairs]
  simpa only [ClassField.normalizedHeckeValueReciprocal, Finset.attach_eq_univ,
    ClassField.CriticalPair.ratio] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- At a prime coprime to the twist modulus, the local chain reciprocal is
bounded using the ramified ratios between stages and the projection and Hecke
estimates at each lift. All estimates are evaluated at the specified twist. -/
lemma norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection
    {E r n V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V] {m t k level : ℕ} {M : Set (FinPlace E)} {weightUpper : ℝ}
    {X : Set.Icc 1 m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    (ι : PrimePadicIso) (e : ℤ) (ϑ : MFoldTwist E level m) (χ : ℕ → AutChar E)
    (quotientPair : Set.Icc 1 m → ClassField.CriticalPair E M t weightUpper)
    (O : Set.Icc 1 m → DescentPair E r n) (lift : ∀ j, X j →ₗ[ℂ] (O j).FormV)
    (T : ∀ j, End ℂ (O j).FormV)
    (stagePair : Set.Icc 1 m → Option ℤˣ → ClassField.CriticalPair E M t weightUpper)
    (G : Set.Icc 1 m → ↥(heckeMainIndices m k) → ℂ)
    (hm : Even m) (hk : Even k) (h_dim : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_char : ∀ j i, (quotientPair j).character = χ (i + j.val) / χ i)
    (h_z : ∀ j, (quotientPair j).z = t)
    (h_quotient : ∀ j, (quotientPair j).IsRamified)
    (h_stage : ∀ j s, (stagePair j s).IsRamified)
    {ρ β pairing primeSumLog : ℝ}
    (h_twist : ϑ.HasInverseRatioBoundAt (allowed := M) (pointUpper := t)
      (weightUpper := weightUpper) ι ρ)
    {e₀ : ∀ j, MonoidAlgebra ℂ ((O j).ChosenGL r)}
    (h_inj : ∀ j, Function.Injective (lift j))
    (h_clears : ∀ j, ∃ Λ : End ℂ (lift j).range,
      ThetaLift.Selmer.ClearsProjectionAt ι.iso (O j) (e₀ j) (lift j).range β Λ)
    (h_integral : ∀ j (z : (lift j).range), (z : (O j).FormV) ∈ IntegralForm ι.place →
      T j z ∈ IntegralForm ι.place)
    (h_orth : ∀ j (z : (lift j).range),
      (O j).IsOrthogonalToFalseLifts (e₀ j) (lift j).rangeᗮ (T j z))
    (h_main : ∀ j a, ‖ι.iso (G j a)‖ ≤ Real.exp (pairing + 2 * ρ + 2 * primeSumLog)) :
    let jOf (j : ↥(Icc 1 m)) : Set.Icc 1 m := ⟨j.1, mem_Icc.1 j.2⟩
    ‖ι.iso (normalizedChainVolumeReciprocal V ϑ.toAutChar M ϑ.Q χ t e
      (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
      (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
        (lowerExchangeRatioIndices m)))‖ ≤
      Real.exp (chainReciprocalLocalLogBound (finrank ℂ V) m t ρ
        (liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog)) := by
  intro jOf
  have h_scalar := norm_padic_inv_chainNormQRatioFactor_le ι e ϑ χ quotientPair h_twist.coprime h_char h_z
    (fun j a _ ↦ h_twist.norm_inv_ratio_le j ((quotientPair j).lowerPoint a) 1 (h_quotient j))
  let stageBound := liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog
  have h_lift (j : Set.Icc 1 m) :
      ‖ι.iso (normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ.powTwist j).toAutChar M (ϑ.powTwist j).Q
        (LiftHeckeFactors.ofSignedCriticalPairs (stagePair j) (G j) (lowerExchangeRatioIndices m)))‖ ≤
        Real.exp stageBound := by
    have h := norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
      ι (O j) (lift j) (T j) (ϑ.powTwist j) hm hk (stagePair j) (G j) h_twist.coprime (h_inj j)
      (h_clears j) (h_integral j) (h_orth j) (h_main j)
      (fun b _ ↦ h_twist.norm_inv_ratio_le j ((stagePair j b.1).lowerPoint b.2) (b.1.getD 1) (h_stage j b.1))
    simpa only [h_dim j, stageBound, liftReciprocalLocalLogBound, add_assoc] using h
  have h := norm_map_normalizedChainVolumeReciprocal_le ι.iso V ϑ.toAutChar M ϑ.Q χ t e
    (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
    (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
      (lowerExchangeRatioIndices m))
    (a := fun _ ↦ stageBound) h_scalar (fun j ↦ h_lift (jOf j))
  simpa [chainReciprocalLocalLogBound, chainRatioScalarLogBound, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_coe, Nat.card_Icc, stageBound] using h

end ThetaLift
