module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.Data.PrimeLosses
import MainProof.Data.PrimeLosses
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtExceptionalPrime
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtOrdinaryPrime
public import MainProof.Data.Defs
public import MainProof.Data.IntegralSourceForms
public import MainProof.Data.RamificationProjection
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule

/-! # Ramified source coordinates for the product formula -/

open AutomorphicForm CyclotomicTower NumberFields ProductFormula Selmer ThetaFunction ThetaLift
open scoped ENNReal

public section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

private theorem ramifiedLocalSourceModuleAt_eq_upIntegral (ι : PrimePadicIso)
    (h : (ι.prime : ℕ) ∉ D.smallNonsplitPrimes ∧ (ι.prime : ℕ) = D.N) :
    D.ramifiedLocalSourceModuleAt ι = D.upIntegralSourceLatticeAt ι h.2 := by
  obtain ⟨hs, hN⟩ := h
  rcases ι with ⟨⟨p, hp⟩, iso⟩
  dsimp only at hN
  subst p
  let iN : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
  let : PadicPlace D.N := iN.place
  simp only [ramifiedLocalSourceModuleAt, upIntegralSourceLatticeAt, D.localSourceModule_eq_atLevel hs]

/-- Assemble the exceptional small nonsplit, nonexceptional small nonsplit, level,
and remaining cases. At every embedding `ι`, the coordinates lie in
`D.ramifiedLocalSourceModuleAt ι`, with colength norm at most the prime raised to
`D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm`. -/
theorem exists_ramifiedSourceCoordinates (ι : PrimePadicIso) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedLocalSourceModuleAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  let : PadicPlace ι.prime := ι.place
  rcases D.primeKind_partition (ι.prime : ℕ) with h | h | h | h
  · simpa only [ramifiedLocalSourceModuleAt, exceptionalSourceLatticeAt,
      D.localSourceModule_eq_atExceptional h.1 h.2, D.allowedLoss_eq_of_exceptionalSmall h] using
      D.exists_ramifiedSourceCoordinates_at_exceptionalPrime ι h
  · have hN : (ι.prime : ℕ) ≠ D.N := fun hN ↦ D.levelPrime_notMem_smallNonsplitPrimes (hN ▸ h.1)
    have he : ¬ ((ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime) := fun he ↦ h.2 he.2
    obtain ⟨cs, h_coords, h_bound⟩ := D.exists_ramifiedSourceCoordinates_at_ordinarySmallNonsplitPrime ι h
    refine ⟨cs, ?_, h_bound.trans ?_⟩
    · simpa only [ramifiedLocalSourceModuleAt, ramifiedIntegralLatticeAt,
        D.localSourceModule_eq_integral hN he] using h_coords
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
      apply mul_nonneg _ (Nat.cast_nonneg _)
      rw [D.allowedLoss_eq_of_ordinarySmall h]
      exact ordinaryPrimeLoss_nonneg P.d ι.prime D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-((ι.prime : ℕ) ^ e))))
        (pow_nonneg (HasLogBound.pos D : 0 < D.x).le _)
        (mul_nonneg (Nat.cast_nonneg _) (ThetaFunction.collisionSum_nonneg P.d ι.prime D.a
          D.aPlaces ∅ (fun e ↦ D.placeOfInt (-((ι.prime : ℕ) ^ e))) (Nat.cast_nonneg _)))
  · simpa only [D.ramifiedLocalSourceModuleAt_eq_upIntegral ι h, D.allowedLoss_eq_of_atLevel h] using
      D.exists_ramifiedSourceCoordinates_at_levelPrime ι h
  · have he : ¬ ((ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime) := fun he ↦ h.1 he.1
    simpa only [ramifiedLocalSourceModuleAt, ramifiedIntegralLatticeAt,
      D.localSourceModule_eq_integral h.2 he, D.allowedLoss_eq_of_remaining h,
      zero_mul, Real.rpow_zero, ENNReal.ofReal_one] using
      D.exists_ramifiedSourceCoordinates_at_remainingPrime ι h

end AdmissibleData
