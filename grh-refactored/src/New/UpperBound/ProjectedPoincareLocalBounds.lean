module

public import New.UpperBound.ProjectedPoincareMinors
public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates
import NumberTheory.ProductFormula.TwistedLattice.LocalMinorBounds
public import AutomorphicTheory.AutomorphicForm.General.IntegralTranslateSums
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates

/-! # Source colengths and target minor bounds for Theorem A(b) -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

open scoped NNReal ENNReal

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

open LevelPlaces.LevelForm in
/-- If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target
minor norm by `p ^ (#t * ProductFormula.primeSourceColength κ p - n * gainExponent p)`. The coordinates
evaluate the lifted form at class representatives integral above `p`. At each twist the same
representatives work for all embeddings over `p`, including conjugate embeddings. -/
theorem exists_targetMinorCoordinates_projectedPoincare
    {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ (ι : PrimePadicIso) i, ∃ s ∈ t,
      y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (letI := ι.place
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) : Set _)) :
    ∃ (κ : PrimePadicIso → ℝ≥0∞)
      (coords : ∀ (ϑ : D.MFoldTwist) (_ : Nat.Primes),
        D.targetLattice.Space ϑ →ₗ[ℂ] (ValueIndex (lastResidueLevel ϑ.toTameChar) D.columnsY) → ℂ),
      (∀ p, ProductFormula.primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm) ∧
      ∀ (ι : PrimePadicIso) (ϑ : D.MFoldTwist), Nat.Coprime ι.prime ϑ.normQ →
        coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι ∧
        (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
          ((ι.prime : ℕ) : ℝ) ^
            (t.card * ProductFormula.primeSourceColength κ ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  have h_exists (ϑ : D.MFoldTwist) :
      ∃ c : Nat.Primes → D.targetLattice.Space ϑ →ₗ[ℂ] (ValueIndex (lastResidueLevel ϑ.toTameChar) D.columnsY) → ℂ,
        ∀ ι : PrimePadicIso, coordinateLattice ι (c ι.prime) = D.targetLattice.lattice ϑ ι :=
    AutomorphicForm.LevelPlaces.exists_primeValueCoords
      (S := D.levelPlaces ϑ.toTameChar) (H := lastResidueLevel ϑ.toTameChar)
      (χ := lastLevelChar ϑ.toTameChar) (κ := D.columnsY) (e := D.lastEntry D.m)
  choose coords h_coords using h_exists
  let ramifiedLattice (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
    letI := ι.place
    D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  let A (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
    letI := ι.place
    (D.localSourceModule ι.prime).comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  have h_source (ι : PrimePadicIso) :
      ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) → ℂ,
        coordinateLattice ι cs ≤ A ι ∧
        colengthNorm ι cs (ramifiedLattice ι) ≤
          ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
    classical
    by_cases hN : (ι.prime : ℕ) = D.N
    · obtain ⟨cs, h_mem, h_col⟩ := D.exists_sourceCoordinates_at_levelPrime ι hN
      exact ⟨cs, fun _ hφ ↦ h_mem _ hφ, h_col⟩
    by_cases hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime
    · obtain ⟨cs, _, hc, hk, hk_bound⟩ := D.exists_exceptionalSourceCoordinates ι hm.1 hm.2
      exact ⟨cs, fun _ hφ ↦ hc _ hφ, hk.trans hk_bound⟩
    let : PadicPlace ι.prime := ι.place
    obtain ⟨ev, h_ev⟩ := AutomorphicForm.exists_coordinateLattice_eq_integralFormAt_one
      (κ := D.columnCount) (e := D.lastEntry 0) (K := D.levelX 0) ι
    let cs := ev.comp D.RamifiedSourceForm.subtype
    have h_coords : coordinateLattice ι cs =
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) := by
      rw [coordinateLattice_comp, h_ev]
    have h_local : D.localSourceModule ι.prime = D.IntegralSourceForm := by
      by_cases h_small : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
      · have he : ¬D.IsExceptional ι.prime := fun he ↦ hm ⟨h_small, he⟩
        simp [localSourceModule, h_small, he]
      · simp [localSourceModule, h_small, hN]
    refine ⟨cs, fun φ hφ ↦ ?_, ?_⟩
    · simpa only [A, h_local] using h_coords.le hφ
    rw [colengthNorm_eq_one_of_le_coordinateLattice ι cs _ h_coords.ge, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
    apply mul_nonneg _ (Nat.cast_nonneg _)
    by_cases h_small : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
    · let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      have h_exceptional : ¬D.IsExceptional ι.prime := fun he ↦ hm ⟨h_small, he⟩
      simp only [allowedLoss, h_small, h_exceptional, dite_true, ite_false, ordinaryPrimeLoss]
      refine add_nonneg ?_ (diagramComparisonLossSum_nonneg P.d ι.prime D.m
        (fun j ↦ D.n (j + 1)) D.columnCount
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-((ι.prime : ℕ) : ℤ) ^ e))) ∅
        (x₁ := D.x₁) (ε := D.x ^ 60) (by positivity))
      unfold collisionLoss collisionSum
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
        split <;> positivity)
    · simp [allowedLoss, h_small, hN]
  obtain ⟨κ, h_bound, h_minor⟩ := D.targetLattice.exists_primeSourceColength_and_coordinateMinor_le
    ramifiedLattice A (fun p ↦ D.allowedLoss p * Module.finrank ℂ D.SourceForm)
    (fun p ↦ D.gainExponent p) t (D.projectedPoincareAt g₀ t₀ scale) (y := y) hy h_source coords
    (fun ι ϑ ↦ h_coords ϑ ι)
    (by
      intro ι ϑ hϑ s _ φ hφ
      let : PadicPlace ι.prime := ι.place
      let f := D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)
      obtain ⟨Ψ, hΨ, h_scale_eq⟩ := h_scale ϑ.toTameChar
      have h_seesaw : D.lowerChain ϑ.toTameChar f = compositeLift ϑ.toTameChar Ψ φ.val := by
        simp [f, scaledInclusion, h_scale_eq]
      have h_module : φ.val ∈ D.localSourceModule ι.prime := hφ
      have h_gauge := localSourceModule_gauge (D := D) (p := ι.prime) ϑ.toTameChar Ψ
        hΨ hϑ φ.val h_module φ.prop
      rw [← h_seesaw] at h_gauge
      rw [D.projectedPoincareAt_apply]
      let : Fintype D.chosenGL := Fintype.ofFinite _
      exact AutomorphicForm.LevelPlaces.zpow_smul_mem_integralForm_of_sum_rightTranslations ι.place
        h_gauge ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
        Finset.univ (fun t : D.chosenGL ↦ Nat.card D.chosenGL * D.e₀.coeff t)
        (fun t ↦ firstBlockLift ϑ.toTameChar (t * s))
        (fun t _ ↦ norm_le_one_of_isIntegral _ (D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral t))
        (fun t _ ↦ stdLevel_le_localLevel (firstBlockLift ϑ.toTameChar (t * s)).2)
        (lowerChainAtLevel_goodProjTranslate_apply ϑ.toTameChar s f))
  exact ⟨κ, coords, h_bound, fun ι ϑ hϑ ↦ ⟨h_coords ϑ ι, h_minor ι ϑ hϑ⟩⟩

end New.Data

end
