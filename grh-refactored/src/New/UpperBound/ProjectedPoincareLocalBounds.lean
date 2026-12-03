module

public import New.UpperBound.ProjectedPoincareMinors
public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates

/-! # Source colengths and target minor bounds for Theorem A(b) -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

open scoped NNReal ENNReal

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

/-- At an embedding over `p`, source coordinates exist with colength norm at most
`p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source.
Their coordinate lattice maps into the local source module.
This is the coordinate colength component of the former `localSourceModule_spec`. -/
theorem exists_localSourceModule_colengthNorm (ι : PrimePadicIso) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ,
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (D.integralRamifiedAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^
          (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  classical
  by_cases hN : (ι.prime : ℕ) = D.N
  · exact D.exists_sourceCoordinates_at_levelPrime ι hN
  by_cases hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime
  · obtain ⟨cs, _, hc, hk, hk_bound⟩ := D.exists_exceptionalSourceCoordinates ι hm.1 hm.2
    exact ⟨cs, hc, hk.trans hk_bound⟩
  obtain ⟨cs, hc, hk⟩ := D.exists_ordinarySourceCoordinates ι hN hm
  refine ⟨cs, hc, ?_⟩
  rw [hk, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
  apply mul_nonneg _ (Nat.cast_nonneg _)
  by_cases h_small : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
  · let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    rw [D.allowedLoss_eq_ordinary h_small (fun he ↦ hm ⟨h_small, he⟩)]
    exact D.ordinaryPrimeLoss_nonneg _
  · simp [allowedLoss, h_small, hN]

/-- The local source coordinates can be chosen at all embeddings with bounds `κ ι` on
their colength norms. At each rational prime `p`, the supremum `primeSourceColengthNorm κ p`
is finite, and its logarithmic colength is at most `allowedLoss p * finrank ℂ SourceForm`. -/
theorem exists_sourceColengthNorms :
    ∃ (κ : PrimePadicIso → ℝ≥0∞)
      (cs : PrimePadicIso → D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ),
      (∀ (ι : PrimePadicIso) (φ : D.RamifiedSourceForm), φ ∈ coordinateLattice ι (cs ι) →
        letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) ∧
      (∀ ι, colengthNorm ι (cs ι) (D.integralRamifiedAt ι) ≤ κ ι) ∧
      (∀ p, primeSourceColengthNorm κ p ≠ ⊤) ∧
      ∀ p, primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
  classical
  choose cs h_cs h_bound using D.exists_localSourceModule_colengthNorm
  let κ (ι : PrimePadicIso) := colengthNorm ι (cs ι) (D.integralRamifiedAt ι)
  have h_atPrime (p : Nat.Primes) (ι : PrimePadicIso) (h : ι.prime = p) :
      κ ι ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)) := by
    simpa only [h] using h_bound ι
  have h_sup (p : Nat.Primes) : primeSourceColengthNorm κ p ≤
      ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)) :=
    iSup_le fun ι ↦ iSup_le (h_atPrime p ι)
  refine ⟨κ, cs, h_cs, fun _ ↦ le_rfl,
    fun p ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_sup p), fun p ↦ ?_⟩
  apply D.primeSourceColength_le κ p (h_atPrime p)
  let : Fact (p : ℕ).Prime := ⟨p.prop⟩
  obtain ⟨iso⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.mk_complex ▸ Cardinal.cantor Cardinal.aleph0)
    (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := (p : ℕ))))
  let ι : PrimePadicIso := ⟨p, iso⟩
  exact (one_le_colengthNorm ι (cs ι) (D.integralRamifiedAt ι)).trans
    (le_iSup_of_le ι (le_iSup_of_le rfl le_rfl))

open LevelPlaces.LevelForm in
/-- The value indices at a fixed twist consist of a class at its last residue level and a
Weyl basis index for `D.columnsY`. -/
abbrev TargetValueIndex (ϑ : D.MFoldTwist) :=
  ValueIndex (lastResidueLevel ϑ.toTameChar) D.columnsY

open LevelPlaces.LevelForm in
/-- If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target
minor norm by `p ^ (#t * primeSourceColength κ p - n * gainExponent p)`. The coordinates
evaluate the lifted form at class representatives integral above `p`. At each twist the same
representatives work for all embeddings over `p`, including conjugate embeddings. -/
theorem exists_targetMinorCoordinates_projectedPoincare
    {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ (ι : PrimePadicIso) i, ∃ s ∈ t,
      y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _)) :
    ∃ (κ : PrimePadicIso → ℝ≥0∞)
      (coords : ∀ (ϑ : D.MFoldTwist) (_ : Nat.Primes),
        D.targetLattice.Space ϑ →ₗ[ℂ] D.TargetValueIndex ϑ → ℂ),
      (∀ p, primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm) ∧
      ∀ (ι : PrimePadicIso) (ϑ : D.MFoldTwist), Nat.Coprime ι.prime ϑ.normQ →
        coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι ∧
        (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
          ((ι.prime : ℕ) : ℝ) ^
            (t.card * primeSourceColength κ ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  obtain ⟨κ, cs, hs, hκ, h_fin, h_bound⟩ := D.exists_sourceColengthNorms
  let K (ϑ : D.MFoldTwist) :=
    levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)
  have h_exists (ϑ : D.MFoldTwist) (p : Nat.Primes) :
      ∃ r : StdClasses (K ϑ) → Gf D.E (D.Y D.m),
        (∀ x, DoubleCoset.mk stdRatPoints (K ϑ) (r x) = x) ∧
        ∀ x, r x ∈ integralAbove (D.Y D.m) (p : ℕ) := by
    let : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact exists_reps_integralAbove (K := K ϑ) (p : ℕ)
  choose r hr hr_int using h_exists
  let coords (ϑ : D.MFoldTwist) (p : Nat.Primes) :
      D.targetLattice.Space ϑ →ₗ[ℂ] D.TargetValueIndex ϑ → ℂ :=
    AutomorphicForm.LevelPlaces.valueCoordAt (χ := lastLevelChar ϑ.toTameChar)
      (κ := D.columnsY) (e := D.lastEntry D.m) (r ϑ p)
  refine ⟨κ, coords, h_bound, fun ι ϑ hϑ ↦ ?_⟩
  have h_c : coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι :=
    D.coordinateLattice_valueCoordAt_target ι ϑ (hr ϑ ι.prime) (hr_int ϑ ι.prime)
  exact ⟨h_c, D.targetIndexNorm_projectedPoincare_le h_scale κ ι t (hy ι) ϑ hϑ (coords ϑ ι.prime)
    h_c (cs ι) (hs ι) (hκ ι) (h_fin ι.prime)⟩

end New.Data

end
