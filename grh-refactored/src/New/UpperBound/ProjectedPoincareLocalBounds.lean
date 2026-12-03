module

public import New.UpperBound.ProjectedPoincareMinors
public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates

/-! # Source colengths and target minor bounds for Theorem A(b) -/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

/-- The coordinate colength component of the former `localSourceModule_spec`:
at each embedding there are integral source coordinates whose colength norm
is bounded by the allowed loss times the dimension. -/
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
  · obtain ⟨cs, k, hc, hk, hk_bound⟩ := D.exists_exceptionalSourceCoordinates ι hm.1 hm.2
    exact ⟨cs, hc, hk.trans hk_bound⟩
  obtain ⟨cs, hc, hk⟩ := D.exists_ordinarySourceCoordinates ι hN hm
  refine ⟨cs, hc, ?_⟩
  rw [hk, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
  apply mul_nonneg _ (Nat.cast_nonneg _)
  by_cases h_small : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
  · simp only [allowedLoss, h_small, ite_true]
    have h_loss : 0 ≤ D.loss ι.prime := le_trans (by positivity) (D.le_loss ι.prime)
    positivity
  · simp [allowedLoss, h_small, hN]

/-- Choose source coordinates and colength bounds simultaneously at all embeddings. The
bound at a rational prime is the supremum over the embeddings at that prime. -/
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
  have h_sup (p : Nat.Primes) : primeSourceColengthNorm κ p ≤
      ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)) := by
    refine iSup_le fun ι ↦ iSup_le fun h ↦ ?_
    simpa only [h] using h_bound ι
  refine ⟨κ, cs, h_cs, fun _ ↦ le_rfl,
    fun p ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_sup p), fun p ↦ ?_⟩
  apply D.primeSourceColength_le κ p (fun ι h ↦ by simpa only [h] using h_bound ι)
  let : Fact (p : ℕ).Prime := ⟨p.prop⟩
  obtain ⟨iso⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.mk_complex ▸ Cardinal.cantor Cardinal.aleph0)
    (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := (p : ℕ))))
  let ι : PrimePadicIso := ⟨p, iso⟩
  exact (one_le_colengthNorm ι (cs ι) (D.integralRamifiedAt ι)).trans
    (le_iSup_of_le ι (le_iSup_of_le rfl le_rfl))

open LevelPlaces.LevelForm in
/-- The value indices of the lifted forms at a single twist. -/
abbrev TargetValueIndex (ϑ : D.MFoldTwist) :=
  ValueIndex (lastResidueLevel ϑ.toTameChar) D.columnsY

open LevelPlaces.LevelForm in
/-- A choice of coordinates depending only on the rational prime and the twist. In these
coordinates Theorem A(b) bounds the target minors by the source colength and the global gain
exponent. The representatives serve both an embedding and its complex conjugate. -/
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
    New.LevelPlaces.valueCoordAt (χ := lastLevelChar ϑ.toTameChar)
      (κ := D.columnsY) (e := D.lastEntry D.m) (r ϑ p)
  refine ⟨κ, coords, h_bound, fun ι ϑ hϑ ↦ ?_⟩
  have h_c : coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι :=
    D.coordinateLattice_valueCoordAt_target ι ϑ (hr ϑ ι.prime) (hr_int ϑ ι.prime)
  exact ⟨h_c, D.targetIndexNorm_projectedPoincare_le h_scale κ ι t (hy ι) ϑ hϑ (coords ϑ ι.prime)
    h_c (cs ι) (hs ι) (hκ ι) (h_fin ι.prime)⟩

end New.Data

end
