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
  have h_exists (ι : PrimePadicIso) :
      ∃ (c : D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ) (k : ℝ≥0∞),
        (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι c →
          letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) ∧
        colengthNorm ι c (D.integralRamifiedAt ι) ≤ k ∧
        k ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
    by_cases hN : (ι.prime : ℕ) = D.N
    · obtain ⟨c, hc, hk⟩ := D.exists_sourceCoordinates_at_levelPrime ι hN
      exact ⟨c, colengthNorm ι c (D.integralRamifiedAt ι), hc, le_rfl, hk⟩
    by_cases hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime
    · exact D.exists_exceptionalSourceCoordinates ι hm.1 hm.2
    obtain ⟨c, hc, hk⟩ := D.exists_ordinarySourceCoordinates ι hN hm
    refine ⟨c, 1, hc, hk.le, ?_⟩
    let : PadicPlace ι.prime := ι.place
    have h_loss : 0 ≤ D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm :=
      (Nat.cast_nonneg (D.localSourceColengthExponent ι.prime)).trans
        (localSourceModule_spec (D := D) (p := ι.prime)).1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le) h_loss)
  choose cs κ h_cs hκ h_bound using h_exists
  have h_sup (p : Nat.Primes) : primeSourceColengthNorm κ p ≤
      ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)) := by
    refine iSup_le fun ι ↦ iSup_le fun h ↦ ?_
    simpa only [h] using h_bound ι
  refine ⟨κ, cs, h_cs, hκ,
    fun p ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_sup p), fun p ↦ ?_⟩
  apply D.primeSourceColength_le κ p (fun ι h ↦ by simpa only [h] using h_bound ι)
  let : Fact (p : ℕ).Prime := ⟨p.prop⟩
  obtain ⟨iso⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.mk_complex ▸ Cardinal.cantor Cardinal.aleph0)
    (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := (p : ℕ))))
  let ι : PrimePadicIso := ⟨p, iso⟩
  exact (one_le_colengthNorm ι (cs ι) (D.integralRamifiedAt ι)).trans
    ((hκ ι).trans (le_iSup_of_le ι (le_iSup_of_le rfl le_rfl)))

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
