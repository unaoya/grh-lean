module

public import New.UpperBound.NormalizedPoincare
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.ThetaLift.TargetLattice
public import New.ThetaLift.GoodProjectionLifts

/-!
# Theorem A (b): the index of normalized Poincaré forms

At each place `ι ∣ p`, the permitted loss at `p` bounds the index of a family of
normalized Poincaré forms. The bounds add under a union of translates.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P)

/-- At `ι ∣ p`, suppose every composite lift of `φ` for a tame character of level prime to `p`
has valuation at least `gain p - allowedLoss p`. For each such character, the lower chain applied to
the projected Poincaré form is integral after division by `p ^ gainExponent p`. -/
lemma zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (ϑ : D.TameChar) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
        D.lowerChainAtLevel ϑ (D.projectedPoincare s φ).val ∈ IntegralForm ι.place := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      ∀ φ : D.RamifiedSourceForm, D.lowerChain ϑ (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  -- As `g_p ≤ gain_p - err_p`, the form `B_ϑ φ` is `p ^ g_p` times an integral form.
  have h_gauge : GaugeLe 1 1 (c • compositeLift ϑ Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  rw [← h_seesaw φ] at h_gauge
  have h_lift_mem :
      c • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈ IntegralForm ι.place :=
    fun g ↦ by
      have h_value :
          (c • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ))) g =
            c • (D.lowerChain ϑ (D.poincare (D.scaledInclusion φ))).val g := by
        rw [Rows.apply_eq_evalForm, LinearMap.map_smul, ← Rows.apply_eq_evalForm,
          coe_lowerChainAtLevel_apply]
      simpa only [h_value, Submodule.coe_smul, Pi.smul_apply, mul_one] using h_gauge g
  exact goodProjTranslate_mem_integralForm ι.place h_lift_mem s

/-- For every twist allowed by the target lattice at `ι`, the local gain factor carries the
projected Poincaré form into the integral vectors. -/
lemma zpow_smul_projectedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) • D.projectedPoincare s φ ∈
      D.targetLattice.integralVectors ι := by
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  rw [LinearMap.map_smul]
  exact D.zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm s ϑ.toTameChar hϑ hφ

/-- At `ι`, the rational gain factor has the absolute value of the local gain factor. -/
private lemma normalizedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.prime := ι.place
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  have h_norm : ‖ιₚ (D.invGainFactor : ℂ)‖ = ‖ιₚ c‖ := by
    simp [c, norm_invGainFactor]
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  have h_integral := D.zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm
    s ϑ.toTameChar hϑ hφ
  simp only [normalizedPoincare, LinearMap.smul_apply, LinearMap.map_smul]
  intro g
  have h_gauge :
      weylGauge D.columnsY (D.lastEntry D.m) g
        ((D.invGainFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) g) =
      weylGauge D.columnsY (D.lastEntry D.m) g
        (c • D.Θ ϑ (D.projectedPoincare s φ) g) := by
    rw [weylGauge_smul, weylGauge_smul, h_norm]
  have h_at :
      weylGauge D.columnsY (D.lastEntry D.m) g (c • D.Θ ϑ (D.projectedPoincare s φ) g) ≤ 1 := by
    simpa only [Rows.apply_eq_evalForm, LinearMap.map_smul, Θ, LinearMap.comp_apply,
      Submodule.subtype_apply, c] using h_integral g
  simpa only [Rows.apply_eq_evalForm, LinearMap.map_smul] using h_gauge.trans_le h_at

/-- The ramified source forms integral at the single place `ι`. -/
def integralRamifiedAt (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- Integrality at every place implies integrality at `ι`. -/
lemma integralRamified_subset_integralRamifiedAt (ι : PrimePadicIso) :
    D.integralRamified ⊆ (D.integralRamifiedAt ι : Set D.RamifiedSourceForm) :=
  fun _ hφ ↦ hφ ι

/-- Pulling back the integral vectors by a normalized translate costs at most the local source
colength at `ι ∣ p`. -/
lemma colengthDvd_comap_normalizedPoincare (ι : PrimePadicIso) (s : D.chosenGL) :
    ColengthDvd (D.integralRamifiedAt ι)
      ((D.targetLattice.integralVectors ι).comap
        ((D.normalizedPoincare s).restrictScalars ι.integers))
      ((ι.prime : ℕ) ^ D.localSourceExponent ι.prime) := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨-, h_index, h_gauge⟩ := localSourceModule_spec (D := D) (p := ι.prime)
  exact h_index.comap _ (fun _ hφ ↦ hφ) fun φ _ hφ ↦
    D.normalizedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦
      h_gauge ϑ Ψ hΨ hϑ φ.val hφ φ.prop

/-- At `ι ∣ p`, a family in a single normalized translate of the ramified source integral at `ι`
has index at most the local source exponent. -/
lemma indexAtLe_of_mem_image_normalizedPoincare (ι : PrimePadicIso) (s : D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, y i ∈ D.normalizedPoincare s '' (D.integralRamifiedAt ι : Set _)) :
    D.targetLattice.IndexAtLe ι y (D.localSourceExponent ι.prime) := by
  let A := (D.normalizedPoincare s).restrictScalars ι.integers
  exact TwistedLattice.indexAtLe_of_colengthDvd ι (j := D.localSourceExponent ι.prime) le_rfl hy
    ((D.colengthDvd_comap_normalizedPoincare ι s).map A le_sup_left (map_comap_le A _))

/-- **Theorem A (b).** At `ι ∣ p`, a family of normalized Poincaré forms from the ramified source
integral at `ι` and translates in `t` has index at most `#t * D.localSourceExponent p`. -/
theorem indexAtLe_normalizedPoincare (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' (D.integralRamifiedAt ι : Set _)) :
    D.targetLattice.IndexAtLe ι y (#t * D.localSourceExponent ι.prime) :=
  TwistedLattice.indexAtLe_card_mul ι t
    (fun s _ _ _ ↦ D.indexAtLe_of_mem_image_normalizedPoincare ι s) hy

/-- The local rescaling of a projected translate pulls integral target vectors back with the
same colength bound as the local source module. -/
private lemma colengthDvd_comap_zpow_smul_projectedPoincare
    (ι : PrimePadicIso) (s : D.chosenGL) :
    let A := ((((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
      D.projectedPoincare s).restrictScalars ι.integers
    ColengthDvd (D.integralRamifiedAt ι) ((D.targetLattice.integralVectors ι).comap A)
      ((ι.prime : ℕ) ^ D.localSourceExponent ι.prime) := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨-, h_index, h_gauge⟩ := localSourceModule_spec (D := D) (p := ι.prime)
  exact h_index.comap _ (fun _ hφ ↦ hφ) fun φ _ hφ ↦
    D.zpow_smul_projectedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦
      h_gauge ϑ Ψ hΨ hϑ φ.val hφ φ.prop

/-- **Signed Theorem A (b).** At `ι ∣ p`, the local colength costs at most
`#t * localSourceExponent p` for a family from translates in `t`. The gain subtracts
`gainExponent p` for each member of the family. -/
theorem signedIndexAtLe_projectedPoincare (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincare s '' (D.integralRamifiedAt ι : Set _)) :
    D.targetLattice.SignedIndexAtLe ι y
      (#t * D.localSourceExponent ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  let A (s : D.chosenGL) := (c • D.projectedPoincare s).restrictScalars ι.integers
  have h_index : D.targetLattice.IndexAtLe ι (fun i ↦ c • y i) (#t * D.localSourceExponent ι.prime) := by
    refine TwistedLattice.indexAtLe_card_mul ι (A := fun s ↦ A s '' (D.integralRamifiedAt ι : Set _)) t
      (fun s _ _ _ hz ↦ ?_) fun i ↦ ?_
    · exact TwistedLattice.indexAtLe_of_colengthDvd ι (j := D.localSourceExponent ι.prime) le_rfl hz
        ((D.colengthDvd_comap_zpow_smul_projectedPoincare ι s).map (A s) le_sup_left
          (map_comap_le (A s) _))
    · obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy i
      exact ⟨s, hs, φ, hφ, congrArg (c • ·) h_eq⟩
  exact h_index.signedIndexAtLe_of_zpow_smul (D.gainExponent ι.prime)

/-- The local source exponent at `ι ∣ p` is at most the permitted loss times the source dimension. -/
lemma localSourceExponent_le_allowedLoss_mul_finrank (ι : PrimePadicIso) :
    (D.localSourceExponent ι.prime : ℝ) ≤ D.allowedLoss ι.prime * finrank ℂ D.SourceForm := by
  let : PadicPlace ι.prime := ι.place
  exact (localSourceModule_spec (D := D) (p := ι.prime)).1

/-- A family from translates of the source integral everywhere has the numerical bound from
Theorem A (b) at every finite place. -/
lemma indexAtLe_normalizedPoincare_le_allowedLoss (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexAtLe ι y (#t * (finrank ℂ D.SourceForm * D.allowedLoss ι.prime)) := by
  refine (D.indexAtLe_normalizedPoincare ι t (fun i ↦ ?_)).mono ?_
  · obtain ⟨s, hs, h_mem⟩ := hy i
    exact ⟨s, hs, Set.image_mono (D.integralRamified_subset_integralRamifiedAt ι) h_mem⟩
  · rw [mul_comm (finrank ℂ D.SourceForm : ℝ)]
    exact mul_le_mul_of_nonneg_left (D.localSourceExponent_le_allowedLoss_mul_finrank ι) (by positivity)

/-- The summed index bound from Theorem A (b). A family of normalized Poincaré forms from the
integral ramified source `src = D.RamifiedSourceForm` and translates in `t` has logarithmic index
at most `#t · dim src · 2 f a log³ b` in the target lattice. -/
theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.RamifiedSourceForm * (2 * D.errorUnit)) := by
  refine TwistedLattice.indexLe_of_indexAtLe
    (e := fun p ↦ #t * (finrank ℂ D.SourceForm * D.allowedLoss p))
    (fun p ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (D.allowedLoss_nonneg p)))
    (fun ι ↦ D.indexAtLe_normalizedPoincare_le_allowedLoss ι t hy) (fun U _ ↦ ?_)
  have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  have h_rank : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.RamifiedSourceForm := by
    exact_mod_cast D.finrank_sourceForm_le_two_mul
  calc
    _ = #t * ((finrank ℂ D.SourceForm : ℝ) * ∑ p ∈ U, D.allowedLoss p * log p) := by
      simp only [mul_assoc, mul_sum]
    _ ≤ #t * (2 * finrank ℂ D.RamifiedSourceForm * D.errorUnit) := by
      grw [D.sum_allowedLoss_mul_log_le U, h_rank]
    _ = _ := by ring

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.normalizedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has
logarithmic index at most `δ = dim src · 2 · D.errorUnit` in `D.targetLattice`. Here `src` is the
space `D.RamifiedSourceForm`, and `D.errorUnit` is the unit of loss `D.f * D.a * D.logB ^ 3`. -/
lemma indexLe_of_mem_image_normalizedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.RamifiedSourceForm * (2 * D.errorUnit)) := by
  simpa using D.indexLe_normalizedPoincare {s} (fun i ↦ ⟨s, mem_singleton_self s, hy i⟩)

end New.Data

end
