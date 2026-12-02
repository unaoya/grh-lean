module

public import New.UpperBound.ProjectedPoincare
public import New.AutomorphicForm.SourceForms.Integrality
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts

/-!
# Theorem A (b): the signed index of projected Poincaré forms

At `ι ∣ p` the signed index of `n` projected Poincaré forms from translates in `t`
is at most `#t * localSourceColengthExponent p - n * gainExponent p`. The local source
exponent is bounded by the permitted loss at `p` times the source dimension.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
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
        D.lowerChainAtLevel ϑ (D.projectedPoincareAt g₀ t₀ scale s φ).val ∈ IntegralForm ι.place := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      ∀ φ : D.RamifiedSourceForm,
        D.lowerChain ϑ (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) =
          compositeLift ϑ Ψ φ :=
    D.exists_lowerChain_poincare_eq scale h_scale ϑ
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  -- As `g_p ≤ gain_p - err_p`, the form `B_ϑ φ` is `p ^ g_p` times an integral form.
  have h_gauge : GaugeLe 1 1 (c • compositeLift ϑ Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  rw [← h_seesaw φ] at h_gauge
  have h_lift_mem :
      c • D.lowerChainAtLevel ϑ (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) ∈ IntegralForm ι.place :=
    fun g ↦ by
      have h_value :
          (c • D.lowerChainAtLevel ϑ (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ))) g =
            c • (D.lowerChain ϑ (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ))).val g := by
        rw [Rows.apply_eq_evalForm, LinearMap.map_smul, ← Rows.apply_eq_evalForm,
          coe_lowerChainAtLevel_apply]
      simpa only [h_value, Submodule.coe_smul, Pi.smul_apply, mul_one] using h_gauge g
  rw [D.projectedPoincareAt_apply]
  exact goodProjTranslate_mem_integralForm ι.place h_lift_mem s

include h_scale in
/-- The vector `p ^ (-g_p) • projectedPoincareAt g₀ t₀ scale s φ` is integral at `ι ∣ p` when every allowed tame
twist satisfies the chain valuation bound. The map `normalizedPoincare` used the rational factor
`c_B = ∏ p ^ (-g_p)` to enforce integrality at all finite places at once. -/
lemma zpow_smul_projectedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) • D.projectedPoincareAt g₀ t₀ scale s φ ∈
      D.targetLattice.integralVectors ι := by
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  rw [LinearMap.map_smul]
  exact D.zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm h_scale s ϑ.toTameChar hϑ hφ

/-- The ramified source forms integral at the single place `ι`. -/
def integralRamifiedAt (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- Integrality at every place implies integrality at `ι`. -/
lemma integralRamified_subset_integralRamifiedAt (ι : PrimePadicIso) :
    D.integralRamified ⊆ (D.integralRamifiedAt ι : Set D.RamifiedSourceForm) :=
  fun _ hφ ↦ hφ ι

include h_scale in
/-- The local rescaling of a projected translate pulls integral target vectors back with the
same colength bound as the local source module. -/
private lemma colengthDvd_comap_zpow_smul_projectedPoincare
    (ι : PrimePadicIso) (s : D.chosenGL) :
    let A := ((((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
      D.projectedPoincareAt g₀ t₀ scale s).restrictScalars ι.integers
    ColengthDvd (D.integralRamifiedAt ι) ((D.targetLattice.integralVectors ι).comap A)
      ((ι.prime : ℕ) ^ D.localSourceColengthExponent ι.prime) := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨-, h_index, h_gauge⟩ := localSourceModule_spec (D := D) (p := ι.prime)
  exact h_index.comap _ (fun _ hφ ↦ hφ) fun φ _ hφ ↦
    D.zpow_smul_projectedPoincare_mem_integralVectors h_scale s fun ϑ Ψ hΨ hϑ ↦
      h_gauge ϑ Ψ hΨ hϑ φ.val hφ φ.prop

include h_scale in
/-- **Theorem A (b).** At `ι ∣ p`, the signed index is at most
`#t * localSourceColengthExponent p - n * gainExponent p` for `n` forms from translates in `t`.
In `indexLe_normalizedPoincare`, the map `normalizedPoincare` used
`c_B = ∏ p ^ (-g_p)` to make the gain integral before estimating the unsigned index. -/
theorem signedIndexAtLe_projectedPoincare (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _)) :
    D.targetLattice.SignedIndexAtLe ι y
      (#t * D.localSourceColengthExponent ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  let A (s : D.chosenGL) := (c • D.projectedPoincareAt g₀ t₀ scale s).restrictScalars ι.integers
  have h_index : D.targetLattice.IndexAtLe ι (fun i ↦ c • y i) (#t * D.localSourceColengthExponent ι.prime) := by
    refine TwistedLattice.indexAtLe_card_mul ι (A := fun s ↦ A s '' (D.integralRamifiedAt ι : Set _)) t
      (fun s _ _ _ hz ↦ ?_) fun i ↦ ?_
    · exact TwistedLattice.indexAtLe_of_colengthDvd ι (j := D.localSourceColengthExponent ι.prime) le_rfl hz
        ((D.colengthDvd_comap_zpow_smul_projectedPoincare h_scale ι s).map (A s) le_sup_left
          (map_comap_le (A s) _))
    · obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy i
      exact ⟨s, hs, φ, hφ, congrArg (c • ·) h_eq⟩
  exact h_index.signedIndexAtLe_of_zpow_smul (D.gainExponent ι.prime)

/-- The local source exponent at `ι ∣ p` is at most the permitted loss times the source dimension. -/
lemma localSourceColengthExponent_le_allowedLoss_mul_finrank (ι : PrimePadicIso) :
    (D.localSourceColengthExponent ι.prime : ℝ) ≤ D.allowedLoss ι.prime * finrank ℂ D.SourceForm := by
  let : PadicPlace ι.prime := ι.place
  exact (localSourceModule_spec (D := D) (p := ι.prime)).1

end New.Data

end
