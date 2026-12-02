module

public import New.UpperBound.ProjectedPoincare
public import New.AutomorphicForm.SourceForms.Integrality
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts

/-!
# Local integrality of projected Poincaré lifts

At `ι ∣ p`, division by `p ^ gainExponent p` makes the projected lift integral at an allowed
twist when the source vectors satisfy the composite-lift bounds. The ramified source lattice is
defined at each embedding.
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
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ D.seesawChainCoeffBound →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
        D.lowerChainAtLevel ϑ (D.projectedPoincareAt g₀ t₀ scale s φ).val ∈ IntegralForm ι.place := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ D.seesawChainCoeffBound ∧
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

/-- The ramified source forms integral at the single place `ι`. -/
def integralRamifiedAt (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- Integrality at every place implies integrality at `ι`. -/
lemma integralRamified_subset_integralRamifiedAt (ι : PrimePadicIso) :
    D.integralRamified ⊆ (D.integralRamifiedAt ι : Set D.RamifiedSourceForm) :=
  fun _ hφ ↦ hφ ι

/-- The local source exponent at `ι ∣ p` is at most the permitted loss times the source dimension. -/
lemma localSourceColengthExponent_le_allowedLoss_mul_finrank (ι : PrimePadicIso) :
    (D.localSourceColengthExponent ι.prime : ℝ) ≤ D.allowedLoss ι.prime * finrank ℂ D.SourceForm := by
  let : PadicPlace ι.prime := ι.place
  exact (localSourceModule_spec (D := D) (p := ι.prime)).1

end New.Data

end
