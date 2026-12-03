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

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
/-- The lower chain of the projected Poincaré form, scaled by `p ^ (-gainExponent p)`,
is integral at `ι ∣ p` when `p` is prime to the twist modulus norm. The hypothesis is the
gauge bound `p ^ (allowedLoss p - gain p)` for every composite lift of `φ` with such a twist. -/
lemma zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (ϑ : D.TameChar) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ D.seesawChainCoeffBound →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime)) (compositeLift ϑ Ψ φ)) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
        D.lowerChainAtLevel ϑ (D.projectedPoincareAt g₀ t₀ scale s φ).val ∈ IntegralForm ι.place := by
  let : PadicPlace ι.prime := ι.place
  let f := D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)
  obtain ⟨Ψ, hΨ, h_seesaw⟩ := D.exists_lowerChain_poincare_eq scale h_scale ϑ
  let c : ℂ := ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)
  -- As `g_p ≤ gain_p - err_p`, the form `B_ϑ φ` is `p ^ g_p` times an integral form.
  have h_gauge : GaugeLe 1 1 (c • compositeLift ϑ Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  rw [← h_seesaw φ] at h_gauge
  have h_lift_mem :
      c • D.lowerChainAtLevel ϑ f ∈ IntegralForm ι.place :=
    fun g ↦ by
      have h_value :
          (c • D.lowerChainAtLevel ϑ f) g =
            c • (D.lowerChain ϑ f).val g := by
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

end New.Data

end
