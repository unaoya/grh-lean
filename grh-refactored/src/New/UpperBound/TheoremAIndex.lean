module

public import New.UpperBound.ProjectedPoincare
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.ThetaLift.TargetLattice
public import New.ThetaLift.GoodProjectionLifts

/-!
# Integrality of a projected Poincaré form at one prime

The gain at a prime determines the power of that prime that can be removed from a projected form.
-/

@[expose] public section

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P)

/-- Let `p = ι.1` be the prime below `ι`, let `gain_p = D.gain p` be the divisibility asked of the
chain of lifts at `p` and `err_p = D.allowedLoss p` the error allowed in it. Suppose that
`B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_p - err_p` at `ι`, for every tame character `ϑ`
whose level `ϑ.normQ` is prime to `p` and every chain datum `Ψ`. Then the projected Poincaré form
is integral at `ι` after division by `p ^ ⌊gain_p - err_p⌋`. -/
lemma zpow_smul_projectedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.allowedLoss ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1)) • D.projectedPoincare s φ ∈
      D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.1 := ι.place
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTameChar Ψ ∧
      ∀ φ : D.RamifiedSourceForm, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ.toTameChar
  let c : ℂ := ((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1)
  -- As `g_p ≤ gain_p - err_p`, the form `B_ϑ φ` is `p ^ g_p` times an integral form.
  have h_gauge : GaugeLe 1 1 (c • compositeLift ϑ.toTameChar Ψ φ) :=
    (hφ ϑ.toTameChar Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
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
  rw [LinearMap.map_smul]
  exact goodProjTranslate_mem_integralForm ι.place h_lift_mem s

end New.Data

end
