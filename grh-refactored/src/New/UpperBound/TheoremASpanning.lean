module

public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import New.AutomorphicForm.RamifiedShortSpanning
public import New.UpperBound.ProjectedPoincareNorm

/-!
# Integral ramified forms with bounded projected lifts

The ramified source is spanned by integral forms whose projected lifts satisfy
the archimedean bound for every translate.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- The integral ramified forms whose projected lifts satisfy the squared norm bound
for every translate and complex conjugate span the ramified source when `exp B` covers
the short-basis threshold. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        D.projectedPoincareClassFactor * exp (D.mainAmount - D.m * D.totalRemainder +
          2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + (D.errorUnit + B))} = ⊤ := by
  -- The short forms span the source, so it suffices to bound the lifts for a short form `φ`.
  refine eq_top_mono (span_mono ?_) (D.span_isShort_ramifiedSourceForm_eq_top (exp B) hB)
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ D.normSqAt_projectedPoincare_le s σ B (h_size σ)⟩
  · -- A short form is integral at every `ι`.
    let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, h_integral ι.1⟩

/-- The projected short spanning bound with the source threshold rounded by `D.errorUnit`. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder +
          2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p +
          (D.x ^ 99 + 2 * D.errorUnit))} = ⊤ := by
  refine eq_top_mono (span_mono ?_) (D.span_setOf_normSqAt_projectedPoincare_le_eq_top
    D.errorUnit D.shortSpanningThreshold_le_exp_errorUnit)
  rintro φ ⟨hφ, h_size⟩
  refine ⟨hφ, fun s σ ↦ (h_size s σ).trans ?_⟩
  calc
    _ ≤ exp (D.x ^ 99) * _ :=
      mul_le_mul_of_nonneg_right D.projectedPoincareClassFactor_le_exp (exp_nonneg _)
    _ = _ := by rw [← exp_add]; congr 1; ring

end New.Data

end
