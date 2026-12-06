module

public import KeyTheorems.PoincareMap.BesselPoincare.NearIsometry
public import KeyTheorems.PoincareMap.BesselPoincare.Map
public import MainProof.Data.BesselFillingBounds
public import KeyTheorems.PoincareMap.SecondMoment
public import Foundations.LinearAlgebra.TheoremB
public import MainProof.Data.UpperBoundProjectedPoincare
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import New.Setting.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.RamificationProjection
public import MainProof.Data.RowIndices
public import MainProof.Data.SourceLevel
public import MainProof.Data.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import Representations.SchurModule.YoungDiagram.Weights.Weights

/-!
# Poincaré map inputs for the spanning argument

The near-isometry and second-moment contributions give a common error. A range
identity relates the two nonzero normalizations of the translated projection on ramified forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace MatrixAlgebra

open Finset Module Submodule

/-- From a spanning set of source forms, the images under few projected translates
contain an independent family. The missing dimension is at most the near-isometry
loss plus the source codimension for each translate. -/
theorem exists_independent_short_translates
    {S S' T Γ : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S]
    [AddCommGroup S'] [Module ℂ S']
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ]
    {ρ : Representation ℂ Γ T} {idempotent : MonoidAlgebra ℂ Γ} {L : S →ₗ[ℂ] T}
    (e : S' ≃ₗ[ℂ] S) {U : Submodule ℂ S'}
    {projected : Γ → U →ₗ[ℂ] (ρ.asAlgebraHom idempotent).range} {short : Set U}
    (hspan : span ℂ short = ⊤)
    (himage : ∀ s, (U.map e.toLinearMap).map ((ρ.asAlgebraHom idempotent).rangeRestrict ∘ₗ ρ s ∘ₗ L) =
      (projected s).range)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y)
    (hcentral : IsCentralProj idempotent)
    (htarget : 0 < finrank ℂ (ρ.asAlgebraHom idempotent).range)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 16)
    (hisom : IsNearIsometry (ρ.asAlgebraHom idempotent ∘ₗ L) ε)
    (hmoment : finrank ℂ (ρ.asAlgebraHom idempotent).range * ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    ∃ (t : Finset Γ) (n : ℕ) (y : Fin n → (ρ.asAlgebraHom idempotent).range),
      #t * finrank ℂ S' ≤ 5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank ℂ (ρ.asAlgebraHom idempotent).range ∧
      LinearIndependent ℂ y ∧
      (finrank ℂ (ρ.asAlgebraHom idempotent).range : ℝ) -
          (16 * ε * finrank ℂ (ρ.asAlgebraHom idempotent).range + #t * (finrank ℂ S' - finrank ℂ U : ℝ)) ≤ n ∧
      ∀ i, ∃ s ∈ t, y i ∈ projected s '' short := by
  let pr := ρ.asAlgebraHom idempotent
  have hcomm (s : Γ) : Commute pr (ρ s) := by
    simpa using ((hcentral.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  obtain ⟨t, ht, hrank⟩ :=
    exists_few_translates_finrank_map_ge hρ (hcentral.isSymmetricProjection hρ)
      hcomm htarget (U.map e.toLinearMap) hε hε_lt hisom hmoment
  let images : Set pr.range := ⋃ s ∈ t, projected s '' short
  have h_span : span ℂ images = ⨆ s ∈ t, (projected s).range := by
    simp only [images, span_iUnion₂, span_image, hspan, Submodule.map_top]
  have h_image :
      (⨆ s ∈ t, (U.map e.toLinearMap).map (pr.rangeRestrict ∘ₗ ρ s ∘ₗ L)) = span ℂ images := by
    rw [h_span]
    exact iSup_congr fun s ↦ iSup_congr fun _ ↦ himage s
  rw [h_image, e.finrank_map_eq, ← e.finrank_eq] at hrank
  obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
  refine ⟨t, _, y, ?_, h_indep, ?_, fun i ↦ ?_⟩
  · simpa only [e.finrank_eq] using ht
  · linarith only [hrank]
  · simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i

end MatrixAlgebra

namespace PoincareMap.BesselSeriesData

open Real

/-- The common error for the near isometry and the second moment. -/
def spanningError (b : ℝ) : ℝ :=
  max (nearIsometryError b) (secondMomentFactor b - 1)

/-- The common spanning error satisfies `spanningError b ≤ 6 / b ^ 4` for `1000 ≤ b`. -/
lemma spanningError_le (b : ℝ) (hb : 1000 ≤ b) :
    spanningError b ≤ 6 / b ^ 4 := by
  have hb₁ : 1 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  let u := (b ^ 4)⁻¹
  have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
  have hu : u ≤ 1 / 10 := by
    dsimp only [u]
    grw [← hb]
    norm_num
  have h_inv : (b ^ 6)⁻¹ ≤ u := by
    dsimp only [u]
    gcongr
    norm_num
  have h_near : nearIsometryError b ≤ 6 * u := by
    unfold nearIsometryError
    linarith
  have h_moment : secondMomentFactor b - 1 ≤ 6 * u := by
    have h_nonneg : 0 ≤ u * (1 - 6 * u) := mul_nonneg hu_nonneg (by linarith)
    have h_ratio : (1 + 4 * u) / (1 - u) ≤ 1 + 6 * u :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    simpa only [secondMomentFactor, u, div_eq_mul_inv, add_sub_cancel_left] using
      (sub_le_sub_right h_ratio 1)
  simpa only [spanningError, u, div_eq_mul_inv] using max_le h_near h_moment

/-- The logarithmic translate factor is nonnegative for `0 < ε ≤ 1 / 16`. -/
lemma spanningTranslateFactor_nonneg {ε : ℝ} (hε : 0 < ε) (h_small : ε ≤ 1 / 16) :
    0 ≤ (5 / 2 : ℝ) * (1 + log (16 * ε)⁻¹) := by
  have h_log : 0 ≤ log (16 * ε)⁻¹ := log_nonneg
    ((one_le_inv₀ (by positivity)).2 (by linarith))
  positivity

/-- The translate factor for the spanning error is bounded by
`(5 / 2) * (1 + 4 * log b)` when `0 < b`. -/
lemma spanningTranslateFactor_le (b : ℝ) (hb : 0 < b) :
    (5 / 2 : ℝ) * (1 + log (16 * spanningError b)⁻¹) ≤ 5 / 2 * (1 + 4 * log b) := by
  let ε := spanningError b
  let u := (b ^ 4)⁻¹
  have h_error : u ≤ 16 * ε := by
    have h : nearIsometryError b ≤ ε := le_max_left ..
    unfold nearIsometryError at h
    dsimp only [u]
    have h_six : 0 ≤ (b ^ 6)⁻¹ := by positivity
    have h_four : 0 ≤ (b ^ 4)⁻¹ := by positivity
    linarith
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hε_pos : 0 < ε := by linarith
  have h_log_inv : log (16 * ε)⁻¹ ≤ 4 * log b := by
    have h_inv : (16 * ε)⁻¹ ≤ b ^ 4 := calc
      _ ≤ u⁻¹ := (inv_le_inv₀ (by positivity) hu_pos).2 h_error
      _ = _ := inv_inv _
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h_inv
  linarith only [h_log_inv]

end PoincareMap.BesselSeriesData

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
open scoped InnerProductSpace

variable {P : Parameters} (D : Data P)

/-- The Poincaré map at the point and functional determined by the local averages: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
abbrev poincare : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  D.filling_fits.rieszMapOfBesselAverages
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (fun v ↦ (D.besselSystemWithAverage v).2)

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients given by the Bessel coordinates at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap := by
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  exact D.filling_fits.rieszMap_besselPeriodOn_eq_poincareMap_comp
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (D.latticeScale 0) (fun v ↦ (D.besselSystemWithAverage v).2) hj_genericConst

/-- The error used to span the good target is the larger of the near-isometry error and the
excess of the second-moment factor over one. -/
def poincareSpanningError : ℝ :=
  BesselSeriesData.spanningError D.b

/-- The near-isometry contribution makes the spreading error positive. -/
lemma poincareSpanningError_pos : 0 < D.poincareSpanningError := by
  have h : 0 < BesselSeriesData.nearIsometryError D.b := by
    unfold BesselSeriesData.nearIsometryError
    positivity
  exact h.trans_le (le_max_left ..)

/-- The filling bound gives `D.poincareSpanningError < 1 / 16`. -/
lemma poincareSpanningError_lt_one_div_sixteen : D.poincareSpanningError < 1 / 16 := by
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  calc
    _ ≤ 6 / D.b ^ 4 := BesselSeriesData.spanningError_le D.b hb
    _ ≤ 6 / (1000 : ℝ) ^ 4 := by gcongr
    _ < _ := by norm_num

/-- The source coordinate map and the two nonzero normalizations preserve the image of the
ramified source under each translated projection. -/
lemma map_scaledPoincare_eq_range_projectedPoincareAt (scale : ℂˣ) (s : D.chosenGL) :
    let period := D.filling_fits.besselPeriodInputs (fun v ↦ (D.besselSystemWithAverage v).2)
    (D.RamifiedSourceForm.map (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap).map
        (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
          D.principalRep (D.spaceY 0) s ∘ₗ D.filling_fits.scaledPoincare) =
      (D.projectedPoincareAt period.1 period.2 scale s).range := by
  intro period
  rw [D.range_projectedPoincareAt]
  have h_scale : (D.filling.poincareScale : ℂ) ≠ 0 := mod_cast D.filling.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  let coords : D.SourceForm →ₗ[ℂ] _ :=
    (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap
  let translate : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] _ :=
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s
  let series : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.poincareMap
  let a : ℂ := D.filling.poincareScale
  have h_scaled : D.filling_fits.scaledPoincare = a • series := rfl
  have h_translated :
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.filling_fits.scaledPoincare =
        a • (translate ∘ₗ series) := by
    rw [h_scaled]
    exact LinearMap.comp_smul translate a series
  have h_coords : (translate ∘ₗ series) ∘ₗ coords = translate ∘ₗ D.poincare := by
    rw [D.poincare_eq_poincareMap_comp]
    rfl
  calc
    _ = (D.RamifiedSourceForm.map coords).map (a • (translate ∘ₗ series)) :=
      congrArg (fun L ↦ (D.RamifiedSourceForm.map coords).map L) h_translated
    _ = _ := by
      rw [← Submodule.map_comp, LinearMap.smul_comp, h_coords, Submodule.map_smul _ _ _ h_scale]
      have h_period : D.poincare = D.poincareAt period.1 period.2 := rfl
      simp only [h_period, goodProjTranslate, translate, LinearMap.smul_comp,
        Submodule.map_smul _ _ _ h_card,
        LinearMap.comp_assoc]

end New.Data

end
