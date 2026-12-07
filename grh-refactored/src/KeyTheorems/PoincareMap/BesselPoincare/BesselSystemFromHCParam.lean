module

public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import KeyTheorems.PoincareMap.BesselPoincare.LocalBesselSystems

/-! # Bessel systems from Harish-Chandra parameters -/

open Analysis DiscreteSeries MatrixAlgebra SchurModule
open MeasureTheory Matrix Fintype PoincareMap PoincareMap.DiscreteSeries RealPlace Norms.L2Operator

@[expose] public section

/-- Construct the full Bessel function, its cut, and the local correlation from a
normalized discrete-series average at a real place. -/
noncomputable def PoincareMap.BesselSystem.ofHCParam
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    {b : ℝ} {f A L m : ℕ} [NeZero f]
    (l : _root_.DiscreteSeries.HCParam ε) (columns : ℕ → ℕ) (x : 𝔰.G₁)
    (h_gap : l.HasLargeGap A) (h_abs : ∀ i, |l i| ≤ L)
    (h_volume : besselBallVolume (ε := ε) x ≤ ENNReal.ofReal (b ^ m) *
      (ENNReal.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l (unitarySchurRep (𝔰 := 𝔰) (fun _ : Unit ↦ columns)) x
          (unitarySchurVector (𝔰 := 𝔰) (fun _ : Unit ↦ columns)
            (besselValueParameter 𝔰 columns)) y‖ₑ ^ 2 ∂besselQuotMeasure))
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (hb_large : 2000 ≤ b) (hr : 100 ≤ 𝔰.r)
    (hm : m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A)
    (h_schurScale : (𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ b ^ 5)
    (h_sizes : Floors.RealPlaceSizes 𝔰 (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b)
    (h_eight : 8 * 𝔰.r ≤ b) : Σ B : BesselSystem 𝔰 b f, BesselAverageData B l :=
  let weight (_ : Unit) := columns
  let rep := unitarySchurRep (𝔰 := 𝔰) weight
  let h_param := besselValueParameter_spec 𝔰 columns
  let h_rep := unitarySchurRep_spec (𝔰 := 𝔰) h_param
  let h_irred := h_rep.2.1
  let h_cont := h_rep.2.2.1
  let I : Type := WeylIndex 𝔰.κ weight
  let e : EuclideanSpace ℂ I := unitarySchurVector (𝔰 := 𝔰) weight (besselValueParameter 𝔰 columns)
  let he : ‖e‖ = 1 := unitarySchurVector_norm (𝔰 := 𝔰) h_param
  let F := normalizedBesselAverage x h_cont he h_gap
  let h_norm := normalizedBesselAverage_spec h_gap h_abs f h_cont he h_volume hx hb_large hr hm hL_le hf
  let hF_fix := h_norm.1
  let h_tail := h_norm.2
  let hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (h_schurScale.trans hP)
  let J := Floors.cutBesselLocalCorrelation (F := besselCut b F) ⟨h_tail, h_sizes, h_irred⟩
  let B : BesselSystem 𝔰 b f :=
    { Index := I
      besselFn := FullOrCut.select F (besselCut b F)
      deg := l.formalDegree
      deg_pos := formalDegree_pos h_gap
      rep := rep
      isCutPair := h_tail
      irreducible := h_irred
      hasSchurBound := h_schur
      eight_mul_rank_le := h_eight
      bandLimit := J }
  ⟨B, BesselAverageData.ofNormalizedBesselAverage B (l := l) x h_cont he h_gap (fun _ ↦ rfl)⟩
