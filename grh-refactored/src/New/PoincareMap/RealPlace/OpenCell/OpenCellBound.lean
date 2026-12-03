module

public import New.PoincareMap.RealPlace.OpenCell.OpenCellKernelAveraging

/-!
# Bounds near a point of Ω and the open cell bound for a Bessel system

Write Ω = `New.Shape.openCell`, 𝗀(Z) = |det Z|² − |D_ϱ|² and ν(Z)² = 1 − |ξ|², where ξ is the last
diagonal entry of Z⁻¹. At and near a point `Z` of Ω (so `0 < 𝗀(Z)`) the matrix, its inverse, 𝗀 and ν
obey explicit size bounds. Such bounds on a ball supply the hypothesis of
`New.RealPlace.lintegral_gramSection_integral_le`. For a Bessel system, a family of kernels is then
shown to be an `L²` contraction at each `γ` in `New.Shape.G₁` whose frame Gram matrix lies in Ω,
provided that some `y` and `γ⁻¹ y` both lie in a frame box of large enough size.

## Main definitions and results

* `New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal`: if `M⁻¹ ≤ 𝗀(Z)` and the entries of `Z` are
  at most `M ^ 2`, a power of `M` bounds the matrix, its inverse and `1 / ν`.
* `New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`: on a small ball about such a `Z` the
  matrix stays in Ω with these bounds, and 𝗀 drops by at most a factor two.
* `New.BesselSystem.openCellBound_spec`: the family of shifted kernels is a contraction from
  `L²(ν)` to `L²(m)`, with `m` a probability measure and `ν` of total mass at most `pairingBoundSq`
  (`New.BesselSystem.IsFrameFixerAveragedKernelBound`).

Notions from other files:
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|² for a (ϱ+1)×(ϱ+1) complex matrix Z
  (`New.Shape.FrameMatrix`), where D_l (`New.leadingMinor`) is the leading principal minor of order
  l.
* `New.Shape.openCell`: The set of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last
  diagonal entry ξ of absolute value less than 1; `New.RealPlace.oneSubSqNormInvLastDiagonal` is
  ν² = 1 − |ξ|².
* `New.RealPlace.gramSection`: For Z in Ω, an element γ_Z of G₁ whose frame Gram matrix
  (`New.realFrameGram`) is Z.
* `New.frameBox`: The set of y in G₁ such that every vector y⁻¹f_a of the moved frame
  (`New.frameVector`) has Euclidean norm at most a given bound.
* `New.besselLength`: For y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S
  (`New.Shape.Form.besselS`).
* `New.BesselSystem 𝔰 B f`: a Bessel function `besselFn .full` on G₁ with values in ℂ^I, its cut
  `besselFn .cut` and their bounds. The real `B ≥ 8 r` (r the rank of G₁) sets the scale of the
  bounds, the natural number `f` the rate of decay, and |I| / `deg` is the constant of Schur's
  bound.

## Relation to the literature

Source: undetermined.

See `New.BesselPoincare.LocalBesselSystems` for related work.
-/

@[expose] public section

/-!
## The open cell bound for a Bessel system

Let `γ` in `New.Shape.G₁` have its frame Gram matrix in the open cell, and let `X` be a Bessel
system (`New.BesselSystem`). For shifts `t` in `besselFixer`, the products of the values of
`X.besselFn` at `γ t y` and at `t y` form a kernel, which is integrated against `φ y` over a compact
set. The mean of its squared norm over the shifts is at most `∫ ‖φ‖² dν` for a finite measure `ν` of
total mass at most `pairingBoundSq`. In this part the letter `Ω` in the code denotes a subset of
`besselU0`.
-/

section OpenCellBound

open Finset Fintype Subgroup Matrix New.RealPlace MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin

/-- The conclusion of the open cell bound at `γ` in `G₁` and scale `ρ`, for the uncut function
`W = X.besselFn .full` of a Bessel system `X`. The shifts `t x`, with `x` drawn from `m`, fix the
frame, and the kernels `W (γ t z) ⊗ conj (W (t z))` on the set `A` are bounded on average by the
measure `ν`. Its mass is at most `pairingBoundSq`, the number
`(ρ ^ (9 n) / 𝗀) ^ (10⁵ n⁴) |I|² / (X.deg · openCellConst · (𝗀 / 2) ^ (k - 1))` with
`𝗀 = gramDiscReal (realFrameGram γ)`, `n = ϱ + 1`, `k = |κ|` and `I = X.Index`.
The name `IsOpenCellBound` referred to the open Gram cell in the application. -/
structure New.BesselSystem.IsFrameFixerAveragedKernelBound {𝔰 : Shape} {B : ℝ} {f : ℕ} (X : BesselSystem 𝔰 B f)
    (γ : 𝔰.G₁) (ρ : ℝ) {T : Type*} [MeasurableSpace T] (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁)
    (m : Measure T) (t : T → 𝔰.G₁) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The shift is a measurable map. -/
  measurable : Measurable t
  /-- Every shift lies in the fixer of the frame. -/
  mem_besselFixer (x : T) : t x ∈ besselFixer
  /-- The shifts are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The mean over `m` of the squared Hilbert–Schmidt norm of
  `∫_A φ z • W (γ t z) ⊗ conj (W (t z))` is at most `∫ ‖φ‖ ^ 2 dν`, for bounded measurable `φ`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : 𝔰.G₁) ↦
      X.besselFn .full (γ * t x * z) i.1 * conj (X.besselFn .full (t x * z) i.2)
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The total mass of the bounding measure is at most `pairingBoundSq`. -/
  measureReal_univ_le : ν.real .univ ≤ pairingBoundSq γ X.deg ρ (card X.Index)
  /-- For almost every shift, `A` contains every `z` in `frameBox ρ` such that `γ t z` has
  `besselLength` at most `ρ`. -/
  ae_mem_of_besselLength_le :
    ∀ᵐ x : T ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ → z ∈ A

/-- A mean `L²` bound for the kernels `W (g x * z) ⊗ conj (W (t x * z))`, where
`W = X.besselFn .full` is the uncut function of a Bessel system `X`, `x` is drawn from `m` and `z`
ranges over `A`. The bounding measure `ν` has mass at most `C`, and `A` captures the points of
Bessel length at most `M`. -/
structure New.BesselSystem.IsKernelBound {𝔰 : Shape} {B : ℝ} {f : ℕ} (X : BesselSystem 𝔰 B f)
    {T : Type*} [MeasurableSpace T] (g t : T → 𝔰.G₁) (M C : ℝ) (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁)
    (m : Measure T) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The mean over `m` of the squared Hilbert–Schmidt norm of
  `∫_A φ z • W (g x * z) ⊗ conj (W (t x * z))` is at most `∫ ‖φ‖ ^ 2 dν`, for bounded measurable
  `φ`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : 𝔰.G₁) ↦
      X.besselFn .full (g x * z) i.1 * conj (X.besselFn .full (t x * z) i.2)
  /-- The parameters are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The total mass of the bounding measure is at most `C`. -/
  measureReal_univ_le : ν.real .univ ≤ C
  /-- For almost every `x`, `A` contains every `z` in `frameBox M` such that `g x * z` has
  `besselLength` at most `M`. -/
  ae_mem_of_besselLength_le :
    ∀ᵐ x : T ∂m, ∀ z ∈ frameBox M, besselLength (g x * z) ≤ M → z ∈ A

/-- The integration domain for the kernel at scale `M`.
The name `gramKernelDomain` referred to the domain of integration for the Gram kernel. -/
noncomputable def New.Shape.gramKernelTube (𝔰 : Shape) (M : ℝ) : Set 𝔰.G₁ :=
  tubeSet ((M ^ (9 * 𝔰.n)) ^ 5)

/-- The probability measure used to average the kernel shifts.
The name `gramKernelShiftMeasure` referred to the measure averaging the shifts in that kernel. -/
noncomputable def New.Shape.tubeConditionedFixerHaar (𝔰 : Shape) (M : ℝ)
    (Z : 𝔰.FrameMatrix) : Measure 𝔰.FixerFactors :=
  (𝔰.fixerMeasure (gramDiscReal Z / 2))[|.univ ×ˢ tubeBall ((M ^ (9 * 𝔰.n)) ^ 5)]

/-- The weighted Haar measure that bounds the kernel in the integral over the tube. -/
noncomputable def New.BesselSystem.gramKernelBoundMeasure {𝔰 : Shape} {B : ℝ} {f : ℕ}
    (X : BesselSystem 𝔰 B f) (M : ℝ) (Z : 𝔰.FrameMatrix) : Measure 𝔰.G₁ :=
  let T := (M ^ (9 * 𝔰.n)) ^ 5
  let μ : Measure 𝔰.FixerFactors := 𝔰.fixerMeasure (gramDiscReal Z / 2)
  let K : ℝ≥0∞ := .ofReal ((T ^ 𝔰.n) ^ (gramSectionSobolevExponent 𝔰.n)) *
    (.ofReal X.deg⁻¹ * card X.Index)
  ((μ (.univ ×ˢ tubeBall T))⁻¹ * K) •
    volume.withDensity fun y ↦ (𝔰.gramKernelTube M).indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2

/-- The open cell bound at the section `γ_Z = gramSection Z`, for the uncut function
`W = X.besselFn .full` of a Bessel system `X` with scale `B`. Here `n = ϱ + 1` and `I = X.Index`.

Let `B ≤ M` and `M⁻¹ ≤ gramDiscReal Z = |det Z|² − |D_ϱ|²`, D_ϱ the leading principal minor of order
ϱ, let the entries of `Z` have norm at most `M ^ 2`, and let `s` and all `t x` lie in the Bessel
subgroup `besselS`. For `x = (h, v)` in `U(κ) × besselU0` (`FixerFactors`) put
`g x = s γ_Z (v h)⁻¹`. There are (`IsKernelBound`) a compact set `A`, a probability measure `m` and
a finite measure `ν` such that the kernel `W (g x * z) ⊗ conj (W (t x * z))`, integrated against
volume on `A`, has norm at most one from `L²(ν)` to `L²(m)` (`IsL2Contraction`). The mass of `ν` is
at most `M ^ (10⁵ n⁴) |I|² / (X.deg · openCellConst · (gramDiscReal Z / 2) ^ (k - 1))`, where
`k = |κ|` and `openCellConst` is vol U(k) · (2π^k/(k−1)!) / vol U(r), `r` the rank of `G₁`. Almost
surely `A` contains every `z` with all `‖z⁻¹ f_a‖ ≤ M` and `besselLength (g x * z) ≤ M`. -/
lemma New.BesselSystem.gramKernelBound_spec {𝔰 : Shape} {B M : ℝ} {f : ℕ}
    (X : BesselSystem 𝔰 B f) {Z : 𝔰.FrameMatrix} (hBM : B ≤ M) (h_disc : M⁻¹ ≤ gramDiscReal Z)
    (hZ : ∀ a c : Fin (𝔰.ϱ + 1), ‖Z a c‖ ≤ M ^ 2) {s : 𝔰.G₁} (hs : s ∈ besselS)
    {g t : 𝔰.FixerFactors → 𝔰.G₁} (ht : ∀ x : 𝔰.FixerFactors, t x ∈ besselS)
    (hg_eq : ∀ x : 𝔰.FixerFactors, g x = s * (gramSection Z * (x.2 * embedH x.1)⁻¹)) :
    X.IsKernelBound g t M
      (M ^ (10 ^ 5 * 𝔰.n ^ 4) *
        (card X.Index ^ 2 / (X.deg * 𝔰.openCellConst * (gramDiscReal Z / 2) ^ (𝔰.k - 1))))
      (𝔰.gramKernelTube M) (X.gramKernelBoundMeasure M Z) (𝔰.tubeConditionedFixerHaar M Z) := by
  -- Take for `A` a tube over a set `Ω ⊆ besselU0`, for `m` Haar measure conditioned on `v ∈ Ω`, and
  -- for `ν` a multiple of `‖W‖²` on `A`; Schur's bound gives the contraction.
  have hB : 8 * 𝔰.r ≤ B := X.eight_mul_rank_le
  have h_rank : (𝔰.r : ℝ) = 𝔰.ϱ + (card 𝔰.κ + 1 + 𝔰.ϱ) := by simp
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg 𝔰.ϱ
  have hM_eight : 8 * (𝔰.ϱ + 1) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (card 𝔰.κ)]
  have hM_two : 2 ≤ M := by linarith
  have h_disc_half : 0 < gramDiscReal Z / 2 := half_pos (h_disc.trans_lt' (by positivity))
  -- the scales `M ≤ M₀ ≤ M₀ ^ 5 ≤ P`
  have hM_one : 1 ≤ M := one_le_two.trans hM_two
  set M₀ : ℝ := M ^ (9 * 𝔰.n) with hM₀_def
  set P : ℝ := (M₀ ^ 5) ^ 𝔰.n with hP_def
  have hM₀ : M ≤ M₀ := le_self_pow₀ hM_one (by lia)
  have h_le_pow : M₀ ≤ M₀ ^ 5 := le_self_pow₀ (hM_one.trans hM₀) (by norm_num)
  have h_pow_le : M₀ ^ 5 ≤ P := le_self_pow₀ (by linarith) (by lia)
  let A := tubeSet (𝔰 := 𝔰) (M₀ ^ 5)
  let Ω := tubeBall (𝔰 := 𝔰) (M₀ ^ 5)
  have h_tube : IsTube (M₀ ^ 5) A Ω := tubeSet_spec (by linarith)
  have hA_norm : ∀ y ∈ A, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20 := fun y hy ↦ by
    grw [h_tube.norm_le y hy, h_pow_le]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_mass : ∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 ≤
      .ofReal (M₀ ^ 5) * 𝔰.besselHaar₀ Ω * .ofReal ((M * (P ^ 20 * P ^ 20)) ^ (2 * 𝔰.n ^ 2)) *
        card X.Index := by
    grw [X.lintegral_indicator_mul_enorm_sq_le h_tube.isCompact.measurableSet (by bound) hA_norm
      h_tube.lintegral_indicator_le, hM_two,
      show (3 : ℝ≥0∞) ≤ .ofReal (M₀ ^ 5) from ofNat_le_ofReal.2 (by linarith)]
  -- `μ` is the measure and `K` the constant of Schur's bound
  set c : ℝ := 𝔰.openCellConst * (gramDiscReal Z / 2) ^ (𝔰.k - 1) with hc_def
  have hc : 0 < c := mul_pos 𝔰.openCellConst_pos (pow_pos h_disc_half _)
  let μ : Measure 𝔰.FixerFactors := 𝔰.fixerMeasure (gramDiscReal Z / 2)
  let K : ℝ≥0∞ := .ofReal (P ^ (gramSectionSobolevExponent 𝔰.n)) * (.ofReal X.deg⁻¹ * card X.Index)
  have hμΩ : μ (.univ ×ˢ Ω) = .ofReal c * 𝔰.besselHaar₀ Ω := by simp [μ, Shape.fixerMeasure, hc_def]
  have hμ_ne_zero : μ (.univ ×ˢ Ω) ≠ 0 := by simp [hμΩ, h_tube.measure_ne_zero, hc]
  have hμ_ne_top : μ (.univ ×ˢ Ω) ≠ ∞ := by simp [hμΩ, h_tube.measure_ne_top, mul_eq_top]
  let ν₀ : Measure 𝔰.G₁ := volume.withDensity fun y ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2
  change X.IsKernelBound g t M _ A (((μ (.univ ×ˢ Ω))⁻¹ * K) • ν₀) (μ[|.univ ×ˢ Ω])
  refine ⟨h_tube.isCompact, ?_,
    cond_isProbabilityMeasure_of_finite hμ_ne_zero hμ_ne_top, ?_, ?_, ?_⟩
  · -- the contraction: the sizes stay bounded by `P` near `Z`, so Schur's bound applies
    have hΩA (v : besselU0) (hv : v ∈ Ω) : (v : 𝔰.G₁) ∈ A := by
      simpa using h_tube.mul_mem v hv 1 (norm_one.trans_le (by linarith))
    have hBP : B ^ 5 ≤ P :=
      (pow_le_pow_left₀ (hB.trans' (by positivity)) (hBM.trans hM₀) 5).trans h_pow_le
    simp only [hg_eq]
    exact X.isL2Contraction_gramSection (by linarith) hBP h_disc_half
      (gramDiscReal_div_two_le_and_isBoundedInCell h_disc hM_eight hZ (h_le_pow.trans h_pow_le))
      h_tube.isCompact hA_norm hΩA hs ht rfl rfl
  · have : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity
      (h_mass.trans_lt (by finiteness [h_tube.measure_ne_top])).ne
    exact smul_finite ν₀ (by simp [K, mul_eq_top, hμ_ne_zero])
  · -- in the mass of `ν` the volume of `Ω` cancels
    have hν : (((μ (.univ ×ˢ Ω))⁻¹ * K) • ν₀).real .univ = ((μ (.univ ×ˢ Ω))⁻¹ * K *
        ∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2).toReal := by simp [ν₀, real_def]
    have h_deg : 0 < X.deg := X.deg_pos
    grw [hν, hμΩ, mul_assoc X.deg, ← hc_def, ← scale_mul_le_pow hM_one hM₀_def hP_def]
    exact toReal_inv_mul_mul_le (by positivity) (by positivity) hc (by positivity) h_deg
      h_tube.measure_ne_zero h_tube.measure_ne_top h_mass
  · -- since `z = v * (v⁻¹ * z)` and `‖v⁻¹ * z‖ ≤ M₀ ^ 5`, the tube property applies
    have h_cell : IsBoundedInCell Z M₀ := isBoundedInCell_of_inv_le_gramDiscReal h_disc
      ((Nat.cast_succ 𝔰.ϱ).trans_le (by linarith)) hZ (pow_le_pow_right₀ hM_one (by lia))
    filter_upwards [ae_cond_mem (.prod .univ h_tube.measurableSet)] with ⟨h, v⟩ ⟨_, hv⟩ z hz hgz
    rw [hg_eq] at hgz
    simpa only [mul_inv_cancel_left] using h_tube.mul_mem v hv ((v : 𝔰.G₁)⁻¹ * z)
      (norm_inv_mul_le_of_besselLength_le hM_eight le_rfl h_disc h_cell.norm_inv_le hs v.prop hz
        hgz)

/-- The scale of the Gram kernel expressed in terms of the frame bound and Gram discriminant.
The name `openCellKernelScale` referred to the scale in the open-cell kernel estimate. -/
noncomputable def New.RealPlace.frameBoundPowerDivGramDiscriminant {𝔰 : Shape} (γ : 𝔰.G₁) (ρ : ℝ) : ℝ :=
  ρ ^ (9 * 𝔰.n) / gramDiscReal (realFrameGram γ)

/-- The open cell bound, for the uncut function `W = X.besselFn .full` of a Bessel system `X` of
scale `B`. Let `Z = realFrameGram γ`, the matrix of products of the frame `f_a` with its translate
by `γ`, have `0 < gramDiscReal Z`. Let `B ≤ ρ`, and let some `y` have all `‖y⁻¹ f_a‖` and
`‖y⁻¹ γ f_a‖` at most `ρ` (`frameBox ρ`). There are (`IsFrameFixerAveragedKernelBound`) a compact set `A`, a
probability measure `m` on the pairs `FixerFactors`, a measurable map `t` from them into the fixer
`besselFixer` of the frame, and a finite measure `ν` of mass at most `pairingBoundSq`, such that the
mean over `m` of the squared Hilbert–Schmidt norm of `∫_A φ z • W (γ t z) ⊗ conj (W (t z))` is at
most `∫ ‖φ‖ ^ 2 dν` for all bounded measurable `φ`. Almost surely `A` contains every
`z ∈ frameBox ρ` with `besselLength (γ t z) ≤ ρ`. With `𝗀 = gramDiscReal Z`, `n = ϱ + 1`, `k = |κ|`
and `I = X.Index`, the number `pairingBoundSq` is `(ρ ^ (9 n) / 𝗀) ^ (10⁵ n⁴)
|I|² / (X.deg · openCellConst · (𝗀 / 2) ^ (k - 1))`. -/
lemma New.BesselSystem.openCellBound_spec {𝔰 : Shape} {B : ℝ} {f : ℕ} {ρ : ℝ} {γ y : 𝔰.G₁}
    (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal (realFrameGram γ))
    (hy : y ∈ frameBox ρ) (hγy : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) :
    let M := frameBoundPowerDivGramDiscriminant γ ρ
    let Z := realFrameGram γ
    X.IsFrameFixerAveragedKernelBound γ ρ (𝔰.gramKernelTube M) (X.gramKernelBoundMeasure M Z)
      (𝔰.tubeConditionedFixerHaar M Z) (gramSectionShift (mem_openCell_iff.2 hγ)) := by
  -- Reduce to the section: with `Z` the Gram matrix of the two frames, the shifts `t` satisfy
  -- `γ t(h, v) = s γ_Z (v h)⁻¹`. Use the scale `M = ρ ^ (9 n) / gramDiscReal Z`.
  have hn_rank : (𝔰.n : ℝ) ≤ 𝔰.r := Nat.cast_le.2 (by simp +arith)
  have hρ_n : 𝔰.n ≤ ρ := by linarith [X.eight_mul_rank_le, Nat.cast_nonneg (α := ℝ) 𝔰.n]
  have hρ_one : 1 ≤ ρ := (Nat.one_le_cast.2 𝔰.ϱ.succ_pos).trans hρ_n
  have hZρ (a c : Fin (𝔰.ϱ + 1)) : ‖realFrameGram γ a c‖ ≤ ρ ^ 2 := by
    grw [norm_realFrameGram_le_mul γ y a c, hy a, hγy c, ← sq]
  set Z : 𝔰.FrameMatrix := realFrameGram γ
  let M := frameBoundPowerDivGramDiscriminant γ ρ
  have hρM : ρ ≤ M := le_pow_div_gramDiscReal hγ hρ_n hρ_one hZρ
  have hZM (a c : Fin (𝔰.ϱ + 1)) : ‖Z a c‖ ≤ M ^ 2 := by grw [hZρ, hρM]
  obtain ⟨hs, h_meas, h_fixer, h_shift⟩ := gramSectionShift_spec (mem_openCell_iff.2 hγ)
  have h_bound :=
    X.gramKernelBound_spec (hρ.trans hρM) (inv_pow_div_gramDiscReal_le hγ hρ_one _)
      hZM hs (fun x ↦ mem_besselS_of_mem_besselFixer (h_fixer x)) h_shift
  exact { h_bound with
    measurable := h_meas
    mem_besselFixer := h_fixer
    ae_mem_of_besselLength_le := h_bound.ae_mem_of_besselLength_le.mono fun x hx z hz_box hz_size ↦
      hx z (fun a ↦ (hz_box a).trans hρM) (hz_size.trans hρM) }

end OpenCellBound
