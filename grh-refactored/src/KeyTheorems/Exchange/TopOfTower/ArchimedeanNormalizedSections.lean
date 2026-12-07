module

public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.Fock.WeightedNorms
public import AutomorphicTheory.Weil.MixedModel.FockSections
public import KeyTheorems.Exchange.Weil.LineSlices.Slices
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Normalized archimedean sections

The integrated vacuum slice fixes the normalization of a real section. The slices
recover the vector at zero. Real box products of Schwartz vectors remain Schwartz.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil CyclotomicTower

@[expose] public section

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

/-- The quotient of the integrated vacuum slice by the mass of the bump.
The former name `realSliceScale` referred to matching the bump mass to the vacuum integral. -/
noncomputable def vacuumSliceIntegralDivBumpMass (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) : ℂ :=
  (∫ x, (isAdapted_homSource D V').mixedModel.slice x Fock.vacVector 0 ∂normalizedVolume _) /
    (∫ x, τ x ∂normalizedVolume _ : ℝ)

/-- The Fock section of `v` with scalar density
`x ↦ τ x • vacuumSliceIntegralDivBumpMass D V' τ`
and the identity Weil action at each slice. -/
noncomputable def normalizedRealSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (v : PairFock E s t') :
    PairFock E r t' :=
  (isAdapted_homSource D V').mixedModel.sliceSection (fun x ↦ τ x • vacuumSliceIntegralDivBumpMass D V' τ)
    (fun _ ↦ 1) v

/-- In the splitting `D` the section has slice `(τ x • sliceScale) • realWeil 1 v`.
In the opposite splitting `D.symm` the zero slice recovers `v`, by the normalization of the
integral of the slices. -/
lemma normalizedRealSection_spec (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    {v : fockSpace (realSigns E (homSigns s t'))} (hv : IsSchwartzVector v)
    (hsupp : HasCompactSupport τ) (hτ₀ : 0 ≤ τ) (y : InfinitePlace E × a × b → ℂ) (hy : τ y ≠ 0) :
    let sliceScale := vacuumSliceIntegralDivBumpMass D V' τ
    let Λ := normalizedRealSection D V' τ v
    IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : InfinitePlace E × a × b → ℂ,
        (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • sliceScale) • realWeil 1 v := by
  -- Choose `sliceScale` so that `τ sliceScale` and the Gaussian slices of the vacuum have the same integral. The
  -- slice at `0` for `D.symm` is the integral of all slices, so the section `τ sliceScale • v` gives `v`.
  have hpos : 0 < ∫ x, τ x ∂normalizedVolume _ :=
    hτ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hτ₀ hy
  set 𝓜 := (isAdapted_homSource D V').mixedModel
  let sliceScale := vacuumSliceIntegralDivBumpMass D V' τ
  let Λ := normalizedRealSection D V' τ v
  have hκ : ∫ x, 𝓜.slice x Fock.vacVector 0 ∂normalizedVolume _ =
      (∫ x, τ x ∂normalizedVolume _ : ℝ) * sliceScale :=
    (mul_div_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')).symm
  obtain ⟨hΛ, hslice⟩ : IsSchwartzVector Λ ∧
      ∀ x, 𝓜.slice x Λ = (τ x • sliceScale) • realWeil 1 v :=
    𝓜.sliceSection_spec (hτ.smul_const sliceScale) hsupp.smul_right
      (u := fun _ ↦ 1) contDiff_const hv
  refine ⟨hΛ, eq_of_integrated_zeroTerm_eq (isAdapted_homSource D.symm V') fun f ↦ ?_, hslice⟩
  -- Both sides are integrals of slices for `volume`, which is a multiple of the Haar measure
  -- `vacuumMeasure` moved by `star g`, for the change of frame `g`.
  let g : GL (a × b) (𝔸 E) := adaptedHomBasis b V'
  have : MeasurableConstSMul (GL (a × b) (𝔸 E)) (a × b → 𝔸 E) :=
    ContinuousConstSMul.toMeasurableConstSMul
  let translatedMeasure : Measure (a × b → 𝔸 E) := DomMulAct.mk (star g) • vacuumMeasure
  obtain ⟨c, hc⟩ : ∃ c : NNReal, volume = c • translatedMeasure := ⟨_, isAddLeftInvariant_eq_smul volume translatedMeasure⟩
  let term (x : a × b → 𝔸 E) : 𝒮 (X.hom V') → 𝒮 (W₁.hom V') :=
    (D.homSource V').slice ((g⁻¹ : GL (a × b) (𝔸 E)).valᴴ *ᵥ x)
  suffices h : ∫ x, term x ((X.hom V').integrated Λ f) ∂vacuumMeasure =
      ∫ x, (W₁.hom V').integrated v (term x ((X.hom V').projReal f)) ∂vacuumMeasure by
    calc _ = (D.symm.homSource V').zeroTerm ((X.hom V').integrated Λ f) :=
        (zeroTerm_integrated (isAdapted_homSource D.symm V') Λ f).symm
      _ = ∫ x, (D.homSource V').slice x ((X.hom V').integrated Λ f) :=
        symm_homSource_zeroTerm_eq_integral D V' _
      _ = ∫ x,
          (W₁.hom V').integrated v ((D.homSource V').slice x ((X.hom V').projReal f)) := by
        simpa [hc, translatedMeasure, term, integral_domSMul, star, -coe_units_inv] using congrArg (c • ·) h
      _ = (W₁.hom V').integrated v ((D.symm.homSource V').zeroTerm ((X.hom V').projReal f)) := by
        rw [symm_homSource_zeroTerm_eq_integral,
          ← (integrated _ v).integral_comp_comm (by fun_prop)]
  -- In real and finite coordinates, both integrands are a function of the real variable times the
  -- same function `ψ` of the finite one.
  have term_eq (Φ : PairFock E r t') (x : a × b → 𝔸 E) : term x ((X.hom V').integrated Φ f) =
      (W₁.hom V').integrated (𝓜.slice (realCoord x) Φ) ((D.homSource V').slice
        (g⁻¹.valᴴ *ᵥ fun i ↦ (0, (x i).2)) ((X.hom V').projReal f)) :=
    slice_integrated (isAdapted_homSource D V') x Φ f
  let ψ (x : a × b → 𝔸f E) : 𝒮 (W₁.hom V') :=
    (W₁.hom V').integrated v ((D.homSource V').slice
      (g.val⁻¹ᴴ *ᵥ fun i ↦ (0, (WeilData.scaleIdele E).val.2 * x i)) ((X.hom V').projReal f))
  let μ := (normalizedVolume (InfinitePlace E × a × b)).prod (latticeMeasure E (a × b))
  -- Split off the real integrals (Fubini) and compare them by `hκ`.
  have h : ∫ x, ((τ x.1 : ℂ) * sliceScale) • ψ x.2 ∂μ = ∫ x, 𝓜.slice x.1 Fock.vacVector 0 • ψ x.2 ∂μ := by
    rw [integral_prod_smul (fun x ↦ (τ x : ℂ) * sliceScale) ψ, integral_mul_const, integral_complex_ofReal,
      integral_prod_smul (fun x ↦ 𝓜.slice x Fock.vacVector 0) ψ, hκ]
  -- Here `projReal` is `integrated` at the vacuum, so `term_eq` applies to both sides.
  simp only [term_eq]
  -- Insert the slice of `Λ` and split the adelic variable into real and finite parts.
  have h_realCoord (y : a × b → 𝔸 E) : realCoord y =
      fun p ↦ (y p.2).1 p.1 / (WeilData.scaleIdele E).val.1 p.1 :=
    funext (realCoord_apply y)
  simpa [g, (adelicSum E 1).integral_eq_integral_prod, adelicSum, h_realCoord, hslice] using h

/-- The section defined by the standard smooth bump along the opposite splitting.
For a Schwartz input, evaluation at the zero slice recovers that input.
The former name `realZeroSection` referred to this recovery at the real zero slice. -/
noncomputable def zeroSliceSection (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') (v : PairFock E s t') : PairFock E r t' :=
  normalizedRealSection A.symm V' ExistsContDiffBumpBase.u v

/-- The lift is Schwartz and its value at zero is the given vector. -/
lemma zeroSliceSection_spec (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    IsSchwartzVector (zeroSliceSection A V' v) ∧ realSlice A V' 0 (zeroSliceSection A V' v) = v := by
  -- Prescribe the slices along `A.symm`, with the standard smooth bump function. The splitting
  -- opposite to `A.symm` is `A` by definition.
  let τ : (InfinitePlace E × a × b → ℂ) → ℝ := ExistsContDiffBumpBase.u
  have hτ_zero : τ 0 ≠ 0 := (ExistsContDiffBumpBase.u_support _).ge (by simp)
  obtain ⟨hw, hw_zero, -⟩ := normalizedRealSection_spec A.symm V' τ
    (ExistsContDiffBumpBase.u_smooth _) hv (ExistsContDiffBumpBase.u_compact_support _)
    ExistsContDiffBumpBase.u_nonneg 0 hτ_zero
  exact ⟨hw, hw_zero⟩

/-- The external product `realBoxProd he v w` of two Schwartz Fock vectors (all moments finite), for
a splitting `e` of the coordinates compatible with the signs, is a Schwartz vector. -/
lemma isSchwartzVector_realBoxProd {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}
    {e : ι₁ ⊕ ι₂ ≃ ι}
    (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) {v : fockSpace ε₁} {w : fockSpace ε₂} (hv : IsSchwartzVector v)
    (hw : IsSchwartzVector w) : IsSchwartzVector (realBoxProd he v w) := by
  -- `realBoxProd he v w` is an iterated integral of translates of the vacuum, against `w` and then
  -- `v`; padding a vector with zeros does not increase its maximum norm.
  intro N
  have pad_left (x : ι₁ → ℂ) : ‖(realCoordSum he).equiv (x, 0)‖ₑ ≤ ‖x‖ₑ := by
    simp [realCoordSum, enorm, pi_nnnorm_le_iff, e.surjective.forall, nnnorm_le_pi_nnnorm]
  have pad_right (y : ι₂ → ℂ) : ‖(realCoordSum he).equiv (0, y)‖ₑ ≤ ‖y‖ₑ := by
    simp [realCoordSum, enorm, pi_nnnorm_le_iff, e.surjective.forall, nnnorm_le_pi_nnnorm]
  let inner : fockSpace ε := ∫ y, w y • realHeisenbergOp ((realCoordSum he).equiv (0, y))
    Fock.vacVector
    ∂normalizedVolume ι₂
  have inner_le : fockMoment N inner ≤
      fockMoment N (Fock.vacVector : fockSpace ε) * fockMoment N w := by
    refine (fockMoment_integral_le _).trans (lintegral_fockMoment_smul_le fun y ↦ ?_)
    grw [fockMoment_realHeisenbergOp_le, pad_right, mul_comm]
  have outer_le : fockMoment N (realBoxProd he v w) ≤
      fockMoment N (Fock.vacVector : fockSpace ε) * fockMoment N w * fockMoment N v := by
    refine (fockMoment_integral_le _).trans (lintegral_fockMoment_smul_le fun x ↦ ?_)
    change fockMoment N (realHeisenbergOp ((realCoordSum he).equiv (x, 0)) inner) ≤ _
    grw [fockMoment_realHeisenbergOp_le, pad_left, inner_le, mul_comm]
  exact ne_top_of_le_ne_top (mul_ne_top (mul_ne_top (isSchwartzVector_vacVector N) (hw N)) (hv N))
    outer_le

end Exchange
