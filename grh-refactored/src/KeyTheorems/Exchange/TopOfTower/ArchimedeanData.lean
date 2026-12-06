module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaPeriods
public import KeyTheorems.Exchange.TopOfTower.SmoothWittData

/-!
# Archimedean slices for the exchange identity between `V' ⊕ W₁` and `V'`

Construction of the real data for the exchange identity
between the theta integrals of the pairs `(X, V' ⊕ W₁)` and `(X, V')`, where `X` splits over `W₁`.

* `Exchange.normalizedRealSection_spec`: a Schwartz Fock vector whose slices are a
  bump function times `realWeil 1 v`, scaled so that its slice at 0 for the opposite splitting is
  `v`.
* `Exchange.HasSmoothGramInverseAndFrameTransport.standardExchangeAt_spec`: the two explicit sections of a Witt bump
  give the standard exchange with the coefficient evaluated at its real period weight.

Notions from other files:
* `UnitaryGroups.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ with dual isotropic frames l, k and
  an isometric embedding i of V₀; `UnitaryGroups.Space.Splitting.symm` exchanges k and l. It is adapted
  (`Weil.Exchange.IsBaseAdapted`) if the frames are orthonormal at the infinite places and integral
  at the finite ones.
* `Weil.PairFock E s t`: the Fock space of matrices whose `(i, j)` coordinate has the sign
  `t i * s j`, repeated at every infinite place. These signs are `Weil.homSigns s t`, and repeating
  them at every place is `NumberFields.realSigns`.
* `Weil.realPairWeil γ γ'`: the Weil representation on this Fock space, restricted to a pair of
  unitary groups at the infinite places, twisted by the powers of the determinants with exponents
  `γ` on the second and `-γ'` on the first.
* `Weil.Exchange.IsSchwartzVector`: all moments of the Fock vector are finite.
* `Exchange.realSlice`: the slice of a vector in the mixed Schrödinger–Fock model of an adapted
  splitting.
* `Exchange.StandardExchangeAt`: the theta integrals on standard row and column data, with
  a specified coefficient.

## Relation to the literature

Source: new. Real data for the exchange identity, built for this proof. Related work:
KeyTheorems.Exchange.ExchangeIdentity; ingredients: Lib.Adelic.Witt.IwasawaDecomposition.

See `KeyTheorems.Exchange.ExchangeIdentity` for related work. See
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil

open ThetaLift

open Exchange

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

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

/-- The bottom-right block of `g * k * diag(u, 1)`. The former name `frameComplementMatrix`
referred to the action on the complement once the composite fixes the first frame. -/
def unitaryCompositeBottomRightBlock {t' : b → ℤˣ}
    (g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (u : U (signMatrix t' : Matrix b b ℂ)) : Matrix n n ℂ :=
  (g * k * U.sum (signMatrix_sum t' s) (u, 1)).val.val.toBlocks₂₂

/-- Let `g`, `k` be unitary for the diagonal form with signs `t' ⊕ᵥ s` and `u` unitary for the form
with signs `t'`. If `k * x₀ * u = g⁻¹ * x₀`, where `x₀ = fromRows 1 0` is the frame of the first
summand, then `g * k * diag(u, 1)` fixes `x₀` and so is `diag(1, q)` with `q` unitary for `s`. -/
private lemma exists_frameComplement {t' : b → ℤˣ}
    {g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {u : U (signMatrix t' : Matrix b b ℂ)}
    (h_frame : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (u : Matrix b b ℂ) =
      (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    ∃ q : U (signMatrix s : Matrix n n ℂ),
      U.sum (signMatrix_sum t' s) (1, q) = g * k * U.sum (signMatrix_sum t' s) (u, 1) := by
  refine (mem_range_sum_right (signMatrix_sum t' s) isUnit).2 ?_
  have h_fix : (g : Matrix (b ⊕ n) (b ⊕ n) ℂ) * ((k : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * (u : Matrix b b ℂ)) = fromRows 1 0 := by
    simp [h_frame, ← Matrix.mul_assoc]
  simpa [U.sum, ← fromCols_fromRows_eq_fromBlocks, Matrix.mul_assoc] using h_fix

/-- The block of a unitary diagonal decomposition is its bottom-right matrix. -/
lemma unitaryCompositeBottomRightBlock_spec {t' : b → ℤˣ}
    {g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {u : U (signMatrix t' : Matrix b b ℂ)}
    (h_frame : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (u : Matrix b b ℂ) =
      (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    (unitaryCompositeBottomRightBlock g k u)ᴴ * signMatrix s * unitaryCompositeBottomRightBlock g k u = signMatrix s ∧
      fromBlocks (1 : Matrix b b ℂ) 0 0 (unitaryCompositeBottomRightBlock g k u) =
        (g * k * U.sum (signMatrix_sum t' s) (u, 1)).val.val := by
  obtain ⟨q, hq⟩ := exists_frameComplement h_frame
  have hq_matrix : fromBlocks (1 : Matrix b b ℂ) 0 0 (q : Matrix n n ℂ) =
      (g * k * U.sum (signMatrix_sum t' s) (u, 1)).val.val :=
    congrArg (fun v ↦ v.val.val) hq
  have hq_block : (q : Matrix n n ℂ) = unitaryCompositeBottomRightBlock g k u := by
    simpa only [Matrix.toBlocks_fromBlocks₂₂, unitaryCompositeBottomRightBlock] using
      congrArg Matrix.toBlocks₂₂ hq_matrix
  rw [← hq_block]
  exact ⟨mem_U.1 q.prop, hq_matrix⟩

/-- The coordinates at the infinite places of an `a × b` matrix, read as one complex matrix for each
place. -/
noncomputable def placeMatrices (E a b : Type) [Field E] [CMType E] [Fintype a] [Fintype b] :
    (InfinitePlace E × a × b → ℂ) ≃L[ℝ] InfinitePlace E → Matrix a b ℂ :=
  (LinearEquiv.curry ℝ ℂ (InfinitePlace E) (a × b) ≪≫ₗ LinearEquiv.piCongrRight
    fun _ : InfinitePlace E ↦ LinearEquiv.curry ℝ ℂ a b).toContinuousLinearEquiv

/-- The real slice at an adelic matrix `x` is the slice at its coordinates at infinity. -/
lemma realSlice_eq_slice_placeMatrices_symm (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    (V : Space E a t) (x : Matrix a b (𝔸 E)) :
    realSlice D V x =
      (isAdapted_homSource D V).mixedModel.slice ((placeMatrices E a b).symm (atRealPlace x)) :=
  rfl

/-- For a function `γ` that inverts Gram matrices, the projection of the frame `fromRows 1 0` of the
first summand to the span of the frame `x`, orthogonal for the form with signs `t' ⊕ᵥ s`.
The former name `frameProjection` referred to this projection along the form. -/
def projectStandardFrame {t' : b → ℤˣ} (gramInverse : Matrix b b ℂ → Matrix b b ℂ) (x : Matrix (b ⊕ n) b ℂ) :
    Matrix (b ⊕ n) b ℂ :=
  x * (gramInverse (xᴴ * signMatrix (t' ⊕ᵥ s) * x) * (xᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0))

/-- The family `x` of frames moved by the inverses of the unitary elements `k (y v)`.
The former name `unitaryMovedFrame` referred to this change of frame. -/
def inverseUnitaryTranslateFrame {t' : b → ℤˣ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : InfinitePlace E → Matrix (b ⊕ n) b ℂ :=
  fun v : InfinitePlace E ↦ (↑(k (y v))⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x v

/-- For families `y`, `x` of frames, one for each infinite place `w`, unitary elements `k y` indexed
by frames, a constant `sliceScale` and vectors `v`, `v₁` in the Fock spaces `PairFock` of the signs `(s, t')`
and `(s, s)`, the vector `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v ⊠
v₁)`, where `x' w = (k (y w))⁻¹ * x w` (`inverseUnitaryTranslateFrame`), `(x' w)₁` is its upper square block,
`ω` is the real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group
of `t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`. In the applications `t'` and `s` are
the signs of spaces `V'` and `W₁`, `halfRank` is half the rank of `W₁`, `naturalWeight` is the weight of a character,
and this vector is a prescribed slice for the pair `(X, V' ⊕ W₁)`.
The former name `exchangeSection` referred to the prescribed slices used in the exchange identity. -/
noncomputable def detWeightedMovedBoxProd {t' : b → ℤˣ}
    (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : PairFock E s (t' ⊕ᵥ s) :=
  ((bump y * bump (inverseUnitaryTranslateFrame k y x)) •
      ((∏ w : InfinitePlace E, (inverseUnitaryTranslateFrame k y x w).toRows₁ᴴ.det ^ (naturalWeight w * 2)) * sliceScale)) •
    realPairWeil (fun w : InfinitePlace E ↦ (halfRank : ℤ) - naturalWeight w) 0 (1, k ∘ y)
      (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

/-- At a square frame `x` the density is the bump at the embedded frame
`w ↦ [I; 0] * x w` times `‖∏ w, det (x w) ^ N w‖ ^ 2`. -/
noncomputable def frameBumpDensity (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (N : InfinitePlace E → ℕ) (x : InfinitePlace E → Matrix b b ℂ) : ℝ :=
  bump (fun w ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * x w) * ‖∏ w, (x w).det ^ N w‖ ^ 2

/-- The image of the standard first frame under the inverse unitary at each infinite place. -/
def inverseStandardFrame {t' : b → ℤˣ} (h : GInf E (t' ⊕ᵥ s)) :
    InfinitePlace E → Matrix (b ⊕ n) b ℂ :=
  fun w ↦ (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)

/-- Evaluate the bump at the projections of the standard first frame onto the spans of its
images under `h⁻¹` at the infinite places. -/
noncomputable def realFramePeriodWeight {t' : b → ℤˣ}
    (gramInverse : Matrix b b ℂ → Matrix b b ℂ)
    (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (h : GInf E (t' ⊕ᵥ s)) : ℝ :=
  bump (projectStandardFrame (t' := t') (s := s) gramInverse ∘ inverseStandardFrame h)

/-- Slices of the normalized section for the weighted frame bump. -/
lemma normalizedFrameBump_schwartz_and_realSlice (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (N : InfinitePlace E → ℕ)
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} (hσ : ContDiff ℝ ∞ bump)
    (hσ_cpt : HasCompactSupport bump) (hσ₀ : ∀ x : InfinitePlace E → Matrix (b ⊕ n) b ℂ, 0 ≤ bump x)
    (hσ₁ : bump (fun _ : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) = 1)
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    let τ := frameBumpDensity bump N ∘ placeMatrices E b b
    let sliceScale := vacuumSliceIntegralDivBumpMass D V' τ
    let Λ := normalizedRealSection D V' τ v
    IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
        ((bump (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
          ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ N w‖ ^ 2) • sliceScale) • v := by
  let C := placeMatrices E b b
  let τ := frameBumpDensity bump N
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    unfold τ frameBumpDensity
    refine .mul (by fun_prop) (.norm_sq ℂ ?_)
    simp only [det_apply]
    fun_prop
  -- `x` is recovered from the frame `(x, 0)`, which lies in the support of `bump`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine (hσ_cpt.image_of_continuous (C.symm ∘ fun (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) w ↦
      (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)ᴴ * x w)).closure_of_subset fun x hx ↦
      ⟨fun w ↦ fromRows 1 0 * C x w, subset_closure (left_ne_zero_of_mul hx), ?_⟩
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨hΛ, hΛ₀, hΛ_slice⟩ := normalizedRealSection_spec D V' (τ ∘ C) τ_smooth hv
    τ_cpt
    (fun _ ↦ mul_nonneg (hσ₀ _) (sq_nonneg _)) (C.symm fun _ ↦ 1) (by simp [τ, frameBumpDensity, hσ₁])
  refine ⟨hΛ, hΛ₀, fun x ↦ ?_⟩
  rw [realSlice_eq_slice_placeMatrices_symm]
  exact (hΛ_slice _).trans (by
    simp only [Function.comp_apply, map_one]
    rfl)

/-- Let `y p = z (x p)` and `w p = (k (y p))⁻¹ * x p`. The density of the exchange section at `x` multiplies
`bump y * bump w` by `sliceScale` and the conjugate determinant powers of the upper blocks of `w`.
The two products of determinant powers of `k (y p)` come from the twist in `realPairWeil`. -/
noncomputable def exchangeSliceDensity {t' : b → ℤˣ} (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ) (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : ℂ :=
  let w := inverseUnitaryTranslateFrame k (z ∘ x) x
  (bump (z ∘ x) * bump w) • ((∏ p, star (w p).toRows₁.det ^ (naturalWeight p * 2)) * sliceScale *
    ((∏ p, (k (z (x p)) : Matrix (b ⊕ n) (b ⊕ n) ℂ).det ^ halfRank) * ∏ p, star (k (z (x p)) : Matrix (b ⊕ n) (b ⊕ n) ℂ).det ^ naturalWeight p))

/-- Read a frame by `C = placeMatrices E (b ⊕ n) b`. At that point the section has the
external product of the two input vectors acted on by the real Weil element for `(1, k ∘ z ∘ C x)`,
multiplied by the density `exchangeSliceDensity … (C x)`. -/
noncomputable def exchangeSliceSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ) (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ)
    (v : PairFock E s t') (v₁ : PairFock E s s) : PairFock E r (t' ⊕ᵥ s) :=
  let C := placeMatrices E (b ⊕ n) b
  (isAdapted_homSource D (V'.sum W₁)).mixedModel.sliceSection (exchangeSliceDensity bump k z halfRank naturalWeight sliceScale ∘ C)
    (fun x ↦ pairHomInf (1, k ∘ z ∘ C x))
    (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

/-- The exchange vector is Schwartz. Its slice at the real frame `atRealPlace x` is the
exchange section with projected frame `z ∘ atRealPlace x` and original frame `atRealPlace x`. -/
lemma exchangeSliceSection_spec (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hσ : ContDiff ℝ ∞ bump) (hσ_cpt : HasCompactSupport bump)
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (hk : ContDiff ℝ ∞ fun y : Matrix (b ⊕ n) b ℂ ↦ (k y : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    {z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ} (hz : ContDiff ℝ ∞ z)
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) {v : PairFock E s t'} {v₁ : PairFock E s s}
    (hv : IsSchwartzVector v) (hv₁ : IsSchwartzVector v₁) :
    let Φ := exchangeSliceSection D V' bump k z halfRank naturalWeight sliceScale v v₁
    IsSchwartzVector Φ ∧
      ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ =
        detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v v₁ (z ∘ atRealPlace x) (atRealPlace x) := by
  let C := placeMatrices E (b ⊕ n) b
  let S (y : Matrix (b ⊕ n) b ℂ) : Matrix (b ⊕ n) (b ⊕ n) ℂ := k y
  replace hk : ContDiff ℝ ∞ S := hk
  let w (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) := inverseUnitaryTranslateFrame k (z ∘ x) x
  -- The scalar of the section, times the determinant factor of `realPairWeil`.
  let τ := exchangeSliceDensity bump k z halfRank naturalWeight sliceScale
  have section_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) :
      detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v v₁ (z ∘ x) x = τ x • realWeil (pairHomInf (1, k ∘ z ∘ x))
        (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁) := by
    simp [detWeightedMovedBoxProd, τ, exchangeSliceDensity, realPairWeil, ← smul_assoc, -real_smul, zpow_sub₀, division_def,
      inv_eq_conj, GeneralLinearGroup.det_ne_zero, prod_mul_distrib]
  -- `τ` is `bump * bump` times a polynomial in the entries of `x` and `k (z x)` and their conjugates.
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    have w_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) :
        inverseUnitaryTranslateFrame k (z ∘ x) x = fun p ↦
        signMatrix (t' ⊕ᵥ s) * (S (z (x p)))ᴴ * signMatrix (t' ⊕ᵥ s) * x p :=
      funext fun p ↦ congrArg (· * x p) (U.coe_inv IsHermitianInvolution.mul_self _)
    have k_matrix (y : Matrix (b ⊕ n) b ℂ) :
        (k y : Matrix (b ⊕ n) (b ⊕ n) ℂ) = S y := rfl
    simp only [τ, comp_def]
    simp only [exchangeSliceDensity, w_eq, k_matrix]
    simp [comp_def, det_apply, -real_smul, Matrix.mul_assoc]
    fun_prop
  -- On the support, `x = k y * w x` with `y = z ∘ x` and `w x` in the support of `bump`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine ((hσ_cpt.prod hσ_cpt).image_of_continuous
      (C.symm ∘ fun (p, q) v ↦ S (p v) * q v)).closure_of_subset fun x hx ↦ ?_
    have hσ_ne : bump (z ∘ C x) ≠ 0 ∧ bump (w (C x)) ≠ 0 := mul_ne_zero_iff.1 (left_ne_zero_of_smul hx)
    exact ⟨(z ∘ C x, w (C x)), closure_prod_eq.le (subset_closure hσ_ne),
      by simp [S, w, inverseUnitaryTranslateFrame]⟩
  -- The entries of the unitary matrix are entries of `k (z x)` or `0`.
  have u_smooth : ContDiff ℝ ∞ fun x ↦ (pairHomInf (1, k ∘ z ∘ C x) : USign
      (realSigns E (homSigns s (t' ⊕ᵥ s)))).val.val := by
    refine contDiff_pi' fun p ↦ contDiff_pi' fun q ↦ ?_
    suffices ContDiff ℝ ∞ fun x ↦
        if p.1 = q.1 then if p.2.2 = q.2.2 then S (z (C x p.1)) p.2.1 q.2.1 else 0 else 0 by
      simpa [pairHomInf, blockDiagonal_apply, pairHom, S, Matrix.one_apply]
    split_ifs <;> fun_prop
  obtain ⟨hΦ, hΦ_slice⟩ := sliceSection_spec
    (isAdapted_homSource D (V'.sum W₁)).mixedModel
    τ_smooth τ_cpt u_smooth (isSchwartzVector_realBoxProd _ hv hv₁)
  refine ⟨hΦ, fun x ↦ ?_⟩
  simp only [exchangeSliceSection]
  rw [realSlice_eq_slice_placeMatrices_symm, hΦ_slice, section_eq, Function.comp_apply,
    C.apply_symm_apply]

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v₀`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v₀
v₁ y x` is `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v₀ ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`inverseUnitaryTranslateFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd`. Write `projectStandardFrame gramInverse x` for the projection of
the frame `(1, 0)` to the span of the frame `x`, with `gramInverse` in the place of the inversion of the Gram
matrix. If `gramInverse` inverts the Gram matrices of the frames on which `bump` is nonzero and of each `x w`,
then in the section with second argument `A w = x w * C w` (`C w` invertible) and first argument the
projections for `A`, these may be replaced by the projections for `x`. -/
lemma detWeightedMovedBoxProd_projectStandardFrame_mul {t' : b → ℤˣ}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hγ_supp : ∀ y : InfinitePlace E → Matrix (b ⊕ n) b ℂ, bump y ≠ 0 → ∀ w : InfinitePlace E,
      gramInverse ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w) = ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w)⁻¹)
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v₀ : PairFock E s t') (v₁ : PairFock E s s)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) (C : InfinitePlace E → GL b ℂ)
    (hγx : ∀ w : InfinitePlace E,
      gramInverse ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) = ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w)⁻¹) :
    detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v₀ v₁
        (projectStandardFrame (t' := t') (s := s) gramInverse ∘ fun w : InfinitePlace E ↦ x w * (C w).val)
        (fun w : InfinitePlace E ↦ x w * (C w).val) =
      detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v₀ v₁ (projectStandardFrame (t' := t') (s := s) gramInverse ∘ x)
        (fun w : InfinitePlace E ↦ x w * (C w).val) := by
  set A : InfinitePlace E → Matrix (b ⊕ n) b ℂ := fun w ↦ x w * (C w).val
  rcases forall_or_exists_not fun y ↦ bump (inverseUnitaryTranslateFrame k y A) = 0 with hσ_zero | ⟨y, hy⟩
  · simp [detWeightedMovedBoxProd, hσ_zero]
  -- It is enough to see that `A w` and `x w` give the same projection.
  congr 1
  funext w
  have hγA : gramInverse ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w) = ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w)⁻¹ := by
    simpa only [inverseUnitaryTranslateFrame, U.gram_invariant] using hγ_supp _ hy w
  simp only [Function.comp_apply, projectStandardFrame, hγA, hγx, A]
  exact mul_gram_inv_mul_of_isUnit_det _ (x w) _ (isUnits_det_units _)

omit [CMType E] [WeilData E] in
/-- The top-left block of `k⁻¹ * h⁻¹`. The former name `frameFirstMatrix` referred to the
coefficient relating the two frames. -/
def inverseUnitaryCompositeTopLeftBlock {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) : Matrix b b ℂ :=
  ((k⁻¹ * h⁻¹).val.val * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)).toRows₁

omit [CMType E] [WeilData E] in
private lemma inverseUnitaryCompositeTopLeftBlock_eq {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) {c : Matrix b b ℂ}
    (hc : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
      (↑h⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    inverseUnitaryCompositeTopLeftBlock h k = c := by
  have h_left := congrArg (fun x : Matrix (b ⊕ n) b ℂ =>
    (↑k⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x) hc
  have h_block := congrArg Matrix.toRows₁ h_left
  simpa [inverseUnitaryCompositeTopLeftBlock, ← Matrix.mul_assoc] using h_block.symm

omit [CMType E] [WeilData E] in
/-- The first unitary block is obtained from the inverse composite. -/
noncomputable def unitaryFrameFirst {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') : InfinitePlace E → U (signMatrix t' : Matrix b b ℂ) :=
  fun v ↦ U.of isUnit (inverseUnitaryCompositeTopLeftBlock (h v) (k v)) (by
    obtain ⟨c, hc, hgram⟩ := hframe v
    rwa [inverseUnitaryCompositeTopLeftBlock_eq (h v) (k v) hc])

omit [CMType E] [WeilData E] in
/-- The first block sends the given frame to the target frame. -/
lemma unitaryFrameFirst_spec {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') (v : InfinitePlace E) :
    (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (unitaryFrameFirst h k hframe v : Matrix b b ℂ) =
      (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) := by
  obtain ⟨c, hc, _⟩ := hframe v
  simpa only [unitaryFrameFirst, U.val_of_coe, inverseUnitaryCompositeTopLeftBlock_eq (h v) (k v) hc] using hc

omit [CMType E] [WeilData E] in
/-- The second block is read after moving the first block back to the standard frame. -/
noncomputable def unitaryFrameComplement {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    InfinitePlace E → U (signMatrix s : Matrix n n ℂ) :=
  fun v ↦ U.of isUnit (unitaryCompositeBottomRightBlock (h v) (k v) (unitaryFrameFirst h k hframe v))
    (unitaryCompositeBottomRightBlock_spec (unitaryFrameFirst_spec h k hframe v)).1

omit [CMType E] [WeilData E] in
/-- The upper unitary block `u` recovers the moved first frame by `k * [I; 0] * u = h⁻¹ * [I; 0]`.
The lower block `q` then gives `diag(u, q⁻¹) * h * k = 1` at each infinite place. -/
lemma unitaryFrameBlocks_recover_frame_and_composite {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    let u := unitaryFrameFirst h k hframe
    let q := unitaryFrameComplement h k hframe
    ∀ v : InfinitePlace E,
        (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
            (u v : Matrix b b ℂ) =
          (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
        U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1 := by
  let u := unitaryFrameFirst h k hframe
  let q := unitaryFrameComplement h k hframe
  have hu := unitaryFrameFirst_spec h k hframe
  have hq (v : InfinitePlace E) :
      U.sum (signMatrix_sum t' s) (1, q v) = h v * k v * U.sum (signMatrix_sum t' s) (u v, 1) :=
    Subtype.ext (Units.ext (unitaryCompositeBottomRightBlock_spec (hu v)).2)
  refine fun v ↦ ⟨hu v, ?_⟩
  change U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1
  have hhk : h v * k v = U.sum (signMatrix_sum t' s) ((1, q v) * (u v, 1)⁻¹) := by
    rw [map_mul, map_inv, hq, mul_inv_cancel_right]
  simp [mul_assoc, hhk, ← map_mul, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `𝔠` be a tame character (`SplitTameChar`) of strictly positive weight `μ` with automorphic character
`ν = 𝔠.character` of the norm-one ideles, so that `ν` has weight `μ w` at each infinite place `w`,
and let `z` be the idele with infinite part `ζ` and finite part 1. Then the product of the
`conj (ζ w) ^ (2 μ w)` is `‖∏ ζ w ^ (halfRank + μ w)‖ ^ 2 / (ν(z / z̄) |z| ^ halfRank)`. -/
lemma prod_conj_pow_eq_norm_div {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) (halfRank : ℕ) (ζ : (InfinitePlace E → ℂ)ˣ) :
    ∏ w : InfinitePlace E, star (ζ.val w) ^ (μ w * 2) =
      (‖∏ w : InfinitePlace E, ζ.val w ^ (halfRank + μ w)‖ ^ 2 : ℝ) /
        ((𝔠.character.baseChange.val (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))) : ℂ) *
          √(ideleAbs (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))) ^ (2 * halfRank)) := by
  set z := ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))
  set P : ℂ := ∏ w, ζ.val w with hP
  set Q : ℂ := ∏ w, ζ.val w ^ μ w with hQ
  have hP₀ : (‖P‖ : ℂ) ≠ 0 := by simp [hP, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have hQ₀ : Q ≠ 0 := by simp [hQ, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have h_char : (𝔠.character.baseChange.val z : ℂ) = Q ^ 2 / ‖Q‖ ^ 2 := by
    simp [z, hQ, 𝔠.hasWeight.baseChange_apply_inf, _root_.zpow_mul, div_pow, ← prod_pow,
      pow_right_comm _ 2]
  have h_abs : √(ideleAbs z) = ‖P‖ := by
    simp [z, hP, ideleAbs_eq_prod_of_v_eq_one, prod_pow, prod_nonneg]
  have h_lhs : ∏ w, star (ζ.val w) ^ (μ w * 2) = star Q ^ 2 := by simp [hQ, pow_mul, prod_pow]
  have h_num : ∏ w, ζ.val w ^ (halfRank + μ w) = P ^ halfRank * Q := by
    simp [hP, hQ, pow_add, prod_mul_distrib, prod_pow]
  have h_conj : star Q = ‖Q‖ ^ 2 / Q := by rw [eq_div_iff hQ₀, star_def, conj_mul']
  push_cast [h_lhs, h_char, h_abs, h_num, h_conj, norm_mul, norm_pow]
  field

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v
v₁ y x` is `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`inverseUnitaryTranslateFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd` (its first argument is the proof that the signs
split accordingly). Suppose that `g * (k ∘ y) = 1` and `x' = (B, 0)` whenever `bump y ≠ 0`. Then `ω (1,
g)` carries this value to `bump y * bump (B, 0) * sliceScale * ∏ w, conj (det (B w)) ^ (2 * naturalWeight w)` times `v ⊠ v₁`.
-/
lemma realPairWeil_exchangeSection {t' : b → ℤˣ} {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    {y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ} {g : GInf E (t' ⊕ᵥ s)}
    {B : InfinitePlace E → Matrix b b ℂ} (hg : bump y ≠ 0 → g * (k ∘ y) = 1)
    (hx : bump y ≠ 0 → inverseUnitaryTranslateFrame k y x = fun w : InfinitePlace E ↦ fromRows (B w) 0) :
    realPairWeil (fun w : InfinitePlace E ↦ (halfRank : ℤ) - naturalWeight w) 0 (1, g)
        (detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v v₁ y x) =
      ((bump y * bump fun w : InfinitePlace E ↦ fromRows (B w) 0) •
          ((∏ w : InfinitePlace E, star (B w).det ^ (naturalWeight w * 2)) * sliceScale)) •
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁ := by
  by_cases hσ : bump y = 0
  · simp [detWeightedMovedBoxProd, hσ]
  rw [detWeightedMovedBoxProd, map_smul, ← mul_apply_eq_comp, ← map_mul, hx hσ]
  simp [hg hσ, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `h` be a point of `GInf E (t' ⊕ᵥ s)`, the unitary group for the signs `t' ⊕ᵥ s` at the
infinite places. Let `u`, `q` be points of `GInf E t'` and `GInf E s`. All three are completed by
`1` at the finite places to adelic points, and `G.sum` is the block sum of `u` and `q`. At each
infinite place `w`, the adelic matrix `(diag(u, q) * h)⁻¹ * fromRows B 0` has component
`h⁻¹ * fromRows 1 0 * u⁻¹ * B`. -/
lemma atRealPlace_inv_sum_mul_fromRows {t' : b → ℤˣ} (u : GInf E t') (q : GInf E s)
    (h : GInf E (t' ⊕ᵥ s)) (B : Matrix b b (𝔸 E)) (w : InfinitePlace E) :
    atRealPlace (G.adeleMatrix ((G.sum ((u, 1), q, 1)).1 * h, 1)⁻¹ * fromRows (m₂ := n) B 0) w =
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        ((↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B w) := by
  rw [← Matrix.mul_assoc]
  ext
  -- `↓`: expand the products into sums of entries before the factors are rewritten.
  simp [G.sum, ↓mul_apply, Prod.fst_sum, U.sum, blockGL, Matrix.one_apply]

/-- The Gram matrix of the frame `fromRows 1 0` of the first summand, for the form with signs
`t' ⊕ᵥ s`, is the form with signs `t'`. -/
lemma gram_signMatrix_fromRows_one_zero (t' : b → ℤˣ) (s : n → ℤˣ) :
    (fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ))ᴴ * signMatrix (t' ⊕ᵥ s) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) = signMatrix t' := by
  simp [← signMatrix_sum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

omit [CMType E] [WeilData E] in
private lemma gram_inverseStandardFrame {t' : b → ℤˣ}
    (h : GInf E (t' ⊕ᵥ s)) (w : InfinitePlace E) :
    (inverseStandardFrame h w)ᴴ * signMatrix (t' ⊕ᵥ s) * inverseStandardFrame h w =
      signMatrix t' := by
  unfold inverseStandardFrame
  rw [U.gram_invariant, gram_signMatrix_fromRows_one_zero]

omit [WeilData E] in
private lemma HasSmoothGramInverseAndFrameTransport.inv_gram_inverseStandardFrame
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    (h : GInf E (t' ⊕ᵥ s)) (w : InfinitePlace E) :
    let x := inverseStandardFrame h w
    gramInverse (xᴴ * signMatrix (t' ⊕ᵥ s) * x) =
      (xᴴ * signMatrix (t' ⊕ᵥ s) * x)⁻¹ := by
  dsimp only
  rw [gram_inverseStandardFrame, ← gram_signMatrix_fromRows_one_zero t' s, hW.inv_gram_base]

/-- The upper block of the frame moved back by the unitary for its projection. -/
def wittFrameCoefficient
    {t' : b → ℤˣ} (gramInverse : Matrix b b ℂ → Matrix b b ℂ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (x : Matrix (b ⊕ n) b ℂ) : Matrix b b ℂ :=
  ((↑(k (projectStandardFrame (t' := t') (s := s) gramInverse x))⁻¹ :
    Matrix (b ⊕ n) (b ⊕ n) ℂ) * x).toRows₁

omit [WeilData E] in
/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`HasSmoothGramInverseAndFrameTransport`): for each member `z` of a family of frames where the bump function `bump` is nonzero,
`gramInverse` inverts the Gram matrix of `z` and `z` lies in the span of `k z * x₀`, with `k z` unitary. Let
`y w = projectStandardFrame gramInverse (x w)` be the projection of `x₀` to the span of the frame `x w`, with `gramInverse`
in the place of the inverse Gram matrix. If `bump y ≠ 0`, then `x w = k (y w) * x₀ * c` for a matrix
`c` that carries the form with signs `t'` to the Gram matrix of `x w`. -/
lemma HasSmoothGramInverseAndFrameTransport.wittFrameCoefficient_spec
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    {x : InfinitePlace E → Matrix (b ⊕ n) b ℂ}
    (hx : bump (projectStandardFrame (t' := t') (s := s) gramInverse ∘ x) ≠ 0) (w : InfinitePlace E) :
    let c := wittFrameCoefficient gramInverse k (x w);
      (k (projectStandardFrame (t' := t') (s := s) gramInverse (x w)) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c = x w ∧
      cᴴ * signMatrix t' * c = (x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w := by
  have h_det := (congrArg Matrix.det (gram_signMatrix_fromRows_one_zero t' s)).trans_ne
    (IsHermitianInvolution.det_ne_zero _)
  have hc := hW.span_mul_eq h_det _ hx w
  let c := wittSpanCoefficient (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0)
    (projectStandardFrame (t' := t') (s := s) gramInverse (x w)) (k (projectStandardFrame (t' := t') (s := s) gramInverse (x w)))
  let A := gramInverse ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) *
    ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0)
  let g := k (projectStandardFrame (t' := t') (s := s) gramInverse (x w))
  have h := mul_mul_inv_eq_and_gram_eq g (A := A) hc (hW.det_gram_ne_zero _ hx w)
  have h_coeff : c * A⁻¹ = wittFrameCoefficient gramInverse k (x w) := by
    have h_moved := congrArg (fun y : Matrix (b ⊕ n) b ℂ ↦
      ((↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * y).toRows₁) h.1
    simpa [wittFrameCoefficient, g, ← Matrix.mul_assoc, fromRows_mul] using h_moved
  dsimp only
  rw [← gram_signMatrix_fromRows_one_zero t' s, ← h_coeff]
  exact h

omit [WeilData E] in
private lemma HasSmoothGramInverseAndFrameTransport.wittFrameCoefficient_inverseStandardFrame
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    (h : GInf E (t' ⊕ᵥ s)) (hσ : realFramePeriodWeight gramInverse bump h ≠ 0)
    (w : InfinitePlace E) :
    let x := inverseStandardFrame h w
    let g := k (projectStandardFrame (t' := t') (s := s) gramInverse x)
    let c := inverseUnitaryCompositeTopLeftBlock (h w) g
    (g : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c = x ∧
      cᴴ * signMatrix t' * c = signMatrix t' := by
  let x := inverseStandardFrame h w
  let g := k (projectStandardFrame (t' := t') (s := s) gramInverse x)
  -- The upper block of g⁻¹ * (h⁻¹ * [I; 0]) is the top-left block of g⁻¹ * h⁻¹.
  have h_block : wittFrameCoefficient gramInverse k x = inverseUnitaryCompositeTopLeftBlock (h w) g :=
    (congrArg Matrix.toRows₁ (Matrix.mul_assoc (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ)
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ)
      (fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)))).symm
  dsimp only
  rw [← h_block]
  exact (hW.wittFrameCoefficient_spec (x := inverseStandardFrame h) hσ w).imp_right
    (·.trans (gram_inverseStandardFrame h w))

omit [WeilData E] in
/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`HasSmoothGramInverseAndFrameTransport`); in particular `gramInverse` inverts the Gram matrix of `x₀` and the bump function `bump` is `1`
at the constant family `x₀`. For `h` near `1` in `GInf`, the product of the unitary groups of the
form over the infinite places, `bump` does not vanish at the family of projections `projectStandardFrame gramInverse`
of `x₀` to the spans of the frames `(h w)⁻¹ * x₀`, formed with `gramInverse` in the place of the inverse Gram
matrix. -/
lemma HasSmoothGramInverseAndFrameTransport.eventually_bump_frameProjection_ne_zero
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump) :
    ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, realFramePeriodWeight gramInverse bump h ≠ 0 := by
  have γ_smooth : ContDiff ℝ ∞ gramInverse := hW.contDiff_inv
  have σ_smooth : ContDiff ℝ ∞ bump := hW.contDiff_bump
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  have proj_base : projectStandardFrame (t' := t') (s := s) gramInverse x₀ = x₀ := by
    change x₀ * (gramInverse (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀) * (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀)) = x₀
    rw [hW.inv_gram_base, gram_signMatrix_fromRows_one_zero]
    simp [IsHermitianInvolution.det_ne_zero]
  refine (Continuous.tendsto (by fun_prop [realFramePeriodWeight, projectStandardFrame, inverseStandardFrame]) 1).eventually_ne ?_
  simp [realFramePeriodWeight, inverseStandardFrame, comp_def, x₀, proj_base, hW.bump_base]

/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` (`HasSmoothGramInverseAndFrameTransport`): for frames `y`
where the bump function `bump` is nonzero, `y` lies in the span of `k y * x₀` with `k y` unitary, and
`gramInverse` inverts the Gram matrix of `y`; `projectStandardFrame gramInverse x` is the projection of `x₀` to the span of
`x`, formed with `gramInverse`. Let `D` be an adapted Witt decomposition of the Hermitian space `X` as `W₁`
plus `card b` hyperbolic planes, let `W₁` have rank `2 halfRank` and split off a hyperbolic plane by `D₁`,
let `V'` have rank `card b`, and let `𝔠` be a tame character of weight `μ`, with automorphic
character `ν = 𝔠.character`. Let `v₁` be a Schwartz vector (all moments finite). Suppose that the
slice of `Φ` at `x` is `detWeightedMovedBoxProd` at `x` and `y = projectStandardFrame gramInverse ∘ x`, namely
`(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * μ w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`inverseUnitaryTranslateFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (halfRank - μ w)` on the unitary group of
`t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`, and that the slice of `Λ` at `x` is
`bump (x, 0) * ‖∏ w, det (x w) ^ (halfRank + μ w)‖ ^ 2 * sliceScale` times `v`. Then `IsPeriodIdentity` holds: for each
`h` at infinity there is `p` in `U V' × U W₁` such that for all invertible `B` the theta functional
of the slice of `Φ` at `(p h)⁻¹ (B, 0)`, moved by `p h` and integrated over the adelic quotient of
`U W₁`, is `ρ h * I₀ / (ν(z / z̄) |z| ^ halfRank)` times the theta functional of the slice of `Λ` at `B`.
Here `z` is the idele with infinite part `det B` and finite part 1, `ρ h` is `bump` at the projections
of `x₀` to the spans of `(h w)⁻¹ * x₀`, and the period `I₀` is the value at `1` of the theta
integral `ramifiedThetaIntegral` over `U W₁` with real part `v₁` and, at the ramified places of `𝔠`, the
function `stdColDatum`. -/
lemma HasSmoothGramInverseAndFrameTransport.isPeriodIdentity {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') {halfRank : ℕ}
    (hj : Fintype.card n = 2 * halfRank) {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) {sliceScale : ℂ} {v : PairFock E s t'}
    {v₁ : PairFock E s s} (hv₁ : IsSchwartzVector v₁) {Φ : PairFock E r (t' ⊕ᵥ s)}
    {Λ : PairFock E r t'}
    (hΦ : ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ = detWeightedMovedBoxProd bump k halfRank μ sliceScale v v₁
      (projectStandardFrame (t' := t') (s := s) gramInverse ∘ atRealPlace x) (atRealPlace x))
    (hΛ : ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
      ((bump (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
        ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ (halfRank + μ w)‖ ^ 2) • sliceScale) • v) :
    IsPeriodIdentity X D V' 𝔠 Φ Λ
      (realFramePeriodWeight gramInverse bump)
      (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1) := by
  -- Fix `h` and let `y` be these projections. If `bump y ≠ 0`, then `h * k y` keeps the span of `x₀`,
  -- so it is block diagonal. Its blocks give a point at which the moved slice of `Φ` is a multiple
  -- of the product vector of `v` and `v₁`.
  intro h
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x₁ := inverseStandardFrame h
  have γ_inv := hW.inv_gram_inverseStandardFrame h
  let y : InfinitePlace E → Matrix (b ⊕ n) b ℂ := projectStandardFrame (t' := t') (s := s) gramInverse ∘ x₁
  obtain ⟨u, q, huq⟩ : ∃ (u : GInf E t') (q : GInf E s), bump y ≠ 0 → ∀ w : InfinitePlace E,
      (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * (u w : Matrix b b ℂ) = x₁ w ∧
        U.sum (signMatrix_sum t' s) (u w, (q w)⁻¹) * h w * k (y w) = 1 := by
    by_cases hσ : bump y = 0
    · simp [hσ]
    have hframe (w : InfinitePlace E) : ∃ c : Matrix b b ℂ,
        (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * c = x₁ w ∧
          cᴴ * signMatrix t' * c = signMatrix t' :=
      ⟨inverseUnitaryCompositeTopLeftBlock (h w) (k (y w)),
        hW.wittFrameCoefficient_inverseStandardFrame h hσ w⟩
    exact ⟨unitaryFrameFirst h (k ∘ y) hframe, unitaryFrameComplement h (k ∘ y) hframe,
      fun _ ↦ unitaryFrameBlocks_recover_frame_and_composite h (k ∘ y) hframe⟩
  refine ⟨(u, q⁻¹), fun B β f x g y' ↦ ?_⟩
  -- The slice of `Φ` is read at `A = h⁻¹ x₀ u⁻¹ B`, which spans the same space as `x₁ = h⁻¹ x₀`.
  let C (w : InfinitePlace E) : GL b ℂ := (u⁻¹ w).val * B.map (evalInf w)
  have C_val (w : InfinitePlace E) :
      (C w).val = (↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B.val w := rfl
  let p : GInf E (t' ⊕ᵥ s) := (fun w ↦ U.sum (signMatrix_sum t' s) (u w, q⁻¹ w)) * h
  have re_A : atRealPlace (G.adeleMatrix (p, 1)⁻¹ * fromRows (m₂ := n) B.val 0) =
      fun w ↦ x₁ w * (C w).val := funext (atRealPlace_inv_sum_mul_fromRows u q⁻¹ h B.val)
  -- The group elements cancel, the moved frame is `(B, 0)`, and the period splits off `v₁`.
  have cancel (hσ : bump y ≠ 0) : p * (k ∘ y) = 1 := funext fun w ↦ (huq hσ w).2
  have moved_frame (hσ : bump y ≠ 0) : inverseUnitaryTranslateFrame k y (fun w ↦ x₁ w * (C w).val) =
      fun w ↦ fromRows (atRealPlace B.val w) 0 :=
    funext fun w ↦ by simp [inverseUnitaryTranslateFrame, C_val, ← (huq hσ w).1, Matrix.mul_assoc, x₀]
  have weight_eq : rankTwistInverseWeight (Fintype.card n) (fun w ↦ (μ w : ℤ)) =
      fun w ↦ (halfRank : ℤ) - μ w := by
    funext w
    simp [rankTwistInverseWeight, hj]
  rw [hΦ, hΛ, re_A, detWeightedMovedBoxProd_projectStandardFrame_mul k hW.inv_gram halfRank μ sliceScale v v₁ x₁ C γ_inv,
    weight_eq, realPairWeil_exchangeSection halfRank μ sliceScale v v₁ cancel moved_frame]
  simp only [map_smul, smul_eq_mul, integral_const_mul, thetaOnRealData_boxProd_eq_mul]
  -- The factor of `v₁` integrates to a theta integral that does not depend on `g`.
  rw [← equalRankRamifiedThetaIntegral_isConstant D₁ 𝔠 (Dvd.intro halfRank hj.symm) hv₁ g]
  simp only [thetaIntegral, ← infiniteDet_apply, y, x₁, realFramePeriodWeight,
    prod_conj_pow_eq_norm_div 𝔠 halfRank, hj,
    real_smul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  push_cast
  ring

omit [WeilData E] in
open scoped Pointwise in
/-- The cutoff period weight of a Witt bump is integrable and invariant under left block sums.
On its support the real part has a representative in the image of the support of the bump
under the inverse Witt unitary, and the finite part has a representative in `stdLevel`. -/
lemma HasSmoothGramInverseAndFrameTransport.integrable_and_invariant_periodWeight
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → USign (t' ⊕ᵥ s)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump) :
    Integrable (finiteLevelPeriodWeight (realFramePeriodWeight (t' := t') (s := s) gramInverse bump))
      (cosetMeasure volume (volume.prod volume) G.sum) ∧
      ∀ a : G E t' × G E s, ∀ g,
        finiteLevelPeriodWeight (realFramePeriodWeight gramInverse bump) (G.sum a * g) =
          finiteLevelPeriodWeight (realFramePeriodWeight gramInverse bump) g := by
  classical
  let ρ : GInf E (t' ⊕ᵥ s) → ℝ := realFramePeriodWeight gramInverse bump
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x (h : GInf E (t' ⊕ᵥ s)) := inverseStandardFrame h
  let y (h : GInf E (t' ⊕ᵥ s)) := projectStandardFrame (t' := t') (s := s) gramInverse ∘ x h
  let rep (v : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : GInf E (t' ⊕ᵥ s) :=
    fun w ↦ (k (v w))⁻¹
  let K : Set (Gf E (b ⊕ n)) := stdLevel E (b ⊕ n)
  let S (g : Gf E (b ⊕ n)) := ∃ u : Gf E b × Gf E n, U.blockSumOne u * g ∈ K
  have hρ (h : GInf E (t' ⊕ᵥ s)) : ρ h = bump (y h) := rfl
  have h_cut (g : G E (t' ⊕ᵥ s)) :
      finiteLevelPeriodWeight ρ g = if S g.2 then (ρ g.1 : ℂ) else 0 :=
    finiteLevelPeriodWeight_apply ρ g
  have h_k : Continuous k :=
    (U.isClosedEmbedding_coe IsHermitianInvolution.isUnit).continuous_iff.2
      hW.contDiff_unitary.continuous
  have h_rep : Continuous rep := continuous_pi fun w ↦ (h_k.comp (continuous_apply w)).inv
  let C := (rep '' tsupport bump) ×ˢ K
  have hC : IsCompact C :=
    (hW.hasCompactSupport_bump.image h_rep).prod isCompact_stdLevel
  have hS : IsOpen {g | S g} := by
    have h_union : {g | S g} = ⋃ u : Gf E b × Gf E n, (U.blockSumOne u * ·) ⁻¹' K := by
      ext g
      simp [S]
    rw [h_union]
    exact isOpen_iUnion fun _ ↦ isOpen_stdLevel.preimage (continuous_const.mul continuous_id)
  have h_ρ_cont : Continuous ρ := by
    have hγ := hW.contDiff_inv.continuous
    have hσ := hW.contDiff_bump.continuous
    have hρ_fun : ρ = bump ∘ y := rfl
    rw [hρ_fun]
    apply hσ.comp
    dsimp only [y, x, Function.comp_def]
    fun_prop [projectStandardFrame, inverseStandardFrame]
  have h_meas : Measurable (finiteLevelPeriodWeight ρ) := by
    rw [funext h_cut]
    exact ((Complex.continuous_ofReal.comp (h_ρ_cont.comp continuous_fst)).measurable).ite
      (hS.measurableSet.preimage measurable_snd) measurable_const
  obtain ⟨M, hM⟩ :=
    hW.contDiff_bump.continuous.bounded_above_of_compact_support hW.hasCompactSupport_bump
  refine ⟨integrable_cosetMeasure_of_support_subset volume (volume.prod volume)
    G.isClosedEmbedding_sum hC h_meas (M := M) ?_ ?_, ?_⟩
  · intro g
    rw [h_cut, hρ]
    split
    · simpa using hM (y g.1)
    · simpa only [norm_zero] using (norm_nonneg _).trans (hM (y g.1))
  · intro g hg
    have hg' : finiteLevelPeriodWeight ρ g ≠ 0 := hg
    rw [h_cut, hρ] at hg'
    by_cases hs : S g.2
    · simp only [ite_eq_left hs, Complex.ofReal_ne_zero] at hg'
      obtain ⟨v, hv⟩ := hs
      have h_frame (w : InfinitePlace E) : ∃ c : Matrix b b ℂ,
          (k (y g.1 w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * c = x g.1 w ∧
          cᴴ * signMatrix t' * c = signMatrix t' :=
        ⟨inverseUnitaryCompositeTopLeftBlock (g.1 w) (k (y g.1 w)),
          hW.wittFrameCoefficient_inverseStandardFrame g.1 hg' w⟩
      let u := unitaryFrameFirst g.1 (k ∘ y g.1) h_frame
      let q := unitaryFrameComplement g.1 (k ∘ y g.1) h_frame
      let a : G E t' × G E s := ((u, v.1), (q⁻¹, v.2))
      have h_left : (G.sum a * g).1 = rep (y g.1) := by
        funext w
        exact eq_inv_of_mul_eq_one_left
          (unitaryFrameBlocks_recover_frame_and_composite g.1 (k ∘ y g.1) h_frame w).2
      have h_right : (G.sum a * g).2 ∈ K := hv
      refine Set.mem_mul.2 ⟨(G.sum a)⁻¹, ⟨a⁻¹, map_inv _ _⟩, G.sum a * g, ?_, by simp⟩
      refine ⟨?_, h_right⟩
      rw [h_left]
      exact Set.mem_image_of_mem rep (subset_tsupport _ hg')
    · simp [ite_eq_right hs] at hg'
  · intro a g
    have hreal : ρ (G.sum a * g).1 = ρ g.1 := by
      rw [hρ, hρ]
      congr 1
      funext w
      have h_shift : x (G.sum a * g).1 w = x g.1 w * (↑(a.1.1⁻¹ w) : Matrix b b ℂ) := by
        have h_block : (G.sum a).1 w = U.sum (signMatrix_sum t' s) (a.1.1 w, a.2.1 w) := rfl
        have h_inv : (G.sum a * g).1⁻¹ w = g.1⁻¹ w *
            U.sum (signMatrix_sum t' s) (a.1.1⁻¹ w, a.2.1⁻¹ w) := by
          simp only [Prod.fst_mul, Pi.inv_apply, Pi.mul_apply, _root_.mul_inv_rev, h_block,
            ← map_inv, Prod.inv_mk]
        dsimp only [x, inverseStandardFrame]
        rw [h_inv]
        simp [U.sum, blockGL, Matrix.mul_assoc, fromBlocks_mul_fromRows, fromRows_mul]
      have h_inverse (h : GInf E (t' ⊕ᵥ s)) :
          gramInverse ((x h w)ᴴ * signMatrix (t' ⊕ᵥ s) * x h w) =
            ((x h w)ᴴ * signMatrix (t' ⊕ᵥ s) * x h w)⁻¹ :=
        hW.inv_gram_inverseStandardFrame h w
      simp only [y, Function.comp_apply, projectStandardFrame, h_inverse]
      rw [h_shift]
      exact mul_gram_inv_mul_of_isUnit_det _ _ x₀
        ((Matrix.isUnit_iff_isUnit_det _).mp (a.1.1⁻¹ w).val.isUnit)
    exact finiteLevelPeriodWeight_sum_mul_eq ρ a g hreal

/-- At the infinite places, restrict the frame bump to the first block and weight it
by the squared determinant powers with exponent `halfRank + μ(w).toNat`. -/
noncomputable def standardExchangeSliceDensity
    (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ) (μ : InfinitePlace E → ℤ) :
    (InfinitePlace E × b × b → ℂ) → ℝ :=
  frameBumpDensity bump (fun w ↦ Fintype.card n / 2 + (μ w).toNat) ∘ placeMatrices E b b

/-- The small-rank section for a Witt bump has the normalized weighted bump as its slice density. -/
noncomputable def standardExchangeLowerSection (D : X.Splitting W₁ b) [IsBaseAdapted D]
    {t' : b → ℤˣ} (V' : Space E b t') (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (μ : InfinitePlace E → ℤ) (v : PairFock E s t') : PairFock E r t' :=
  normalizedRealSection D V' (standardExchangeSliceDensity bump μ) v

/-- The large-rank section for the same density uses the unitary that moves the Witt frame. -/
noncomputable def standardExchangeUpperSection (D : X.Splitting W₁ b) [IsBaseAdapted D]
    {t' : b → ℤˣ} (V' : Space E b t')
    (gramInverse : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix (b ⊕ n) b ℂ → USign (t' ⊕ᵥ s))
    (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (μ : InfinitePlace E → ℤ) (v : PairFock E s t') (v₁ : PairFock E s s) : PairFock E r (t' ⊕ᵥ s) :=
  let τ := standardExchangeSliceDensity bump μ
  exchangeSliceSection D V' bump k (projectStandardFrame (t' := t') (s := s) gramInverse)
    (Fintype.card n / 2)
    (Int.toNat ∘ μ) (vacuumSliceIntegralDivBumpMass D V' τ) v v₁

/-- The lower section recovers `v` at the opposite zero slice. Both sections are Schwartz and
satisfy the standard exchange with the real frame weight of the same Witt bump. -/
theorem HasSmoothGramInverseAndFrameTransport.standardExchangeAt_spec {t' : b → ℤˣ}
    {gramInverse : Matrix b b ℂ → Matrix b b ℂ} {k : Matrix (b ⊕ n) b ℂ → USign (t' ⊕ᵥ s)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : HasSmoothGramInverseAndFrameTransport (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁]
    (V' : Space E b t') (e : b ⊕ b ⊕ n ≃ m) (hn : 2 ∣ Fintype.card n) (μ : InfinitePlace E → ℤ)
    {v : PairFock E s t'} {v₁ : PairFock E s s} (hv : IsSchwartzVector v)
    (hv₁ : IsSchwartzVector v₁) :
    realSlice D.symm V' 0 (standardExchangeLowerSection D V' bump μ v) = v ∧
      IsSchwartzVector (standardExchangeUpperSection D V' gramInverse k bump μ v v₁) ∧
      IsSchwartzVector (standardExchangeLowerSection D V' bump μ v) ∧
      0 < periodExchangeScale D V' (realFramePeriodWeight gramInverse bump) ∧
      ∀ 𝔠 : SplitTameChar E μ,
        let c := periodExchangeCoefficient D V' 𝔠 e (realFramePeriodWeight gramInverse bump)
          (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1)
        (periodExchangeScale D V' (realFramePeriodWeight gramInverse bump))⁻¹ ^ 2 * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (targetRankSubHalfCommonRank (Fintype.card m) (Fintype.card (b ⊕ n))) *
            normalizedEqualRankPeriod W₁ 𝔠 v₁ ∧
        StandardExchangeAt X (V'.sum W₁) V' 𝔠 e
          (standardExchangeUpperSection D V' gramInverse k bump μ v v₁)
          (standardExchangeLowerSection D V' bump μ v) c := by
  -- A smooth unitary `k y` moves the span of `x₀ = fromRows 1 0` onto that of a nearby frame `y`.
  -- The vectors have bump functions as slices, the one for `V' ⊕ W₁` twisted by `k`, and
  -- `norm_sq_and_standardExchangeAt_of_periodIdentity` compares periods.
  let halfRank := Fintype.card n / 2
  have hj : Fintype.card n = 2 * halfRank := (Nat.mul_div_cancel' hn).symm
  let z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ := projectStandardFrame (t' := t') (s := s) gramInverse
  have γ_smooth : ContDiff ℝ ∞ gramInverse := hW.contDiff_inv
  have z_smooth : ContDiff ℝ ∞ z := by fun_prop [projectStandardFrame]
  -- The real Weil action uses integral weights. The polynomial powers in the bump use
  -- natural exponents. Here the positive weight of each split tame character justifies the lift.
  let naturalWeight : InfinitePlace E → ℕ := Int.toNat ∘ μ
  let τ := frameBumpDensity bump (fun w ↦ halfRank + naturalWeight w) ∘ placeMatrices E b b
  let sliceScale := vacuumSliceIntegralDivBumpMass D V' τ
  let Λ := normalizedRealSection D V' τ v
  obtain ⟨hΛ, Λ_zero, Λ_slice⟩ :=
    normalizedFrameBump_schwartz_and_realSlice D V' (fun w ↦ halfRank + naturalWeight w)
      hW.contDiff_bump hW.hasCompactSupport_bump hW.bump_nonneg hW.bump_base hv
  let Φ := exchangeSliceSection D V' bump k z halfRank naturalWeight sliceScale v v₁
  obtain ⟨hΦ, Φ_slice⟩ := exchangeSliceSection_spec D V' hW.contDiff_bump
    hW.hasCompactSupport_bump hW.contDiff_unitary z_smooth halfRank naturalWeight sliceScale hv hv₁
  change ∀ x, realSlice D (V'.sum W₁) x Φ = _ at Φ_slice
  -- Where the slice of `Φ` is nonzero, the frame is `k x₀ c`, and `c` represents its Gram matrix.
  have h_vanish : SlicesVanishOutside D (V'.sum W₁) t' Φ := fun x hx w ↦ by
    have hσ : bump (z ∘ atRealPlace x) ≠ 0 := fun h₀ ↦ hx (by simp [Φ_slice, detWeightedMovedBoxProd, h₀])
    exact ⟨wittFrameCoefficient gramInverse k (atRealPlace x w), (hW.wittFrameCoefficient_spec hσ w).2.trans (gram_atRealPlace _ w)⟩
  let ρ : GInf E (t' ⊕ᵥ s) → ℝ := realFramePeriodWeight gramInverse bump
  have h_period (𝔠 : SplitTameChar E μ) :
      IsPeriodIdentity X D V' 𝔠 Φ Λ ρ (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1)
        1) := by
    lift μ to InfinitePlace E → ℕ using fun w ↦ (𝔠.weight_pos w).le
    exact hW.isPeriodIdentity D D₁ V' hj 𝔠 hv₁ Φ_slice Λ_slice
  obtain ⟨hρ_int, hρ_inv⟩ := hW.integrable_and_invariant_periodWeight
  exact ⟨Λ_zero, hΦ, hΛ,
    norm_sq_and_standardExchangeAt_of_periodIdentity X D D₁ V' _ hn (fun _ ↦ hW.bump_nonneg _)
    hW.eventually_bump_frameProjection_ne_zero hρ_int hρ_inv hΦ hΛ h_period (.inl h_vanish)⟩

end Exchange
