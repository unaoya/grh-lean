module

public import New.Determinant.Exchange.LargeTriple

/-!
# Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`

Construction of the real data for the exchange identity
between the theta integrals of the pairs `(X, V' ⊕ W₁)` and `(X, V')`, where `X` splits over `W₁`.

* `New.Exchange.normalizedRealSection_spec`: a Schwartz Fock vector whose slices are a
  bump function times `realWeil 1 v`, scaled so that its slice at 0 for the opposite splitting is
  `v`.
* `New.Exchange.exists_contDiff_witt`: a local form of Witt's theorem for spans: frames near a
  nondegenerate frame `x` lie in the span of a unitary image of `x` that depends smoothly on them.
* `New.Exchange.exists_standardExchangeAt_sum_of_realSlice`: two vectors, one with a prescribed slice at
  zero, and a real weight that gives the coefficient of the standard exchange.

Notions from other files:
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ with dual isotropic frames l, k and
  an isometric embedding i of V₀; `New.Space.Splitting.symm` exchanges k and l. It is adapted
  (`New.Exchange.IsBaseAdapted`) if the frames are orthonormal at the infinite places and integral
  at the finite ones.
* `New.PairFock E s t`: the Fock space of matrices whose `(i, j)` coordinate has the sign
  `t i * s j`, repeated at every infinite place. These signs are `New.homSigns s t`, and repeating
  them at every place is `New.realSigns`.
* `New.realPairWeil γ γ'`: the Weil representation on this Fock space, restricted to a pair of
  unitary groups at the infinite places, twisted by the powers of the determinants with exponents
  `γ` on the second and `-γ'` on the first.
* `New.Exchange.IsSchwartzVector`: all moments of the Fock vector are finite.
* `New.Exchange.realSlice`: the slice of a vector in the mixed Schrödinger–Fock model of an adapted
  splitting.
* `New.Exchange.StandardExchangeAt`: the theta integrals on standard row and column data, with
  a specified coefficient.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work. See
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

@[expose] public section

namespace New.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

/-- The quotient of the integrated vacuum slice by the mass of the bump. -/
noncomputable def realSliceScale (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) : ℂ :=
  (∫ x, (isAdapted_homSource D V').mixedModel.slice x Fock.vacVector 0 ∂normalizedVolume _) /
    (∫ x, τ x ∂normalizedVolume _ : ℝ)

/-- The Fock section with scalar density equal to the normalized bump. -/
noncomputable def normalizedRealSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (v : PairFock E s t') :
    PairFock E r t' :=
  (isAdapted_homSource D V').mixedModel.sliceSection (fun x ↦ τ x • realSliceScale D V' τ)
    (fun _ ↦ 1) v

/-- The normalized section has the prescribed slices and recovers the input at the opposite zero term. -/
lemma normalizedRealSection_spec (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    {v : fockSpace (realSigns E (homSigns s t'))} (hv : IsSchwartzVector v)
    (hsupp : HasCompactSupport τ) (hτ₀ : 0 ≤ τ) (y : InfinitePlace E × a × b → ℂ) (hy : τ y ≠ 0) :
    let sliceScale := realSliceScale D V' τ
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
  let sliceScale := realSliceScale D V' τ
  let Λ := normalizedRealSection D V' τ v
  have hκ : ∫ x, 𝓜.slice x Fock.vacVector 0 ∂normalizedVolume _ =
      (∫ x, τ x ∂normalizedVolume _ : ℝ) * sliceScale :=
    (mul_div_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')).symm
  obtain ⟨hΛ, hslice⟩ := 𝓜.sliceSection_spec (hτ.smul_const sliceScale) hsupp.smul_right
    (u := fun _ ↦ 1) contDiff_const hv
  change ∀ x, 𝓜.slice x Λ = _ at hslice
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

/-- Lift a vector along the opposite splitting using the standard smooth bump. -/
noncomputable def realZeroSection (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') (v : PairFock E s t') : PairFock E r t' :=
  normalizedRealSection A.symm V' ExistsContDiffBumpBase.u v

/-- The lift is Schwartz and its value at zero is the given vector. -/
lemma realZeroSection_spec (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    IsSchwartzVector (realZeroSection A V' v) ∧ realSlice A V' 0 (realZeroSection A V' v) = v := by
  -- Prescribe the slices along `A.symm`, with the standard smooth bump function. The splitting
  -- opposite to `A.symm` is `A` by definition.
  let τ : (InfinitePlace E × a × b → ℂ) → ℝ := ExistsContDiffBumpBase.u
  have hτ_zero : τ 0 ≠ 0 := (ExistsContDiffBumpBase.u_support _).ge (by simp)
  obtain ⟨hw, hw_zero, -⟩ := normalizedRealSection_spec A.symm V' τ
    (ExistsContDiffBumpBase.u_smooth _) hv (ExistsContDiffBumpBase.u_compact_support _)
    ExistsContDiffBumpBase.u_nonneg 0 hτ_zero
  exact ⟨hw, hw_zero⟩

/-- A smooth local form of Witt's theorem, for spans. Let `J` be Hermitian and `x` a frame
(a matrix of column vectors) with invertible Gram matrix `xᴴ * J * x`. There are elements `k y` of
the unitary group `U J`, indexed by all frames `y`, such that the matrix of `k y` is a smooth
function of `y` and, for `y` near `x`, the columns of `y` are linear combinations of those of
`k y * x`. -/
theorem exists_contDiff_witt {J : Matrix m m ℂ} (hJ : Jᴴ = J) {x : Matrix m b ℂ}
    (hdet : (xᴴ * J * x).det ≠ 0) :
    ∃ k : Matrix m b ℂ → U J,
      ContDiff ℝ ∞ (fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)) ∧
      ∀ᶠ y : Matrix m b ℂ in nhds x, ∃ c : Matrix b b ℂ, (k y : Matrix m m ℂ) * x * c = y := by
  -- `L a` lies in the Lie algebra of `U J`, and `a - L a` keeps the span of `x`. The map
  -- `T a = exp (L a) * (a - L a)` has derivative the identity at `1`, so it has a local inverse
  -- `A`; apply `A` to a matrix `z y` near `1` with `z y * x = y`.
  let w : Matrix b m ℂ := (xᴴ * J * x)⁻¹ * xᴴ
  have hw (y : Matrix m b ℂ) : y * w * J * x = y := by
    rw [Matrix.mul_assoc] at hdet
    simp [w, hdet, Matrix.mul_assoc]
  let L (a : Matrix m m ℂ) : Matrix m m ℂ := (a * x * w - x * w * aᴴ) * J
  have hL (a : Matrix m m ℂ) : L a ∈ unitaryLie J := by
    simp [unitaryLie, L, w, hJ, conjTranspose_nonsing_inv, Matrix.mul_assoc, sub_mul, mul_sub]
  have hL_span (a : Matrix m m ℂ) : (a - L a) * x = x * (w * aᴴ * J * x) := by
    simp only [L, Matrix.sub_mul, hw, _root_.sub_sub_cancel, Matrix.mul_assoc x]
  let T (a : Matrix m m ℂ) : Matrix m m ℂ := NormedSpace.exp (L a) * (a - L a)
  have hL₁ : L 1 = 0 := by simp [L]
  have hT₁ : T 1 = 1 := by simp [T, hL₁]
  have hT' : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap 1 := by
    obtain ⟨L', hL'⟩ := (by fun_prop : ContDiff ℝ 1 L).differentiable_one 1
    open Norms.L2Operator in
      -- The product rule gives `(id - L') + L'`.
      refine ((HasFDerivAt.comp 1 (by simpa [hL₁] using hasFDerivAt_exp_zero) hL').fun_mul'
        ((hasFDerivAt_id 1).fun_sub hL')).congr_fderiv ?_
      simp only [hL₁, NormedSpace.exp_zero, sub_zero, id, one_smul, MulOpposite.op_one]
      exact sub_add_cancel _ L'
  obtain ⟨A, hA, hTA⟩ : ∃ A, ContDiff ℝ ∞ A ∧ ∀ᶠ z in nhds 1, T (A z) = z := by
    have hT : ContDiffAt ℝ ω T 1 := by fun_prop
    have h_inverse := hT.to_localInverse hT' (by simp)
    obtain ⟨r, hr, h_ball⟩ := Metric.mem_nhds_iff.1 (h_inverse.eventually (by simp))
    let bump : ContDiffBump (T 1) :=
      ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
    obtain ⟨hA, h_eq⟩ := smoothCutoff_spec bump _
      (Metric.closedBall_subset_ball (half_lt_self hr) |>.trans h_ball)
    rw [← hT₁]
    exact ⟨_, hA, (h_eq.fun_comp T).trans (HasStrictFDerivAt.eventually_right_inverse _)⟩
  let z (y : Matrix m b ℂ) : Matrix m m ℂ := 1 - (x - y) * w * J
  have hz : Tendsto z (nhds x) (nhds 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp [z])
  refine ⟨fun y ↦ expU ⟨L (A (z y)), hL _⟩, by fun_prop,
    (hz.eventually hTA).mono fun y hy ↦ ⟨w * (A (z y))ᴴ * J * x, ?_⟩⟩
  calc NormedSpace.exp (L (A (z y))) * x * (w * (A (z y))ᴴ * J * x)
    _ = T (A (z y)) * x := by rw [Matrix.mul_assoc, ← hL_span, ← Matrix.mul_assoc]
    _ = z y * x := by rw [hy]
    _ = y := by simp [z, Matrix.sub_mul, hw]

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

/-- The cutoff starts below one third of the base determinant's squared norm and is one
above two thirds of that squared norm. -/
noncomputable def matrixInverseCutoffArg (A₀ A : Matrix b b ℂ) : ℝ :=
  3 * Complex.normSq A.det / Complex.normSq A₀.det - 1

/-- The inverse multiplied by a smooth cutoff that vanishes around singular matrices. -/
noncomputable def smoothMatrixInverse (A₀ A : Matrix b b ℂ) : Matrix b b ℂ :=
  Real.smoothTransition (matrixInverseCutoffArg A₀ A) • A⁻¹

/-- The cutoff makes inversion smooth globally and leaves it unchanged near the base matrix. -/
lemma smoothMatrixInverse_spec {A₀ : Matrix b b ℂ} (hdet : A₀.det ≠ 0) :
    ContDiff ℝ ∞ (smoothMatrixInverse A₀) ∧
      smoothMatrixInverse A₀ =ᶠ[nhds A₀] fun A : Matrix b b ℂ ↦ A⁻¹ := by
  have det_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det) := by
    simp only [det_apply]
    fun_prop
  have re_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det.re) :=
    (Complex.reCLM.contDiff : ContDiff ℝ ∞ Complex.re).comp det_smooth
  have im_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det.im) :=
    (Complex.imCLM.contDiff : ContDiff ℝ ∞ Complex.im).comp det_smooth
  have normSq_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ Complex.normSq A.det) := by
    simpa only [Complex.normSq_apply] using (re_smooth.mul re_smooth).add (im_smooth.mul im_smooth)
  have arg_smooth : ContDiff ℝ ∞ (matrixInverseCutoffArg A₀) :=
    (((contDiff_const (c := (3 : ℝ))).mul normSq_smooth).div_const
      (Complex.normSq A₀.det)).sub contDiff_const
  refine ⟨contDiff_iff_contDiffAt.2 fun A ↦ ?_, ?_⟩
  · by_cases hA : A.det = 0
    · have h_neg : matrixInverseCutoffArg A₀ A < 0 := by simp [matrixInverseCutoffArg, hA]
      refine (contDiffAt_const (c := (0 : Matrix b b ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [arg_smooth.continuous.continuousAt.eventually_lt continuousAt_const h_neg]
        with B hB
      simp [smoothMatrixInverse, Real.smoothTransition.zero_of_nonpos hB.le]
    · have adjugate_smooth : ContDiffAt ℝ ∞ (fun B : Matrix b b ℂ ↦ B.adjugate) A := by
        refine contDiffAt_pi.2 fun i : b ↦ contDiffAt_pi.2 fun j : b ↦ ?_
        simp only [adjugate_apply, det_apply, updateRow_apply, prod_ite]
        fun_prop
      have h_inv : ContDiffAt ℝ ∞ (fun B : Matrix b b ℂ ↦ B⁻¹) A := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact (det_smooth.contDiffAt.inv hA).smul adjugate_smooth
      exact (Real.smoothTransition.contDiff.comp arg_smooth).contDiffAt.smul h_inv
  · have h_base : 1 < matrixInverseCutoffArg A₀ A₀ := by
      unfold matrixInverseCutoffArg
      rw [mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hdet).ne']
      norm_num
    filter_upwards [continuousAt_const.eventually_lt arg_smooth.continuous.continuousAt h_base]
      with B hB
    simp [smoothMatrixInverse, Real.smoothTransition.one_of_one_le hB.le]

/-- If `x * A` has an invertible Gram matrix for `J` and equals `g * x₀ * c` with `g` in the unitary
group `U J`, then `x` has the same form `g * x₀ * c'`, and `c'` carries the Gram matrix of `x₀` to
that of `x`. -/
lemma mul_mul_inv_eq_and_gram_eq {J : Matrix m m ℂ} (g : U J) {x₀ x : Matrix m b ℂ}
    {A c : Matrix b b ℂ}
    (hc : (g : Matrix m m ℂ) * x₀ * c = x * A) (hdet : ((x * A)ᴴ * J * (x * A)).det ≠ 0) :
    (g : Matrix m m ℂ) * x₀ * (c * A⁻¹) = x ∧
      (c * A⁻¹)ᴴ * (x₀ᴴ * J * x₀) * (c * A⁻¹) = xᴴ * J * x := by
  rw [gram_mul, det_mul] at hdet
  have hx : (g : Matrix m m ℂ) * x₀ * (c * A⁻¹) = x := by
    simp [← Matrix.mul_assoc, hc, right_ne_zero_of_mul hdet]
  exact ⟨hx, by conv_rhs => rw [← hx, gram_mul, U.gram_invariant]⟩

/-- Apply the Gram left inverse of the base frame after moving the vector back by `g`. -/
noncomputable def wittSpanCoefficient (J : Matrix m m ℂ) (x₀ y : Matrix m b ℂ) (g : U J) : Matrix b b ℂ :=
  (x₀ᴴ * J * x₀)⁻¹ * (x₀ᴴ * J * ((↑g⁻¹ : Matrix m m ℂ) * y))

/-- The Gram left inverse recovers any coefficient that represents the moved frame. -/
lemma wittSpanCoefficient_spec (J : Matrix m m ℂ) (x₀ y : Matrix m b ℂ) (g : U J)
    (h_det : (x₀ᴴ * J * x₀).det ≠ 0) {c : Matrix b b ℂ}
    (h : (g : Matrix m m ℂ) * x₀ * c = y) :
    wittSpanCoefficient J x₀ y g = c := by
  unfold wittSpanCoefficient
  rw [← h]
  have h_inv : (↑g⁻¹ : Matrix m m ℂ) * ((g : Matrix m m ℂ) * x₀ * c) = x₀ * c := by
    simp [← Matrix.mul_assoc]
  rw [h_inv, ← Matrix.mul_assoc (x₀ᴴ * J), nonsing_inv_mul_cancel_left _ _ h_det.isUnit]

/-- Smooth data for Witt's theorem near a frame `x₀`, for a form `J`: a function `γ` on square
matrices, unitary elements `k y` indexed by frames `y`, and a bump function `σ` on families of
frames. For each member `y` of a family at which `σ` does not vanish, `γ` inverts the Gram matrix of
`y` and `y` lies in the span of `k y * x₀`. -/
structure IsWittBump {ι : Type*} [Fintype ι] (J : Matrix m m ℂ) (x₀ : Matrix m b ℂ)
    (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ) :
    Prop where
  /-- `γ` is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ γ
  /-- `γ` inverts the Gram matrix of `x₀`. -/
  inv_gram_base : γ (x₀ᴴ * J * x₀) = (x₀ᴴ * J * x₀)⁻¹
  /-- The matrix of `k y` is a smooth function of `y`. -/
  contDiff_unitary : ContDiff ℝ ∞ fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)
  /-- `σ` is smooth. -/
  contDiff_bump : ContDiff ℝ ∞ σ
  /-- `σ` has compact support. -/
  hasCompactSupport_bump : HasCompactSupport σ
  /-- `σ` is nonnegative. -/
  bump_nonneg : ∀ x : ι → Matrix m b ℂ, 0 ≤ σ x
  /-- `σ` is `1` at the constant family `x₀`. -/
  bump_base : σ (fun _ : ι ↦ x₀) = 1
  /-- Where `σ` does not vanish, `wittSpanCoefficient` expresses the frame in the span. -/
  span_mul_eq (_ : (x₀ᴴ * J * x₀).det ≠ 0)
      (x : ι → Matrix m b ℂ) (_ : σ x ≠ 0) (i : ι) :
    (k (x i) : Matrix m m ℂ) * x₀ * wittSpanCoefficient J x₀ (x i) (k (x i)) = x i
  /-- Where `σ` does not vanish, `γ` inverts the Gram matrix of each frame. -/
  inv_gram : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι,
    γ ((x i)ᴴ * J * x i) = ((x i)ᴴ * J * x i)⁻¹
  /-- Where `σ` does not vanish, the Gram matrix of each frame is invertible. -/
  det_gram_ne_zero : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι, ((x i)ᴴ * J * x i).det ≠ 0

/-- For `J` Hermitian and a frame `x₀` with invertible Gram matrix there are a smooth function `γ`,
elements `k y` of `U J` depending smoothly on the frame `y` and a bump function `σ`, equal to 1 at
the constant family `x₀`, such that for each member `y` of a family where `σ` is nonzero `γ` inverts
the invertible Gram matrix of `y` and `y` lies in the span of `k y * x₀` (`IsWittBump`). -/
lemma exists_contDiff_witt_and_bump {ι : Type*} [Fintype ι] {J : Matrix m m ℂ} (hJ : Jᴴ = J)
    {x₀ : Matrix m b ℂ} (hdet : (x₀ᴴ * J * x₀).det ≠ 0) :
    ∃ (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ),
      IsWittBump J x₀ γ k σ := by
  let γ := smoothMatrixInverse (x₀ᴴ * J * x₀)
  obtain ⟨γ_smooth, γ_inv⟩ := smoothMatrixInverse_spec hdet
  obtain ⟨k, k_smooth, span_near⟩ := exists_contDiff_witt hJ hdet
  have gram_near : ∀ᶠ y : Matrix m b ℂ in nhds x₀,
      γ (yᴴ * J * y) = (yᴴ * J * y)⁻¹ ∧ (yᴴ * J * y).det ≠ 0 :=
    Continuous.tendsto (f := fun y : Matrix m b ℂ ↦ yᴴ * J * y) (by fun_prop) x₀
      (γ_inv.and (ContinuousAt.eventually_ne (by fun_prop) hdet))
  obtain ⟨σ, σ_supp, σ_cpt, σ_smooth, σ_range, σ_one⟩ :=
    exists_contDiff_tsupport_subset
      (nhds_pi.le (eventually_pi fun _ : ι ↦ span_near.and gram_near))
  have near (x : ι → Matrix m b ℂ) (hx : σ x ≠ 0) (i : ι) :
      (∃ c : Matrix b b ℂ, (k (x i) : Matrix m m ℂ) * x₀ * c = x i) ∧
        γ ((x i)ᴴ * J * x i) = ((x i)ᴴ * J * x i)⁻¹ ∧ ((x i)ᴴ * J * x i).det ≠ 0 :=
    σ_supp (subset_closure hx) i
  simp only [forall_and] at near
  obtain ⟨span_supp, inv_supp, det_supp⟩ := near
  refine ⟨γ, k, σ, γ_smooth, γ_inv.eq_of_nhds, k_smooth, σ_smooth, σ_cpt,
    fun x ↦ (σ_range ⟨x, rfl⟩).1, σ_one, fun h_det x hx i ↦ ?_, inv_supp, det_supp⟩
  obtain ⟨c, hc⟩ := span_supp x hx i
  rwa [wittSpanCoefficient_spec J x₀ (x i) (k (x i)) h_det hc]

omit [DecidableEq m] in
/-- The `J`-orthogonal projection `x * (xᴴ * J * x)⁻¹ * xᴴ * J * x₀` of `x₀` to the span of a frame
`x` does not change when `x` is multiplied on the right by an invertible matrix. -/
lemma mul_gram_inv_mul_of_isUnit_det (J : Matrix m m ℂ) (x x₀ : Matrix m b ℂ) {C : Matrix b b ℂ}
    (hC : IsUnit C.det) :
    x * C * (((x * C)ᴴ * J * (x * C))⁻¹ * ((x * C)ᴴ * J * x₀)) =
      x * ((xᴴ * J * x)⁻¹ * (xᴴ * J * x₀)) := by
  have hC' : IsUnit Cᴴ.det := by simpa using hC
  rw [gram_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hC,
    nonsing_inv_mul_cancel_left _ _ hC']

/-- Read the bottom-right block after moving the first frame back to its standard position. -/
def frameComplementMatrix {t' : b → ℤˣ}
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
lemma frameComplementMatrix_spec {t' : b → ℤˣ}
    {g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {u : U (signMatrix t' : Matrix b b ℂ)}
    (h_frame : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (u : Matrix b b ℂ) =
      (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    (frameComplementMatrix g k u)ᴴ * signMatrix s * frameComplementMatrix g k u = signMatrix s ∧
      fromBlocks (1 : Matrix b b ℂ) 0 0 (frameComplementMatrix g k u) =
        (g * k * U.sum (signMatrix_sum t' s) (u, 1)).val.val := by
  obtain ⟨q, hq⟩ := exists_frameComplement h_frame
  have hq_matrix : fromBlocks (1 : Matrix b b ℂ) 0 0 (q : Matrix n n ℂ) =
      (g * k * U.sum (signMatrix_sum t' s) (u, 1)).val.val :=
    congrArg (fun v ↦ v.val.val) hq
  have hq_block : (q : Matrix n n ℂ) = frameComplementMatrix g k u := by
    simpa only [Matrix.toBlocks_fromBlocks₂₂, frameComplementMatrix] using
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
first summand to the span of the frame `x`, orthogonal for the form with signs `t' ⊕ᵥ s`. -/
def frameProjection {t' : b → ℤˣ} (gramInverse : Matrix b b ℂ → Matrix b b ℂ) (x : Matrix (b ⊕ n) b ℂ) :
    Matrix (b ⊕ n) b ℂ :=
  x * (gramInverse (xᴴ * signMatrix (t' ⊕ᵥ s) * x) * (xᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0))

/-- The family `x` of frames moved by the inverses of the unitary elements `k (y v)`. -/
def unitaryMovedFrame {t' : b → ℤˣ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : InfinitePlace E → Matrix (b ⊕ n) b ℂ :=
  fun v : InfinitePlace E ↦ (↑(k (y v))⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x v

/-- For families `y`, `x` of frames, one for each infinite place `w`, unitary elements `k y` indexed
by frames, a constant `sliceScale` and vectors `v`, `v₁` in the Fock spaces `PairFock` of the signs `(s, t')`
and `(s, s)`, the vector `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v ⊠
v₁)`, where `x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block,
`ω` is the real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group
of `t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`. In the applications `t'` and `s` are
the signs of spaces `V'` and `W₁`, `halfRank` is half the rank of `W₁`, `naturalWeight` is the weight of a character,
and this vector is a prescribed slice for the pair `(X, V' ⊕ W₁)`. -/
noncomputable def exchangeSection {t' : b → ℤˣ}
    (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : PairFock E s (t' ⊕ᵥ s) :=
  ((bump y * bump (unitaryMovedFrame k y x)) •
      ((∏ w : InfinitePlace E, (unitaryMovedFrame k y x w).toRows₁ᴴ.det ^ (naturalWeight w * 2)) * sliceScale)) •
    realPairWeil (fun w : InfinitePlace E ↦ (halfRank : ℤ) - naturalWeight w) 0 (1, k ∘ y)
      (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

/-- Restrict the bump to the embedded frame and weight it by the squared determinant powers. -/
noncomputable def frameBumpDensity (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (N : InfinitePlace E → ℕ) (x : InfinitePlace E → Matrix b b ℂ) : ℝ :=
  bump (fun w ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * x w) * ‖∏ w, (x w).det ^ N w‖ ^ 2

/-- Slices of the normalized section for the weighted frame bump. -/
lemma normalizedFrameBump_schwartz_and_realSlice (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (N : InfinitePlace E → ℕ)
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} (hσ : ContDiff ℝ ∞ bump)
    (hσ_cpt : HasCompactSupport bump) (hσ₀ : ∀ x : InfinitePlace E → Matrix (b ⊕ n) b ℂ, 0 ≤ bump x)
    (hσ₁ : bump (fun _ : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) = 1)
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    let τ := frameBumpDensity bump N ∘ placeMatrices E b b
    let sliceScale := realSliceScale D V' τ
    let Λ := normalizedRealSection D V' τ v
    IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
        ((bump (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
          ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ N w‖ ^ 2) • sliceScale) • v := by
  let C := placeMatrices E b b
  let τ (x : InfinitePlace E → Matrix b b ℂ) : ℝ :=
    bump (fun w ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * x w) * ‖∏ w, (x w).det ^ N w‖ ^ 2
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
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
    (fun _ ↦ mul_nonneg (hσ₀ _) (sq_nonneg _)) (C.symm fun _ ↦ 1) (by simp [τ, hσ₁])
  change IsSchwartzVector (normalizedRealSection D V' (τ ∘ C) v) ∧ _
  refine ⟨hΛ, hΛ₀, fun x ↦ ?_⟩
  rw [realSlice_eq_slice_placeMatrices_symm]
  exact (hΛ_slice _).trans (by
    simp only [Function.comp_apply, map_one]
    rfl)

/-- The scalar density of the exchange section, in its real frame coordinates. -/
noncomputable def exchangeSliceDensity {t' : b → ℤˣ} (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ) (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : ℂ :=
  let w := unitaryMovedFrame k (z ∘ x) x
  (bump (z ∘ x) * bump w) • ((∏ p, star (w p).toRows₁.det ^ (naturalWeight p * 2)) * sliceScale *
    ((∏ p, (k (z (x p)) : Matrix (b ⊕ n) (b ⊕ n) ℂ).det ^ halfRank) * ∏ p, star (k (z (x p)) : Matrix (b ⊕ n) (b ⊕ n) ℂ).det ^ naturalWeight p))

/-- Assemble the exchange vector from the frame density and the external product of the inputs. -/
noncomputable def exchangeSliceSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ) (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ)
    (v : PairFock E s t') (v₁ : PairFock E s s) : PairFock E r (t' ⊕ᵥ s) :=
  let C := placeMatrices E (b ⊕ n) b
  (isAdapted_homSource D (V'.sum W₁)).mixedModel.sliceSection (exchangeSliceDensity bump k z halfRank naturalWeight sliceScale ∘ C)
    (fun x ↦ pairHomInf (1, k ∘ z ∘ C x))
    (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

/-- The exchange vector is Schwartz and realizes the exchange section at every real frame. -/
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
        exchangeSection bump k halfRank naturalWeight sliceScale v v₁ (z ∘ atRealPlace x) (atRealPlace x) := by
  let C := placeMatrices E (b ⊕ n) b
  let S (y : Matrix (b ⊕ n) b ℂ) : Matrix (b ⊕ n) (b ⊕ n) ℂ := k y
  replace hk : ContDiff ℝ ∞ S := hk
  let w (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) := unitaryMovedFrame k (z ∘ x) x
  -- The scalar of the section, times the determinant factor of `realPairWeil`.
  let τ (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : ℂ := (bump (z ∘ x) * bump (w x)) •
    ((∏ p, star (w x p).toRows₁.det ^ (naturalWeight p * 2)) * sliceScale *
      ((∏ p, (S (z (x p))).det ^ halfRank) * ∏ p, star (S (z (x p))).det ^ naturalWeight p))
  have section_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) :
      exchangeSection bump k halfRank naturalWeight sliceScale v v₁ (z ∘ x) x = τ x • realWeil (pairHomInf (1, k ∘ z ∘ x))
        (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁) := by
    simp [exchangeSection, τ, w, S, realPairWeil, ← smul_assoc, -real_smul, zpow_sub₀, division_def,
      inv_eq_conj, GeneralLinearGroup.det_ne_zero, prod_mul_distrib]
  -- `τ` is `bump * bump` times a polynomial in the entries of `x` and `k (z x)` and their conjugates.
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    have w_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : w x = fun p ↦
        signMatrix (t' ⊕ᵥ s) * (S (z (x p)))ᴴ * signMatrix (t' ⊕ᵥ s) * x p :=
      funext fun p ↦ congrArg (· * x p) (U.coe_inv IsHermitianInvolution.mul_self _)
    simp [τ, w_eq, comp_def, det_apply, -real_smul, Matrix.mul_assoc]
    fun_prop
  -- On the support, `x = k y * w x` with `y = z ∘ x` and `w x` in the support of `bump`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine ((hσ_cpt.prod hσ_cpt).image_of_continuous
      (C.symm ∘ fun (p, q) v ↦ S (p v) * q v)).closure_of_subset fun x hx ↦ ?_
    have hσ_ne : bump (z ∘ C x) ≠ 0 ∧ bump (w (C x)) ≠ 0 := mul_ne_zero_iff.1 (left_ne_zero_of_smul hx)
    exact ⟨(z ∘ C x, w (C x)), closure_prod_eq.le (subset_closure hσ_ne),
      by simp [S, w, unitaryMovedFrame]⟩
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
  change realSlice D (V'.sum W₁) x ((isAdapted_homSource D (V'.sum W₁)).mixedModel.sliceSection (τ ∘ C) _ _) = _
  rw [realSlice_eq_slice_placeMatrices_symm, hΦ_slice, section_eq, Function.comp_apply,
    C.apply_symm_apply]

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v₀`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `exchangeSection bump k halfRank naturalWeight sliceScale v₀
v₁ y x` is `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v₀ ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd`. Write `frameProjection gramInverse x` for the projection of
the frame `(1, 0)` to the span of the frame `x`, with `gramInverse` in the place of the inversion of the Gram
matrix. If `gramInverse` inverts the Gram matrices of the frames on which `bump` is nonzero and of each `x w`,
then in the section with second argument `A w = x w * C w` (`C w` invertible) and first argument the
projections for `A`, these may be replaced by the projections for `x`. -/
lemma exchangeSection_frameProjection_mul {t' : b → ℤˣ}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hγ_supp : ∀ y : InfinitePlace E → Matrix (b ⊕ n) b ℂ, bump y ≠ 0 → ∀ w : InfinitePlace E,
      gramInverse ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w) = ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w)⁻¹)
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v₀ : PairFock E s t') (v₁ : PairFock E s s)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) (C : InfinitePlace E → GL b ℂ)
    (hγx : ∀ w : InfinitePlace E,
      gramInverse ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) = ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w)⁻¹) :
    exchangeSection bump k halfRank naturalWeight sliceScale v₀ v₁
        (frameProjection (t' := t') (s := s) gramInverse ∘ fun w : InfinitePlace E ↦ x w * (C w).val)
        (fun w : InfinitePlace E ↦ x w * (C w).val) =
      exchangeSection bump k halfRank naturalWeight sliceScale v₀ v₁ (frameProjection (t' := t') (s := s) gramInverse ∘ x)
        (fun w : InfinitePlace E ↦ x w * (C w).val) := by
  set A : InfinitePlace E → Matrix (b ⊕ n) b ℂ := fun w ↦ x w * (C w).val
  rcases forall_or_exists_not fun y ↦ bump (unitaryMovedFrame k y A) = 0 with hσ_zero | ⟨y, hy⟩
  · simp [exchangeSection, hσ_zero]
  -- It is enough to see that `A w` and `x w` give the same projection.
  congr 1
  funext w
  have hγA : gramInverse ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w) = ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w)⁻¹ := by
    simpa only [unitaryMovedFrame, U.gram_invariant] using hγ_supp _ hy w
  simp only [Function.comp_apply, frameProjection, hγA, hγx, A]
  exact mul_gram_inv_mul_of_isUnit_det _ (x w) _ (isUnits_det_units _)

omit [CMType E] [WeilData E] in
/-- The first block of the inverse composite is the unique coefficient taking one frame to the other. -/
def frameFirstMatrix {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) : Matrix b b ℂ :=
  ((k⁻¹ * h⁻¹).val.val * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)).toRows₁

omit [CMType E] [WeilData E] in
private lemma frameFirstMatrix_eq {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) {c : Matrix b b ℂ}
    (hc : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
      (↑h⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    frameFirstMatrix h k = c := by
  have h_left := congrArg (fun x : Matrix (b ⊕ n) b ℂ =>
    (↑k⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x) hc
  have h_block := congrArg Matrix.toRows₁ h_left
  simpa [frameFirstMatrix, ← Matrix.mul_assoc] using h_block.symm

omit [CMType E] [WeilData E] in
/-- The first unitary block is obtained from the inverse composite. -/
noncomputable def unitaryFrameFirst {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') : InfinitePlace E → U (signMatrix t' : Matrix b b ℂ) :=
  fun v ↦ U.of isUnit (frameFirstMatrix (h v) (k v)) (by
    obtain ⟨c, hc, hgram⟩ := hframe v
    rwa [frameFirstMatrix_eq (h v) (k v) hc])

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
  simpa only [unitaryFrameFirst, U.val_of_coe, frameFirstMatrix_eq (h v) (k v) hc] using hc

omit [CMType E] [WeilData E] in
/-- The second block is read after moving the first block back to the standard frame. -/
noncomputable def unitaryFrameComplement {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    InfinitePlace E → U (signMatrix s : Matrix n n ℂ) :=
  fun v ↦ U.of isUnit (frameComplementMatrix (h v) (k v) (unitaryFrameFirst h k hframe v))
    (frameComplementMatrix_spec (unitaryFrameFirst_spec h k hframe v)).1

omit [CMType E] [WeilData E] in
/-- The two computed unitary blocks recover the frame and the original unitary composite. -/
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
    Subtype.ext (Units.ext (frameComplementMatrix_spec (hu v)).2)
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
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `exchangeSection bump k halfRank naturalWeight sliceScale v
v₁ y x` is `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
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
    (hx : bump y ≠ 0 → unitaryMovedFrame k y x = fun w : InfinitePlace E ↦ fromRows (B w) 0) :
    realPairWeil (fun w : InfinitePlace E ↦ (halfRank : ℤ) - naturalWeight w) 0 (1, g)
        (exchangeSection bump k halfRank naturalWeight sliceScale v v₁ y x) =
      ((bump y * bump fun w : InfinitePlace E ↦ fromRows (B w) 0) •
          ((∏ w : InfinitePlace E, star (B w).det ^ (naturalWeight w * 2)) * sliceScale)) •
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁ := by
  by_cases hσ : bump y = 0
  · simp [exchangeSection, hσ]
  rw [exchangeSection, map_smul, ← mul_apply_eq_comp, ← map_mul, hx hσ]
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

/-- The upper block of the frame moved back by the unitary for its projection. -/
def wittFrameCoefficient
    {t' : b → ℤˣ} (gramInverse : Matrix b b ℂ → Matrix b b ℂ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (x : Matrix (b ⊕ n) b ℂ) : Matrix b b ℂ :=
  ((↑(k (frameProjection (t' := t') (s := s) gramInverse x))⁻¹ :
    Matrix (b ⊕ n) (b ⊕ n) ℂ) * x).toRows₁

omit [WeilData E] in
/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`IsWittBump`): for each member `z` of a family of frames where the bump function `bump` is nonzero,
`gramInverse` inverts the Gram matrix of `z` and `z` lies in the span of `k z * x₀`, with `k z` unitary. Let
`y w = frameProjection gramInverse (x w)` be the projection of `x₀` to the span of the frame `x w`, with `gramInverse`
in the place of the inverse Gram matrix. If `bump y ≠ 0`, then `x w = k (y w) * x₀ * c` for a matrix
`c` that carries the form with signs `t'` to the Gram matrix of `x w`. -/
lemma IsWittBump.wittFrameCoefficient_spec
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    {x : InfinitePlace E → Matrix (b ⊕ n) b ℂ}
    (hx : bump (frameProjection (t' := t') (s := s) gramInverse ∘ x) ≠ 0) (w : InfinitePlace E) :
    let c := wittFrameCoefficient gramInverse k (x w);
      (k (frameProjection (t' := t') (s := s) gramInverse (x w)) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c = x w ∧
      cᴴ * signMatrix t' * c = (x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w := by
  have h_det := (congrArg Matrix.det (gram_signMatrix_fromRows_one_zero t' s)).trans_ne
    (IsHermitianInvolution.det_ne_zero _)
  have hc := hW.span_mul_eq h_det _ hx w
  let c := wittSpanCoefficient (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0)
    (frameProjection (t' := t') (s := s) gramInverse (x w)) (k (frameProjection (t' := t') (s := s) gramInverse (x w)))
  let A := gramInverse ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) *
    ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0)
  let g := k (frameProjection (t' := t') (s := s) gramInverse (x w))
  have h := mul_mul_inv_eq_and_gram_eq g (A := A) hc (hW.det_gram_ne_zero _ hx w)
  have h_coeff : c * A⁻¹ = wittFrameCoefficient gramInverse k (x w) := by
    have h_moved := congrArg (fun y : Matrix (b ⊕ n) b ℂ ↦
      ((↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * y).toRows₁) h.1
    simpa [wittFrameCoefficient, g, ← Matrix.mul_assoc, fromRows_mul] using h_moved
  dsimp only
  rw [← gram_signMatrix_fromRows_one_zero t' s, ← h_coeff]
  exact h

omit [WeilData E] in
/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`IsWittBump`); in particular `gramInverse` inverts the Gram matrix of `x₀` and the bump function `bump` is `1`
at the constant family `x₀`. For `h` near `1` in `GInf`, the product of the unitary groups of the
form over the infinite places, `bump` does not vanish at the family of projections `frameProjection gramInverse`
of `x₀` to the spans of the frames `(h w)⁻¹ * x₀`, formed with `gramInverse` in the place of the inverse Gram
matrix. -/
lemma IsWittBump.eventually_bump_frameProjection_ne_zero
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump) :
    ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1,
      bump (frameProjection (t' := t') (s := s) gramInverse ∘ fun w : InfinitePlace E ↦
        (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)) ≠ 0 := by
  have γ_smooth : ContDiff ℝ ∞ gramInverse := hW.contDiff_inv
  have σ_smooth : ContDiff ℝ ∞ bump := hW.contDiff_bump
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  have proj_base : frameProjection (t' := t') (s := s) gramInverse x₀ = x₀ := by
    change x₀ * (gramInverse (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀) * (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀)) = x₀
    rw [hW.inv_gram_base, gram_signMatrix_fromRows_one_zero]
    simp [IsHermitianInvolution.det_ne_zero]
  refine (Continuous.tendsto (by fun_prop [frameProjection]) 1).eventually_ne ?_
  simp [comp_def, x₀, proj_base, hW.bump_base]

/-- Let `gramInverse`, `k`, `bump` be smooth Witt data near `x₀ = fromRows 1 0` (`IsWittBump`): for frames `y`
where the bump function `bump` is nonzero, `y` lies in the span of `k y * x₀` with `k y` unitary, and
`gramInverse` inverts the Gram matrix of `y`; `frameProjection gramInverse x` is the projection of `x₀` to the span of
`x`, formed with `gramInverse`. Let `D` be an adapted Witt decomposition of the Hermitian space `X` as `W₁`
plus `card b` hyperbolic planes, let `W₁` have rank `2 halfRank` and split off a hyperbolic plane by `D₁`,
let `V'` have rank `card b`, and let `𝔠` be a tame character of weight `μ`, with automorphic
character `ν = 𝔠.character`. Let `v₁` be a Schwartz vector (all moments finite). Suppose that the
slice of `Φ` at `x` is `exchangeSection` at `x` and `y = frameProjection gramInverse ∘ x`, namely
`(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * μ w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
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
lemma IsWittBump.isPeriodIdentity {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') {halfRank : ℕ}
    (hj : Fintype.card n = 2 * halfRank) {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) {sliceScale : ℂ} {v : PairFock E s t'}
    {v₁ : PairFock E s s} (hv₁ : IsSchwartzVector v₁) {Φ : PairFock E r (t' ⊕ᵥ s)}
    {Λ : PairFock E r t'}
    (hΦ : ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ = exchangeSection bump k halfRank μ sliceScale v v₁
      (frameProjection (t' := t') (s := s) gramInverse ∘ atRealPlace x) (atRealPlace x))
    (hΛ : ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
      ((bump (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
        ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ (halfRank + μ w)‖ ^ 2) • sliceScale) • v) :
    IsPeriodIdentity X D V' 𝔠 Φ Λ
      (fun h : GInf E (t' ⊕ᵥ s) ↦ bump (frameProjection (t' := t') (s := s) gramInverse ∘
        fun w : InfinitePlace E ↦ (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)))
      (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1) := by
  -- Fix `h` and let `y` be these projections. If `bump y ≠ 0`, then `h * k y` keeps the span of `x₀`,
  -- so it is block diagonal. Its blocks give a point at which the moved slice of `Φ` is a multiple
  -- of the product vector of `v` and `v₁`.
  intro h
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x₁ (w : InfinitePlace E) : Matrix (b ⊕ n) b ℂ := (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀
  have gram₁ (w : InfinitePlace E) : (x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w = signMatrix t' := by
    rw [U.gram_invariant, gram_signMatrix_fromRows_one_zero]
  have γ_inv (w : InfinitePlace E) : gramInverse ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w) =
      ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w)⁻¹ := by
    rw [gram₁, ← gram_signMatrix_fromRows_one_zero t' s, hW.inv_gram_base]
  let y : InfinitePlace E → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) gramInverse ∘ x₁
  obtain ⟨u, q, huq⟩ : ∃ (u : GInf E t') (q : GInf E s), bump y ≠ 0 → ∀ w : InfinitePlace E,
      (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * (u w : Matrix b b ℂ) = x₁ w ∧
        U.sum (signMatrix_sum t' s) (u w, (q w)⁻¹) * h w * k (y w) = 1 := by
    by_cases hσ : bump y = 0
    · simp [hσ]
    have hframe (w : InfinitePlace E) : ∃ c : Matrix b b ℂ,
        (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * c = x₁ w ∧
          cᴴ * signMatrix t' * c = signMatrix t' :=
      ⟨wittFrameCoefficient gramInverse k (x₁ w), (hW.wittFrameCoefficient_spec hσ w).imp_right (·.trans (gram₁ w))⟩
    exact ⟨unitaryFrameFirst h (k ∘ y) hframe, unitaryFrameComplement h (k ∘ y) hframe,
      fun _ ↦ unitaryFrameBlocks_recover_frame_and_composite h (k ∘ y) hframe⟩
  refine ⟨((u, 1), q⁻¹, 1), fun B β f x g y' ↦ ?_⟩
  -- The slice of `Φ` is read at `A = h⁻¹ x₀ u⁻¹ B`, which spans the same space as `x₁ = h⁻¹ x₀`.
  let C (w : InfinitePlace E) : GL b ℂ := (u⁻¹ w).val * B.map (evalInf w)
  have C_val (w : InfinitePlace E) :
      (C w).val = (↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B.val w := rfl
  let p : GInf E (t' ⊕ᵥ s) := (G.sum ((u, 1), q⁻¹, 1)).1 * h
  have re_A : atRealPlace (G.adeleMatrix (p, 1)⁻¹ * fromRows (m₂ := n) B.val 0) =
      fun w ↦ x₁ w * (C w).val := funext (atRealPlace_inv_sum_mul_fromRows u q⁻¹ h B.val)
  -- The group elements cancel, the moved frame is `(B, 0)`, and the period splits off `v₁`.
  have cancel (hσ : bump y ≠ 0) : p * (k ∘ y) = 1 := funext fun w ↦ (huq hσ w).2
  have moved_frame (hσ : bump y ≠ 0) : unitaryMovedFrame k y (fun w ↦ x₁ w * (C w).val) =
      fun w ↦ fromRows (atRealPlace B.val w) 0 :=
    funext fun w ↦ by simp [unitaryMovedFrame, C_val, ← (huq hσ w).1, Matrix.mul_assoc, x₀]
  have weight_eq : exchangeWeight (Fintype.card n) (fun w ↦ (μ w : ℤ)) =
      fun w ↦ (halfRank : ℤ) - μ w := by
    funext w
    simp [exchangeWeight, hj]
  rw [hΦ, hΛ, re_A, exchangeSection_frameProjection_mul k hW.inv_gram halfRank μ sliceScale v v₁ x₁ C γ_inv,
    weight_eq, realPairWeil_exchangeSection halfRank μ sliceScale v v₁ cancel moved_frame]
  simp only [map_smul, smul_eq_mul, integral_const_mul, thetaOnRealData_boxProd_eq_mul]
  -- The factor of `v₁` integrates to a theta integral that does not depend on `g`.
  rw [← equalRankRamifiedThetaIntegral_isConstant D₁ 𝔠 (Dvd.intro halfRank hj.symm) hv₁ g]
  simp only [thetaIntegral, ← infiniteDet_apply, y, x₁, x₀, prod_conj_pow_eq_norm_div 𝔠 halfRank, hj,
    real_smul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  push_cast
  ring

omit [WeilData E] in
open scoped Pointwise in
/-- The cutoff period weight of a Witt bump is integrable and invariant under left block sums.
On its support the real part has a representative in the image of the support of the bump
under the inverse Witt unitary, and the finite part has a representative in `stdLevel`. -/
lemma IsWittBump.integrable_and_invariant_periodWeight
    {t' : b → ℤˣ} {gramInverse : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → USign (t' ⊕ᵥ s)}
    {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) gramInverse k bump) :
    let ρ (h : GInf E (t' ⊕ᵥ s)) :=
      bump (frameProjection (t' := t') (s := s) gramInverse ∘ fun w : InfinitePlace E ↦
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) 0)
    Integrable (finiteLevelPeriodWeight ρ) (cosetMeasure volume (volume.prod volume) G.sum) ∧
      ∀ a : G E t' × G E s, ∀ g,
        finiteLevelPeriodWeight ρ (G.sum a * g) = finiteLevelPeriodWeight ρ g := by
  classical
  intro ρ
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x (h : GInf E (t' ⊕ᵥ s)) (w : InfinitePlace E) :=
    (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀
  let y (h : GInf E (t' ⊕ᵥ s)) := frameProjection (t' := t') (s := s) gramInverse ∘ x h
  let rep (v : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : GInf E (t' ⊕ᵥ s) :=
    fun w ↦ (k (v w))⁻¹
  let K : Set (Gf E (b ⊕ n)) := stdLevel E (b ⊕ n)
  let S (g : Gf E (b ⊕ n)) := ∃ u : Gf E b × Gf E n, U.blockSumOne u * g ∈ K
  have hρ (h : GInf E (t' ⊕ᵥ s)) : ρ h = bump (y h) := rfl
  have h_cut (g : G E (t' ⊕ᵥ s)) :
      finiteLevelPeriodWeight ρ g = if S g.2 then (ρ g.1 : ℂ) else 0 :=
    finiteLevelPeriodWeight_apply ρ g
  have h_gram (h : GInf E (t' ⊕ᵥ s)) (w : InfinitePlace E) :
      (x h w)ᴴ * signMatrix (t' ⊕ᵥ s) * x h w = signMatrix t' := by
    dsimp only [x, x₀]
    rw [U.gram_invariant, gram_signMatrix_fromRows_one_zero]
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
    fun_prop [frameProjection]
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
        ⟨wittFrameCoefficient gramInverse k (x g.1 w),
          (hW.wittFrameCoefficient_spec hg' w).imp_right (·.trans (h_gram g.1 w))⟩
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
    have hfin : S (G.sum a * g).2 ↔ S g.2 := by
      let v : Gf E b × Gf E n := (a.1.2, a.2.2)
      have h_snd : (G.sum a * g).2 = U.blockSumOne v * g.2 := rfl
      rw [h_snd]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u * v, by simpa only [map_mul, mul_assoc] using hu⟩
      · rintro ⟨u, hu⟩
        exact ⟨u * v⁻¹, by simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hu⟩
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
        dsimp only [x]
        rw [h_inv]
        simp [x₀, U.sum, blockGL, Matrix.mul_assoc, fromBlocks_mul_fromRows, fromRows_mul]
      have h_inverse (h : GInf E (t' ⊕ᵥ s)) :
          gramInverse ((x h w)ᴴ * signMatrix (t' ⊕ᵥ s) * x h w) =
            ((x h w)ᴴ * signMatrix (t' ⊕ᵥ s) * x h w)⁻¹ := by
        rw [h_gram, ← gram_signMatrix_fromRows_one_zero t' s, hW.inv_gram_base]
      simp only [y, Function.comp_apply, frameProjection, h_inverse]
      rw [h_shift]
      exact mul_gram_inv_mul_of_isUnit_det _ _ x₀
        ((Matrix.isUnit_iff_isUnit_det _).mp (a.1.1⁻¹ w).val.isUnit)
    rw [h_cut, h_cut, hfin, hreal]

/-- Let `D` be an adapted Witt decomposition of the Hermitian space `X` (signs `r`) as `W₁` (signs
`s`) plus `card b` hyperbolic planes, where `W₁` has even rank and an adapted splitting `D₁` along
an isotropic line, and let `V'` be a space with basis indexed by `b` and signs `t'`. Let `v` and
`v₁` be Schwartz vectors for `(W₁, V')` and `(W₁, W₁)`. Then there are vectors `Φ` for
`(X, V' ⊕ W₁)` and `Λ` for `(X, V')` with two properties. The slice `realSlice` of `Λ` at `0`, its
value at `0` in the mixed Schrödinger–Fock model of the splitting `D.symm` with the isotropic frames
exchanged, is `v`. Both vectors are Schwartz. The weight `ρ` from the real bump has positive
`periodExchangeScale D V' ρ`. For each tame character `𝔠` of weight `μ`, the coefficient `c` is
`periodExchangeCoefficient D V' 𝔠 e ρ` applied to the equal-rank period of `v₁` at `1`.
Its squared norm divided by the square of the scale is
`lValueProdInt 𝔠 (rk (V' ⊕ W₁) - rk X / 2) * normalizedEqualRankPeriod W₁ 𝔠 v₁`.
For all integral `z` the theta
integral of `Φ` and the row datum of `z` is `c` times that of `Λ` and the column datum of `z`. With
`χ` the character of `𝔠` at its ramified places, these data are `x ↦ χ⁻¹ (det)` of the matrix with
the rows of `z` and `x` ordered by `e`, and `x ↦ χ⁻¹ (det (z * x))`. -/
theorem exists_standardExchangeAt_sum_of_realSlice (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    {t' : b → ℤˣ} {W : Space E a t} (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁]
    (V' : Space E b t') (e : b ⊕ b ⊕ n ≃ m) (hn : 2 ∣ Fintype.card n) (μ : InfinitePlace E → ℤ)
    {v : PairFock E s t'} {v₁ : PairFock E s s} (hv : IsSchwartzVector v)
    (hv₁ : IsSchwartzVector v₁) :
    ∃ (Φ : PairFock E r (t' ⊕ᵥ s)) (Λ : PairFock E r t') (ρ : GInf E (t' ⊕ᵥ s) → ℝ),
      realSlice D.symm V' 0 Λ = v ∧ IsSchwartzVector Φ ∧ IsSchwartzVector Λ ∧
      0 < periodExchangeScale D V' ρ ∧
      ∀ 𝔠 : SplitTameChar E μ,
        let c := periodExchangeCoefficient D V' 𝔠 e ρ
          (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1)
        (periodExchangeScale D V' ρ)⁻¹ ^ 2 * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (exchangeIndex (Fintype.card m) (Fintype.card (b ⊕ n))) *
            normalizedEqualRankPeriod W₁ 𝔠 v₁ ∧
        StandardExchangeAt X (V'.sum W₁) V' 𝔠 e Φ Λ c := by
  -- A smooth unitary `k y` moves the span of `x₀ = fromRows 1 0` onto that of a nearby frame `y`.
  -- The vectors have bump functions as slices, the one for `V' ⊕ W₁` twisted by `k`, and
  -- `norm_sq_and_standardExchangeAt_of_periodIdentity` compares periods.
  obtain ⟨halfRank, hj⟩ : ∃ halfRank : ℕ, Fintype.card n = 2 * halfRank := exists_eq_mul_right_of_dvd hn
  obtain ⟨gramInverse, k, bump, hW⟩ := exists_contDiff_witt_and_bump (ι := InfinitePlace E)
    (J := signMatrix (t' ⊕ᵥ s)) (x₀ := fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) isHermitian
    (by simp [gram_signMatrix_fromRows_one_zero, IsHermitianInvolution.det_ne_zero])
  let z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) gramInverse
  have γ_smooth : ContDiff ℝ ∞ gramInverse := hW.contDiff_inv
  have z_smooth : ContDiff ℝ ∞ z := by fun_prop [frameProjection]
  -- The real Weil action uses integral weights. The polynomial powers in the bump use
  -- natural exponents. Here the positive weight of each split tame character justifies the lift.
  let naturalWeight : InfinitePlace E → ℕ := Int.toNat ∘ μ
  let τ := frameBumpDensity bump (fun w ↦ halfRank + naturalWeight w) ∘ placeMatrices E b b
  let sliceScale := realSliceScale D V' τ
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
    have hσ : bump (z ∘ atRealPlace x) ≠ 0 := fun h₀ ↦ hx (by simp [Φ_slice, exchangeSection, h₀])
    exact ⟨wittFrameCoefficient gramInverse k (atRealPlace x w), (hW.wittFrameCoefficient_spec hσ w).2.trans (gram_atRealPlace _ w)⟩
  let ρ (h : GInf E (t' ⊕ᵥ s)) : ℝ := bump (z ∘ fun w ↦
    (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ))
  have h_period (𝔠 : SplitTameChar E μ) :
      IsPeriodIdentity X D V' 𝔠 Φ Λ ρ (ramifiedThetaIntegral W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1)
        1) := by
    lift μ to InfinitePlace E → ℕ using fun w ↦ (𝔠.weight_pos w).le
    exact hW.isPeriodIdentity D D₁ V' hj 𝔠 hv₁ Φ_slice Λ_slice
  obtain ⟨hρ_int, hρ_inv⟩ := hW.integrable_and_invariant_periodWeight
  exact ⟨Φ, Λ, ρ, Λ_zero, hΦ, hΛ, norm_sq_and_standardExchangeAt_of_periodIdentity X D D₁ V' _ hn (fun _ ↦ hW.bump_nonneg _)
    hW.eventually_bump_frameProjection_ne_zero hρ_int hρ_inv hΦ hΛ h_period (.inl h_vanish)⟩

end New.Exchange
