module

public import KeyTheorems.Exchange.SiegelWeil.SingularForms.CentreCoefficients
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaTerms
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaData
public import KeyTheorems.Exchange.TopOfTower.ParabolicPeriodWeights
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaPeriods
public import KeyTheorems.Exchange.TopOfTower.SmoothWittData
public import KeyTheorems.Exchange.Weil.LineSlices.Slices
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanNormalizedSections
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanFrameSections
public import KeyTheorems.Exchange.TopOfTower.UnitaryFrameCoordinates
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Archimedean data for the exchange identity

The two sections associated to a Witt bump satisfy the real period identity. This gives
the coefficient and squared norm identity for standard exchange on a self-dual Gram.

See `KeyTheorems.Exchange.ExchangeIdentity` for the exchange identity and
`Lib.Adelic.Witt.IwasawaDecomposition` for its ingredients.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil ClassField DiscreteSeries FormalSeries

@[expose] public section

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange DiscreteSeries.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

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
