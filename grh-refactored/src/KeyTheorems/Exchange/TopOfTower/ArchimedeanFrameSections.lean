module

public import KeyTheorems.Exchange.SiegelWeil.SingularForms.CentreCoefficients
public import KeyTheorems.Exchange.TopOfTower.SmoothWittData
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.MixedModel.FockSections
public import KeyTheorems.Exchange.Weil.LineSlices.Slices
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanNormalizedSections
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Archimedean sections on unitary frames

Unitary translations of a frame define the determinant-weighted Fock sections,
their real slices, and the period weight attached to the frame.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil FormalSeries

@[expose] public section

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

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

end Exchange
