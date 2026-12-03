module

public import Foundations.LinearAlgebra.General.LinearAlgebra.ComplexUnitaryMatrices
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import KeyTheorems.Exchange.TopOfTower.SmoothMatrixInverse

/-!
# Smooth Witt data near a nondegenerate frame

## Relation to the literature

Source: undetermined. A smooth local form of Witt's theorem for spans; no reference is recorded
here.
-/

open Analysis FormalSeries MatrixAlgebra

@[expose] public section

open Exchange

namespace Exchange

open Matrix Complex ContDiff Filter Norms.Elementwise IsHermitianInvolution U

variable {m b : Type} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]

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

/-- If `y = g * x₀ * c`, applying the Gram left inverse
`(x₀ᴴ * J * x₀)⁻¹ * x₀ᴴ * J` to `g⁻¹ * y` recovers `c`. -/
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
frames. The inverse is exact at the base frame and at every frame in a family on which the bump
is nonzero. On that nonzero set each frame lies in the span of the transported base frame.
The former name `IsWittBump` referred to the bump that restricts this Witt construction. -/
structure HasSmoothGramInverseAndFrameTransport {ι : Type*} [Fintype ι] (J : Matrix m m ℂ) (x₀ : Matrix m b ℂ)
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

/-- Near a frame `x₀` with invertible Gram matrix for Hermitian `J`, use the cutoff inverse
based at `x₀ᴴ * J * x₀`. A smooth Witt family `k` and a bump `σ` make that inverse exact
on the nonzero set of `σ`, where the frames lie in the span of `k y * x₀`. -/
lemma exists_contDiff_witt_and_bump {ι : Type*} [Fintype ι] {J : Matrix m m ℂ} (hJ : Jᴴ = J)
    {x₀ : Matrix m b ℂ} (hdet : (x₀ᴴ * J * x₀).det ≠ 0) :
    ∃ (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ),
      HasSmoothGramInverseAndFrameTransport J x₀ (smoothMatrixInverse (x₀ᴴ * J * x₀)) k σ := by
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
  refine ⟨k, σ, γ_smooth, γ_inv.eq_of_nhds, k_smooth, σ_smooth, σ_cpt,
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

end Exchange
