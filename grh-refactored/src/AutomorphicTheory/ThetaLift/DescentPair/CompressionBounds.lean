module

public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant

/-!
# Determinant bounds for a compressed operator on level forms

If an operator preserves local integrality and its image is orthogonal to the false lifts,
a denominator for the projection to the lifts bounds the local determinant of the compression.
At an automorphism of the complex numbers, contraction of the projection bounds the determinant
from the norm bound on the uncompressed operator.

## Relation to the literature

Source: undetermined. The argument bounds the eigenvalues of the cleared compression using
integral eigenvectors and the local gauge of level forms, and bounds the complex conjugate
of the determinant using the norm of an eigenvector.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace AutomorphicForm.LevelPlaces.LevelForm

open Matrix LinearMap Submodule
open scoped ComplexOrder

/-- Multiplying a form on the space `V` of a descent pair `O` by `c` multiplies its squared norm
`normSqAt` at an automorphism `σ` of `ℂ` by `‖σ c‖ ^ 2`. -/
lemma normSqAt_smul {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (c : ℂ) (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    (c • φ).normSqAt σ = ‖σ c‖ ^ 2 * φ.normSqAt σ := by
  rw [normSqAt, normSqAt, mul_classSum]
  exact congrArg _ (funext fun g ↦ weylNormSq_comp_smul (φ g) σ c)

/-- The squared norm `φ.normSqAt σ` of a form (the weighted sum over classes of the squared norms
of the values after applying `σ`) is not negative. -/
lemma normSqAt_nonneg {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    0 ≤ φ.normSqAt σ := by
  rw [normSqAt, classSum]
  exact finsum_nonneg fun _ ↦ smul_nonneg (by positivity) (weylNormSq_nonneg _)

/-- Let `E` be a CM field with a CM type and Weil data, and `O` a descent pair over `E`: the datum
of a lift from a hermitian space `W` with basis indexed by `r` to the standard space `V` with basis
indexed by `n`. For `φ ≠ 0` in `O.FormV`, the algebraic forms on `V` of the weight and level of `O`,
the squared norm `φ.normSqAt σ` is positive at every automorphism `σ` of `ℂ`. -/
lemma normSqAt_pos {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {φ : O.FormV} (hφ : φ ≠ 0) (σ : ℂ ≃+* ℂ) :
    0 < φ.normSqAt σ := by
  obtain ⟨c, hc⟩ : ∃ c : StdClasses (levelOf O.placeAt
    (descentResidueLevel O.toLevelPlaces O.incl)),
      φ c.out ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets Quot.out_eq h)
  exact classSum_pos (c := c) (by simp)
    (weylGramOver_posDef.re_dotProduct_pos (by simpa [funext_iff] using hc : σ ∘ φ c.out ≠ 0))

end AutomorphicForm.LevelPlaces.LevelForm

namespace ThetaLift.DescentPair

open Matrix LinearMap LevelPlaces LevelPlaces.LevelForm Submodule Module

/-- A nonzero form `φ` in the space `O.FormV` of forms on `V` of a descent pair `O` over the CM
field `E` can be scaled to valuation `0` at a place `ι` (an embedding `ι.ιₚ` of `ℂ` into `ℂ_[p]`):
there is `c ≠ 0` such that `c • φ` is integral at `ι`, and `α • c • φ` is integral only if
`‖ι.ιₚ α‖ ≤ 1`. -/
lemma exists_smul_mem_integralForm_maximal {E r n : Type} [Field E]
    [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {φ : O.FormV} (hφ : φ ≠ 0) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p) :
    ∃ c : ℂ, c ≠ 0 ∧ c • φ ∈ IntegralForm ι ∧
      ∀ α : ℂ, α • c • φ ∈ IntegralForm ι → ‖ι.ιₚ α‖ ≤ 1 := by
  -- Divide by a coordinate of least valuation at representatives that are integral above `p`.
  let K : Subgroup (Gf E n) := levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)
  obtain ⟨s, hs_mk, hs_int⟩ := exists_reps_integralAbove (K := K) p
  obtain ⟨x₁, hx₁⟩ : ∃ x : StdClasses K × WeylIndex n O.columnCount, φ (s x.1) x.2 ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets hs_mk fun q ↦ funext fun i ↦ h (q, i))
  have : Nonempty (StdClasses K × WeylIndex n O.columnCount) := ⟨x₁⟩
  obtain ⟨x, h_max⟩ :=
    Finite.exists_max fun y : StdClasses K × WeylIndex n O.columnCount ↦ ‖ι.ιₚ (φ (s y.1) y.2)‖
  have hx : 0 < ‖ι.ιₚ (φ (s x.1) x.2)‖ := lt_of_lt_of_le (by simpa using hx₁) (h_max x₁)
  have hx_ne : φ (s x.1) x.2 ≠ 0 := by simpa using hx
  have h_smul (c : ℂ) (ψ : O.FormV) (g : Gf E n) : (c • ψ) g = c • ψ g := rfl
  refine ⟨(φ (s x.1) x.2)⁻¹, inv_ne_zero hx_ne, fun g ↦ ?_, fun α hα ↦ ?_⟩
  · -- Write `g = γ (s q) k` with `γ` rational and `k` in the level; the gauge is that at `s q`.
    let q : StdClasses K := DoubleCoset.mk _ _ g
    let ψ : O.FormV := (φ (s x.1) x.2)⁻¹ • φ
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ :
        ∃ γ' ∈ (stdSpace E n).Γf, ∃ k ∈ K, g = γ' * s q * k :=
      (DoubleCoset.eq ..).1 (hs_mk q)
    have h_char : ‖ι.ιₚ (O.levelChar ⟨k, hk⟩)‖ = 1 :=
      (ι.ιₚ.isOfFinOrder (LevelPlaces.isOfFinOrder_level_char _)).norm_eq_one
    have h_bound (i : WeylIndex n O.columnCount) : ‖ι.ιₚ (ψ (s q) i)‖ ≤ 1 := by
      simpa [ψ, h_smul, ← div_eq_inv_mul] using (div_le_one hx).2 (h_max (q, i))
    have h_value : ψ g =
        O.levelChar ⟨k, hk⟩ • (stdSpace E n).weightRep O.columnCount O.detExp γ (ψ (s q)) := by
      rw [hg]
      exact levelSpace_smoothFormRep_apply ψ.2 γ (s q) ⟨k, hk⟩
    calc weylGauge O.columnCount O.detExp g (ψ g)
      _ = weylGauge O.columnCount O.detExp (s q) (ψ (s q)) := by
        rw [h_value, weylGauge_smul, h_char, one_mul, hg,
          weylGauge_mul_of_mem_integralAbove _ (stdLevel_le_localLevel (levelOf_le_stdLevel hk)),
            weylGauge_embFin]
      _ ≤ 1 := (weylGauge_le_one_iff _ (hs_int q)).2 h_bound
  · simpa [h_smul, hx_ne] using (weylGauge_le_one_iff _ (hs_int x.1)).1 (hα (s x.1)) x.2

/-- If `T` preserves integral vectors in the range of `u` and sends that range to
forms orthogonal to the false lifts, an endomorphism clearing the projection bounds
the local norm of the compressed determinant. -/
lemma norm_padic_det_compressToRange_le {E r n U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (u : U →ₗ[ℂ] O.FormV) (T : End ℂ O.FormV)
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {p : ℕ} [Fact p.Prime]
    (ι : ℂ ≃+* PadicAlgCl p) {β : ℝ} {Λ : End ℂ u.range}
    (h_clears : ThetaLift.Selmer.ClearsProjectionAt ι O e₀ u.range β Λ)
    (h_integral : ∀ z : u.range, (z : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ι) →
      T z ∈ IntegralForm (PadicPlace.ofIso ι))
    (h_orthogonal : ∀ z : u.range, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (T z)) :
    ‖ι (MatrixAlgebra.compressToRange u T).det‖ ≤
      Real.exp (finrank ℂ u.range * (Fintype.card r * β)) := by
  obtain ⟨h_det, hΛ_integral⟩ := h_clears
  have h_one : ‖ι (Λ * MatrixAlgebra.compressToRange u T).det‖ ≤ 1 ^ finrank ℂ u.range := by
    refine MatrixAlgebra.norm_map_det_le_pow ι.toRingHom _ (IsAlgClosed.splits _) fun α hα ↦ ?_
    obtain ⟨z, hz⟩ := hα.exists_hasEigenvector
    -- An eigenvector can be scaled to an integral form of valuation zero.
    obtain ⟨c, -, h_int, h_least⟩ :=
      exists_smul_mem_integralForm_maximal (Subtype.coe_ne_coe.2 hz.2) (PadicPlace.ofIso ι)
    have h_image : (Λ (u.range.orthogonalProjectionOnto (T (c • z.1))) : O.FormV) ∈
        IntegralForm (PadicPlace.ofIso ι) :=
      hΛ_integral _ (h_integral (c • z) h_int) (h_orthogonal (c • z))
    have h_apply : Λ (u.range.orthogonalProjectionOnto (T z.1)) = α • z :=
      hz.apply_eq_smul
    have h_eigen : (Λ (u.range.orthogonalProjectionOnto (T (c • z.1))) : O.FormV) =
        α • c • z.1 := by
      rw [map_smul, map_smul, map_smul, h_apply, smul_comm α c]
      rfl
    rw [h_eigen] at h_image
    -- The inclusion of the algebraic closure into the completed field is isometric.
    have h_norm : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ι α)‖ ≤ 1 := h_least α h_image
    simpa using h_norm
  rw [map_mul, map_mul, norm_mul, one_pow] at h_one
  have h_mul : Real.exp (-(finrank ℂ u.range * (Fintype.card r * β))) *
      ‖ι (MatrixAlgebra.compressToRange u T).det‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_det (norm_nonneg _)).trans h_one
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h_mul

/-- At an automorphism `σ`, the determinant of the compression to the range of `u` is
bounded by `B ^ finrank ℂ u.range` when `T` increases the norm on that range by at most `B`.
The projection does not increase the norm on the images of `T`, because they are
orthogonal to the false lifts. -/
lemma norm_map_det_compressToRange_le {E r n U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (u : U →ₗ[ℂ] O.FormV) (T : End ℂ O.FormV)
    {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (h_range : u.range ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
    (h_orthogonal : ∀ z : u.range, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (T z))
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h_norm : ∀ z : u.range, (T z).normSqAt σ ≤ B ^ 2 * z.1.normSqAt σ) :
    ‖σ (MatrixAlgebra.compressToRange u T).det‖ ≤ B ^ finrank ℂ u.range := by
  refine MatrixAlgebra.norm_map_det_le_pow σ.toRingHom _ (IsAlgClosed.splits _) fun α hα ↦ ?_
  obtain ⟨z, hz⟩ := hα.exists_hasEigenvector
  have hz_pos : 0 < z.1.normSqAt σ := normSqAt_pos (Subtype.coe_ne_coe.2 hz.2) σ
  have h_proj : (u.range.starProjection (T z)).normSqAt σ ≤ (T z).normSqAt σ :=
    O.normSqAt_starProjection_le hw hw_off he h_range (h_orthogonal z) σ
  have h_eigen : u.range.starProjection (T z) = α • z.1 :=
    congrArg Subtype.val hz.apply_eq_smul
  rw [h_eigen, normSqAt_smul] at h_proj
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (h_proj.trans (h_norm z)) hz_pos) hB

end ThetaLift.DescentPair
