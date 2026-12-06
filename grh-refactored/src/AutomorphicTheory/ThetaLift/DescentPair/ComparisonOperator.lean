module

public import AutomorphicTheory.ThetaLift.DescentPair.CompressionBounds
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.General.LinearAlgebra.TightFrameOperator

/-!
# Bounds for a comparison operator built from a frame

## Relation to the literature

Source: undetermined. The proof clears the automorphism factors in the class
sum defining the pairing and applies the rank-one expansion of the operator.
At an archimedean place, the same expansion bounds the operator by the norms of the frame images.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.DescentPair

open Space LevelPlaces LevelPlaces.LevelForm Submodule

/-- The comparison operator formed from a gluing map, a stabilizer multiplier and a hook number. -/
noncomputable def comparisonOperator
    {E r n U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (G : U →ₗ[ℂ] O.FormV) (A : ℕ) (hk : ℤ) : Module.End ℂ O.FormV :=
  (A * hk ^ 2 : ℂ) • G ∘ₗ G.adjoint

/-- Pull back a comparison operator along a lift by composing with the lift and its adjoint. -/
noncomputable def pullbackComparison
    {E r n U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (Θ : U →ₗ[ℂ] O.FormV) (T : Module.End ℂ O.FormV) : Module.End ℂ U :=
  Θ.adjoint ∘ₗ T ∘ₗ Θ

/-- Orthogonality of the glued period images to the false lifts implies the
same orthogonality for the scaled comparison operator on the lift range. -/
lemma isOrthogonalToFalseLifts_smul_comp_adjoint
    {E r n S U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (u : S →ₗ[ℂ] O.FormV)
    (G : U →ₗ[ℂ] O.FormV) (period : S →ₗ[ℂ] U) (A : ℂ)
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) {c : ℂ}
    (h_adj : ∀ x, G.adjoint (u x) = c⁻¹ • period x)
    (h_period : ∀ x, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (G (period x)))
    (z : u.range) :
    O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ ((A • (G ∘ₗ G.adjoint)) z) := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1 z.2
  intro w hw hS
  rw [← hx, LinearMap.smul_apply, LinearMap.comp_apply, h_adj, map_smul, smul_smul]
  exact Submodule.smul_mem _ _ (h_period x w hw hS)

/-- If the images of a tight frame under `G` are integral both at `ι` and at its conjugate,
then the scaled composition of `G` and its adjoint preserves integrality at `ι`. The
integer `A` in the scale must be divisible by the orders of the class stabilizers. -/
lemma smul_comp_adjoint_apply_mem_integralForm {E r n U I : Type}
    [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Module.Finite ℂ U] [Fintype I]
    (O : DescentPair E r n) (G : U →ₗ[ℂ] O.FormV) (f : I → U) (A : ℕ) {κ : ℂ}
    (h_frame : ∀ x : U, ∑ i, inner ℂ (f i) x • f i = κ • x)
    (h_stabilizer : ∀ g : Gf E n,
      Nat.card (classAut stdRatPoints (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) g) ∣ A)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (h_integral : ∀ i, G (f i) ∈ IntegralForm ι)
    (h_conj : ∀ i, G (f i) ∈ IntegralForm ⟨ι.ιₚ.comp (starRingEnd ℂ)⟩)
    {φ : O.FormV} (hφ : φ ∈ IntegralForm ι) :
    (((A : ℂ) * κ) • (G ∘ₗ G.adjoint)) φ ∈ IntegralForm ι := by
  rw [MatrixAlgebra.smul_comp_adjoint_apply_eq_sum_of_tightFrame G f A h_frame]
  refine sum_mem fun i _ ↦ ?_
  have h_coeff := (G (f i)).norm_nsmul_inner_le_one φ ι h_stabilizer (h_conj i) hφ
  exact (IntegralForm ι).smul_mem ⟨_, h_coeff⟩ (h_integral i)

section Norm

open Real

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n]

/-- The conjugated pairing at `σ` satisfies Cauchy–Schwarz in the norm at `σ` on both entries. -/
lemma norm_map_innerAt_le (O : DescentPair E r n) (σ : ℂ ≃+* ℂ) (x y : O.FormV) :
    ‖σ (innerAt σ x y)‖ ≤ √(x.normSqAt σ) * √(y.normSqAt σ) := by
  have h_pair : σ (innerAt σ x y) =
      stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (σ ∘ x g) (σ ∘ y g) :=
    (congrArg σ (innerAt_eq_stdClassSum σ x y)).trans (σ.apply_symm_apply _)
  rw [h_pair]
  have h_id : ((starRingAut.trans (RingEquiv.refl ℂ)).trans starRingAut) =
      RingEquiv.refl ℂ := by
    ext z
    simp
  simpa only [h_id, RingEquiv.refl_apply, RingEquiv.coe_refl, Function.id_comp, normSqAt] using
    norm_map_stdClassSum_gramForm_le O.levelGroup (RingEquiv.refl ℂ)
      (fun g ↦ σ ∘ x g) (fun g ↦ σ ∘ y g)

/-- The squared norm of a sum is bounded by the square of the sum of the individual norms. -/
lemma normSqAt_sum_le (O : DescentPair E r n) (σ : ℂ ≃+* ℂ) {I : Type} [Fintype I]
    (f : I → O.FormV) :
    (∑ i, f i).normSqAt σ ≤ (∑ i, √((f i).normSqAt σ)) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, (σ (innerAt σ (f i) (f j))).re := by
      rw [O.normSqAt_eq_re_innerAt]
      simp only [map_sum, LinearMap.sum_apply, Complex.re_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, ∑ j, √((f i).normSqAt σ) * √((f j).normSqAt σ) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun j _ ↦
        (Complex.re_le_norm _).trans (O.norm_map_innerAt_le σ (f i) (f j))
    _ = _ := by rw [pow_two, Finset.sum_mul_sum]

variable [WeilData E]

/-- At `σ`, the operator norm of the scaled composition from a tight frame is bounded by
the stabilizer multiplier times the sum of the products of the norms of its images
at `σ` and at `conj ∘ σ ∘ conj`. -/
lemma normSqAt_smul_comp_adjoint_apply_le {U I : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [Module.Finite ℂ U] [Fintype I]
    (O : DescentPair E r n) (G : U →ₗ[ℂ] O.FormV) (f : I → U) (A : ℕ) {κ : ℂ}
    (h_frame : ∀ x : U, ∑ i, inner ℂ (f i) x • f i = κ • x)
    (σ : ℂ ≃+* ℂ) (φ : O.FormV) :
    ((((A : ℂ) * κ) • (G ∘ₗ G.adjoint)) φ).normSqAt σ ≤
      ((A : ℝ) * ∑ i, √((G (f i)).normSqAt σ) *
        √((G (f i)).normSqAt ((starRingAut.trans σ).trans starRingAut))) ^ 2 * φ.normSqAt σ := by
  let σ' := (starRingAut.trans σ).trans starRingAut
  let c (i : I) : ℂ := A • inner ℂ (G (f i)) φ
  have h_term (i : I) :
      √((c i • G (f i)).normSqAt σ) ≤
        (A : ℝ) * (√((G (f i)).normSqAt σ) * √((G (f i)).normSqAt σ')) * √(φ.normSqAt σ) := by
    rw [normSqAt_smul, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
    have h_c : ‖σ (c i)‖ ≤ (A : ℝ) * (√(φ.normSqAt σ) * √((G (f i)).normSqAt σ')) := by
      simp only [c, nsmul_eq_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_map_inner_le φ (G (f i)) σ) (Nat.cast_nonneg _)
    calc
      _ ≤ (A : ℝ) * (√(φ.normSqAt σ) * √((G (f i)).normSqAt σ')) *
          √((G (f i)).normSqAt σ) :=
        mul_le_mul_of_nonneg_right h_c (sqrt_nonneg _)
      _ = _ := by ring
  have h_sum : ∑ i, √((c i • G (f i)).normSqAt σ) ≤
      ((A : ℝ) * ∑ i, √((G (f i)).normSqAt σ) * √((G (f i)).normSqAt σ')) *
        √(φ.normSqAt σ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ h_term i
  rw [MatrixAlgebra.smul_comp_adjoint_apply_eq_sum_of_tightFrame G f A h_frame]
  calc
    _ ≤ (∑ i, √((c i • G (f i)).normSqAt σ)) ^ 2 := O.normSqAt_sum_le σ _
    _ ≤ (((A : ℝ) * ∑ i, √((G (f i)).normSqAt σ) * √((G (f i)).normSqAt σ')) *
          √(φ.normSqAt σ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _) h_sum _
    _ = _ := by rw [mul_pow, sq_sqrt (normSqAt_nonneg φ σ)]

/-- A common bound on the squared norms of the frame images gives a bound in terms of the
number of frame vectors and the stabilizer multiplier. -/
lemma normSqAt_smul_comp_adjoint_apply_le_of_frame_bound
    {U I : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [Fintype I]
    (O : DescentPair E r n) (G : U →ₗ[ℂ] O.FormV) (f : I → U) (A : ℕ) {κ : ℂ}
    (h_frame : ∀ x : U, ∑ i, inner ℂ (f i) x • f i = κ • x)
    {C : ℝ} (hC : 0 ≤ C)
    (h_image : ∀ (i : I) (τ : ℂ ≃+* ℂ), (G (f i)).normSqAt τ ≤ C)
    (σ : ℂ ≃+* ℂ) (φ : O.FormV) :
    ((((A : ℂ) * κ) • (G ∘ₗ G.adjoint)) φ).normSqAt σ ≤
      ((A : ℝ) * Fintype.card I * C) ^ 2 * φ.normSqAt σ := by
  let σ' := (starRingAut.trans σ).trans starRingAut
  have h_term (i : I) : √((G (f i)).normSqAt σ) * √((G (f i)).normSqAt σ') ≤ C := calc
    _ ≤ √C * √C :=
      mul_le_mul (sqrt_le_sqrt (h_image i σ)) (sqrt_le_sqrt (h_image i σ')) (sqrt_nonneg _) (sqrt_nonneg _)
    _ = C := mul_self_sqrt hC
  have h_sum : (A : ℝ) * ∑ i, √((G (f i)).normSqAt σ) * √((G (f i)).normSqAt σ') ≤
      (A : ℝ) * Fintype.card I * C := calc
    _ ≤ (A : ℝ) * ∑ _i : I, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_term i) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact (O.normSqAt_smul_comp_adjoint_apply_le G f A h_frame σ φ).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h_sum _) (normSqAt_nonneg φ σ))

end Norm

end ThetaLift.DescentPair
