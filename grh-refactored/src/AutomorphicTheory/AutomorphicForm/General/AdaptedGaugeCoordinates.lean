module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ProductFormula.CoordinateMinors
import NumberTheory.ProductFormula.CoordinateColength
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# Integral gauges at adapted class representatives

## Relation to the literature

Source: new.
-/

open MatrixAlgebra NumberFields ProductFormula SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm

open Matrix NumberField

/-- If the level conjugated by the gauge base point is integral above `p`, integrality
of a level-fixed form can be tested at representatives of the double cosets. -/
theorem mem_integralFormAt_iff_weylGauge_le_at_reps
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : Subgroup (Gf E n)} {φ : AlgForm (E := E) n κ e}
    (hφ : φ ∈ levelSpace (algFormRep κ e) K 1) (d : Gf E n)
    (r : StdClasses K → Gf E n)
    (hr : ∀ g : Gf E n, ∃ (c : StdClasses K) (γ : U (stdSpace E n).J) (k : K),
      g = stdEmbFin γ * r c * (k : Gf E n))
    (hK : ∀ k : K, d⁻¹ * (k : Gf E n) * d ∈ integralAbove n p) :
    φ ∈ IntegralFormAt (levelSpace (algFormRep κ e) K 1) d ↔
      ∀ c, weylGauge κ e (r c * d) (φ.val (r c)) ≤ 1 := by
  refine ⟨fun h c ↦ h.2 (r c), fun h ↦ ⟨hφ, fun g ↦ ?_⟩⟩
  obtain ⟨c, γ, k, rfl⟩ := hr g
  have h_value : φ.val (stdEmbFin γ * r c * (k : Gf E n)) =
      (stdSpace E n).weightRep κ e γ (φ.val (r c)) := by
    simpa using levelSpace_smoothFormRep_apply hφ γ (r c) k
  have h_point :
      (stdEmbFin γ * r c * (k : Gf E n)) * d = (stdEmbFin γ * (r c * d)) * (d⁻¹ * (k : Gf E n) * d) := by
    simp [mul_assoc]
  rw [h_value, h_point, weylGauge_mul_of_mem_integralAbove _ (hK k), weylGauge_embFin]
  exact h c

/-- At a level with trivial character, Weyl coordinates at representatives integral above
the prime of `ι` detect integrality at gauge base point one. -/
theorem mem_integralFormAt_one_iff_norm_values_le_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K] {φ : AlgForm (E := E) n κ e}
    (ι : PrimePadicIso) (hφ : φ ∈ levelSpace (algFormRep κ e) K 1)
    {r : StdClasses K → Gf E n}
    (hr : ∀ c, DoubleCoset.mk stdRatPoints K (r c) = c)
    (hr_int : ∀ c, r c ∈ integralAbove n (ι.prime : ℕ)) :
    (letI := ι.place; φ ∈ IntegralFormAt (levelSpace (algFormRep κ e) K 1) 1) ↔
      ∀ c i, ‖ι.iso (φ.val (r c) i)‖ ≤ 1 := by
  let : PadicPlace ι.prime := ι.place
  have hrep (g : Gf E n) : ∃ (c : StdClasses K) (γ : U (stdSpace E n).J) (k : K),
      g = stdEmbFin γ * r c * k := exists_eq_map_mul_rep_mul stdEmbFin K hr g
  have hk (k : K) : (1 : Gf E n)⁻¹ * (k : Gf E n) * 1 ∈ integralAbove n ι.prime := by
    simpa only [inv_one, one_mul, mul_one] using
      (stdLevel_le_localLevel (IsLevel.le (K := K) k.prop) : (k : Gf E n) ∈ integralAbove n ι.prime)
  rw [mem_integralFormAt_iff_weylGauge_le_at_reps hφ 1 r hrep hk]
  simp only [mul_one]
  constructor
  · intro h c i
    exact (ι.norm_place _).symm.trans_le ((weylGauge_le_one_iff _ (hr_int c)).1 (h c) i)
  · intro h c
    exact (weylGauge_le_one_iff _ (hr_int c)).2 fun i ↦ (ι.norm_place _).trans_le (h c i)

/-- The gauge at an adelic point is the norm of a vector whose image under the
Weyl action of that point is the embedded value vector. -/
lemma weylGauge_eq_norm_of_weylRep_mulVec
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (d : Gf E n) (v : WeylIndex n κ → ℂ) (u : WeylIndex n κ → ℂ_[p])
    (h : ιₚ ∘ v = weylRep κ e (fun τ ↦
      GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val) *ᵥ u) :
    weylGauge κ e d v = ‖u‖ := by
  have h_inv :
      (fun τ : InfinitePlace E ↦ GeneralLinearGroup.map
        (adeleExtension (weightEmbedding ιₚ τ)) d⁻¹.val) *
      (fun τ : InfinitePlace E ↦ GeneralLinearGroup.map
        (adeleExtension (weightEmbedding ιₚ τ)) d.val) = 1 := by
    funext τ
    simp [Pi.mul_apply]
  rw [weylGauge, h, Matrix.mulVec_mulVec, ← map_mul, h_inv, map_one, Matrix.one_mulVec]

/-- Normalized values at adapted double coset representatives give the integral
lattice at the chosen gauge base point. The conjugated level is integral above
the rational prime of the chosen embedding. -/
theorem exists_coordinateLattice_eq_integralFormAt_of_adapted_reps
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} (ι : PrimePadicIso) (d : Gf E n)
    (r : StdClasses K → Gf E n) (a : WeylIndex n κ → ℂ)
    (h_reps : ∀ g : Gf E n, ∃ (c : StdClasses K) (γ : U (stdSpace E n).J) (k : K),
      g = stdEmbFin γ * r c * k)
    (h_level : ∀ k : K, d⁻¹ * (k : Gf E n) * d ∈ integralAbove n ι.prime)
    (h_normalize : letI := ι.place
      ∀ (c : StdClasses K) (v : WeylIndex n κ → ℂ),
        weylGauge κ e (r c * d) v = ‖fun j ↦ ιₚ (a j * v j)‖) :
    let S := levelSpace (algFormRep κ e) K 1
    letI := ι.place
    ∃ c : S →ₗ[ℂ] (StdClasses K × WeylIndex n κ) → ℂ,
      coordinateLattice ι c = (IntegralFormAt S d).comap (S.subtype.restrictScalars ι.integers) := by
  let : PadicPlace ι.prime := ι.place
  let c : levelSpace (algFormRep κ e) K 1 →ₗ[ℂ] (StdClasses K × WeylIndex n κ) → ℂ :=
    { toFun φ j := a j.2 * φ.val.val (r j.1) j.2
      map_add' φ ψ := by
        funext j
        exact mul_add _ _ _
      map_smul' z φ := by
        funext j
        exact mul_left_comm _ _ _ }
  refine ⟨c, ?_⟩
  ext φ
  have h_gauge := mem_integralFormAt_iff_weylGauge_le_at_reps φ.prop d r h_reps h_level
  refine (coordinateLattice_mem_iff ι c φ).trans (Iff.trans ?_ h_gauge.symm)
  constructor
  · intro h x
    rw [h_normalize x (φ.val.val (r x))]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (ι.norm_place _).trans_le (h (x, j))
  · intro h j
    rw [← ι.norm_place]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).1
      ((h_normalize j.1 (φ.val.val (r j.1))).symm.trans_le (h j.1)) j.2

/-- At gauge base point one and trivial level character, evaluation at an integral
representative of each double coset gives the lattice of integral forms. -/
theorem exists_coordinateLattice_eq_integralFormAt_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K] (ι : PrimePadicIso) :
    let S := levelSpace (algFormRep κ e) K 1
    letI := ι.place
    ∃ c : S →ₗ[ℂ] (StdClasses K × WeylIndex n κ) → ℂ,
      coordinateLattice ι c =
        (IntegralFormAt S 1).comap (S.subtype.restrictScalars ι.integers) := by
  let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  obtain ⟨r, hr, h_int⟩ := exists_reps_integralAbove (K := K) (ι.prime : ℕ)
  refine ⟨(LinearEquiv.curry ℂ ℂ _ _).symm.toLinearMap ∘ₗ
    evalClassReps stdEmbFin ((stdSpace E n).weightRep κ e) 1 r, ?_⟩
  ext φ
  have h_values := mem_integralFormAt_one_iff_norm_values_le_one ι φ.prop hr h_int
  refine (coordinateLattice_mem_iff _ _ _).trans ?_
  exact ⟨fun h ↦ h_values.2 fun c i ↦ h (c, i), fun h j ↦ h_values.1 h j.1 j.2⟩

/-- At a free level, evaluation at integral class representatives gives
coordinates whose integral vectors map back onto the lattice of integral forms. -/
theorem exists_classCoordinates_integralFormAt_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K] (ι : PrimePadicIso)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) :
    let S := levelSpace (algFormRep κ e) K 1
    let I := StdClasses K × WeylIndex n κ
    letI := ι.place
    ∃ (ev : S ≃ₗ[ℂ] (I → ℂ)) (F : (I → ι.integers) →ₗ[ι.integers] S),
      (∀ x, ev (F x) = fun i ↦ (x i : ℂ)) ∧
      F.range = (IntegralFormAt S 1).comap (S.subtype.restrictScalars ι.integers) := by
  intro S I
  let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  obtain ⟨r, hr, h_int⟩ := exists_reps_integralAbove (K := K) (ι.prime : ℕ)
  let ev : S ≃ₗ[ℂ] (I → ℂ) :=
    freeLevelEquiv stdEmbFin ((stdSpace E n).weightRep κ e) 1 h_free hr ≪≫ₗ
      (LinearEquiv.curry ℂ ℂ _ _).symm
  let F : (I → ι.integers) →ₗ[ι.integers] S :=
    ev.symm.toLinearMap.restrictScalars _ ∘ₗ (Algebra.linearMap ι.integers ℂ).compLeft _
  have hF (x : I → ι.integers) : ev (F x) = fun i ↦ (x i : ℂ) :=
    ev.apply_symm_apply _
  have h_values (φ : S) : φ.val ∈ IntegralFormAt S 1 ↔
      ∀ i : I, ‖ι.iso (ev φ i)‖ ≤ 1 := by
    have h_norm := mem_integralFormAt_one_iff_norm_values_le_one ι φ.prop hr h_int
    exact ⟨fun h i ↦ h_norm.1 h i.1 i.2, fun h ↦ h_norm.2 fun c j ↦ h (c, j)⟩
  refine ⟨ev, F, hF, le_antisymm ?_ ?_⟩
  · rintro φ ⟨x, rfl⟩
    apply (h_values _).2
    rw [hF]
    exact fun i ↦ (ι.norm_place _).symm.trans_le (x i).2
  · intro φ hφ
    let x : I → ι.integers := fun i ↦ ⟨ev φ i, (ι.norm_place _).trans_le ((h_values φ).1 hφ i)⟩
    exact ⟨x, ev.injective (hF x)⟩

/-- Evaluation at integral representatives gives the integral lattice at base
point one after pullback to any space of forms. The lattice has colength norm one
in these coordinates. -/
theorem exists_pullback_coordinateLattice_integralFormAt_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ι : PrimePadicIso)
    (f : V →ₗ[ℂ] levelSpace (algFormRep κ e) K 1) :
    let S := levelSpace (algFormRep κ e) K 1
    letI := ι.place
    let M := ((IntegralFormAt S 1).comap (S.subtype.restrictScalars ι.integers)).comap
      (f.restrictScalars ι.integers)
    ∃ c : V →ₗ[ℂ] (StdClasses K × WeylIndex n κ) → ℂ,
      coordinateLattice ι c = M ∧ colengthNorm ι c M = 1 := by
  intro S
  let : PadicPlace ι.prime := ι.place
  obtain ⟨ev, h_ev⟩ := exists_coordinateLattice_eq_integralFormAt_one (κ := κ) (e := e) (K := K) ι
  refine ⟨ev.comp f, ?_, ?_⟩
  · rw [coordinateLattice_comp, h_ev]
  · refine colengthNorm_eq_one_of_le_coordinateLattice ι _ _ ?_
    rw [coordinateLattice_comp, h_ev]

/-- If `dual * δ = d`, the standard classes have representatives `r` with
`r c * dual` and `δ⁻¹ * (r c * d)` both integral above `p`. -/
lemma exists_integralAbove_classRepresentatives
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] (K : Subgroup (Gf E n)) {d dual δ : Gf E n}
    (h_point : dual * δ = d) :
    ∃ γ : StdClasses K → U (stdSpace E n).J,
      (∀ c, stdEmbFin (γ c) * c.out * dual ∈ integralAbove n p) ∧
      (∀ c, δ⁻¹ * (stdEmbFin (γ c) * c.out * d) ∈ integralAbove n p) := by
  classical
  subst d
  have h_adapt (c : StdClasses K) : ∃ γ : U (stdSpace E n).J,
      stdEmbFin γ * c.out * dual ∈ integralAbove n p ∧
        δ⁻¹ * (stdEmbFin γ * c.out * (dual * δ)) ∈ integralAbove n p := by
    obtain ⟨γ, h_dual, h_diagonal⟩ :=
      exists_mul_mem_integralAbove p (c.out * dual) δ⁻¹
    exact ⟨γ, by simpa only [mul_assoc] using h_dual,
      by simpa only [inv_inv, mul_assoc] using h_diagonal⟩
  choose γ h_dual h_diagonal using h_adapt
  exact ⟨γ, h_dual, h_diagonal⟩

end AutomorphicForm

end
