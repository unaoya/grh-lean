module

public import New.YoungDiagram.Weights.SourceDiagramBoxes
public import New.AutomorphicForm.General.ShortForms
public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Short spanning forms

Bounds on the ramifying operator give a short spanning family for ramified source forms.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Let G_f = `Gf E n` be the unitary group of the form ∑ xᵢx̄ᵢ over the finite adeles of the CM
field E, and φ an algebraic form on G_f of weight (κ, e): at the infinite place τ the Young diagram
has κ τ h columns of height h, and e τ is the power of the determinant. Let φ be B-short, and let
k ∈ G_f have integral entries (`New.stdLevel`). Then φ minus its right translate by k is
4B-short. -/
lemma IsIntegralAndWeylNormSqLe.sub_translate {B : ℝ} {k : Gf E n} {φ : AlgForm n κ e} (hφ : IsIntegralAndWeylNormSqLe B φ)
    (hk : k ∈ stdLevel E n) :
    IsIntegralAndWeylNormSqLe (4 * B) (φ - algFormRep κ e k φ) := by
  obtain ⟨h_int, h_norm⟩ := hφ
  refine ⟨fun p _ _ ↦ ?_, fun σ g ↦ ?_⟩
  · -- The integral forms are a module, and the gauge is unchanged under g ↦ g * k.
    have translate_int : GaugeLe 1 1 (algFormRep κ e k φ) :=
      fun g ↦ by simpa [weylGauge_mul_of_mem_integralAbove, stdLevel_le_localLevel hk] using h_int p
                   (g * k)
    have h_sub : φ - algFormRep κ e k φ ∈ IntegralFormAt (p := p) ⊤ 1 :=
      sub_mem (Submodule.mem_inf.2 ⟨mem_top, h_int p⟩)
        (Submodule.mem_inf.2 ⟨mem_top, translate_int⟩)
    exact (Submodule.mem_inf.1 h_sub).2
  · -- Parallelogram law: `‖a - b‖² = 2 ‖a‖² + 2 ‖b‖² - ‖a + b‖² ≤ 4 B`.
    have parallelogram :
        weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) + weylNormSq (σ ∘ (φ.val g + φ.val (g * k))) =
          2 * weylNormSq (σ ∘ φ.val g) + 2 * weylNormSq (σ ∘ φ.val (g * k)) := by
      simp [weylNormSq, mulVec_sub, mulVec_add]
      ring
    change weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) ≤ 4 * B
    linarith [h_norm σ g, h_norm σ (g * k), weylNormSq_nonneg (σ ∘ (φ.val g + φ.val (g * k)))]

/-- If a set `S` spans a vector space and an endomorphism `f` with image `W` maps `S` into `T`,
then the elements of `W` that lie in `T` span `W`. -/
lemma span_setOf_mem_eq_top_of_eq_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {W : Submodule ℂ V} (hW : W = f.range) {S T : Set V}
    (hS : span ℂ S = ⊤) (h_maps : Set.MapsTo f S T) :
    span ℂ {φ : W | φ.val ∈ T} = ⊤ := by
  subst hW
  have h_image : span ℂ (f.rangeRestrict '' S) = ⊤ := by
    rw [span_image, hS, Submodule.map_top, LinearMap.range_rangeRestrict]
  refine eq_top_mono (span_mono ?_) h_image
  rintro _ ⟨φ, hφ, rfl⟩
  exact h_maps hφ

namespace Data

open Representation Module Valued Subgroup

/-- If the source form `φ` is `B`-short, then `D.ramifyingOp s φ`, its image under the product of
the operators `1 - z_w` over `w ∈ s`, with `z_w = D.scalingGenerator w` acting by its scalar matrix,
is `4 ^ #s * B`-short. -/
lemma isShort_ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) {B : ℝ}
    {φ : D.SourceForm} (hφ : IsIntegralAndWeylNormSqLe B φ.val) :
    IsIntegralAndWeylNormSqLe (4 ^ #s * B) (D.ramifyingOp s φ).val := by
  induction s using cons_induction with
  | empty => simpa [ramifyingOp_empty] using hφ
  | cons w s hw ih =>
    rw [card_cons, pow_succ', mul_assoc]
    simpa [ramifyingOp_cons, coe_centralRep_apply] using
      ih.sub_translate (mem_of_le_of_mem inf_le_left
        (D.scalarFin_scalingGenerator_mem_maxCompactAt w (D.X 0)))

/-- The threshold for a short spanning family of ramified source forms. The factor `4 ^ D.f`
pays for the difference operators of the ramifying projection. -/
def shortSpanningThreshold {P : Parameters} (D : Data P) : ℝ :=
  4 ^ D.f * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
    (6 * (D.k * D.f + D.f * D.a))

/-- The source forms are spanned by the forms short at `B / 4 ^ D.f` whenever `B` covers the
short-basis threshold and the cost of the ramifying projection. -/
lemma span_isShort_eq_top {P : Parameters} (D : Data P) (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ B) :
    span ℂ {φ : D.SourceForm | IsIntegralAndWeylNormSqLe (B / 4 ^ D.f) φ.val} = ⊤ := by
  have h_boxes : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
  have h_rank : Fintype.card (D.X 0) = D.k := by rw [card_X, Data.n_apply_zero]
  refine New.span_isShort_eq_top D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal
    (Nat.add_le_add_left h_boxes _) ?_
  rw [le_div_iff₀' (by positivity)]
  simpa only [shortSpanningThreshold, h_rank] using hB

/-- The ramified source forms are spanned by forms whose values are integral at every prime and
whose conjugates have squared norm at most `B`, for every `B` covering the short-basis threshold. -/
lemma span_isShort_ramifiedSourceForm_eq_top {P : Parameters} (D : Data P) (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ B) :
    span ℂ {φ : D.RamifiedSourceForm | IsIntegralAndWeylNormSqLe B (φ : D.SourceForm).val} = ⊤ := by
  let Z : ℝ := B / 4 ^ D.f
  have h_maps : Set.MapsTo (D.ramifyingOp univ) {φ : D.SourceForm | IsIntegralAndWeylNormSqLe Z φ.val}
      {φ : D.SourceForm | IsIntegralAndWeylNormSqLe B φ.val} := by
    intro φ hφ
    simpa [Z, card_piNPlaces, mul_div_cancel₀] using D.isShort_ramifyingOp univ hφ
  exact span_setOf_mem_eq_top_of_eq_range D.ramifiedSourceForm_eq_range
    (D.span_isShort_eq_top B hB) h_maps

lemma shortSpanningThreshold_pos {P : Parameters} (D : Data P) :
    0 < D.shortSpanningThreshold := by
  have hf : 0 < D.f := Fintype.card_pos
  rw [shortSpanningThreshold, shortBasisConst, card_X, Data.n_apply_zero]
  positivity [D.k_pos, hf, (NeZero.pos D.q₁), P.d_prime.pos]

/-- The short-basis threshold is at most `exp D.errorUnit`. -/
lemma shortSpanningThreshold_le_exp_errorUnit {P : Parameters} (D : Data P) :
    D.shortSpanningThreshold ≤ D.errorUnit.exp := by
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le D.le_of_hasLogBound
  simpa [shortSpanningThreshold] using h_bound

/-- The unramified short spanning bound with the threshold rounded by `D.errorUnit`. -/
lemma span_isShort_eq_top_of_errorUnit {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsIntegralAndWeylNormSqLe (D.errorUnit.exp / 4 ^ D.f) φ.val} = ⊤ :=
  D.span_isShort_eq_top _ D.shortSpanningThreshold_le_exp_errorUnit

/-- The ramified short spanning bound with the threshold rounded by `D.errorUnit`. -/
lemma span_isShort_ramifiedSourceForm_eq_top_of_errorUnit {P : Parameters} (D : Data P) :
    span ℂ {φ : D.RamifiedSourceForm | IsIntegralAndWeylNormSqLe D.errorUnit.exp (φ : D.SourceForm).val} = ⊤ :=
  D.span_isShort_ramifiedSourceForm_eq_top _ D.shortSpanningThreshold_le_exp_errorUnit

end Data

end New

end
