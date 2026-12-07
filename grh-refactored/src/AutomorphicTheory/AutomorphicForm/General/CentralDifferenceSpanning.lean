module

public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-!
# Short integral forms under central differences

At a free level the short basis spans the source. The central difference
operators preserve integrality and multiply the squared norm bound by four at each step.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups UnitaryGroups.Space Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open NumberField Matrix Finset Submodule Module Subgroup

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Let G_f = `Gf E n` be the unitary group of the form ∑ xᵢx̄ᵢ over the finite adeles of the CM
field E, and φ an algebraic form on G_f of weight (κ, e): at the infinite place τ the Young diagram
has κ τ h columns of height h, and e τ is the power of the determinant. Let φ be B-short, and let
k ∈ G_f have integral entries (`UnitaryGroups.stdLevel`). Then φ minus its right translate by k is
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
    have h_bound : weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) ≤ 4 * B := by
      linarith [h_norm σ g, h_norm σ (g * k), weylNormSq_nonneg (σ ∘ (φ.val g + φ.val (g * k)))]
    exact h_bound

/-- If a set `S` spans a vector space and an endomorphism `f` with image `W` maps `S` into `T`,
then the elements of `W` that lie in `T` span `W`. -/
private lemma span_setOf_mem_eq_top_of_eq_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {W : Submodule ℂ V} (hW : W = f.range) {S T : Set V}
    (hS : span ℂ S = ⊤) (h_maps : Set.MapsTo f S T) :
    span ℂ {φ : W | φ.val ∈ T} = ⊤ := by
  subst hW
  have h_image : span ℂ (f.rangeRestrict '' S) = ⊤ := by
    rw [span_image, hS, Submodule.map_top, LinearMap.range_rangeRestrict]
  refine eq_top_mono (span_mono ?_) h_image
  rintro _ ⟨φ, hφ, rfl⟩
  exact h_maps hφ

/-- The product of the differences between the identity and central translations on a level space. -/
def centralDifferenceProduct {K : Subgroup (Gf E n)} {T : Type*}
    (S : Finset T) (z : T → unitary (𝔸f E)) :
    Module.End ℂ (levelSpace (algFormRep κ e) K) :=
  (algFormCentralRep (J := K) (χ := 1)).asAlgebraHom (∏ t ∈ S, (1 - .of ℂ _ (z t)))

/-- Each central difference multiplies the bound on the squared conjugate norm by four. -/
theorem isIntegralAndWeylNormSqLe_centralDifferenceProduct
    {K : Subgroup (Gf E n)} {T : Type*} (S : Finset T) (z : T → unitary (𝔸f E))
    (h_int : ∀ t ∈ S, scalarFin n (z t) ∈ stdLevel E n)
    {B : ℝ} {φ : levelSpace (algFormRep κ e) K} (hφ : IsIntegralAndWeylNormSqLe B φ.val) :
    IsIntegralAndWeylNormSqLe (4 ^ #S * B) (centralDifferenceProduct S z φ).val := by
  revert h_int
  induction S using cons_induction with
  | empty =>
    intro _
    simpa [centralDifferenceProduct] using hφ
  | cons t S ht ih =>
    intro h_int
    have h_product :
        centralDifferenceProduct (κ := κ) (e := e) (K := K) (cons t S ht) z =
          (1 - algFormCentralRep (z t)) * centralDifferenceProduct S z := by
      simp [centralDifferenceProduct]
    rw [card_cons, pow_succ', mul_assoc, h_product]
    exact (ih fun u hu ↦ h_int u (mem_cons_of_mem hu)).sub_translate (h_int t (mem_cons_self _ _))

/-- The short basis at a free level gives short forms spanning the image of the
central difference product. -/
theorem span_isShort_centralDifferenceProduct_range_eq_top
    {K : Subgroup (Gf E n)} [IsLevel K] [Nonempty n] {T : Type*}
    (S : Finset T) (z : T → unitary (𝔸f E))
    (h_int : ∀ t ∈ S, scalarFin n (z t) ∈ stdLevel E n)
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    {N M : ℕ} [NeZero N] (h_diff : ↑N ∈ differentIdeal ℤ (𝓞 E))
    (h_size : Fintype.card n * Fintype.card (InfinitePlace E) +
      boxes κ (Fintype.card n) ≤ M) {B : ℝ}
    (hB : 4 ^ #S * (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    span ℂ {φ : (centralDifferenceProduct (κ := κ) (e := e) (K := K) S z).range |
      IsIntegralAndWeylNormSqLe B φ.val.val} = ⊤ := by
  have h_basis : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B / 4 ^ #S :=
    (le_div_iff₀' (by positivity)).2 hB
  have h_source := span_isShort_eq_top (κ := κ) (e := e) free h_diff h_size h_basis
  have h_maps : Set.MapsTo (centralDifferenceProduct (K := K) S z)
      {φ : levelSpace (algFormRep κ e) K | IsIntegralAndWeylNormSqLe (B / 4 ^ #S) φ.val}
      {φ : levelSpace (algFormRep κ e) K | IsIntegralAndWeylNormSqLe B φ.val} := by
    intro φ hφ
    simpa [mul_div_cancel₀] using isIntegralAndWeylNormSqLe_centralDifferenceProduct S z h_int hφ
  exact span_setOf_mem_eq_top_of_eq_range rfl h_source h_maps

end AutomorphicForm
