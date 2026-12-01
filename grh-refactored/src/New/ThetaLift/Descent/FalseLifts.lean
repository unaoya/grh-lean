module

public import Lib.LocalGL.Shintani.LabelCharacters
public import New.ThetaLift.AuxiliaryPair
public import New.NumberTheory.Fields.PadicPlaces
public import New.ThetaLift.Descent.PointForms

/-!
# False lifts and tested forms

Tested forms and the false lifts used to detect the relevant coefficients.
-/

@[expose] public section

namespace New

/-- The σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt σ` on forms on V is the restriction
of a pairing `B` of all smooth forms of the same weight, semilinear for σ⁻¹ ∘ conj ∘ σ in the first
variable, that is invariant under right translation `New.Space.formTranslation`. -/
noncomputable def DescentPair.invariantFormPairing {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (σ : ℂ ≃+* ℂ) :
    (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)
        →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
        (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp) →ₗ[ℂ] ℂ :=
  let G : (WeylIndex n O.columnCount → ℂ)
    →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
      (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ :=
    Matrix.toLinearMapₛₗ₂' ℂ _ (RingHom.id ℂ) weylGramOver
  have hG (γ : U (stdSpace E n).J) (u v : WeylIndex n O.columnCount → ℂ) :
      G ((stdSpace E n).weightRep O.columnCount O.detExp γ u)
        ((stdSpace E n).weightRep O.columnCount O.detExp γ v) =
        G u v := by
    -- After applying `σ` this is the invariance of `gramForm` on `σ`-conjugates.
    apply σ.injective
    simpa [G, Int.cast_comm, Matrix.toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum] using gramForm_map_weightRep σ γ u v
  (stdLevelIndex O.levelGroup : ℂ) • smoothPairing (κ := (O.columnCount, O.detExp)) G hG

/-- The pairing agrees with the conjugated inner product and is invariant under simultaneous
translation. -/
lemma DescentPair.invariantFormPairing_spec {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (σ : ℂ ≃+* ℂ) :
    let B := O.invariantFormPairing σ
    (∀ φ φ' : O.FormV, φ.innerAt σ φ' = B φ.toSmoothForm φ'.toSmoothForm) ∧
      ∀ (g : Gf E n) (x y : (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)),
        B ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g x)
          ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g y) = B x y := by
  -- By definition `innerAt σ` is the restriction of `smoothPairing` for the Gram form `G`, times
  -- the index of the level.
  let G : (WeylIndex n O.columnCount → ℂ)
    →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
      (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ :=
    Matrix.toLinearMapₛₗ₂' ℂ _ (RingHom.id ℂ) weylGramOver
  have hG (γ : U (stdSpace E n).J) (u v : WeylIndex n O.columnCount → ℂ) :
      G ((stdSpace E n).weightRep O.columnCount O.detExp γ u)
        ((stdSpace E n).weightRep O.columnCount O.detExp γ v) =
        G u v := by
    -- After applying `σ` this is the invariance of `gramForm` on `σ`-conjugates.
    apply σ.injective
    simpa [G, Int.cast_comm, Matrix.toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum] using gramForm_map_weightRep σ γ u v
  dsimp only [DescentPair.invariantFormPairing]
  refine ⟨fun φ φ' ↦ ?_, fun g x y ↦ by simp only [LinearMap.smul_apply, smoothPairing_formTranslation]⟩
  unfold LevelPlaces.LevelForm.innerAt
  rfl

/-- Let w ≠ w̄ be a finite place such that w and w̄ are off the level, that is, outside the places
of M and Q and their conjugates. The operator H_w(X) = `O.heckePolyOnForms` on forms on V is the
polynomial ∑ (−X)^i q^{i(i−1)/2} T_{w,i} in the Hecke operators at w, q the norm of w. Its adjoint
for the σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt` is H_{w̄}(X'), with
X' = σ⁻¹(conj(σX)).
The proof uses `invariantFormPairing`. -/
lemma LevelPlaces.LevelForm.innerAt_heckePolyOnForms {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (σ : ℂ ≃+* ℂ) (φ φ' : O.FormV) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (hw_star_off : star w ∉ O.places.conjClosure) (X : ℂ) :
    innerAt σ (O.heckePolyOnForms hw hw_off X φ) φ' =
      innerAt σ φ
        (O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X))) φ') := by
  have spec := O.invariantFormPairing_spec σ
  set B := O.invariantFormPairing σ
  obtain ⟨hB_eq, hB_inv⟩ := spec
  rw [hB_eq, hB_eq]
  exact heckePolyOp_adjoint hw B (mem_sphericalAt φ hw_off) (mem_sphericalAt φ' hw_off) hB_inv X

/-!
## False lifts, denominators of lifts and the norm bound for projections

Orthogonal complements and projections refer to the inner product `innerAt 1`.
-/

namespace DescentPair

open LinearMap Complex LevelPlaces.LevelForm Submodule IsSymmetric MonoidHom Module Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V
through the representation `New.DescentPair.formAction`. -/
noncomputable abbrev groupAlgAction (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) : End ℂ O.FormV :=
  O.formAction.asAlgebraHom e₀

/-- The false lifts for a split place `w` off the level: the forms in the image of `e₀` that are
killed by the Hecke polynomial operator `H_w`, at the value `O.liftHeckeRoot w`, and lie in `Z`. In
use `Z` is the orthogonal complement of a space of lifts, or the kernel of the descent
`O.normalizedDescent`. -/
noncomputable abbrev falseLiftsAt {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) : Submodule ℂ O.FormV :=
  (O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker ⊓ Z

/-- The form `y` on `V` is orthogonal to the false lifts `O.falseLiftsAt hw hS e₀ Z` for every split
place `w` off the level. -/
def IsOrthogonalToFalseLifts (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (y : O.FormV) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    y ∈ (O.falseLiftsAt hw hS e₀ Z)ᗮ

open scoped Classical in
/-- The form Ξ is integral above l (at every embedding ℂ → ℂ_l, all values of Ξ have gauge at
most 1: `IntegralForm`) and orthogonal to the false lifts
(`New.DescentPair.IsOrthogonalToFalseLifts`) for e₀ and Z. Here e₀ is `tupleIdem` at X − 1, that is,
the tensor product over w ∈ M of the idempotents `labelIdem` of GL_r(k_w) attached to the polynomial
X − 1; for W of rank one it is the mean over ∏_{w ∈ M} GL_1(k_w). The space Z is the kernel of the
descent `O.normalizedDescent`, the adjoint of the lift from W. -/
def IsTestForm (l : ℕ) [Fact l.Prime] (Ξ : O.FormV) : Prop :=
  (∀ j : PadicPlace l, Ξ ∈ IntegralForm j) ∧
  O.IsOrthogonalToFalseLifts (tupleIdem r fun _ : O.ChosenIndex ↦ Polynomial.X - 1)
    O.normalizedDescent.ker Ξ

/-- The projection `pr` to `Z` has denominator at most `exp β` per dimension and row at `ι`: there
is an operator `Λ` on `Z` with `log |ι (det Λ)| ≥ -dim Z * #r * β` such that, for every form `y`
that is integral at `ι` and has `O.IsOrthogonalToFalseLifts e₀ Zᗮ y`, the form `Λ (pr y)` is
integral at `ι`, and its inner product with every form that is integral at every embedding `ℂ → ℂ_ℓ`
has absolute value at most 1 at `ι`. A form is integral (`IntegralForm`) at an embedding if all its
values have gauge at most 1 there. -/
def _root_.New.Selmer.DenominatorLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z, Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ IntegralForm (PadicPlace.ofIso ι),
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ι) ∧
        ∀ y' : O.FormV, (∀ j : PadicPlace ℓ, y' ∈ IntegralForm j) →
          ‖ι (inner ℂ y' (Λ (Z.orthogonalProjectionOnto y) : O.FormV))‖ ≤ 1

omit [WeilData E] [DecidableEq n] in
/-- For g in ∏_{w ∈ M} GL_r(k_w), the number ∏_w χ_w(det g_w) is a root of unity, where
χ_w = `O.tamePart w` is the tame part at w of the character μ of `O`, a character of the residue
field k_w. -/
lemma isOfFinOrder_prod_tamePart_det (g : O.ChosenGL r) :
    IsOfFinOrder (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) :=
  (CommMonoid.torsion ℂ).prod_mem fun i _ ↦
    isOfFinOrder (O.tamePart (O.chosenPlace i)).toMonoidHom (g i).det.isUnit.isOfFinOrder

/-- Let M = `O.ChosenIndex` be the set of chosen places w of the pair, with residue fields k_w, and
ψ_w = `O.tamePart w` the tame part at w of the character μ of `O`, a character of k_w. In the
action `O.formAction` of ∏_{w ∈ M} GL_r(k_w) on forms on V, an element g acts as ∏_w ψ_w(det g_w)
times right translation by an integral element that reduces at each w in M to the matrix equal to
g_w on the indices `O.incl` and to 1 on the others, and to 1 at the places of Q. For every
automorphism σ of ℂ this action preserves the σ-conjugate pairing: ⟨gx, gy⟩_σ = ⟨x, y⟩_σ.
The proof uses `invariantFormPairing`. -/
lemma innerAt_formAction (σ : ℂ ≃+* ℂ) (g : O.ChosenGL r) (x y : O.FormV) :
    innerAt σ (O.formAction g x) (O.formAction g y) = innerAt σ x y := by
  -- `O.formAction g` is a translation `T` times a root of unity `c`.
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det
  let T : End ℂ ((stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)) :=
    (stdSpace E n).formTranslation (O.columnCount, O.detExp)
      (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))
  have h_act (z : O.FormV) : (O.formAction g z).toSmoothForm = c • T z.toSmoothForm := rfl
  have h_norm : ‖σ c‖ = 1 :=
    (isOfFinOrder σ.toMonoidHom (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one
  have h_unit : σ.symm (star (σ c)) * c = 1 := by
    apply σ.injective
    simp [conj_mul', h_norm]
  have spec := O.invariantFormPairing_spec σ
  set B := O.invariantFormPairing σ
  obtain ⟨hB_eq, hB_inv⟩ := spec
  calc innerAt σ (O.formAction g x) (O.formAction g y)
      = (σ.symm (star (σ c)) * c) • B (T x.toSmoothForm) (T y.toSmoothForm) := by
        rw [hB_eq, h_act, h_act, map_smulₛₗ₂, LinearMap.map_smul, smul_smul]
        rfl
    _ = innerAt σ x y := by rw [h_unit, one_smul, hB_inv, hB_eq]

omit [WeilData E] in
/-- An operator f on forms on V that commutes with the action `New.DescentPair.formAction` of
∏_{w ∈ M} GL_r(k_w) preserves the image of every element e₀ of the group algebra. -/
lemma range_groupAlgAction_mem_invtSubmodule {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {f : End ℂ O.FormV} (h_comm : ∀ g : O.ChosenGL r, Commute f (O.formAction g)) :
    (O.groupAlgAction e₀).range ∈ End.invtSubmodule f := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  rintro _ ⟨y, rfl⟩
  have h_apply (g : O.ChosenGL r) : f (O.formAction g y) = O.formAction g (f y) :=
    LinearMap.congr_fun (h_comm g).eq y
  -- `O.groupAlgAction e₀` is a linear combination of the `O.formAction g`.
  have h_alg : O.groupAlgAction e₀ (f y) = f (O.groupAlgAction e₀ y) := by
    simp [asAlgebraHom_eq_sum, h_apply]
  exact ⟨f y, h_alg⟩

omit [WeilData E] in
/-- The Hecke polynomial operators `New.DescentPair.heckePolyOnForms` at two split places w and u
off the level commute: H_w(X) H_u(Y) y = H_u(Y) H_w(X) y for all complex X, Y and all forms y on V.
The places may be equal or conjugate. -/
lemma heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    {u : FinPlace E} (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (X Y : ℂ) (y : O.FormV) :
    O.heckePolyOnForms hw hw_off X (O.heckePolyOnForms hu hu_off Y y) =
      O.heckePolyOnForms hu hu_off Y (O.heckePolyOnForms hw hw_off X y) := by
  -- Both sides are double sums of products of Hecke operators at `w` and `u`, which commute on
  -- `y` since it is spherical at both places.
  let π := algFormRep (n := n) O.columnCount O.detExp
  have h_comm (i j : ℕ) :
      heckeSplit π hw i (heckeSplit π hu j y.val) = heckeSplit π hu j (heckeSplit π hw i y.val) :=
    heckeSplit_comm hw hu i j (y.mem_sphericalAt hw_off) (y.mem_sphericalAt hu_off)
  have h_poly :
      heckePolyOp π hw X (heckePolyOp π hu Y y.val) =
        heckePolyOp π hu Y (heckePolyOp π hw X y.val) := by
    simp only [heckePolyOp, heckePolyEval, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul, h_comm]
    rw [Finset.sum_comm]
    simp [mul_comm]
  exact Subtype.ext h_poly

/-- A central idempotent e₀ of the group algebra of ∏_{w ∈ M} GL_r(k_w) acts on forms on V
self-adjointly for the pairing `innerAt σ`, for every σ: ⟨e₀x, y⟩_σ = ⟨x, e₀y⟩_σ. -/
lemma innerAt_groupAlgAction {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (σ : ℂ ≃+* ℂ) (x y : O.FormV) :
    innerAt σ (O.groupAlgAction e₀ x) y = innerAt σ x (O.groupAlgAction e₀ y) := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  exact he.self_adjoint O.formAction σ (innerAt σ) (O.innerAt_formAction σ) x y

/-- The adjoint Hecke operator, evaluated at the conjugate place and at the scalar conjugated
through `σ`. Extracted from the adjointness identity. -/
noncomputable def adjointHeckePolyOnForms {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) : End ℂ O.FormV :=
  O.heckePolyOnForms (star_injective.ne hw) (by simpa [Set.conjClosure, and_comm] using hw_off)
    (σ.symm (star (σ X)))

/-- The Hecke polynomial operator H_w(X) at a split place w off the level is normal for the pairing
`innerAt σ`: it has an adjoint `A'` with which it commutes. -/
lemma adjointHeckePolyOnForms_spec {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) :
    let A' := O.adjointHeckePolyOnForms hw hw_off X σ
    (∀ x y : O.FormV, innerAt σ (O.heckePolyOnForms hw hw_off X x) y = innerAt σ x (A' y)) ∧
      ∀ x : O.FormV,
        O.heckePolyOnForms hw hw_off X (A' x) = A' (O.heckePolyOnForms hw hw_off X x) := by
  have hw_star_off : star w ∉ O.places.conjClosure := by
    simpa [Set.conjClosure, and_comm] using hw_off
  exact ⟨fun x y ↦ innerAt_heckePolyOnForms σ x y hw hw_off hw_star_off X,
    O.heckePolyOnForms_comm hw hw_off (star_injective.ne hw) hw_star_off X _⟩

/-- The image of the Hecke polynomial operator H_w(X) is orthogonal to its kernel for the pairing
`innerAt σ`. -/
lemma innerAt_heckePolyOnForms_eq_zero {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) {z : O.FormV}
    (hz : O.heckePolyOnForms hw hw_off X z = 0) (v : O.FormV) :
    innerAt σ (O.heckePolyOnForms hw hw_off X v) z = 0 := by
  let A' := O.adjointHeckePolyOnForms hw hw_off X σ
  obtain ⟨h_adj, h_comm⟩ := O.adjointHeckePolyOnForms_spec hw hw_off X σ
  have h_self : innerAt σ (A' z) (A' z) = 0 := by
    rw [← h_adj (A' z) z, h_comm, hz, map_zero, map_zero]
    rfl
  rw [h_adj, eq_zero_of_innerAt_self σ (A' z) h_self, map_zero]

/-- A form orthogonal to the image of the Hecke polynomial operator H_w(X) lies in its kernel. -/
lemma orthogonal_range_heckePolyOnForms_le_ker {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) :
    (O.heckePolyOnForms hw hw_off X).rangeᗮ ≤ (O.heckePolyOnForms hw hw_off X).ker := by
  intro u hu
  let A' := O.adjointHeckePolyOnForms hw hw_off X 1
  obtain ⟨h_adj, h_comm⟩ := O.adjointHeckePolyOnForms_spec hw hw_off X 1
  have h_orth : innerAt 1 u (O.heckePolyOnForms hw hw_off X (A' u)) = 0 :=
    inner_left_of_mem_orthogonal (mem_range_self _ (A' u)) hu
  exact eq_zero_of_innerAt_self 1 _ (by rw [h_adj, ← h_comm, h_orth])

omit [WeilData E] in
/-- The squared norm ‖v‖²_σ = `normSqAt v σ`, defined as the class sum of the squared Gram norms of
the vectors σ(v(g)), is the real part of σ(⟨v, v⟩_σ), where ⟨v, v⟩_σ = `innerAt σ v v`. -/
lemma normSqAt_eq_re_innerAt (v : O.FormV) (σ : ℂ ≃+* ℂ) :
    normSqAt v σ = re (σ (innerAt σ v v)) := by
  have h_sum : σ (innerAt σ v v) =
      stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (σ ∘ v g) (σ ∘ v g) :=
    (congrArg σ (innerAt_eq_stdClassSum σ v v)).trans (σ.apply_symm_apply _)
  rw [h_sum]
  exact (map_classSum reLm _).symm

omit [WeilData E] in
/-- If ⟨x, z⟩_σ = 0, then ‖z‖²_σ ≤ ‖z + x‖²_σ for the squared norm `normSqAt`, the class sum of the
squared Gram norms of the σ-conjugated values of a form. -/
lemma normSqAt_le_add_of_innerAt_eq_zero {σ : ℂ ≃+* ℂ} {x z : O.FormV}
    (h_orth : innerAt σ x z = 0) : normSqAt z σ ≤ normSqAt (z + x) σ := by
  have h_orth' : innerAt σ z x = 0 := by simp [← conj_innerAt σ z x, h_orth]
  have h_pythagoras : normSqAt (z + x) σ = normSqAt z σ + normSqAt x σ := by
    simp [normSqAt_eq_re_innerAt, h_orth, h_orth']
  linarith [show 0 ≤ normSqAt x σ from finsum_nonneg fun c ↦ by simp [smul_nonneg]]

/-- Let e₀ be a central idempotent of the group algebra of ∏_{v ∈ M} GL_r(k_v), M the chosen places
of the pair, acting on forms on V through `O.formAction`, and let Z be a space of forms. For a place
w ≠ w̄ off the level let H_w(X_*) be the Hecke polynomial operator at the explicit number
X_* = `O.liftHeckeRoot w`, built from the norm of w and a character of the Weil data. A false lift
for e₀ and Z^⊥ is a form in Z^⊥ and in the image of e₀ that such an operator kills. If y is
orthogonal to all false lifts, then for every such w it lies in the sum of Z, the kernel of e₀ and
the image of H_w(X_*). -/
lemma mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀) {y : O.FormV}
      (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) :
    y ∈ Z ⊔
      ((O.groupAlgAction e₀).ker ⊔ (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).range) := by
  -- As e₀ is self-adjoint and A = H_w(X_*) is normal, a form orthogonal to ker e₀ + range A lies in
  -- range e₀ ∩ ker A; if it is also orthogonal to Z, it is a false lift.
  set A : End ℂ O.FormV := O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)
  have h_symm : (O.groupAlgAction e₀).IsSymmetric := O.innerAt_groupAlgAction he 1
  have h_le : (Z ⊔ ((O.groupAlgAction e₀).ker ⊔ A.range))ᗮ ≤ O.falseLiftsAt hw hw_off e₀ Zᗮ := by
    intro u hu
    obtain ⟨huZ, hu_e, hu_range⟩ : u ∈ Zᗮ ∧ u ∈ (O.groupAlgAction e₀).range ∧ u ∈ A.rangeᗮ := by
      simpa only [← inf_orthogonal, ← h_symm.orthogonal_range, orthogonal_orthogonal, mem_inf]
        using hu
    exact ⟨⟨hu_e, O.orthogonal_range_heckePolyOnForms_le_ker hw hw_off _ hu_range⟩, huZ⟩
  rw [← orthogonal_orthogonal (Z ⊔ _)]
  exact orthogonal_le h_le (hy w hw hw_off)

/-- Let e₀ be a central idempotent of the group algebra of ∏_{v ∈ M} GL_r(k_v), M the chosen places
of the pair: an idempotent whose coefficients form a class function. Let Z be a space of forms in
the image of e₀ killed by the Hecke polynomial operator H_w(X) = ∑ (−X)^i q^{i(i−1)/2} T_{w,i} at
the explicit number X = X_* = `O.liftHeckeRoot w`, for one place w ≠ w̄ off the level, q its norm.
Let y be orthogonal to the false lifts. Then the orthogonal projection of y to Z (for σ = 1) has
squared norm `normSqAt` at most that of y, at every σ. -/
lemma normSqAt_starProjection_le {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
    {y : O.FormV} (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) (σ : ℂ ≃+* ℂ) :
    normSqAt (Z.starProjection y) σ ≤ normSqAt y σ := by
  -- Write y = z + x with z in Z and x in ker e₀ + range A, where A = H_w(X_*). This space is
  -- orthogonal to range e₀ ∩ ker A, so to Z, at every σ. Hence z is the projection of y, and
  -- Pythagoras applies at σ.
  set A : End ℂ O.FormV := O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)
  obtain ⟨z, hz, x, hx, rfl⟩ : ∃ z ∈ Z, ∃ x ∈ (O.groupAlgAction e₀).ker ⊔ A.range, z + x = y :=
    mem_sup.mp (O.mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts hw hw_off he hy)
  have h_orth (τ : ℂ ≃+* ℂ) (z' : O.FormV) (hz' : z' ∈ Z) : innerAt τ x z' = 0 := by
    obtain ⟨⟨u, rfl⟩, hAz : A (O.groupAlgAction e₀ u) = 0⟩ := hZ hz'
    obtain ⟨k, hk : O.groupAlgAction e₀ k = 0, _, ⟨v, rfl⟩, rfl⟩ :
        ∃ k ∈ (O.groupAlgAction e₀).ker, ∃ m ∈ A.range, k + m = x := mem_sup.mp hx
    have h_ker : innerAt τ k (O.groupAlgAction e₀ u) = 0 := by
      rw [← O.innerAt_groupAlgAction he, hk, LinearMap.map_zero₂]
    have h_range : innerAt τ (A v) (O.groupAlgAction e₀ u) = 0 :=
      O.innerAt_heckePolyOnForms_eq_zero hw hw_off _ τ hAz v
    rw [LinearMap.map_add₂, h_ker, h_range, add_zero]
  have h_proj : Z.starProjection (z + x) = z :=
    eq_starProjection_of_mem_of_inner_eq_zero hz fun z' hz' ↦ by
      rw [add_sub_cancel_left]
      exact h_orth 1 z' hz'
  rw [h_proj]
  exact O.normSqAt_le_add_of_innerAt_eq_zero (h_orth σ z hz)

end DescentPair

end New
