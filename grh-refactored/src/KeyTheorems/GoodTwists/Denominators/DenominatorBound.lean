module

public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import KeyTheorems.GoodTwists.Denominators.RibetOperators

/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`ThetaLift.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `GoodTwists.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `GoodTwists.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `GoodTwists.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `GoodTwists.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `GoodTwists.Selmer.denominatorLe_projectionDenominatorValuationBound`: scaling by a common multiple of the class-stabiliser
  orders clears the denominator of the integral pairing. This adds the valuation of that
  multiple to the bound for the eigenvalues.

Notions from other files:
* `Selmer.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `GoodTwists.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `GoodTwists.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

Source: new. The bound for the denominator of the projection to the theta lifts, shown for this
proof. The references below concern ingredients.

For a twist with short Selmer groups, an operator of bounded p-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- Let `typeProjection O c` be the action on forms of the idempotent of the tuple of types `c`,
with range in the image of the element `E` of the group algebra. Let `Z` be stable under it and
under the Hecke polynomial operators `O.heckePolyOnForms`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial
operator at its lift Hecke root `O.liftHeckeRoot`, the value expected of a lift, kills. If at one
split place `w` this operator kills the nonzero isotypic forms in the range of `typeProjection O c`
that lie outside `M`, then `typeProjection O c` takes the component of `y` orthogonal to `Z` into
`M`. -/
lemma typeProjection_sub_starProjection_mem {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction e).range)
    (hy : O.IsOrthogonalToFalseLifts e Zᗮ y)
    {w : FinPlace E} {hw : star w ≠ w} {hS : w ∉ O.places.conjClosure}
    (h_kill : ∀ x : Isotypic (stdSpace E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- Let `U` be the part of the range orthogonal to `Z`, and `K` the forms in `U` that the Hecke
  -- polynomial kills, which are false lifts. Then `U ⊓ Kᗮ ≤ M`, and the form lies in `U ⊓ Kᗮ`.
  let U : Submodule ℂ O.FormV := (typeProjection O c).range ⊓ Zᗮ
  let K : Submodule ℂ O.FormV := U ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker
  have hU (u : FinPlace E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      U ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule :=
    Sublattice.inf_mem (range_typeProjection_mem_invtSubmodule hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hZ_hecke u hu hu_off ξ)
  have hK (u : FinPlace E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      K ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule := by
    refine Sublattice.inf_mem (hU u hu hu_off ξ) fun v ↦ ?_
    -- The operators at `u` and `w` commute.
    simp +contextual [O.heckePolyOnForms_comm hw]
  have h_inf_le : U ⊓ Kᗮ ≤ M := by
    refine le_of_isotypic_mem (fun u hu hu_off ξ ↦ Sublattice.inf_mem (hU u hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hK u hu hu_off ξ)) ?_
    rintro x v ⟨⟨hv_range, hv_orth⟩, hv_perp⟩ ⟨hx_mem, hx_ne⟩
    -- An isotypic `v` outside `M` would lie in `K`, so be orthogonal to itself.
    by_contra hM
    have hvK : v ∈ K := ⟨⟨hv_range, hv_orth⟩, h_kill x v hv_range ⟨hx_mem, hx_ne⟩ hM⟩
    exact inner_self_ne_zero.2 (ne_zero_of_map hx_ne) (hv_perp v hvK)
  have h_mem_U : typeProjection O c (y - Z.starProjection y) ∈ U :=
    ⟨mem_range_self _ _,
      isSymmetric_typeProjection.orthogonalComplement_mem_invtSubmodule hZ_type (by simp)⟩
  refine h_inf_le ⟨h_mem_U, ?_⟩
  rintro u ⟨⟨hu_range, hu_orth⟩, hu_ker⟩
  -- `typeProjection O c` is symmetric and fixes `u`; both `y` and its projection to `Z` are
  -- orthogonal to the false lifts at `w`, among which is `u`.
  have h_test : y - Z.starProjection y ∈ (O.falseLiftsAt hw hS e Zᗮ)ᗮ :=
    sub_mem (hy w hw hS) (orthogonal_le inf_le_right (by simp))
  have hu_false : u ∈ O.falseLiftsAt hw hS e Zᗮ := ⟨⟨h_le hu_range, hu_ker⟩, hu_orth⟩
  rw [← isSymmetric_typeProjection, typeProjection_eq_self_of_mem_range hu_range, h_test u hu_false]

/-- The labels, eigensystem and twisted lattice data supplied for a lift generator. -/
structure LiftGeneratorData {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] (p : ℕ) [ThePrime p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) where
  /-- The polynomial label at each chosen place of `O`. -/
  labels : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]
  /-- The Hecke eigensystem indexed by finite places and coefficient degrees. -/
  eigenvalues : FinPlace E → ℕ → ℂ
  /-- The Galois representation of the main summand. -/
  rep : GalRep p E r
  /-- The descent pair attached to the main summand. -/
  pair : DescentPair E r n
  /-- The Galois element whose action on the twisted lattice is scalar. -/
  inertiaElement : Gal(Ω/E)
  /-- The integral scalar by which the specified Galois element acts on the twisted lattice. -/
  scalar : intQpBar p

/-- A lift (`O.HasLiftHeckePolynomial`: a form whose Hecke polynomials are those of the lift of some
eigenvalues `z`) is an eigenvector of every Hecke polynomial operator, so the span of a set of lifts
is stable under these operators. -/
lemma span_mem_invtSubmodule_heckePolyOnForms {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {S : Set O.FormV} (hS : ∀ y ∈ S, ∃ z : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y z)
    (w : FinPlace E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ S ∈ (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_le.2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y z := hS y hy
  change O.heckePolyOnForms hw hw_off ξ y ∈ span ℂ S
  rw [O.heckePolyOnForms_eq_smul hw hw_off (hz w hw hw_off) ξ]
  exact smul_mem _ _ (subset_span hy)

/-- Suppose `Z` is stable under the Hecke polynomials and the label projection, whose range
lies in the image of the specified group-algebra operator. If `y` is orthogonal to the false lifts,
then the projected difference between `y` and its orthogonal projection to `Z` lies in `M`,
provided every nonzero isotypic form in the range of the label projection outside `M` belongs
to a weak lift. A Hecke polynomial on the supplied base level annihilates those weak lifts. -/
lemma typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair F r n} {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {groupOrder : ℕ} (B : BaseLevel (stdSpace F n) (O.columnCount, O.detExp) groupOrder)
    (h_base : ∀ v ∈ (typeProjection O c).range, v.toSmoothForm ∈ B.FormOfLevel ![])
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace F) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    (h_weak : ∀ x : Isotypic (stdSpace F n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → IsWeakLift O x) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- One Hecke polynomial kills the forms of base level whose systems are weak lifts.
  obtain ⟨w, hw, hS, h_kill⟩ := exists_heckePolyOnForms_eq_zero B
  exact typeProjection_sub_starProjection_mem hZ_hecke hZ_type h_le hy fun x v hv hx hM ↦
    h_kill x v ⟨hx.mem, h_base v hv⟩ hx.ne_zero (h_weak x v hv hx hM)

/-- A form is integral at the place of `ℂ_p` given by `ιℓ` (gauge at most `1` everywhere) if and
only if its algebraic form has `p`-integral coordinates at the points integral above `p`. -/
lemma mem_integralForm_ofIso_iff {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {y : O.FormV} :
    y ∈ IntegralForm (PadicPlace.ofIso ιℓ) ↔ y.toSmoothForm ∈ BaseLevel.EllIntegralForm := by
  constructor
  · intro hy g hg
    -- `using!` reads the value `y g` as the value of the algebraic form of `y`
    simpa [PadicPlace.ιₚ_ofIso]
      using! (weylGauge_le_one_iff (ι := PadicPlace.ofIso ιℓ) (y g) hg).1 (hy g)
  · intro hy
    refine weylGauge_le_one_of_integralAbove (ι := PadicPlace.ofIso ιℓ) _ fun g hg ↦ ?_
    simpa [PadicPlace.ιₚ_ofIso] using! hy g hg

/-- Project to forms of type `c` and apply the diagonal operator with eigenvalues `ιℓ.symm (s x)`. -/
noncomputable def diagOpOnType {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [PadicIso p] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {groupOrder : ℕ}
    {B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder}
    {J : Type} [Finite J] {L : J → FinPlace E}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])
    (s : B.Eigensystem L → PadicAlgCl p) :
    O.FormV →ₗ[ℂ] (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp) :=
  B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c

/-- At each system `x`, `B.diagOp s' ∘ toSmoothForm ∘ typeProjection O c` multiplies a form of `x`
in the range of `typeProjection O c` by `ιℓ.symm (s' x)`. -/
lemma diagOp_toSmoothForm_typeProjection {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [PadicIso p] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {groupOrder : ℕ}
    {B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder}
    {J : Type} [Finite J] {L : J → FinPlace E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (s' : B.Eigensystem L → PadicAlgCl p) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    B.diagOp s' (typeProjection O c v).toSmoothForm = ιℓ.symm (s' x) • v.toSmoothForm := by
  rw [typeProjection_eq_self_of_mem_range hv]
  exact B.diagOp_apply s' x hx.mem

/-- The scalar multiple of the operator acts diagonally on a form of type `c` in one system. -/
lemma smul_diagOpOnType_apply {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [PadicIso p] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {groupOrder : ℕ}
    {B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder}
    {J : Type} [Finite J] {L : J → FinPlace E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (a : ℂ) (s' : B.Eigensystem L → PadicAlgCl p) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    (a • diagOpOnType c s') v = (a * ιℓ.symm (s' x)) • v.toSmoothForm := by
  simp only [diagOpOnType, LinearMap.smul_apply, LinearMap.comp_apply,
    diagOp_toSmoothForm_typeProjection s' x hv hx, smul_smul]

/-- The component of type `c` of a span is killed by a diagonal operator whose coefficients
vanish on the systems of all generators that have that component. -/
lemma diagOp_typeProjection_eq_zero_of_mem_span
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {groupOrder : ℕ}
    {B : BaseLevel (stdSpace F n) (O.columnCount, O.detExp) groupOrder}
    {J : Type} [Finite J] {L : J → FinPlace F}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {A : Set O.FormV}
    (h_case : ∀ v ∈ A, typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
        ∃ x : Isotypic (stdSpace F n) (O.columnCount, O.detExp), IsNonzeroIn v x)
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.FormOfLevel ![])
    {s : B.Eigensystem L → PadicAlgCl p}
    (hs : ∀ x : B.Eigensystem L,
      (∃ v : O.FormV, v ∈ A ∧ IsNonzeroIn v x.val) → s x = 0)
    {z : O.FormV} (hz : z ∈ span ℂ (A)) :
    B.diagOp s (typeProjection O c z).toSmoothForm = 0 := by
  have h_ker : span ℂ (A) ≤
      (B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c).ker := by
    refine span_le.2 fun v hv ↦ mem_ker.2 ?_
    rcases h_case v hv with h_zero | ⟨hvc, x, hvx⟩
    · simp [h_zero]
    · let x' : B.Eigensystem L :=
        ⟨x, v.toSmoothForm, ⟨hvx.mem, B.formOfLevel_base_le L (h_base v hvc)⟩, hvx.ne_zero⟩
      simp [diagOp_toSmoothForm_typeProjection s x' hvc hvx, hs x' ⟨v, hv, hvx⟩]
  exact mem_ker.1 (h_ker hz)

/-- A diagonal operator on an auxiliary level yields an integral operator on the projections
of forms orthogonal to false lifts. Each isotypic generator is either annihilated or
multiplied by its eigenvalue. The prescribed valuation bound transfers to the eigenvalue
of the distinguished vector `v₀`. -/
lemma exists_linearMap_eq_smul_mem_integralForm
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {A : Set O.FormV} (h_span : Z ≤ span ℂ A)
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_case : ∀ v ∈ A, typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
        ∃ x : Isotypic (stdSpace F n) (O.columnCount, O.detExp), IsNonzeroIn v x)
    (hT : ∀ (w : FinPlace F) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZc : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    {groupOrder : ℕ} {B : BaseLevel (stdSpace F n) (O.columnCount, O.detExp) groupOrder}
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.FormOfLevel ![])
    (h_int : ∀ y : O.FormV, y.toSmoothForm ∈ BaseLevel.EllIntegralForm →
      groupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.EllIntegralForm)
    {v₀ : O.FormV} (hv₀c : v₀ ∈ (typeProjection O c).range)
    {x₀ : Isotypic (stdSpace F n) (O.columnCount, O.detExp)} (hx₀ : IsNonzeroIn v₀ x₀)
    {J : Type} [Finite J] {L : J → FinPlace F} (s : B.Eigensystem L → PadicAlgCl p)
    {valuationBound : ENNReal}
    (h_val : ∀ x : B.Eigensystem L, x.val = x₀ →
      ellVal (ℓ := p) (groupOrder ^ 2 * s x) ≤ valuationBound)
    (h_op : ∀ l ∈ B.FormOfLevel ![], groupOrder • l ∈ BaseLevel.EllIntegralForm →
      ∀ y ∈ B.FormOfLevel ![],
      (∀ s' : B.Eigensystem L → PadicAlgCl p,
        (∀ x : B.Eigensystem L, (∃ v ∈ A, IsNonzeroIn v x.val) → s' x = 0) → B.diagOp s' y = 0) →
      (∀ s' : B.Eigensystem L → PadicAlgCl p,
        (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) →
        B.diagOp s' l = B.diagOp s' y) →
      groupOrder • groupOrder • B.diagOp s y ∈ BaseLevel.EllIntegralForm) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace F n).AlgebraicForm (O.columnCount, O.detExp),
      (∀ v ∈ A, ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm → ellVal (ℓ := p) (ιℓ μ) ≤ valuationBound) ∧
      ∀ y : O.FormV, y ∈ IntegralForm (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ IntegralForm (PadicPlace.ofIso ιℓ) := by
  -- `G s'` multiplies a form of type `c` at the system `x` by `s'` at `sys x`.
  let sys {x : Isotypic (stdSpace F n) (O.columnCount, O.detExp)} {v : O.FormV}
      (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x) : B.Eigensystem L :=
    ⟨x, v.toSmoothForm, ⟨hx.mem, B.formOfLevel_base_le L (h_base v hv)⟩, hx.ne_zero⟩
  let G := diagOpOnType (B := B) (L := L) c
  refine ⟨(groupOrder : ℂ) ^ 2 • G s, fun v hv ↦ ?_, fun μ hμ ↦ ?_,
    fun y hy_int hy w hw_eq ↦ ?_⟩
  · rcases h_case v hv with h_zero | ⟨hvc, x, hvx⟩
    · exact ⟨0, by simp [G, diagOpOnType, h_zero]⟩
    · exact ⟨(groupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hvc hvx)),
        smul_diagOpOnType_apply _ s (sys hvc hvx) hvc hvx⟩
  · -- the eigenvalue at `v₀` is `groupOrder ^ 2` times the value of `s` at `x₀`
    have h_eq : μ = (groupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hv₀c hx₀)) := by
      exact smul_left_injective ℂ hx₀.ne_zero (hμ.symm.trans
        (smul_diagOpOnType_apply _ s (sys hv₀c hx₀) hv₀c hx₀))
    rw [h_eq, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact h_val (sys hv₀c hx₀) rfl
  -- The component of type `c` of the projection of `y` is supported on `𝓧`.
  have h_supp (s' : B.Eigensystem L → PadicAlgCl p)
      (hs' : ∀ x : B.Eigensystem L, (∃ v ∈ A, IsNonzeroIn v x.val) → s' x = 0) : G s' (Z.starProjection y) = 0 :=
    diagOp_typeProjection_eq_zero_of_mem_span h_case h_base hs' (h_span (Z.starProjection_apply_mem y))
  -- It agrees with the component of type `c` of `y` at the weak lifts.
  have h_agree (s' : B.Eigensystem L → PadicAlgCl p)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) :
      G s' y = G s' (Z.starProjection y) := by
    refine (LinearMap.sub_mem_ker_iff (f := G s')).1
      (typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts B h_base
      (M := (B.diagOp s' ∘ₗ toSmoothForm).ker) hT hZc h_le hy fun x v hv hx h_notMem ↦ ?_)
    by_contra h_notWeak
    have h_zero : s' (sys hv hx) = 0 :=
      hs' (sys hv hx) ⟨v.toSmoothForm, ⟨hx.mem, h_base v hv⟩, hx.ne_zero⟩ h_notWeak
    exact h_notMem (by simp [B.diagOp_apply s' (sys hv hx) hx.mem, h_zero])
  have h_ell : groupOrder • groupOrder • G s (Z.starProjection y) ∈
      BaseLevel.EllIntegralForm :=
    h_op _ (h_base _ ⟨y, rfl⟩) (h_int y (mem_integralForm_ofIso_iff.1 hy_int)) _
      (h_base _ ⟨Z.starProjection y, rfl⟩) h_supp h_agree
  rw [mem_integralForm_ofIso_iff, hw_eq]
  simpa [sq, mul_smul, Nat.cast_smul_eq_nsmul ℂ] using h_ell

/-- The operator `Λ` on `Z` preserves every eigenspace in `Z` of every Hecke polynomial at a split
place off the places of `O` and their conjugates. -/
def PreservesHeckeEigenspaces {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n} {Z : Submodule ℂ O.FormV}
    (Λ : Module.End ℂ Z) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ a : ℂ) (z : Z),
    O.heckePolyOnForms hw hw_off ξ z = a • (z : O.FormV) →
      O.heckePolyOnForms hw hw_off ξ (Λ z) = a • (Λ z : O.FormV)

/-- An operator on `Z` that is diagonal in a basis of lifts (`O.HasLiftHeckePolynomial`: Hecke
eigenforms that lift some system `z`) preserves the eigenspaces of the Hecke polynomials. -/
lemma preservesHeckeEigenspaces_toLin_diagonal {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {Z : Submodule ℂ O.FormV} {m : ℕ} (b : Basis (Fin m) ℂ Z)
    (hb : ∀ k : Fin m, ∃ z : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial (b k : O.FormV) z)
      (μ : Fin m → ℂ) :
    PreservesHeckeEigenspaces (Matrix.toLin b b (Matrix.diagonal μ)) := by
  intro w hw hw_off ξ a z hz
  -- On `Z` the Hecke polynomial is diagonal in `b` as well, and diagonal operators commute.
  have h_eig (k : Fin m) : ∃ e : ℂ, O.heckePolyOnForms hw hw_off ξ (b k) = e • (b k : O.FormV) := by
    obtain ⟨z_k, hz_k⟩ := hb k
    exact ⟨_, O.heckePolyOnForms_eq_smul hw hw_off (hz_k w hw hw_off) ξ⟩
  choose e he using h_eig
  let T : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal e)
  have h_lin : O.heckePolyOnForms hw hw_off ξ ∘ₗ Z.subtype = Z.subtype ∘ₗ T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, he]
  have hT (z' : Z) : O.heckePolyOnForms hw hw_off ξ z' = T z' := LinearMap.congr_fun h_lin z'
  have h_comm :
      T * Matrix.toLin b b (Matrix.diagonal μ) = Matrix.toLin b b (Matrix.diagonal μ) * T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, smul_smul, mul_comm]
  have hTz : T z = a • z := Subtype.ext ((hT z).symm.trans hz)
  rw [hT, ← Module.End.mul_apply, h_comm, Module.End.mul_apply, hTz, map_smul, Submodule.coe_smul]

/-- If the generators of `Z` are lifts and each has an integral diagonal operator with a
controlled eigenvalue at that generator, then one operator on `Z` is integral and satisfies
the valuation bound at every eigenvalue. It preserves the Hecke eigenspaces at the split
places outside the level. Integrality is tested on the projections to `Z` of integral forms
orthogonal to the false lifts. -/
theorem exists_operator_ellVal_le_liftValuationBound
    {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {e : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {ram sel localDefect error : ENNReal}
    {A : Set O.FormV} (h_mem : ∀ v ∈ A, v ∈ Z) (h_span : Z ≤ span ℂ A)
    (h_lifts : ∀ v ∈ A, ∃ z : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial v z)
    (h_local : ∀ v₀ ∈ A,
      ∃ G : O.FormV →ₗ[ℂ] (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp),
        (∀ v ∈ A, ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
        (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
          ellVal (ℓ := p) (ιℓ μ) ≤ liftValuationBound (card r) O.rankDiff ram sel localDefect error) ∧
        ∀ y : O.FormV, y ∈ IntegralForm (PadicPlace.ofIso ιℓ) →
          O.IsOrthogonalToFalseLifts e Zᗮ y →
          ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
            w ∈ IntegralForm (PadicPlace.ofIso ιℓ)) :
    ∃ Λ : Module.End ℂ Z,
      PreservesHeckeEigenspaces Λ ∧
      (∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := p) (ιℓ μ) ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect error) ∧
      ∀ y : O.FormV, y ∈ IntegralForm (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts e Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ιℓ) := by
  -- Use a basis among the lift forms, and combine the operators diagonally in this basis.
  let ι : Type := Fin (finrank ℂ (span ℂ A))
  obtain ⟨ω, hωA, hω_span, h_indep⟩ : ∃ ω : ι → O.FormV, (∀ k : ι, ω k ∈ A) ∧
      span ℂ (Set.range ω) = span ℂ A ∧ LinearIndependent ℂ ω :=
    exists_fun_fin_finrank_span_eq ℂ A
  have h_eq : span ℂ (Set.range ω) = Z :=
    hω_span.trans (span_eq_of_le _ h_mem h_span)
  let b : Basis ι ℂ Z := (Basis.span h_indep).map (LinearEquiv.ofEq _ _ h_eq)
  have hb (k : ι) : (b k : O.FormV) = ω k := by simp [b, Basis.span_apply]
  choose G hG_eig hG_bound hG_int using fun k : ι ↦ h_local (ω k) (hωA k)
  have h_eigenvalue (k basisIndex : ι) : ∃ μ : ℂ, G k (ω basisIndex) = μ • (ω basisIndex).toSmoothForm :=
    hG_eig k (ω basisIndex) (hωA basisIndex)
  choose eig h_eig using h_eigenvalue
  let Good : Set (Module.End ℂ Z) := {Λ | ∀ y : O.FormV,
    y ∈ IntegralForm (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts e Zᗮ y →
      (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ιℓ)}
  have h_good (k : ι) : Matrix.toLin b b (Matrix.diagonal (eig k)) ∈ Good := by
    intro y hy_int hy
    -- both sides are linear in the vector of `Z` and agree on the basis `b`
    have h_lin : (toSmoothForm : O.FormV →ₗ[ℂ] (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)) ∘ₗ
        Z.subtype ∘ₗ Matrix.toLin b b (Matrix.diagonal (eig k)) = G k ∘ₗ Z.subtype :=
      b.ext fun basisIndex ↦ by simp [Matrix.diagonal, hb, h_eig]
    exact hG_int k y hy_int hy _ (LinearMap.congr_fun h_lin (Z.orthogonalProjectionOnto y))
  have h_comb (G' : ι → Module.End ℂ Z) (d : ι → PadicAlgCl p) (hG' : ∀ basisIndex : ι, G' basisIndex ∈ Good)
      (hd : ∀ basisIndex : ι, ‖d basisIndex‖ ≤ 1) : ∑ basisIndex : ι, ιℓ.symm (d basisIndex) • G' basisIndex ∈ Good := by
    intro y hy_int hy
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have h_nnnorm (basisIndex : ι) : ‖d basisIndex‖₊ ≤ 1 := hd basisIndex
    exact sum_mem fun basisIndex _ ↦
      (IntegralForm _).smul_mem ⟨ιℓ.symm (d basisIndex), by simpa [PadicPlace.ιₚ_ofIso] using h_nnnorm basisIndex⟩
        (hG' basisIndex y hy_int hy)
  obtain ⟨μ, hμ_good, hμ_ge⟩ : ∃ μ : ι → ℂ, Matrix.toLin b b (Matrix.diagonal μ) ∈ Good ∧
      ∀ k : ι, ‖ιℓ (eig k k)‖ ≤ ‖ιℓ (μ k)‖ :=
    exists_diagonal_mem_norm_ge b h_comb eig h_good
  refine ⟨Matrix.toLin b b (Matrix.diagonal μ), ?_, fun ν hν ↦ ?_, hμ_good⟩
  · refine preservesHeckeEigenspaces_toLin_diagonal b (fun k ↦ ?_) μ
    simpa only [hb] using h_lifts (ω k) (hωA k)
  · obtain ⟨k, rfl⟩ : ∃ k : ι, μ k = ν := (hasEigenvalue_toLin_diagonal_iff μ b).1 hν
    calc ellVal (ιℓ (μ k)) ≤ ellVal (ιℓ (eig k k)) := ellVal_le_ellVal (hμ_ge k)
      _ ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect error := hG_bound k (eig k k) (h_eig k k)

/-- If `N * ιℓ μ` has `p`-adic valuation at most `B` for every eigenvalue `μ` of `Λ`, then the
determinant of `N • Λ` has `p`-adic norm at least `exp (-(finrank ℂ Z * (B * log p)))`. -/
lemma exp_le_norm_det_smul_of_ellVal_le {p : ℕ} [ThePrime p] [PadicIso p] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (N : ℕ) (Λ : Module.End ℂ Z) (B : NNReal)
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal ((N : PadicAlgCl p) * ιℓ μ) ≤ B) :
    exp (-(finrank ℂ Z * (B * log p))) ≤ ‖ιℓ (LinearMap.det ((N : ℂ) • Λ))‖ := by
  let ε : NNReal := ⟨exp (-(B * log p)), (exp_pos _).le⟩
  have h_eig' (μ : ℂ) (hμ : Λ.HasEigenvalue μ) : ε ≤ ‖(N : PadicAlgCl p) * ιℓ μ‖₊ :=
    NNReal.coe_le_coe.1 (calc
      (ε : ℝ) = exp (-(B * log p)) := rfl
      _ = (p : ℝ) ^ (-(B : ℝ)) := by simp [rpow_def_of_pos, NeZero.pos, mul_comm]
      _ ≤ _ := ellVal_le_iff.1 (h_eig μ hμ))
  rw [← mul_neg, exp_nat_mul, LinearMap.det_smul, map_mul, map_pow, map_natCast]
  exact_mod_cast pow_finrank_le_nnnorm_det Λ _ h_eig'

/-- Multiplication by a common multiple of the level class-stabiliser orders clears the
pairing of the output with forms that are integral above `p`. If the corresponding increase
in eigenvalue valuations fits within `card r * bound`, the scaled operator certifies
`DenominatorLe` with logarithmic bound `bound * log p`. -/
theorem denominatorLe_projectionDenominatorValuationBound {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p] (ι : PadicIso p)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {e : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {groupOrder : ℕ} (h_groupOrder : groupOrder ≠ 0)
    (h_aut : ∀ g : Gf E n,
      Nat.card (classAut stdRatPoints (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) g) ∣
        groupOrder)
    (Λ : Module.End ℂ Z) {valuationBound : ENNReal} {bound : NNReal}
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := p) (ι.ιℓ μ) ≤ valuationBound)
    (h_int : ∀ y ∈ IntegralForm (PadicPlace.ofIso ι.ιℓ),
      O.IsOrthogonalToFalseLifts e Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ι.ιℓ))
    (h_budget : valuationBound + padicValNat p groupOrder ≤ card r * bound) :
    DenominatorLe ι.ιℓ O e Z (bound * log p) := by
  let _ : PadicIso p := ι
  refine ⟨(groupOrder : ℂ) • Λ, ⟨?_, ?_⟩, ?_⟩
  · -- the determinant is the product of the eigenvalues, each of valuation at most
    -- `card r * bound`
    have h_val (μ : ℂ) (hμ : Λ.HasEigenvalue μ) :
        ellVal ((groupOrder : PadicAlgCl p) * ιℓ μ) ≤ card r * bound := by
      grw [ellVal_mul_le, ellVal_natCast h_groupOrder, h_eig μ hμ, add_comm]
      exact h_budget
    calc exp (-(finrank ℂ Z * (card r * (bound * log p))))
        = exp (-(finrank ℂ Z * (((card r * bound : NNReal) : ℝ) * log p))) := by
          push_cast
          ring_nf
      _ ≤ ‖ιℓ (LinearMap.det ((groupOrder : ℂ) • Λ))‖ :=
          exp_le_norm_det_smul_of_ellVal_le _ Λ _ h_val
  · -- an integer multiple of an integral form is integral
    intro y' hy' hy'_test
    rw [LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul ℂ]
    exact nsmul_mem (h_int y' hy' hy'_test) _
  · -- with the factor `groupOrder` the pairing is integral
    intro y' hy' hy'_test y hy
    have h_pair : ‖(PadicPlace.ofIso ιℓ).ιₚ
        (groupOrder • inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 :=
      y.norm_nsmul_inner_le_one _ (PadicPlace.ofIso ιℓ)
        h_aut (hy _)
        (h_int y' hy' hy'_test)
    rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right_eq_smul,
      Nat.cast_smul_eq_nsmul ℂ]
    simpa [PadicPlace.ιₚ_ofIso, ← PadicComplex.norm_extends p groupOrder] using h_pair

end GoodTwists.Selmer
