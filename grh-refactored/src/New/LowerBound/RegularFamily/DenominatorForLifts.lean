module

public import KeyTheorems.GoodTwists.Denominators.DenominatorBound
public import New.LowerBound.RegularFamily.RibetBounds

/-!
# Projection denominators for the admissible data

Apply the operator construction to lifts with the level, characters and weight bounds of `D`.
The classes of local lattices and the odd classes give the valuation allowance, and the
standard class-stabiliser multiple clears the integral pairings.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`).
The parameter `d` specifies the labels, eigenvalues, main summand and twisted lattice data. -/
structure IsLiftGenerator {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
    (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) (d : LiftGeneratorData p O) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form belongs to the specified lift-setting type. -/
  type_spec : y ∈ (typeProjection O d.labels).range ∧ AdmissibleLiftSetting O d.labels ϑ ∧
    (typeProjection O d.labels).range ≤ (O.groupAlgAction E).range
  /-- The specified eigensystem and main summand give the Hecke and Selmer data. -/
  hecke_spec : O.HasLiftHeckePolynomial y d.eigenvalues ∧
    AdmissibleMainSummand d.pair d.eigenvalues d.rep ∧ O.u1Char = d.pair.u1Char * ϑ.toAutChar ∧
    HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar d.rep ϑ.Q d.inertiaElement d.scalar sel

/-- The set of forms that admit lift generator data. -/
def liftGenerators {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
    (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) : Set O.FormV :=
  {y | ∃ d : LiftGeneratorData p O, IsLiftGenerator ϑ O E Z sel y d}

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
    {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel sel' : ENNReal} {y : O.FormV} {d : LiftGeneratorData p O}
    (hy : IsLiftGenerator ϑ O E Z sel y d) (h_le : sel ≤ sel') :
    IsLiftGenerator ϑ O E Z sel' y d := by
  obtain ⟨hz, hR, hμ, h_sel⟩ := hy.hecke_spec
  exact ⟨hy.mem, hy.type_spec, hz, hR, hμ, h_sel.mono h_le⟩

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range {P : Parameters} {D : Data P} {p : ℕ}
    [ThePrime p] [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v : O.FormV} {d : LiftGeneratorData p O}
    (hv : IsLiftGenerator ϑ O E Z sel v d)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
  classical
  refine or_iff_not_imp_left.2 fun h_ne ↦ ⟨?_, ?_⟩
  · have hc' : v ∈ (typeProjection O d.labels).range := hv.type_spec.1
    have h_labels : c = d.labels := by
      by_contra h_label_ne
      have h_orth : typeProjection O c * typeProjection O d.labels = 0 := by
        rw [← map_mul, tupleIdem_orthogonal.ortho h_label_ne, map_zero]
      apply h_ne
      rw [← typeProjection_eq_self_of_mem_range hc', ← End.mul_apply, h_orth, LinearMap.zero_apply]
    rwa [h_labels]
  · -- Otherwise the line of `v` has no nonzero isotypic form, so it lies in the kernel.
    by_contra h_none
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace D.E → ℕ → ℂ,
      O.HasLiftHeckePolynomial y z := by
      rintro y rfl
      exact ⟨d.eigenvalues, hv.hecke_spec.1⟩
    have h_line : span ℂ {v} ≤ (typeProjection O c).ker := by
      refine le_of_isotypic_mem (span_mem_invtSubmodule_heckePolyOnForms h_lifts) ?_
      rintro x y hy ⟨hy_mem, hy_ne⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • v = y := mem_span_singleton.1 hy
      rw [map_smul] at hy_mem hy_ne
      obtain ⟨ha, hv_ne⟩ := smul_ne_zero_iff.1 hy_ne
      exact absurd ⟨x, (smul_mem_iff _ ha).1 hy_mem, hv_ne⟩ h_none
    exact h_ne (h_line (mem_span_singleton_self v))

/-- A nonzero form in the system `x` gives main-summand weights for `d.rep`.
The normalised representation of `x` has the required lift trace, and the twisted main summand
has the stated Selmer bound with the supplied inertia element and scalar. -/
lemma IsLiftGenerator.exists_mainSummandWeights {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Nonempty n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV} {d : LiftGeneratorData p O}
    (hv : IsLiftGenerator ϑ O E Z sel v d)
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ wt : (D.E →+* ℂ) → Multiset ℤ,
      AdmissibleMainSummandLike (n := r) D O.rankDiff wt d.rep ∧
      HasLiftTrace ϑ.invAvatar d.rep O.rankDiff (normalisedRep O x.galRep) ∧
      HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar d.rep ϑ.Q d.inertiaElement d.scalar sel := by
  obtain ⟨hz, ⟨⟨wt, hR⟩, h_trace⟩, hμ, h_sel⟩ := hv.hecke_spec
  exact ⟨wt, hR, h_trace ϑ.hasWeight hμ hz (isEigenform hvx.mem hvx.ne_zero)
    (attached_galRep hvx.mem hvx.ne_zero), h_sel⟩

/-- Let `w` be a split place such that neither `w` nor its conjugate lies in `O.places`, the places
of the level of the pair `O`, and let `ξ` be any complex number. The Hecke polynomial operator at
`w`, evaluated at `ξ`, preserves the span of the lift generators (`IsLiftGenerator`): the forms in
`Z`, of a type compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of
`E`, that lift Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length
at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P}
    {p : ℕ} [ThePrime p] [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} (w : FinPlace D.E) (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ (liftGenerators ϑ O E Z sel) ∈
      (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_mem_invtSubmodule_heckePolyOnForms (fun y hy ↦ ?_) w hw hw_off ξ
  obtain ⟨d, hd⟩ := hy
  exact ⟨d.eigenvalues, hd.hecke_spec.1⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection {P : Parameters} {D : Data P} {p : ℕ}
    [ThePrime p] [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ (liftGenerators ϑ O E Z sel) ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ (liftGenerators ϑ O E Z sel)
  obtain ⟨d, hd⟩ := hv
  obtain h_zero | ⟨h_range, -⟩ := hd.typeProjection_eq_zero_or_mem_range c
  · rw [h_zero]
    exact zero_mem _
  · rw [typeProjection_eq_self_of_mem_range h_range]
    exact subset_span ⟨d, hd⟩

/-- Consider the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. It is stable under the Hecke polynomial operators `O.heckePolyOnForms`, at every value `ξ`
and every split place `w` (`star w ≠ w`) such that neither `w` nor its conjugate lies in
`O.places`, the places of the level. It is also stable under `typeProjection O c`, the action on
forms of the idempotent of the tuple of types `c`. -/
lemma span_isLiftGenerator_mem_invtSubmodule {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    (∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      span ℂ (liftGenerators ϑ O E Z sel) ∈
        (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule) ∧
    span ℂ (liftGenerators ϑ O E Z sel) ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

/-- Use the distinguished lift data at `x₀` and the ordinary lift data at other systems. -/
def liftGeneratorDataAtSystem {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} (x x₀ : Isotypic (stdSpace E n) (O.columnCount, O.detExp))
    [Decidable (x = x₀)] (d₀ d : LiftGeneratorData p O) : LiftGeneratorData p O :=
  if x = x₀ then d₀ else d

/-- Use the distinguished lift generator's data at `x₀` and the current generator's data at the
other systems. The chosen data give main-summand weights, the lift trace and a twisted lattice,
with the Selmer bound at `x₀`. -/
lemma IsLiftGenerator.exists_weights_hasTwistedLattice {P : Parameters} {D : Data P}
    {p : ℕ} [ThePrime p] [PadicIso p] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {d₀ d : LiftGeneratorData p O} [Decidable (x = x₀)]
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀ d₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator ϑ O E Z ⊤ v d) (hx : IsNonzeroIn v x) :
    let d' := liftGeneratorDataAtSystem x x₀ d₀ d
    ∃ wt : (D.E →+* ℂ) → Multiset ℤ,
      AdmissibleMainSummandLike (n := r) D O.rankDiff wt d'.rep ∧
      HasLiftTrace ϑ.invAvatar d'.rep O.rankDiff (normalisedRep O x.galRep) ∧
      HasTwistedLattice ϑ.invAvatar d'.rep d'.inertiaElement d'.scalar ∧
        (x = x₀ → HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar d'.rep ϑ.Q d'.inertiaElement d'.scalar sel) := by
  by_cases he : x = x₀
  · subst x
    obtain ⟨wt, hR, h_trace, h_sel⟩ := hv₀.exists_mainSummandWeights hx₀
    dsimp only
    rw [liftGeneratorDataAtSystem, ite_eq_left rfl]
    exact ⟨wt, hR, h_trace, h_sel.hasTwistedLattice, fun _ ↦ h_sel⟩
  · obtain ⟨wt, hR, h_trace, h_sel⟩ := hv.exists_mainSummandWeights hx
    dsimp only
    rw [liftGeneratorDataAtSystem, ite_eq_right he]
    exact ⟨wt, hR, h_trace, h_sel.hasTwistedLattice, fun h ↦ absurd h he⟩

/-- An operator for one lift generator. Let `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`Z` be spanned by lift generators for the bound `⊤`, and let `v₀ ≠ 0` be one for the finite `sel`.
Then a linear map `G` from the forms `O.FormV` to their algebraic forms has every lift generator as
an eigenvector, with an eigenvalue at `v₀` of `p`-adic valuation at most
`liftValuationBound`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
p + denominatorError D p`. Let `y` be integral at `ιℓ` and orthogonal to the false lifts: the forms
in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`
kills. Then every form whose algebraic form is `G` of the projection of `y` to `Z` is integral at
`ιℓ`. -/
lemma exists_linearMap_eq_smul_mem_integralForm_of_admissibleData {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    [PadicIso p] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (admissibleBadPlaces D p) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ (liftGenerators ϑ O E Z ⊤))
    {v₀ : O.FormV} {d₀ : LiftGeneratorData p O}
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀ d₀) (hv₀_ne : v₀ ≠ 0) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace D.E n).AlgebraicForm (O.columnCount, O.detExp),
      (∀ (v : O.FormV) (d : LiftGeneratorData p O),
        IsLiftGenerator ϑ O E Z ⊤ v d → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := p) (ιℓ μ) ≤ liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D p) (denominatorError D p)) ∧
      ∀ y : O.FormV, y ∈ IntegralForm (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ IntegralForm (PadicPlace.ofIso ιℓ) := by
  set A : Set O.FormV := liftGenerators ϑ O E Z ⊤ with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y ⟨_, hy⟩ ↦ hy.mem) h_span
  let 𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  let c := d₀.labels
  have hv₀c : v₀ ∈ (typeProjection O c).range := hv₀.type_spec.1
  obtain ⟨hc, h_le⟩ := hv₀.type_spec.2
  have h_system : ∃ x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  obtain ⟨x₀, hx₀⟩ := h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  have h_chosen (i : O.ChosenIndex) : O.chosenPlace i ∈ placesAboveM D :=
    (hc.isChosen_chosenPlace i).mem_placesAboveM
  have h_twistPlaces : Set.range O.twistPlace = ϑ.Q := by
    rw [hc.toLevelPlaces_eq]
    exact Subtype.range_coe
  have h_tame (i : O.TwistIndex) : O.tamePart (O.twistPlace i) = ϑ.tamePart (O.twistPlace i) := by
    have hi : O.twistPlace i ∈ ϑ.Q := by
      rw [← Finset.mem_coe, ← h_twistPlaces]
      exact Set.mem_range_self i
    obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hi)
    obtain ⟨j, -, hj⟩ := hc.tameExponent_spec
    simp [hj, D.chiMLocal_eq_one_of_not_isChosen h_not_chosen]
  have h_dvd : Nat.card (O.ChosenGL r) ∣ D.chosenGroupOrder := by
    rw [hc.toLevelPlaces_eq]
    exact D.card_GL_dvd_chosenGroupOrder (hc.rank_le.left.trans D.nat_le_of_hasLogBound)
  let h_aut (g : Gf D.E n) := D.card_classAut_dvd_chosenGroupOrder hc.card_le le_rfl g
  let B := baseLevelOfLabels O D.chosenGroupOrder c h_aut
  obtain ⟨h_base, h_int, h_rep⟩ := baseLevelOfLabels_spec
    (fun _ ↦ star_mem_placesAboveM.2) h_chosen (placesDividing_union_subset_admissibleBadPlaces D p)
    h_twistPlaces hϑ.1 ϑ.hasWeight ϑ.tamePart_eq_one ϑ.tamePart_ne_one h_tame
    hc.not_isRoot_scaledTypePoly h_dvd h_aut
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, ⟨d₀, hv₀.mono le_top⟩, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  let level : LiftLevel D.E := ⟨D.levelPrime, {w | D.IsChosen w}⟩
  let ranks : LiftRankBounds := ⟨D.r, D.t, D.m, D.k⟩
  let weights : LiftWeightSchedule D.E := ⟨D.halfGap, D.liftWeight⟩
  have h_groupOrder : level.IsCommonInertiaOrder ranks.r D.chosenGroupOrder :=
    ⟨Nat.pos_of_ne_zero (NeZero.ne _), fun _ _ hd hd_le ↦
      levelPrime_pow_sub_one_dvd_chosenGroupOrder D
        ⟨hd, hd_le.trans (D.nat_le_of_hasLogBound : D.r ≤ D.r * D.t)⟩⟩
  obtain ⟨h_loss_le, h_small⟩ := cyclotomicLossExponent_spec p (D.halfGap ^ 2) D.chosenGroupOrder
  obtain ⟨g₁, hg₁_gen, hg₁_dvd⟩ := exists_cyclotomicGenerator_pow_sub_one_dvd D p
  have h_rank : O.rankDiff ≤ D.t := hc.rank_le.2
  have h_gap : D.cyclotomicConductor + O.rankDiff < D.halfGap := by
    grw [h_rank]
    exact D.nat_lt_of_hasLogBound
  have h_inf : 4 ≤ D.f :=
    calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
      _ ≤ D.f := D.f_mem_Icc.1
  have h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < O.rankDiff, ∀ ν : ℕ,
      Module.length A (shaOdd p D.E A a ν) ≤
        IsDiscreteValuationRing.addVal A (oddClassLengthBoundingInteger D) :=
    (eventually_length_shaOdd_le D p).mono fun _ h_odd a ha ν ↦ h_odd a (ha.trans_le h_rank) ν
  have h_def (K : Type) [Finite K] (u : K → FinPlace D.E)
      (hu : ∀ k, u k ∉ admissibleBadPlaces D p)
      (x : B.Eigensystem u) {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep p D.E r}
      (hR : AdmissibleMainSummandLike D O.rankDiff wt R)
      (ϵ : Sigma (SummandCoordIndex r (t := O.rankDiff)) ≃ n) :
      HasLiftLocalDefectBound (fun y : B.Eigensystem u ↦ normalisedRep O y.val.galRep)
        R ϵ x (localDefectBound D p) :=
    eventually_exists_inClass_sum_dualDefect_le (level := level) (ranks := ranks) hc
      (fun _ _ hv ↦ D.q_eq_levelPrime hv)
      (fun _ _ hv ↦ or_iff_not_imp_left.2 ((D.isChosen_star_iff hv).2))
      D.levelPrime_prime D.levelPrime_injective hR.t_le hR.toIsConjSelfDualOfLevel
      (fun y : B.Eigensystem u ↦ (h_rep K u hu y.val y.prop).1) ϵ x (defect := defectBound D p)
      (fun v ↦ summand_defect_le_at_place hR.toIsMainSummandWeights (localChart p D.E v).inducesPlace.2)
      (sum_index_mul_defectBound_le hR.rank_mem.1 hR.t_le)
  obtain ⟨J, _, L, s, h_val, h_op⟩ := exists_ellVal_le_and_diagOp_mem_ellIntegralForm
    (level := level) (ranks := ranks) (weights := weights) (levelPlaceCount := 4 * D.f)
    (h := cyclotomicLossExponent p (D.halfGap ^ 2) D.chosenGroupOrder)
    hc (fun _ _ hv ↦ D.q_eq_levelPrime hv)
    (fun _ _ hv ↦ or_iff_not_imp_left.2 ((D.isChosen_star_iff hv).2)) h_groupOrder
    (fun _ hv ↦ placesDividing_union_subset_admissibleBadPlaces D p (.inr hv))
    (fun T hT ↦ card_le_of_subset_placesAboveM D (T := T) hT) hϑ
    D.algebraMap_mem_cycloField h_gap h_inf h_small hg₁_gen
    (fun a ha ↦ hg₁_dvd a (Set.Ioo_subset_Ioo_right h_rank ha))
    (oddClassLengthBoundingInteger_ne_zero D) h_odd_length (𝓧 := 𝓧) (x₀ := x₀)
    (fun x ⟨v, ⟨d, hd⟩, hvx⟩ ↦ by
      let _ : Decidable (x = x₀) := Classical.propDecidable _
      let d' := liftGeneratorDataAtSystem x x₀ d₀ d
      obtain ⟨wt, hR, h_trace, h_lat, h_sel⟩ := hv₀.exists_weights_hasTwistedLattice hx₀ hd hvx
      exact ⟨wt, d'.rep, hR, h_trace, d'.inertiaElement, d'.scalar, h_lat, h_sel⟩)
    h_sel_ne_top B (fun K _ u hu x hx ↦ (h_rep K u hu x hx).1)
      (fun K _ u hu x hx ↦ (h_rep K u hu x hx).2)
      (localDefect := localDefectBound D p) h_def hx₀_mem hx₀_base
  have h_val_old (x : B.Eigensystem L) (hx : x.val = x₀) :
      ellVal (ℓ := p) (D.chosenGroupOrder ^ 2 * s x) ≤
        liftValuationBound (card r) O.rankDiff ram sel (localDefectBound D p) (denominatorError D p) := by
    refine (h_val x hx).trans ?_
    unfold liftValuationBound
    exact add_le_add le_rfl (Nat.cast_le.2 (ribetError_le_denominatorError h_rank h_loss_le))
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  obtain ⟨G, h_eig, h_val, h_integral⟩ :=
    exists_linearMap_eq_smul_mem_integralForm h_span
      (fun v ⟨d, hd⟩ ↦ hd.typeProjection_eq_zero_or_mem_range c)
      hT hZc h_le h_base h_int hv₀c hx₀ s h_val_old h_op
  exact ⟨G, fun v d hv ↦ h_eig v ⟨d, hv⟩, h_val, h_integral⟩

/-- Denominators for a good twist. Let `ι.ιℓ` be the isomorphism from `ℂ` to the algebraic closure
of `ℚ_p` that `ι` chooses, and `ψ = ϑ.invAvatar` the `p`-adic avatar of `ϑ⁻¹` for it. Let
`β = projectionDenominatorValuationBound D p`, the sum of the local losses, the error terms and the valuation of
`D.chosenGroupOrder`. Assume: (i) the set
`ϑ.Q` is auxiliary for `ψ` and the places above `p` and the level (`admissibleBadPlaces D p`), with
ramification at most `twistRamificationAllowance p` (`IsAuxTwist`); (ii) `Z` is spanned by lift generators
(`IsLiftGenerator`): vectors of `Z` of a type `c` that forms a lift setting inside the image of `E`,
each lifting Hecke eigenvalues `z` with a main summand `R` for some pair `V` with
`O.u1Char = V.u1Char * ϑ.toAutChar`, where the Selmer group of `ψ R` with divisible coefficients has
length at most `twistedSelmerLengthBound p D`. Then `DenominatorLe` holds for `E` and `Z` with exponent `β log p`:
some operator on `Z` with determinant of `p`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log p))))` takes the projection to `Z` of each form integral at
`ι.ιℓ` and orthogonal to the false lifts to a form that is integral at `ι.ιℓ` and has integral
pairings with the forms integral at all places above `p`. -/
theorem denominatorLe_projectionDenominatorValuationBound_of_admissibleData {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    (ι : PadicIso p) (ϑ : D.Twist)
    (hϑ : IsAuxTwist (admissibleBadPlaces D p) ϑ.Q ϑ.invAvatar (twistRamificationAllowance p))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ (liftGenerators ϑ O E Z (twistedSelmerLengthBound p D))) :
    DenominatorLe ι.ιℓ O E Z (projectionDenominatorValuationBound D p * log p) := by
  let _ : PadicIso p := ι
  -- If no generator is nonzero, then `Z = ⊥` and the identity serves. Otherwise some generator
  -- exists; its lift-setting type bounds the rank and the automorphism groups, and
  -- `D.chosenGroupOrder • Λ` serves, with `Λ` of `exists_operator_ellVal_le_liftValuationBound`.
  set A : Set O.FormV := liftGenerators ϑ O E Z (twistedSelmerLengthBound p D)
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, ⟨by simp [h_rank], ?_⟩, ?_⟩
    · intro y' _ _
      rw [h_zero]
      exact zero_mem _
    · intro y' _ _ y _
      rw [h_zero, inner_zero_right, map_zero, norm_zero]
      exact zero_le_one
  obtain ⟨v, hv, -⟩ := h_gen
  obtain ⟨d, hd⟩ := hv
  have hc := hd.type_spec.2.1
  have h_rank_pos : 1 ≤ card r := hc.odd.1.pos
  have h_rankDiff_le := hc.rank_le.2
  have h_budget : liftValuationBound (card r) O.rankDiff (twistRamificationAllowance p) (twistedSelmerLengthBound p D)
      (localDefectBound D p) (denominatorError D p) +
      padicValNat p D.chosenGroupOrder ≤ card r * projectionDenominatorValuationBound D p :=
    add_denominatorError_le_mul_projectionDenominatorValuationBound h_rank_pos h_rankDiff_le le_rfl le_rfl
  have h_span_ne : Z ≤ span ℂ (A \ {0}) := by
    refine h_span.trans (span_le.2 fun v hv ↦ ?_)
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact zero_mem _
    · exact subset_span ⟨hv, hv_ne⟩
  have h_span_top : Z ≤ span ℂ (liftGenerators ϑ O E Z ⊤) :=
    h_span.trans (span_mono fun _ ⟨d, hd⟩ ↦ ⟨d, hd.mono le_top⟩)
  obtain ⟨Λ, -, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound (A := A \ {0}) (e := E)
      (ram := twistRamificationAllowance p) (sel := twistedSelmerLengthBound p D)
      (localDefect := localDefectBound D p) (error := denominatorError D p)
      (fun _ ⟨⟨_, hd⟩, _⟩ ↦ hd.mem) h_span_ne
      (fun _ ⟨⟨d, hd⟩, _⟩ ↦ ⟨d.eigenvalues, hd.hecke_spec.1⟩)
      (fun _ ⟨⟨d, hd⟩, hv_ne⟩ ↦ by
        obtain ⟨G, hG_eig, hG_bound, hG_int⟩ :=
          exists_linearMap_eq_smul_mem_integralForm_of_admissibleData ϑ hϑ ENNReal.coe_ne_top h_span_top hd hv_ne
        exact ⟨G, fun v ⟨⟨d', hd'⟩, _⟩ ↦ hG_eig v d' (hd'.mono le_top), hG_bound, hG_int⟩)
  exact denominatorLe_projectionDenominatorValuationBound ι (NeZero.ne _)
    (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_stdLevel) Λ h_eig h_int h_budget

end New.Selmer
