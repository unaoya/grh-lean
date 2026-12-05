module

public import KeyTheorems.GoodTwists.Denominators.DenominatorBound
public import New.LowerBound.RegularFamily.RibetBounds
import New.LowerBound.RegularFamily.RepresentationData
public import New.LowerBound.RegularFamily.LiftSettings
public import New.ThetaLift.PairLifts.RankOneProjectionBound

/-!
# Projection denominators for lift generators

The operator construction bounds the denominators for the projection to the lift space and
for the main-pair lines. The local lattice defects and the odd classes give the valuation
allowance, and the common class-stabiliser multiple clears the integral pairings.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

open ThetaLift.Selmer Real in
/-- If the projection to `Z` has denominator at most `exp β` per dimension and
source rank, the same operator clears it with any larger logarithmic allowance.
This generalizes `DenominatorLe.clearsProjection` from the standard lift space. -/
lemma ThetaLift.Selmer.DenominatorLe.clearsProjection
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] {embedding : ℂ ≃+* PadicAlgCl p}
    {O : DescentPair E r n} {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {β β' : ℝ}
    (h_denom : DenominatorLe embedding O e₀ Z β) (hββ' : β ≤ β') :
    ∃ Λ : Module.End ℂ Z, ClearsProjectionAt embedding O e₀ Z β' Λ := by
  obtain ⟨Λ, ⟨h_det, h_int⟩, -⟩ := h_denom
  refine ⟨Λ, ⟨?_, h_int⟩⟩
  calc
    exp (-(Module.finrank ℂ Z * (Fintype.card r * β'))) ≤
        exp (-(Module.finrank ℂ Z * (Fintype.card r * β))) := by gcongr
    _ ≤ ‖embedding Λ.det‖ := h_det

namespace GoodTwists.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

section LiftGenerators

variable {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
  {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`).
The parameter `d` specifies the labels, eigenvalues, main summand and twisted lattice data. -/
structure IsLiftGenerator (level : LiftLevel F) (ranks : LiftRankBounds)
    (weights : LiftWeightSchedule F) (ω : (w : FinPlace F) → MulChar (ResField w) ℂ)
    (places : LevelPlaces F) (groupOrder : ℕ) (ϑ : ClassField.Twist F levelModulus)
    (O : DescentPair F r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) (d : LiftGeneratorData p O) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form belongs to the specified lift-setting type. -/
  type_spec : y ∈ (typeProjection O d.labels).range ∧
    IsLiftSetting level.levelPrime level.chosenPlaces ω ranks.m ranks.r ranks.t O d.labels
      places ϑ.tamePart ∧
    (typeProjection O d.labels).range ≤ (O.groupAlgAction E).range
  /-- The specified eigensystem and main summand give the Hecke and Selmer data. -/
  hecke_spec : O.HasLiftHeckePolynomial y d.eigenvalues ∧
    IsConjSelfDualLiftTraceSummand (level.placesAboveLevel)
      level groupOrder ranks weights d.pair d.eigenvalues d.rep ∧ O.u1Char = d.pair.u1Char * ϑ.toAutChar ∧
    HasDivisibleSelmerLengthLe (level.placesAboveLevel) ϑ.invAvatar d.rep ϑ.Q d.inertiaElement d.scalar sel

/-- The set of forms that admit lift generator data. -/
def liftGenerators (level : LiftLevel F) (ranks : LiftRankBounds)
    (weights : LiftWeightSchedule F) (ω : (w : FinPlace F) → MulChar (ResField w) ℂ)
    (places : LevelPlaces F) (groupOrder : ℕ) (ϑ : ClassField.Twist F levelModulus)
    (O : DescentPair F r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) : Set O.FormV :=
  {y | ∃ d : LiftGeneratorData p O, IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel y d}

variable {level : LiftLevel F} {ranks : LiftRankBounds}
  {weights : LiftWeightSchedule F} {ω : (w : FinPlace F) → MulChar (ResField w) ℂ}
  {places : LevelPlaces F} {groupOrder : ℕ} {ϑ : ClassField.Twist F levelModulus}

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel sel' : ENNReal} {y : O.FormV} {d : LiftGeneratorData p O}
    (hy : IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel y d) (h_le : sel ≤ sel') :
    IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel' y d := by
  obtain ⟨hz, hR, hμ, h_sel⟩ := hy.hecke_spec
  exact ⟨hy.mem, hy.type_spec, hz, hR, hμ, h_sel.mono h_le⟩

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v : O.FormV} {d : LiftGeneratorData p O}
    (hv : IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel v d)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace F n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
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
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace F → ℕ → ℂ,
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
lemma IsLiftGenerator.exists_mainSummandWeights
    [Nonempty n] {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV} {d : LiftGeneratorData p O}
    (hv : IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel v d)
    {x : Isotypic (stdSpace F n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ wt : (F →+* ℂ) → Multiset ℤ,
      IsConjSelfDualWithInertiaBounds (n := r) (level.placesAboveLevel)
        level groupOrder ranks weights O.rankDiff wt d.rep ∧
      HasLiftTrace ϑ.invAvatar d.rep O.rankDiff (normalisedRep O x.galRep) ∧
      HasDivisibleSelmerLengthLe (level.placesAboveLevel) ϑ.invAvatar d.rep ϑ.Q d.inertiaElement d.scalar sel := by
  obtain ⟨hz, ⟨⟨wt, hR⟩, h_trace⟩, hμ, h_sel⟩ := hv.hecke_spec
  exact ⟨wt, hR, h_trace ϑ.hasWeight hμ hz (isEigenform hvx.mem hvx.ne_zero)
    (attached_galRep hvx.mem hvx.ne_zero), h_sel⟩

/-- Let `w` be a split place such that neither `w` nor its conjugate lies in `O.places`, the places
of the level of the pair `O`, and let `ξ` be any complex number. The Hecke polynomial operator at
`w`, evaluated at `ξ`, preserves the span of the lift generators (`IsLiftGenerator`): the forms in
`Z`, of a type compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of
`E`, that lift Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length
at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} (w : FinPlace F) (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O E Z sel) ∈
      (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_mem_invtSubmodule_heckePolyOnForms (fun y hy ↦ ?_) w hw hw_off ξ
  obtain ⟨d, hd⟩ := hy
  exact ⟨d.eigenvalues, hd.hecke_spec.1⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O E Z sel) ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O E Z sel)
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
lemma span_isLiftGenerator_mem_invtSubmodule
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    (∀ (w : FinPlace F) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O E Z sel) ∈
        (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule) ∧
    span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O E Z sel) ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

end LiftGenerators

/-- Use the distinguished lift data at `x₀` and the ordinary lift data at other systems. -/
def _root_.New.Selmer.liftGeneratorDataAtSystem {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} (x x₀ : Isotypic (stdSpace E n) (O.columnCount, O.detExp))
    [Decidable (x = x₀)] (d₀ d : LiftGeneratorData p O) : LiftGeneratorData p O :=
  if x = x₀ then d₀ else d

open New.Selmer (liftGeneratorDataAtSystem)

section LiftGenerators

variable {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
  {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

variable {level : LiftLevel F} {ranks : LiftRankBounds}
  {weights : LiftWeightSchedule F} {ω : (w : FinPlace F) → MulChar (ResField w) ℂ}
  {places : LevelPlaces F} {groupOrder : ℕ} {ϑ : ClassField.Twist F levelModulus}

/-- Use the distinguished lift generator's data at `x₀` and the current generator's data at the
other systems. The chosen data give main-summand weights, the lift trace and a twisted lattice,
with the Selmer bound at `x₀`. -/
lemma IsLiftGenerator.exists_weights_hasTwistedLattice
    [Nonempty n] {O : DescentPair F r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace F n) (O.columnCount, O.detExp)}
    {d₀ d : LiftGeneratorData p O} [Decidable (x = x₀)]
    (hv₀ : IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z sel v₀ d₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator level ranks weights ω places groupOrder ϑ O E Z ⊤ v d) (hx : IsNonzeroIn v x) :
    let d' := liftGeneratorDataAtSystem x x₀ d₀ d
    ∃ wt : (F →+* ℂ) → Multiset ℤ,
      IsConjSelfDualWithInertiaBounds (n := r) (level.placesAboveLevel)
        level groupOrder ranks weights O.rankDiff wt d'.rep ∧
      HasLiftTrace ϑ.invAvatar d'.rep O.rankDiff (normalisedRep O x.galRep) ∧
      HasTwistedLattice ϑ.invAvatar d'.rep d'.inertiaElement d'.scalar ∧
        (x = x₀ → HasDivisibleSelmerLengthLe (level.placesAboveLevel) ϑ.invAvatar d'.rep ϑ.Q d'.inertiaElement d'.scalar sel) := by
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

end LiftGenerators

/-- When the lift setting uses a chosen family and a finite twist support, the descent pair's
twist places have exactly that support. -/
lemma IsLiftSetting.range_twistPlace_ofFamilyAndFinset
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {level : LiftLevel F} {ranks : LiftRankBounds} {O : DescentPair F r n}
    {ω θ : (w : FinPlace F) → MulChar (ResField w) ℂ}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {I : Type} [Fintype I] {chosen : I → FinPlace F} {Q : Finset (FinPlace F)}
    {apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥Q → FinPlace F))}
    (hc : level.IsLiftSetting ranks ω O c (LevelPlaces.ofFamilyAndFinset chosen Q apart) θ) :
    Set.range O.twistPlace = Q := by
  rw [hc.toLevelPlaces_eq]
  exact Subtype.range_coe

/-- If the level character is trivial off the chosen places, the tame character at each
twist place of the descent pair is the twist character. -/
lemma IsLiftSetting.tamePart_twistPlace_eq
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {level : LiftLevel F} {ranks : LiftRankBounds} {O : DescentPair F r n}
    {ω θ : (w : FinPlace F) → MulChar (ResField w) ℂ} {places : LevelPlaces F}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω O c places θ)
    (h_ω : ∀ w ∉ level.chosenPlaces, ω w = 1) (i : O.TwistIndex) :
    O.tamePart (O.twistPlace i) = θ (O.twistPlace i) := by
  have h_not_chosen : O.twistPlace i ∉ level.chosenPlaces := by
    intro hw
    rw [← hc.chosenPlaces_eq] at hw
    obtain ⟨j, hj⟩ := hw
    have heq : Sum.elim O.chosenPlace O.twistPlace (Sum.inl j) =
        Sum.elim O.chosenPlace O.twistPlace (Sum.inr i) := hj
    exact Sum.inl_ne_inr (O.toLevelPlaces.apart.injective heq)
  obtain ⟨j, -, hj⟩ := hc.tameExponent_spec
  simp [hj, h_ω _ h_not_chosen]

/-- The split level of the projection operators has a common inertia order for
both ranks, trivial tame characters off the chosen places and at most
`4 * Core.numInfPlaces F` places over the level primes. -/
structure LiftLevel.HasProjectionLevel {F : Type} [Field F] [CMType F]
    (level : LiftLevel F) (ranks : LiftRankBounds)
    (ω : (w : FinPlace F) → MulChar (ResField w) ℂ) (groupOrder : ℕ) : Prop where
  isSplit : level.IsSplit
  isCommonInertiaOrder : level.IsCommonInertiaOrder (max ranks.r (ranks.t - 1)) groupOrder
  tamePart_eq_one_off : ∀ w ∉ level.chosenPlaces, ω w = 1
  card_placesAboveLevel_le : ∀ T : Finset (FinPlace F), (T : Set (FinPlace F)) ⊆ level.placesAboveLevel →
    T.card ≤ 4 * Core.numInfPlaces F

open Period Lift CoeffRing NumberField in
open scoped NumberField in
/-- Lift generators give a scalar operator on each generator that takes the projected integral
forms orthogonal to false lifts back into the integral form, with a bound on the scalar valuation.
The local defect and the cyclotomic and odd-class contributions determine the bound.
The operator is used in `denominatorLe_of_lift_generators`. -/
lemma exists_integral_projection_operator
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {groupOrder : ℕ}
    {I : Type} [Fintype I] {chosen : I → FinPlace F}
    (ϑ : ClassField.Twist F levelModulus)
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace F)))
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    -- Level, twist and generators
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    (chosenGL_dvd : Nat.card (O.ChosenGL r) ∣ groupOrder)
    (classAut_dvd : ∀ g : Gf F n, Nat.card (classAut (stdSpace F n).Γf (stdLevel F n) g) ∣ groupOrder)
    {bad : Finset (FinPlace F)} (h_bad : placesDividing F p ∪ level.placesAboveLevel ⊆ bad)
    {ram sel : ENNReal} (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    (h_span : Z ≤ span ℂ
      (liftGenerators level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ O E Z ⊤))
    {v₀ : O.FormV} {d₀ : LiftGeneratorData p O}
    (hv₀ : IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
      groupOrder ϑ O E Z sel v₀ d₀) (hv₀_ne : v₀ ≠ 0)
    -- Weights and jumps
    (windows : LiftJumpWindows F)
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_letters : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ᶠ A : CoeffRing p in Filter.atTop,
        ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) A)
          (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
          LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding A g ζ)
            (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ windows.highPlaces)
            (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (ranks.k * ranks.t) weights.halfGap T s)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_inertia : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ i : Fin 2, p = level.levelPrime i → Function.Surjective 𝒥.toGp)
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : F →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    -- Cyclotomic estimates
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : F, algebraMap F Ω x ∈ cycloField conductor)
    (h_conductor_gap : conductor + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces F)
    -- Odd-class bound
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < ranks.t, ∀ ν : ℕ,
      Module.length A (shaOdd p F A a ν) ≤ IsDiscreteValuationRing.addVal A oddBound) :
    let defect := tameCrystallineDefectBound p primary
      (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
      ranks.m ranks.k weights.halfGap windows.highBase
    let localDefect := localDefectPerRankBound (Core.numInfPlaces F) defect
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace F n).AlgebraicForm (O.columnCount, O.detExp),
      (∀ (v : O.FormV) (d : LiftGeneratorData p O),
        IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
          groupOrder ϑ O E Z ⊤ v d → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := p) (ιℓ μ) ≤ liftValuationBound (card r) O.rankDiff ram sel localDefect
          (ribetErrorAtGroupVal ranks.t (Core.numInfPlaces F) (padicValNat p oddBound)
            (padicValNat p groupOrder) weights.halfGap)) ∧
      ∀ y : O.FormV, y ∈ IntegralForm (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ IntegralForm (PadicPlace.ofIso ιℓ) := by
  dsimp only
  let defect := tameCrystallineDefectBound p primary
    (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
    ranks.m ranks.k weights.halfGap windows.highBase
  let localDefect := localDefectPerRankBound (Core.numInfPlaces F) defect
  let _ : NeZero groupOrder := ⟨h_level.isCommonInertiaOrder.pos.ne'⟩
  let places := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart
  set A : Set O.FormV := liftGenerators level ranks weights ω places groupOrder ϑ O E Z ⊤ with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y ⟨_, hy⟩ ↦ hy.mem) h_span
  let 𝓧 : Set (Isotypic (stdSpace F n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  let c := d₀.labels
  have hv₀c : v₀ ∈ (typeProjection O c).range := hv₀.type_spec.1
  obtain ⟨hc, h_le⟩ := hv₀.type_spec.2
  have h_system : ∃ x₀ : Isotypic (stdSpace F n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  obtain ⟨x₀, hx₀⟩ := h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  have h_chosen (i : O.ChosenIndex) : O.chosenPlace i ∈ level.placesAboveLevel :=
    h_level.isSplit.chosen_above_level (hc.chosenPlace_mem i)
  let B := baseLevelOfLabels O groupOrder c classAut_dvd
  obtain ⟨h_base, h_int, h_rep⟩ := baseLevelOfLabels_spec
    (fun _ ↦ (star_mem_placesAbovePrimes level.levelPrime).2) h_chosen h_bad
    hc.range_twistPlace_ofFamilyAndFinset hϑ.1 ϑ.hasWeight ϑ.tamePart_eq_one ϑ.tamePart_ne_one
    (hc.tamePart_twistPlace_eq h_level.tamePart_eq_one_off)
    hc.not_isRoot_scaledTypePoly chosenGL_dvd classAut_dvd
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, ⟨d₀, hv₀.mono le_top⟩, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  obtain ⟨h_loss_le, h_small⟩ := cyclotomicLossExponent_spec p (weights.halfGap ^ 2) groupOrder
  have h_halfGap_le_sq := Nat.le_self_pow two_ne_zero weights.halfGap
  have h_cutoff_pos := (h_sizes 0 (Nat.zero_le _)).bound_pos
  have hk : 0 < ranks.k := Nat.pos_of_mul_pos_right h_cutoff_pos
  have h_pos : 0 < ranks.t := Nat.pos_of_mul_pos_left h_cutoff_pos
  have h_sq : 2 ≤ weights.halfGap ^ 2 :=
    (by omega : 2 ≤ weights.halfGap).trans h_halfGap_le_sq
  have h_conductor_le : conductor ≤ weights.halfGap := by omega
  have h_length_le : ranks.t ≤ weights.halfGap := by omega
  obtain ⟨g₁, hg₁_gen, hg₁_dvd⟩ :=
    exists_cyclotomicGenerator_pow_sub_one_dvd_of_prime_powers (p := p)
      h_cyclotomic h_level.isSplit.levelPrime_prime (h_level.isSplit.levelPrime_injective.ne (by decide))
      h_level.isSplit.norm_eq_levelPrime h_level.isCommonInertiaOrder.pos
      (fun i d hd ↦ h_level.isCommonInertiaOrder.pow_sub_one_dvd i d hd.1
        ((show d ≤ ranks.t - 1 by have := hd.2; omega).trans (le_max_right _ _)))
      (h_conductor_le.trans h_halfGap_le_sq) (h_length_le.trans h_halfGap_le_sq)
  have h_rank : O.rankDiff ≤ ranks.t := hc.rank_le.2
  have h_gap : conductor + O.rankDiff < weights.halfGap :=
    (Nat.add_le_add_left h_rank _).trans_lt h_conductor_gap
  have h_def (K : Type) [Finite K] (u : K → FinPlace F)
      (hu : ∀ k, u k ∉ bad)
      (x : B.Eigensystem u) {wt : (F →+* ℂ) → Multiset ℤ} {R : GalRep p F r}
      (hR : IsConjSelfDualWithInertiaBounds level.placesAboveLevel level groupOrder
        ranks weights O.rankDiff wt R)
      (ϵ : Sigma (SummandCoordIndex r (t := O.rankDiff)) ≃ n) :
      HasLiftLocalDefectBound (fun y : B.Eigensystem u ↦ normalisedRep O y.val.galRep)
        R ϵ x localDefect :=
    eventually_exists_inClass_sum_dualDefect_le (level := level) (ranks := ranks) hc
      h_level.isSplit.norm_eq_levelPrime h_level.isSplit.above_level_chosen_or_conj
      h_level.isSplit.levelPrime_prime h_level.isSplit.levelPrime_injective hR.t_le hR.toIsConjSelfDualOfLevel
      (fun y : B.Eigensystem u ↦ (h_rep K u hu y.val y.prop).1) ϵ x (defect := defect)
      (fun v ↦ normLength_dualDefect_le_of_isSummandClass (localChart p F v).inducesPlace.2
        hR.toIsMainSummandWeights windows h_windows.weight_eq_start_add h_windows.halfGap_add_lt_weight
        h_pos hk h_three_t h_sq h_low h_sizes
        (h_letters (localChart p F v).inducesPlace.2)
        (h_inertia (localChart p F v).inducesPlace.2) (fun j _ ↦ h_large j)
        (fun j hj {_} hx hx_le ↦
          two_mul_tame_exponent_le_tameCrystallineDefectBound h_primary_ne
            (hj.symm ▸ h_primary j) hx hx_le)
        (crystalline_bound_le_tameCrystallineDefectBound hk))
      (sum_index_mul_defectBound_le defect h_pos hR.rank_mem.1 hR.t_le)
  obtain ⟨J, _, L, s, h_val, h_op⟩ := exists_ellVal_le_and_diagOp_mem_ellIntegralForm
    (level := level) (ranks := ranks) (weights := weights) (levelPlaceCount := 4 * Core.numInfPlaces F)
    (h := cyclotomicLossExponent p (weights.halfGap ^ 2) groupOrder)
    hc h_level.isSplit.norm_eq_levelPrime h_level.isSplit.above_level_chosen_or_conj
    (h_level.isCommonInertiaOrder.of_le (le_max_left _ _))
    (fun _ hv ↦ h_bad (.inr hv)) h_level.card_placesAboveLevel_le hϑ h_cyclotomic h_gap h_inf h_small hg₁_gen
    (fun a ha ↦ hg₁_dvd a (Set.Ioo_subset_Ioo_right h_rank ha))
    h_oddBound (h_odd_length.mono fun _ h a ha ν ↦ h a (ha.trans_le h_rank) ν) (𝓧 := 𝓧) (x₀ := x₀)
    (fun x ⟨v, ⟨d, hd⟩, hvx⟩ ↦ by
      let _ : Decidable (x = x₀) := Classical.propDecidable _
      let d' := liftGeneratorDataAtSystem x x₀ d₀ d
      obtain ⟨wt, hR, h_trace, h_lat, h_sel⟩ := hv₀.exists_weights_hasTwistedLattice hx₀ hd hvx
      exact ⟨wt, d'.rep, hR, h_trace, d'.inertiaElement, d'.scalar, h_lat, h_sel⟩)
    h_sel_ne_top B (fun K _ u hu x hx ↦ (h_rep K u hu x hx).1)
      (fun K _ u hu x hx ↦ (h_rep K u hu x hx).2)
      (localDefect := localDefect) h_def hx₀_mem hx₀_base
  have h_val_old (x : B.Eigensystem L) (hx : x.val = x₀) :
      ellVal (ℓ := p) (groupOrder ^ 2 * s x) ≤
        liftValuationBound (card r) O.rankDiff ram sel (localDefect)
          (ribetErrorAtGroupVal ranks.t (Core.numInfPlaces F)
            (padicValNat p oddBound)
            (padicValNat p groupOrder) weights.halfGap) := by
    refine (h_val x hx).trans ?_
    unfold liftValuationBound
    exact add_le_add le_rfl (Nat.cast_le.2 (by
      simpa only [ribetErrorAtGroupVal] using
        (ribetError_le_of_bounds (halfGap := weights.halfGap) h_rank h_loss_le)))
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (level := level) (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  obtain ⟨G, h_eig, h_val, h_integral⟩ :=
    exists_linearMap_eq_smul_mem_integralForm h_span
      (fun v ⟨d, hd⟩ ↦ hd.typeProjection_eq_zero_or_mem_range c)
      hT hZc h_le h_base h_int hv₀c hx₀ s h_val_old h_op
  exact ⟨G, fun v d hv ↦ h_eig v ⟨d, hv⟩, h_val, h_integral⟩

open NumberFields.Selmer in
/-- A space spanned by lifts with labels and Hecke eigensystems is spanned by
lift generators if each reference eigensystem has a main summand whose twist
has short Selmer length. Formerly `New.Selmer.denominatorLe_range_goodLift`
assembled this data for the standard space of good lifts. -/
lemma le_span_liftGenerators_of_mainSummands
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {places : LevelPlaces F} {groupOrder : ℕ}
    {ϑ : ClassField.Twist F levelModulus} {O O₀ : DescentPair F r n}
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    {occurs : (FinPlace F × ℕ → ℂ) → Prop}
    (h_char : O.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_span : Z ≤ span ℂ {y ∈ Z |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c places ϑ.tamePart ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e).range) ∧
      ∃ q, occurs q ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))})
    (h_summand : ∀ q, occurs q →
      ∃ R : GalRep p F r,
        IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀
          (fun w i ↦ q (w, i)) R ∧
        ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
          HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar R ϑ.Q γ ζ sel) :
    Z ≤ span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ O e Z sel) := by
  refine h_span.trans (span_mono ?_)
  rintro y ⟨h_mem, ⟨c, hc⟩, q, hq, h_lifts⟩
  obtain ⟨R, hR, γ, ζ, h_length⟩ := h_summand q hq
  exact ⟨⟨c, (fun w i ↦ q (w, i)), R, O₀, γ, ζ⟩, h_mem, hc, h_lifts, hR, h_char, h_length⟩

open NumberFields.Selmer in
/-- The lift of the trivial rank-one eigensystem is a lift generator for its line
when its untwisted main summand has short Selmer length after twisting.
Formerly `New.Selmer.denominatorLe_span_normalizedPairLift` assembled these
hypotheses for the standard main pair. -/
lemma span_pairLift_le_span_liftGenerators
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
    {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData F n) [DecidableEq X.descentPair.ChosenIndex]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {places : LevelPlaces F} {groupOrder : ℕ}
    {ϑ : ClassField.Twist F levelModulus} {O₀ : DescentPair F Unit n}
    {sel : ENNReal} {R : GalRep p F Unit}
    (h_char : X.descentPair.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_setting : level.IsLiftSetting ranks ω X.descentPair
      (fun _ ↦ Polynomial.X - 1) places ϑ.tamePart)
    (hR : IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀ 1 R)
    (h_selmer : ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar R ϑ.Q γ ζ sel) :
    (ℂ ∙ X.pairLift) ≤ span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ X.descentPair
      (tupleIdem Unit fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ X.pairLift) sel) := by
  obtain ⟨γ, ζ, h_length⟩ := h_selmer
  refine span_mono (Set.singleton_subset_iff.2 ?_)
  refine ⟨⟨(fun _ ↦ Polynomial.X - 1), 1, R, O₀, γ, ζ⟩,
    mem_span_singleton_self _, ⟨?_, h_setting, le_rfl⟩,
    X.hasLiftHeckePolynomial_pairLift, hR, h_char, h_length⟩
  -- The decidable equality of the label index is supplied by the caller.
  convert X.pairLift_mem_range_typeProjection

section ProjectionDenominators

open Period Lift CoeffRing NumberField
open scoped NumberField

variable {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [ι : PadicIso p]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {groupOrder : ℕ}
    {I : Type} [Fintype I] {chosen : I → FinPlace F}
    {ram sel : ENNReal} (ϑ : ClassField.Twist F levelModulus)
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace F)))

/-- If the lift generators span `Z`, then `DenominatorLe ι.ιℓ O E Z (bound * log p)`
under the integral projection operator estimates for the split level.
Construct the operator at each nonzero lift generator and assemble them on the span. -/
theorem denominatorLe_of_lift_generators
    -- Level and twist
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    {bad : Finset (FinPlace F)} (h_bad : placesDividing F p ∪ level.placesAboveLevel ⊆ bad)
    (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    -- Weights and jumps
    (windows : LiftJumpWindows F)
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_letters : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ᶠ A : CoeffRing p in Filter.atTop,
        ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) A)
          (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
          LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding A g ζ)
            (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ windows.highPlaces)
            (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (ranks.k * ranks.t) weights.halfGap T s)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_inertia : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ i : Fin 2, p = level.levelPrime i → Function.Surjective 𝒥.toGp)
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : F →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    -- Cyclotomic estimates
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : F, algebraMap F Ω x ∈ cycloField conductor)
    (h_conductor_gap : conductor + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces F)
    -- Odd-class bound
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < ranks.t, ∀ ν : ℕ,
      Module.length A (shaOdd p F A a ν) ≤ IsDiscreteValuationRing.addVal A oddBound)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {bound : NNReal}
    (h_span : Z ≤ span ℂ
      (liftGenerators level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ O E Z sel))
    (chosenGL_dvd : ∀ v d, IsLiftGenerator level ranks weights ω
      (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) groupOrder ϑ O E Z sel v d →
      Nat.card (O.ChosenGL r) ∣ groupOrder)
    (classAut_dvd : ∀ v d, IsLiftGenerator level ranks weights ω
      (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) groupOrder ϑ O E Z sel v d →
      ∀ K ≤ stdLevel F n, ∀ g : Gf F n, Nat.card (classAut stdRatPoints K g) ∣ groupOrder)
    (h_budget :
      let defect := tameCrystallineDefectBound p primary
        (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
        ranks.m ranks.k weights.halfGap windows.highBase
      let localDefect := localDefectPerRankBound (Core.numInfPlaces F) defect
      let error := ribetErrorAtGroupVal ranks.t (Core.numInfPlaces F) (padicValNat p oddBound)
        (padicValNat p groupOrder) weights.halfGap
      ∀ v d, IsLiftGenerator level ranks weights ω
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) groupOrder ϑ O E Z sel v d →
        liftValuationBound (card r) O.rankDiff ram sel localDefect error + padicValNat p groupOrder ≤
          card r * bound) :
    DenominatorLe ι.ιℓ O E Z (bound * log p) := by
  let A : Set O.FormV := liftGenerators level ranks weights ω
    (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) groupOrder ϑ O E Z sel
  have h_span_top : Z ≤ span ℂ
      (liftGenerators level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ O E Z ⊤) :=
    h_span.trans (span_mono fun _ ⟨d, hd⟩ ↦ ⟨d, hd.mono le_top⟩)
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, ⟨by simp [h_rank], ?_⟩, ?_⟩
    · intro y _ _
      rw [h_zero]
      exact zero_mem _
    · intro y _ _ z _
      rw [h_zero, inner_zero_right, map_zero, norm_zero]
      exact zero_le_one
  obtain ⟨v, hv, -⟩ := h_gen
  have h_span_ne : Z ≤ span ℂ (A \ {0}) := by
    refine h_span.trans (span_le.2 fun w hw ↦ ?_)
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exact zero_mem _
    · exact subset_span ⟨hw, hw_ne⟩
  obtain ⟨Λ, -, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound (A := A \ {0}) (e := E) (ram := ram) (sel := sel)
      (fun _ ⟨⟨_, hd⟩, _⟩ ↦ hd.mem) h_span_ne
      (fun _ ⟨⟨d, hd⟩, _⟩ ↦ ⟨d.eigenvalues, hd.hecke_spec.1⟩)
      (fun w ⟨⟨d, hd⟩, hw_ne⟩ ↦ by
        obtain ⟨G, hG_eig, hG_bound, hG_int⟩ := exists_integral_projection_operator ϑ apart h_level
          (chosenGL_dvd w d hd) (classAut_dvd w d hd _ le_rfl) h_bad
          hϑ h_sel_ne_top h_span_top hd hw_ne windows h_windows h_letters h_primary_ne
          h_primary h_inertia h_large h_three_t h_low h_sizes h_cyclotomic
          h_conductor_gap h_inf h_oddBound h_odd_length
        exact ⟨G, fun u ⟨⟨d', hd'⟩, _⟩ ↦ hG_eig u d' (hd'.mono le_top), hG_bound, hG_int⟩)
  obtain ⟨d, hd⟩ := hv
  exact denominatorLe_projectionDenominatorValuationBound ι h_level.isCommonInertiaOrder.pos.ne'
    (classAut_dvd v d hd _ levelOf_le_stdLevel) Λ h_eig h_int (h_budget v d hd)

/-- At an auxiliary twist, the good lift space and the main-pair lines satisfy
`HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound`.
The main summands give lift generators for both denominator estimates. -/
theorem _root_.ThetaLift.Selmer.HasProjectionAndPairingBounds.of_lift_summands
    -- Level and twist
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    {bad : Finset (FinPlace F)} (h_bad : placesDividing F p ∪ level.placesAboveLevel ⊆ bad)
    (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    -- Weights and jumps
    (windows : LiftJumpWindows F)
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_letters : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ᶠ A : CoeffRing p in Filter.atTop,
        ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) A)
          (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
          LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding A g ζ)
            (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ windows.highPlaces)
            (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (ranks.k * ranks.t) weights.halfGap T s)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_inertia : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ i : Fin 2, p = level.levelPrime i → Function.Surjective 𝒥.toGp)
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : F →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    -- Cyclotomic estimates
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : F, algebraMap F Ω x ∈ cycloField conductor)
    (h_conductor_gap : conductor + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces F)
    -- Odd-class bound
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < ranks.t, ∀ ν : ℕ,
      Module.length A (shaOdd p F A a ν) ≤ IsDiscreteValuationRing.addVal A oddBound)
    {r n Pair : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {O O₀ : DescentPair F r n} {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {pairData : ∀ a, LValueData F (pairRank a)} {pairRef : ∀ a, DescentPair F Unit (pairRank a)}
    {liftVector : ∀ a, (pairData a).descentPair.FormV}
    {occurs : (FinPlace F × ℕ → ℂ) → Prop} {R : Pair → GalRep p F Unit}
    {bound : NNReal} {projectionBound mainPairBound : ℝ}
    (h_char : O.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_lift_span : Z ≤ span ℂ {y ∈ Z |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
      ∃ q, occurs q ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))})
    (h_summand : ∀ q, occurs q → ∃ T : GalRep p F r,
      IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀
        (fun w i ↦ q (w, i)) T ∧
      ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar T ϑ.Q γ ζ sel)
    (h_pair_char : ∀ a, (pairData a).descentPair.u1Char = (pairRef a).u1Char * ϑ.toAutChar)
    (h_pair_setting : ∀ a, level.IsLiftSetting ranks ω (pairData a).descentPair
      (fun _ ↦ Polynomial.X - 1) (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart)
    (h_pair_rep : ∀ a, IsConjSelfDualLiftTraceSummand level.placesAboveLevel
      level groupOrder ranks weights (pairRef a) 1 (R a))
    (h_pair_selmer : ∀ a, ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar (R a) ϑ.Q γ ζ sel)
    (h_line : ∀ a, ℂ ∙ liftVector a = ℂ ∙ (pairData a).pairLift)
    (h_free : ∀ a (g : Gf F Unit), classAut stdRatPoints (pairData a).chosenLevel g = ⊥)
    (h_projection_budget : (bound : ℝ) * log p ≤ projectionBound)
    (h_pair_budget : ∀ a, (bound : ℝ) * log p +
      padicValNat p (Nat.card (StdClasses (pairData a).chosenLevel)) * log p ≤ mainPairBound)
    (chosenGL_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d → Nat.card (Q.ChosenGL i) ∣ groupOrder)
    (classAut_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d →
        ∀ K ≤ stdLevel F k, ∀ g : Gf F k, Nat.card (classAut stdRatPoints K g) ∣ groupOrder)
    (h_budget :
      let defect := tameCrystallineDefectBound p primary
        (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
        ranks.m ranks.k weights.halfGap windows.highBase
      let localDefect := localDefectPerRankBound (Core.numInfPlaces F) defect
      let error := ribetErrorAtGroupVal ranks.t (Core.numInfPlaces F) (padicValNat p oddBound)
        (padicValNat p groupOrder) weights.halfGap
      ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
        {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
        IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
          groupOrder ϑ Q e U sel v d →
        liftValuationBound (card i) Q.rankDiff ram sel localDefect error + padicValNat p groupOrder ≤
          card i * bound) :
    HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound := by
  classical
  have h_projection := denominatorLe_of_lift_generators (bound := bound)
    ϑ apart h_level h_bad hϑ h_sel_ne_top windows h_windows h_letters
    h_primary_ne h_primary h_inertia h_large h_three_t h_low h_sizes h_cyclotomic
    h_conductor_gap h_inf h_oddBound h_odd_length
    (le_span_liftGenerators_of_mainSummands h_char h_lift_span h_summand)
    chosenGL_dvd classAut_dvd h_budget
  refine ⟨h_projection.clearsProjection h_projection_budget, fun a _ _ hΞ hΞ' ↦ ?_⟩
  have h_pair := denominatorLe_of_lift_generators (bound := bound)
    ϑ apart h_level h_bad hϑ h_sel_ne_top windows h_windows h_letters
    h_primary_ne h_primary h_inertia h_large h_three_t h_low h_sizes h_cyclotomic
    h_conductor_gap h_inf h_oddBound h_odd_length
    (span_pairLift_le_span_liftGenerators (pairData a) (h_pair_char a)
      (h_pair_setting a) (h_pair_rep a) (h_pair_selmer a))
    chosenGL_dvd classAut_dvd h_budget
  simpa only [h_line a] using
    (h_pair.norm_inner_starProjection_le (pairData a) (h_free a) hΞ hΞ').trans
      (exp_le_exp.2 (h_pair_budget a))

end ProjectionDenominators

section CyclotomicProjectionDenominators

open Period Lift CoeffRing NumberField
open scoped NumberField

variable {P : Parameters} {stage p levelModulus : ℕ} [ThePrime p] [ι : PadicIso p]
    {level : LiftLevel (P.E stage)} {ranks : LiftRankBounds} {weights : LiftWeightSchedule (P.E stage)}
    {ω : (w : FinPlace (P.E stage)) → MulChar (ResField w) ℂ} {groupOrder : ℕ}
    {I : Type} [Fintype I] {chosen : I → FinPlace (P.E stage)}
    {ram sel : ENNReal} (ϑ : ClassField.Twist (P.E stage) levelModulus)
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E stage))))

/-- At an auxiliary twist in a cyclotomic tower, lifts with a sparse set of high
places have projection and main-pair denominator bounds. The high-place signs
give the Kummer letters, the conductor congruence splits the level completions,
and the odd-class allowance is the bound for the tower conductor. -/
theorem _root_.ThetaLift.Selmer.HasProjectionAndPairingBounds.of_lift_summands_at_cyclotomicTower
    -- Level and twist
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    {bad : Finset (FinPlace (P.E stage))} (h_bad : placesDividing (P.E stage) p ∪ level.placesAboveLevel ⊆ bad)
    (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    -- Weights and jumps
    (windows : LiftJumpWindows (P.E stage))
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_sparse : P.IsSparse stage (ranks.k * ranks.t) windows.highPlaces)
    (h_class : ∀ τ ∈ windows.highPlaces, P.placeClass (P.q₀.dvd_mul_right (towerDeg stage)) τ = -1)
    (h_degree : Nat.card ((P.E stage) →+* ℂ) ≤ weights.halfGap)
    (h_cutoff : P.q₀ * P.d ≤ ranks.k * ranks.t) (h_gap : weights.halfGap ^ 3 ≤ (2 ^ stage) ^ 12)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_split_mod : ∀ j, level.levelPrime j ≡ 1 [MOD P.q₁ stage * P.d])
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : (P.E stage) →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    (h_conductor_gap : P.q₁ stage * P.d + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces (P.E stage))
    {r n Pair : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {O O₀ : DescentPair (P.E stage) r n} {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {pairData : ∀ a, LValueData (P.E stage) (pairRank a)} {pairRef : ∀ a, DescentPair (P.E stage) Unit (pairRank a)}
    {liftVector : ∀ a, (pairData a).descentPair.FormV}
    {occurs : (FinPlace (P.E stage) × ℕ → ℂ) → Prop} {R : Pair → GalRep p (P.E stage) Unit}
    {bound : NNReal} {projectionBound mainPairBound : ℝ}
    (h_char : O.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_lift_span : Z ≤ span ℂ {y ∈ Z |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
      ∃ q, occurs q ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))})
    (h_summand : ∀ q, occurs q → ∃ T : GalRep p (P.E stage) r,
      IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀
        (fun w i ↦ q (w, i)) T ∧
      ∃ (γ : Gal(Ω/(P.E stage))) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar T ϑ.Q γ ζ sel)
    (h_pair_char : ∀ a, (pairData a).descentPair.u1Char = (pairRef a).u1Char * ϑ.toAutChar)
    (h_pair_setting : ∀ a, level.IsLiftSetting ranks ω (pairData a).descentPair
      (fun _ ↦ Polynomial.X - 1) (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart)
    (h_pair_rep : ∀ a, IsConjSelfDualLiftTraceSummand level.placesAboveLevel
      level groupOrder ranks weights (pairRef a) 1 (R a))
    (h_pair_selmer : ∀ a, ∃ (γ : Gal(Ω/(P.E stage))) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar (R a) ϑ.Q γ ζ sel)
    (h_line : ∀ a, ℂ ∙ liftVector a = ℂ ∙ (pairData a).pairLift)
    (h_free : ∀ a (g : Gf (P.E stage) Unit), classAut stdRatPoints (pairData a).chosenLevel g = ⊥)
    (h_projection_budget : (bound : ℝ) * log p ≤ projectionBound)
    (h_pair_budget : ∀ a, (bound : ℝ) * log p +
      padicValNat p (Nat.card (StdClasses (pairData a).chosenLevel)) * log p ≤ mainPairBound)
    (chosenGL_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair (P.E stage) i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d → Nat.card (Q.ChosenGL i) ∣ groupOrder)
    (classAut_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair (P.E stage) i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d →
        ∀ K ≤ stdLevel (P.E stage) k, ∀ g : Gf (P.E stage) k, Nat.card (classAut stdRatPoints K g) ∣ groupOrder)
    (h_budget :
      let defect := tameCrystallineDefectBound p primary
        (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
        ranks.m ranks.k weights.halfGap windows.highBase
      let localDefect := localDefectPerRankBound (Core.numInfPlaces (P.E stage)) defect
      let oddBound := oddClassLengthBoundingInteger ranks.t
        (P.algebraMap_mem_cycloField (s := stage))
      let error := ribetErrorAtGroupVal ranks.t (Core.numInfPlaces (P.E stage)) (padicValNat p oddBound)
        (padicValNat p groupOrder) weights.halfGap
      ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
        {Q : DescentPair (P.E stage) i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
        IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
          groupOrder ϑ Q e U sel v d →
        liftValuationBound (card i) Q.rankDiff ram sel localDefect error + padicValNat p groupOrder ≤
          card i * bound) :
    HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound := by
  have h_cyclotomic := P.algebraMap_mem_cycloField (s := stage)
  exact HasProjectionAndPairingBounds.of_lift_summands ϑ apart h_level h_bad hϑ h_sel_ne_top
    windows h_windows
    (fun h_group ↦ eventually_exists_lettersReadThick_of_cyclotomicPlaces h_group
      h_sparse h_class h_degree h_cutoff h_gap)
    h_primary_ne h_primary
    (fun h_group j hj g ↦ mem_range_of_modEq_one h_group (hj.symm ▸ h_split_mod j) g)
    h_large h_three_t h_low h_sizes h_cyclotomic h_conductor_gap h_inf
    (oddClassLengthBoundingInteger_ne_zero ranks.t h_cyclotomic)
    (eventually_length_shaOdd_le (lengthBound := ranks.t) p h_cyclotomic)
    h_char h_lift_span h_summand h_pair_char h_pair_setting h_pair_rep h_pair_selmer
    h_line h_free h_projection_budget h_pair_budget chosenGL_dvd classAut_dvd h_budget

end CyclotomicProjectionDenominators

end GoodTwists.Selmer

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-! ## Standard data -/

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`).
The parameter `d` specifies the labels, eigenvalues, main summand and twisted lattice data. -/
abbrev IsLiftGenerator {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
    (ϑ : (ClassField.Twist D.E (D.M * D.N))) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) (d : LiftGeneratorData p O) : Prop :=
  GoodTwists.Selmer.IsLiftGenerator ⟨D.levelPrime, {w | D.IsChosen w}⟩
    ⟨D.r, D.t, D.m, D.k⟩ ⟨D.halfGap, D.liftWeight⟩ D.chiMLocal (D.levelPlaces ϑ)
    D.chosenGroupOrder ϑ O E Z sel y d

/-- The set of forms that admit lift generator data. -/
abbrev liftGenerators {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
    (ϑ : (ClassField.Twist D.E (D.M * D.N))) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) : Set O.FormV :=
  {y | ∃ d : LiftGeneratorData p O, IsLiftGenerator ϑ O E Z sel y d}

end New.Selmer
