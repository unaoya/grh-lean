module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodTypes
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingData
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingMap

/-!
# Periods of glued forms against false lifts

The hyperplane sums and local vanishing used to show orthogonality to the false lifts.

| Symbol | Meaning |
| --- | --- |
| `O`, `V` | Descent pair and divided splitting into the two factors |
| `Ξ` | False lift on the target of the descent pair |
| `e`, `labels` | Group algebra projector and its polynomial labels |
| `w` | Split place off the level used by the Hecke operator |
| `X`, `L` | Rows of the first-factor congruence and the divided lattice |

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule
  ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open ThetaLift

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open FiniteGL

noncomputable section

namespace ThetaLift
namespace Rows
namespace DividedSplitting
open ThetaLift.Rows.DividedSplitting
end DividedSplitting
end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

open Finset Fintype

open scoped Classical in
/-- In a pairing given by weighted sums of slices, the inner product on one
component vanishes if every slice sum on that component vanishes. -/
lemma sum_inner_component_eq_zero_of_slices
    {I C V : Type} [Fintype I] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {H : I → Type} [∀ i, Fintype (H i)]
    (v : PiLp 2 (fun _ : I × C ↦ V)) (d : ℂ) (w : ∀ i, H i → ℚ)
    (B : ∀ i, C → H i → V → ℂ) (h_zero : ∀ i c h, B i c h 0 = 0)
    (h_inner : ∀ η : PiLp 2 (fun _ : I × C ↦ V),
      inner ℂ η v = d * ∑ i, ∑ c, ∑ h, w i h • B i c h (η (i, c)))
    (i : I) (θ : C → V) (h_slice : ∀ h, ∑ c, B i c h (θ c) = 0) :
    ∑ c, inner ℂ (θ c) (v (i, c)) = 0 := by
  let η : PiLp 2 (fun _ : I × C ↦ V) := .toLp 2 (Function.uncurry (Pi.single i θ))
  have hη (i' : I) (c : C) : η (i', c) = if i' = i then θ c else 0 := by
    simp [η, Pi.single_apply, ite_apply]
  have h_slices (i' : I) (h : H i') : ∑ c, B i' c h (η (i', c)) = 0 := by
    by_cases hi : i' = i
    · subst i'
      simpa only [hη, ite_true] using h_slice h
    · simp [hη, hi, h_zero]
  calc
    _ = inner ℂ η v := by
      rw [PiLp.inner_apply, sum_prod_type (α₂ := C),
        Fintype.sum_eq_single i (by simp +contextual [hη])]
      simp [hη]
    _ = 0 := by
      rw [h_inner]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ ↦ ?_)
      rw [sum_comm]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [← smul_sum, h_slices, smul_zero]

end Rows
end ThetaLift

namespace ThetaLift
namespace DescentPair

/-- `O.HasAllowedPolynomialLabels M labels` means that the chosen tame characters
have order dividing `M`, and every label polynomial satisfies the corresponding
`IsAllowedPolynomial` condition. -/
structure HasAllowedPolynomialLabels
    {E r n : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair E r n) (M : ℕ)
    (labels : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i)))) : Prop where
  /-- The `M`-th power of each chosen tame character is trivial. -/
  tame_pow_eq_one : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ^ M = 1
  /-- Each label satisfies the allowed polynomial condition at every chosen place. -/
  isAllowed : ∀ c ∈ labels, ∀ i : O.ChosenIndex, IsAllowedPolynomial M (Fintype.card r) (c i)

/-- The subspace `((O.groupAlgAction e ∘ₗ O.thetaLiftAtPrincipalLevel h_fit).range)ᗮ`
of forms orthogonal to the projected principal-level lifts. -/
def projectedLiftOrthogonal
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (e : MonoidAlgebra ℂ (O.ChosenGL r)) : Submodule ℂ O.FormV :=
  ((O.groupAlgAction e ∘ₗ O.thetaLiftAtPrincipalLevel h_fit).range)ᗮ

/-- `O.IsProjectedFalseLiftAt h_fit hw hw_off e Ξ` means that `Ξ` belongs to
`O.falseLiftsAt hw hw_off e (O.projectedLiftOrthogonal h_fit e)`. -/
structure IsProjectedFalseLiftAt
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (e : MonoidAlgebra ℂ (O.ChosenGL r))
    (Ξ : O.FormV) : Prop where
  /-- `Ξ` is in the image of the group algebra action of `e`. -/
  mem_range : Ξ ∈ (O.groupAlgAction e).range
  /-- The Hecke polynomial vanishes on `Ξ` at the lift root at `w`. -/
  hecke_eq_zero : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0
  /-- `Ξ` is orthogonal to the projected principal-level lifts. -/
  mem_orthogonal : Ξ ∈ O.projectedLiftOrthogonal h_fit e

/-- `O.IsProjectedFalseLiftAt h_fit hw hw_off e Ξ ↔ Ξ ∈ O.falseLiftsAt hw hw_off e Z`
when `Z` is the orthogonal complement of the projected lifts. -/
theorem isProjectedFalseLiftAt_iff_mem_falseLiftsAt
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (e : MonoidAlgebra ℂ (O.ChosenGL r))
    (Ξ : O.FormV) :
    O.IsProjectedFalseLiftAt h_fit hw hw_off e Ξ ↔
      Ξ ∈ O.falseLiftsAt hw hw_off e (O.projectedLiftOrthogonal h_fit e) := by
  rw [O.mem_falseLiftsAt hw hw_off e]
  exact ⟨fun h ↦ ⟨h.mem_range, h.hecke_eq_zero, h.mem_orthogonal⟩,
    fun ⟨h_range, h_hecke, h_orthogonal⟩ ↦ ⟨h_range, h_hecke, h_orthogonal⟩⟩

end DescentPair
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset ComplexConjugate Submodule

open LinearMap Fintype NumberField LevelPlaces DescentPair

open scoped Classical in
/-- `O.HyperplaneSumsAnnihilate Ξ` holds on the image of the sum of the label projectors
when the labels satisfy `O.HasAllowedPolynomialLabels M S`. -/
lemma _root_.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_of_allowedPolynomials
    {E r n : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {M : ℕ}
    (S : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_labels : O.HasAllowedPolynomialLabels M S) {Ξ : O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction (∑ c ∈ S, tupleIdem r c)).range) :
    O.HyperplaneSumsAnnihilate Ξ := by
  intro i v hv
  obtain ⟨x, rfl⟩ := h_range
  let T : MonoidAlgebra ℂ (O.ChosenGL r) :=
    piTensorElem fun k ↦ hyperplaneSum (O.tamePart (O.chosenPlace k)) (v k)
  let e : MonoidAlgebra ℂ (O.ChosenGL r) := ∑ c ∈ S, tupleIdem r c
  have h_kill : T * e = 0 :=
    FiniteGL.piTensorElem_mul_sum_tupleIdem_eq_zero_of_hyperplaneSum
      S i (h_labels.tame_pow_eq_one i) hv rfl (fun c hc ↦ h_labels.isAllowed c hc i)
  let ρ := O.formAction.asAlgebraHom
  calc ρ T (ρ e x) = ρ (T * e) x := (LinearMap.congr_fun (map_mul ρ T e) x).symm
    _ = 0 := by rw [h_kill, map_zero, LinearMap.zero_apply]

/-- `O.normalizedDescent Ξ = 0` for a form `Ξ` in the range of a central projection
and orthogonal to the projected principal-level lifts. -/
lemma _root_.ThetaLift.DescentPair.normalizedDescent_eq_zero_of_projected_lift
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty r]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) {e : MonoidAlgebra ℂ (O.ChosenGL r)}
    (he : IsCentralProj e) {Ξ : O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction e).range)
    (h_orth : Ξ ∈ O.projectedLiftOrthogonal h_fit e) : O.normalizedDescent Ξ = 0 := by
  apply (O.normalizedDescent_eq_zero_iff_inner_thetaLiftAtPrincipalLevel_eq_zero h_fit Ξ).2
  intro y
  let u := O.thetaLiftAtPrincipalLevel h_fit y
  have h_fixed : O.groupAlgAction e Ξ = Ξ := (he.1.map _).mem_range_iff.1 h_range
  calc
    inner ℂ u Ξ = inner ℂ u (O.groupAlgAction e Ξ) :=
      congrArg (inner ℂ u) h_fixed.symm
    _ = inner ℂ (O.groupAlgAction e u) Ξ := (O.innerAt_groupAlgAction he (.refl ℂ) u Ξ).symm
    _ = 0 := h_orth _ ⟨y, rfl⟩

open ThetaLift.Rows.DividedSplitting in
open scoped Classical in
/-- The unweighted sum `∑ c, gramForm (cartanProduct V.ε 1 y (star (kernelVector …))) (Ξ …)`
vanishes for a false lift whose hyperplane sums vanish, if the class stabilizers
on the second factor are trivial. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.sum_gramForm_kernelVector_eq_zero
    {E r n N a l : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ)
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_false : O.IsProjectedFalseLiftAt h_fit hw hw_off e Ξ)
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    (h_small : ∀ h : Gf E l, classAut stdRatPoints (principalLevel l piSq) h = ⊥)
    (L : DividedLattice O) (x : Gf E N) (y : WeylIndex N O.colsPlus → ℂ)
    (b : AutChar E) (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ) (g : G E O.signs) :
    ∑ c : StdClasses (principalLevel l piSq), gramForm
      (cartanProduct V.ε 1 y (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g c.out)))
      (Ξ (U.block V.ε (x, c.out) * L.point)) = 0 := by
  classical
  have h_descent := O.normalizedDescent_eq_zero_of_projected_lift h_fit he
    h_false.mem_range h_false.mem_orthogonal
  simpa [↓h_small, classSum, ↓finsum_eq_sum_of_fintype, DividedSplitting.productForm, inner_classForm]
    using! V.stdClassSum_inner_productForm_eq_zero h_fit h_twist h_reflect h_descent h_false.hecke_eq_zero
      h_rank h_generator L x y b Ψ g

open ThetaLift.Rows.DividedSplitting in
open scoped Classical in
/-- The component pairing `∑ c, inner ℂ (θ c) (adj Ξ (i, c))` vanishes at a false lift.
The pairing splits into slices indexed by the first-factor classes. -/
private lemma sum_inner_scaledClassSumOfProductForms_adjoint_eq_zero
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r] [Fintype I]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ)
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_false : O.IsProjectedFalseLiftAt h_fit hw hw_off e Ξ)
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    (h_small : ∀ h : Gf E l, classAut stdRatPoints (principalLevel l piSq) h = ⊥)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)] [∀ i, Finite (StdClasses (K i))]
    (d : ℝ) (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (i : I) (b : AutChar E) (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ)
    (g : G E O.signs) :
    ∑ c : StdClasses (principalLevel l piSq),
      @inner ℂ (WeylValueSpace l O.colsMinus) _
        ((star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g c.out) :
          WeylIndex l O.colsMinus → ℂ) : WeylValueSpace l O.colsMinus)
        ((V.scaledClassSumOfProductForms
          (fun p : I × StdClasses (principalLevel l piSq) ↦ K p.1)
          (fun p ↦ L p.1) (fun p ↦ p.2.out) (d : ℂ) (fun p ↦ φ p.1)).adjoint Ξ (i, c)) = 0 := by
  let : ∀ i, Fintype (StdClasses (K i)) := fun i ↦ Fintype.ofFinite (StdClasses (K i))
  let C := StdClasses (principalLevel l piSq)
  let adj := (V.scaledClassSumOfProductForms (fun p : I × C ↦ K p.1)
    (fun p ↦ L p.1) (fun p ↦ p.2.out) (d : ℂ) (fun p ↦ φ p.1)).adjoint
  let θ (c : C) : WeylValueSpace l O.colsMinus :=
    (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g c.out) :
      WeylIndex l O.colsMinus → ℂ)
  let H (i' : I) := StdClasses (K i')
  let w₀ (i' : I) (h : H i') : ℚ := (Nat.card (classAut stdRatPoints (K i') h.out) : ℚ)⁻¹
  let B (i' : I) (c : C) (h : H i') (u : WeylValueSpace l O.colsMinus) :=
    gramForm (cartanProduct V.ε 1 (φ i' h.out) u) (Ξ (U.block V.ε (h.out, c.out) * (L i').point))
  refine ThetaLift.Rows.sum_inner_component_eq_zero_of_slices (adj Ξ) (d : ℂ) w₀ B
    (fun _ _ _ ↦ by simp [B]) (fun η ↦ ?_) i θ (fun h ↦ ?_)
  · simpa only [adj, B, w₀, classSum, finsum_eq_sum_of_fintype] using
      V.inner_adjoint_scaledSumOfClassMaps_productForm K d L (fun c : C ↦ c.out) φ Ξ η
  · simp only [B, θ]
    convert V.sum_gramForm_kernelVector_eq_zero h_fit h_twist h_reflect he h_false
      h_rank h_generator h_small (L i) h.out (φ i h.out) b Ψ g using 1

open ThetaLift.Rows.DividedSplitting in
open scoped Classical in
/-- The sum of `O.secondFactorKernel b z g c.out (star (adj Ξ (i, c)))` over the
second-factor classes vanishes for a false lift with allowed labels. Here `adj`
is the adjoint of the class-product map, and the residue cardinality condition
makes the second-factor stabilizers trivial. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.sum_secondFactorKernel_classProductMap_adjoint_eq_zero_of_allowedPolynomials
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r] [Fintype I]
    {J : Type} [Fintype J]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    {M : ℕ} (labels : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_labels : O.HasAllowedPolynomialLabels M labels)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_false : Ξ ∈ O.falseLiftsAt hw hw_off (∑ c ∈ labels, tupleIdem r c)
      (O.projectedLiftOrthogonal h_fit (∑ c ∈ labels, tupleIdem r c)))
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    {f : J → O.ChosenIndex} {q : ℕ}
    (h_family : IsCommonResidueCardSubfamily O.chosenPlace f q) (h_size : (2 * card l) ^ 2 < q)
    (h_level : principalLevel l piSq ≤ levelOf O.chosenPlace ⊥)
    (d : ℝ) (X : I → Matrix a N O.chosenModulusSq.ResidueRing)
    (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (i : I) (b : AutChar E) (g : G E O.signs) :
    ∑ c : StdClasses (principalLevel l piSq),
      O.secondFactorKernel b z g c.out
        (star ((V.classProductMap (d : ℂ) X L
          (fun c : StdClasses (principalLevel l piSq) ↦ c.out) φ).adjoint Ξ (i, c))) = 0 := by
  apply star_eq_zero.1
  simp only [DescentPair.secondFactorKernel_apply, star_sum,
    star_modKernelStdSpace_letterPoly_eq_inner_kernelVector O]
  have h_projected := (O.isProjectedFalseLiftAt_iff_mem_falseLiftsAt h_fit hw hw_off
    (∑ c ∈ labels, tupleIdem r c) Ξ).2 h_false
  exact sum_inner_scaledClassSumOfProductForms_adjoint_eq_zero V h_fit h_twist
    (O.hyperplaneSumsAnnihilate_of_allowedPolynomials labels h_labels h_projected.mem_range)
    isCentralProj_sum_tupleIdem h_projected h_rank h_generator
    (classAut_eq_bot_of_sq_lt_residueCard_on_subfamily h_family h_size h_level)
    (fun i ↦ rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (X i)) V.fixedEmb)
    d L φ i b (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1) g

alias _root_.ThetaLift.Rows.DividedSplitting.sum_modKernelStdSpace_adjoint_eq_zero_of_allowedPolynomials :=
  ThetaLift.Rows.DividedSplitting.sum_secondFactorKernel_classProductMap_adjoint_eq_zero_of_allowedPolynomials

end Rows
end ThetaLift

end
