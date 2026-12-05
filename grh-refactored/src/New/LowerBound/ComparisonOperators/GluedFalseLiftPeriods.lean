module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingMap

/-!
# Periods of glued forms against false lifts

The hyperplane sums and local vanishing used to show orthogonality to the false lifts.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (FirstFactorIndex)

open FiniteGL

noncomputable section

namespace ThetaLift.Rows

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

end ThetaLift.Rows

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype NumberField LevelPlaces DescentPair

open scoped Classical in
/-- If the chosen tame characters have order dividing `M` and each label
excludes all `M`-th roots of unity, the hyperplane sums annihilate the image
of the sum of the corresponding label projectors. -/
lemma _root_.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_of_allowedPolynomials
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {M : ℕ}
    (S : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_order : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ^ M = 1)
    (h_allowed : ∀ c ∈ S, ∀ i : O.ChosenIndex,
      IsAllowedPolynomial M (card r) (c i)) {Ξ : O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction (∑ c ∈ S, tupleIdem r c)).range) :
    O.HyperplaneSumsAnnihilate Ξ := by
  intro i v hv
  obtain ⟨x, rfl⟩ := h_range
  let T : MonoidAlgebra ℂ (O.ChosenGL r) :=
    piTensorElem fun k ↦ hyperplaneSum (O.tamePart (O.chosenPlace k)) (v k)
  let e : MonoidAlgebra ℂ (O.ChosenGL r) := ∑ c ∈ S, tupleIdem r c
  have h_kill : T * e = 0 :=
    FiniteGL.piTensorElem_mul_sum_tupleIdem_eq_zero_of_hyperplaneSum
      S i (h_order i) hv rfl (fun c hc ↦ h_allowed c hc i)
  let ρ := O.formAction.asAlgebraHom
  calc ρ T (ρ e x) = ρ (T * e) x := (LinearMap.congr_fun (map_mul ρ T e) x).symm
    _ = 0 := by rw [h_kill, map_zero, LinearMap.zero_apply]

/-- The descent vanishes on a form in the image of the central projection when the
projections of all principal-level lifts lie in a subspace orthogonal to that form. -/
lemma _root_.ThetaLift.DescentPair.normalizedDescent_eq_zero_of_projected_lift
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty r]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) {e : MonoidAlgebra ℂ (O.ChosenGL r)}
    (he : IsCentralProj e) {Ξ : O.FormV} {S : Submodule ℂ O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction e).range)
    (h_image : ∀ y, O.groupAlgAction e (O.thetaLiftAtPrincipalLevel h_fit y) ∈ S)
    (h_orth : Ξ ∈ Sᗮ) : O.normalizedDescent Ξ = 0 := by
  apply (O.normalizedDescent_eq_zero_iff_inner_thetaLiftAtPrincipalLevel_eq_zero h_fit Ξ).2
  intro y
  let u := O.thetaLiftAtPrincipalLevel h_fit y
  have h_fixed : O.groupAlgAction e Ξ = Ξ := (he.1.map _).mem_range_iff.1 h_range
  calc
    inner ℂ u Ξ = inner ℂ u (O.groupAlgAction e Ξ) :=
      congrArg (inner ℂ u) h_fixed.symm
    _ = inner ℂ (O.groupAlgAction e u) Ξ := (O.innerAt_groupAlgAction he (.refl ℂ) u Ξ).symm
    _ = 0 := h_orth _ (h_image y)

open scoped Classical in
/-- The unweighted slice sum vanishes when the class stabilizers are trivial and the
form satisfies the conditions for vanishing of the weighted class sum. Formerly
`New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` used the standard divided splitting. -/
lemma DividedSplitting.sum_gramForm_kernelVector_eq_zero
    {E r n N a l : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ)
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e) {S : Submodule ℂ O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction e).range)
    (h_image : ∀ y, O.groupAlgAction e (O.thetaLiftAtPrincipalLevel h_fit y) ∈ S)
    (h_orth : Ξ ∈ Sᗮ)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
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
  have h_descent := O.normalizedDescent_eq_zero_of_projected_lift h_fit he h_range h_image h_orth
  simpa [↓h_small, classSum, ↓finsum_eq_sum_of_fintype, DividedSplitting.productForm, inner_classForm]
    using! V.stdClassSum_inner_productForm_eq_zero h_fit h_twist h_reflect h_descent h_hecke
      h_rank h_generator L x y b Ψ g

open scoped Classical in
/-- Each component of the adjoint of the glued class products is orthogonal to the kernel
at a false lift. The component pairing splits into slices at the first-factor classes. -/
lemma DividedSplitting.sum_inner_adjoint_gluedClassProducts_eq_zero
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r] [Fintype I]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ)
    {e : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e) {S : Submodule ℂ O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction e).range)
    (h_image : ∀ y, O.groupAlgAction e (O.thetaLiftAtPrincipalLevel h_fit y) ∈ S)
    (h_orth : Ξ ∈ Sᗮ)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    (h_small : ∀ h : Gf E l, classAut stdRatPoints (principalLevel l piSq) h = ⊥)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)] [∀ i, Fintype (StdClasses (K i))]
    (d : ℝ) (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (i : I) (b : AutChar E) (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ)
    (g : G E O.signs) :
    let C := StdClasses (principalLevel l piSq)
    let adj := (scaledSumOfClassMaps (fun p : I × C ↦ K p.1) (d : ℂ)
      (fun p h ↦ V.productForm (L p.1) (h, p.2.out) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace l O.colsMinus) p)).adjoint
    let θ (c : C) : WeylValueSpace l O.colsMinus :=
      (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g c.out) :
        WeylIndex l O.colsMinus → ℂ)
    ∑ c : C, inner ℂ (θ c) (adj Ξ (i, c)) = 0 := by
  intro C adj θ
  let H (i' : I) := StdClasses (K i')
  let w₀ (i' : I) (h : H i') : ℚ := (Nat.card (classAut stdRatPoints (K i') h.out) : ℚ)⁻¹
  let B (i' : I) (c : C) (h : H i') (u : WeylValueSpace l O.colsMinus) :=
    gramForm (cartanProduct V.ε 1 (φ i' h.out) u) (Ξ (U.block V.ε (h.out, c.out) * (L i').point))
  refine ThetaLift.Rows.sum_inner_component_eq_zero_of_slices (adj Ξ) (d : ℂ) w₀ B
    (fun _ _ _ ↦ by simp [B]) (fun η ↦ ?_) i θ (fun h ↦ ?_)
  · simpa only [adj, B, w₀, classSum, finsum_eq_sum_of_fintype] using
      V.inner_adjoint_scaledSumOfClassMaps_productForm K d L (fun c : C ↦ c.out) φ Ξ η
  · simp only [B, θ]
    convert V.sum_gramForm_kernelVector_eq_zero h_fit h_twist h_reflect he h_range h_image h_orth
      h_hecke h_rank h_generator h_small (L i) h.out (φ i h.out) b Ψ g using 1

open scoped Classical in
/-- The component pairings with the second-factor kernel vanish on a false
lift in the image of the sum of allowed label projectors. The allowed labels
and character orders give the hyperplane annihilation used in the slice sum. -/
lemma DividedSplitting.sum_inner_adjoint_gluedClassProducts_eq_zero_of_allowedPolynomials
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r] [Fintype I]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    {M : ℕ} (labels : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_order : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ^ M = 1)
    (h_allowed : ∀ c ∈ labels, ∀ i : O.ChosenIndex,
      IsAllowedPolynomial M (card r) (c i)) {S : Submodule ℂ O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction (∑ c ∈ labels, tupleIdem r c)).range)
    (h_image : ∀ y, O.groupAlgAction (∑ c ∈ labels, tupleIdem r c)
      (O.thetaLiftAtPrincipalLevel h_fit y) ∈ S)
    (h_orth : Ξ ∈ Sᗮ)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    (h_small : ∀ h : Gf E l, classAut stdRatPoints (principalLevel l piSq) h = ⊥)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)] [∀ i, Fintype (StdClasses (K i))]
    (d : ℝ) (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (i : I) (b : AutChar E) (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ)
    (g : G E O.signs) :
    let C := StdClasses (principalLevel l piSq)
    let adj := (scaledSumOfClassMaps (fun p : I × C ↦ K p.1) (d : ℂ)
      (fun p h ↦ V.productForm (L p.1) (h, p.2.out) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace l O.colsMinus) p)).adjoint
    let θ (c : C) : WeylValueSpace l O.colsMinus :=
      (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g c.out) :
        WeylIndex l O.colsMinus → ℂ)
    ∑ c : C, inner ℂ (θ c) (adj Ξ (i, c)) = 0 := by
  exact V.sum_inner_adjoint_gluedClassProducts_eq_zero h_fit h_twist
    (O.hyperplaneSumsAnnihilate_of_allowedPolynomials labels h_order h_allowed h_range)
    isCentralProj_sum_tupleIdem h_range h_image h_orth h_hecke h_rank h_generator h_small
    K d L φ i b Ψ g

open scoped Classical in
/-- The theta kernel paired with a component of the adjoint vanishes on a
false lift with allowed labels when the residue cardinality of the chosen
subfamily makes the second-factor stabilisers trivial. -/
lemma DividedSplitting.sum_modKernelStdSpace_adjoint_eq_zero_of_allowedPolynomials
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [Nonempty r] [Fintype I]
    [Nontrivial (NumberField.InfinitePlace E)] {J : Type} [Fintype J]
    {O : DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    {M : ℕ} (labels : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_order : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ^ M = 1)
    (h_allowed : ∀ c ∈ labels, ∀ i : O.ChosenIndex,
      IsAllowedPolynomial M (card r) (c i)) {S : Submodule ℂ O.FormV}
    (h_range : Ξ ∈ (O.groupAlgAction (∑ c ∈ labels, tupleIdem r c)).range)
    (h_image : ∀ y, O.groupAlgAction (∑ c ∈ labels, tupleIdem r c)
      (O.thetaLiftAtPrincipalLevel h_fit y) ∈ S)
    (h_orth : Ξ ∈ Sᗮ)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    (f : J → O.ChosenIndex) (h_places : (O.chosenPlace ∘ f).Injective)
    (h_card : card J = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ j, (O.chosenPlace (f j)).q = q) (h_size : (2 * card l) ^ 2 < q)
    (h_level : principalLevel l piSq ≤ levelOf O.chosenPlace ⊥)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)] [∀ i, Fintype (StdClasses (K i))]
    (d : ℝ) (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (i : I) (b : AutChar E) (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ)
    (g : G E O.signs) :
    let C := StdClasses (principalLevel l piSq)
    let adj := (scaledSumOfClassMaps (fun p : I × C ↦ K p.1) (d : ℂ)
      (fun p h ↦ V.productForm (L p.1) (h, p.2.out) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace l O.colsMinus) p)).adjoint
    ∑ c : C, modKernelStdSpace O.W O.charW b O.chosenModulusSq Ψ
      (letterPoly O.signs O.numbering (-1) O.colsMinus (star (adj Ξ (i, c)))) g c.out = 0 := by
  intro C adj
  apply star_eq_zero.1
  simp only [star_sum, star_modKernelStdSpace_letterPoly_eq_inner_kernelVector O]
  exact V.sum_inner_adjoint_gluedClassProducts_eq_zero_of_allowedPolynomials
    h_fit h_twist labels h_order h_allowed h_range h_image h_orth h_hecke h_rank h_generator
    (classAut_eq_bot_of_sq_lt_residueCard_on_subfamily f h_places h_card h_q h_size h_level)
    K d L φ i b Ψ g

end New.Rows

end
