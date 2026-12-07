module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import KeyTheorems.ChainVolume.ComparisonOperators.GluedFalseLiftPeriods
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingMap

/-!
# Orthogonality of the glued class-product map

An integral formula for the period pairing and the allowed-label vanishing
give orthogonality to the false lifts.
-/

open AutomorphicForm ClassField Finset Fintype Matrix MatrixAlgebra MeasureTheory NumberFields
  SchurModule ThetaLift UnitaryGroups Weil
open ChainVolume Exchange FiniteGL LevelPlaces Submodule

@[expose] public section

namespace ThetaLift.Rows.DividedSplitting

open scoped Classical

/-- A class-product period is orthogonal to the false lifts with the indicated
polynomial labels. -/
theorem classProductMap_apply_mem_orthogonal_of_allowedPolynomials
    {E r n N a l I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l]
    [Nonempty r] [Fintype a] [Fintype I]
    [Nontrivial (NumberField.InfinitePlace E)] {J : Type} [Fintype J]
    {O : ThetaLift.DescentPair E r n} {l₀ : NumberField.InfinitePlace E → r → ℤ} {z : r ↪ l}
    [Module.Finite ℂ (O.PrincipalFormW l₀)] [Module.Finite ℂ O.FormV]
    (V : DividedSplitting N l a O z) (h_fit : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    {M : ℕ} (labels : Finset (∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i))))
    (h_labels : O.HasAllowedPolynomialLabels M labels)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_rank : 2 * card r + 2 * card N + 3 < card n)
    {piSq : NumberField.RingOfIntegers E} [Fact (piSq ≠ 0)]
    [Fintype (StdClasses (principalLevel l piSq))]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {piSq})
    {f : J → O.ChosenIndex} {q : ℕ}
    (h_family : IsCommonResidueCardSubfamily O.chosenPlace f q) (h_size : (2 * card l) ^ 2 < q)
    (h_level : principalLevel l piSq ≤ levelOf O.chosenPlace ⊥)
    (d : ℝ) (X : I → Matrix a N O.chosenModulusSq.ResidueRing)
    (L : I → DividedLattice O) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (b : AutChar E) (μ : Measure (G E O.signs)) (value : G E O.signs → ℂ)
    (trace : I → G E O.signs → ℂ) (weight : I → ℂ)
    {period : PiLp 2 (fun _ : I × StdClasses (principalLevel l piSq) ↦
      WeylValueSpace l O.colsMinus)}
    (h_period : ∀ ζ, inner ℂ ζ period = ∑ i, weight i *
      ∫ g, value g * trace i g *
        kernelClassPairing (fun g (c : StdClasses (principalLevel l piSq)) ↦
          O.secondFactorKernel b z g c.out) (fun c ↦ ζ (i, c)) g ∂μ) :
    V.classProductMap (d : ℂ) X L
      (fun c : StdClasses (principalLevel l piSq) ↦ c.out) φ period ∈
      (O.falseLiftsAt hw hw_off (∑ c ∈ labels, tupleIdem r c)
        (O.projectedLiftOrthogonal h_fit (∑ c ∈ labels, tupleIdem r c)))ᗮ := by
  let classMap := V.classProductMap (d : ℂ) X L
    (fun c : StdClasses (principalLevel l piSq) ↦ c.out) φ
  refine classMap.apply_mem_orthogonal_of_adjoint_kernelPairing_eq_zero μ value trace
    (fun i ζ g ↦ kernelClassPairing (fun g (c : StdClasses (principalLevel l piSq)) ↦
      O.secondFactorKernel b z g c.out) (fun c ↦ ζ (i, c)) g) weight h_period ?_
  intro Ξ hΞ i g
  simpa only [kernelClassPairing_apply, classMap] using
    V.sum_modKernelStdSpace_adjoint_eq_zero_of_allowedPolynomials h_fit h_twist labels h_labels hΞ
      h_rank h_generator h_family h_size h_level d X L φ i b g

end ThetaLift.Rows.DividedSplitting
