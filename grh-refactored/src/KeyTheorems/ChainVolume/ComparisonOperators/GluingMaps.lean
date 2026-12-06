module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingMap

/-! # Injectivity from glued theta periods

A period map into tuples is injective when its component integrals detect zero.
The adjoint gluing formula supplies such component integrals for the composite
of the principal-level theta lift and the adjoint of the class product map.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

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

open LinearMap MeasureTheory

/-- A period map into tuples is injective when the component integrals detect
nonzero forms. Testing against a tuple supported at one component recovers
its integral from the inner product. -/
private theorem injective_of_inner_eq_sum_kernelClassPairing
    {X I J V S : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [StarAddMonoid V]
    [AddCommGroup S] [Module ℂ S]
    (period : S →ₗ[ℂ] PiLp 2 (fun _ : I × J ↦ V))
    (μ : Measure X) (value : S → X → ℂ) (trace : I → X → ℂ)
    (kernel : X → J → V →ₗ[ℂ] ℂ) (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (h_pairing : ∀ (y : S) (ζ : PiLp 2 (fun _ : I × J ↦ V)),
      inner ℂ ζ (period y) = ∑ i, a i * ∫ x, value y x * trace i x *
        kernelClassPairing kernel (fun j ↦ ζ (i, j)) x ∂μ)
    (h_detect : ∀ y, (∀ i (ζ : J → V), ∫ x, value y x * trace i x *
      kernelClassPairing kernel ζ x ∂μ = 0) → y = 0) :
    Function.Injective period := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ h_detect y fun i ζ ↦ ?_
  let η : PiLp 2 (fun _ : I × J ↦ V) := .toLp 2 (Function.uncurry (Pi.single i ζ))
  have hη (k : I) (j : J) : η (k, j) = if k = i then ζ j else 0 := by
    simp [η, Pi.single_apply, ite_apply]
  have h_test := h_pairing y η
  rw [hy, inner_zero_right, Fintype.sum_eq_single i fun k hk ↦ by
    have h_zero : (fun j ↦ η (k, j)) = 0 := by
      funext j
      simp [hη, hk]
    simp [h_zero, kernelClassPairing_zero]] at h_test
  simpa [hη, ha] using h_test.symm

end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
section  -- declarations of `ThetaLift.Rows.DividedSplitting`
open ThetaLift.Rows.DividedSplitting
open ThetaLift.Rows Rows
open ThetaLift.Rows.DividedSplitting

open LinearMap MeasureTheory ThetaLift.Rows

/-- The period map `c • Gmap.adjoint ∘ₗ O.thetaLiftAtPrincipalLevel h_fit ∘ₗ U.subtype`
is injective when the trace integrals against the second-factor kernels detect
forms in `U`. The adjoint period formula supplies the component integrals, and
the coefficients of those integrals are nonzero when `d ≠ 0` and `A ≠ 0`. -/
theorem _root_.ThetaLift.Rows.DividedSplitting.injective_scaledAdjoint_classProductMap_comp_thetaLift
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    [Module.Finite ℂ O.FormV] {l : NumberField.InfinitePlace E → r → ℤ}
    (d : ℝ) (hd : d ≠ 0)
    (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (hL : ∀ i, V.HasBlockNormalisation (M i) (L i))
    {b b' : AutChar E} (hb : b * b' = O.charV)
    {e e' : NumberField.InfinitePlace E → ℤ} {ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_first : b.HasWeight e O.tamePart) (h_second : b'.HasWeight e' ψ')
    (h_support : ∀ w : FinPlace E, w ∉ O.chosenModulusSq.places → ψ' w = 1)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (h_fit : O.FitsParams l) {B : ℕ} (h_cusp : IsCuspKernel B (FormKernel.ofHC l O.signs))
    (U : Submodule ℂ (O.PrincipalFormW l)) (c A : ℂ) (hA : A ≠ 0)
    (trace : I → G E O.signs → ℂ)
    (h_trace : ∀ i g, c * kernelClassSum O b (V.stackOverGenScalar (M i))
      V.fixedEmb (φ i) g = trace i g)
    (h_detect : ∀ y : U,
      (∀ i (ζ : J → WeylIndex m O.colsMinus → ℂ),
        ∫ g, y.val.val g * trace i g *
          kernelClassPairing (fun g j ↦ O.secondFactorKernel b' z g (x j)) ζ g ∂O.W.quotMeasure = 0) →
      y = 0) :
    let Gmap := V.classProductMap (d : ℂ) M L x (fun i h ↦ star (A • φ i h))
    let period : U →ₗ[ℂ] PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus) :=
      c • Gmap.adjoint ∘ₗ O.thetaLiftAtPrincipalLevel h_fit ∘ₗ U.subtype
    Function.Injective period := by
  intro Gmap period
  let : StarAddMonoid (WeylValueSpace m O.colsMinus) :=
    inferInstanceAs (StarAddMonoid (WeylIndex m O.colsMinus → ℂ))
  refine ThetaLift.Rows.injective_of_inner_eq_sum_kernelClassPairing period
    O.W.quotMeasure (fun (y : U) g ↦ y.val.val g) trace
    (fun g j ↦ O.secondFactorKernel b' z g (x j)) (fun i ↦ V.gluingPeriodFactor d (L i) A)
    (fun i ↦ V.gluingPeriodFactor_ne_zero hd (L i) hA) ?_ h_detect
  intro y ζ
  simpa only [period, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, inner_smul_right,
    kernelClassPairing_apply] using
    V.mul_inner_adjoint_scaledSumOfClassMaps_thetaLift_of_kernelClassSum_eq d M L hL hb
      h_first h_second h_support x φ ζ h_fit y.val h_cusp c A trace h_trace

end
end Rows
end ThetaLift

end
