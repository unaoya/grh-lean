module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ClassKernels

/-! # Pairing theta kernels with class coordinates

## Main definitions and results

`kernelClassPairing K ζ g = ∑ c, K g c (star (ζ c))` is additive in the class
coordinates `ζ`. For a coordinate family supported at `c`, the sum reduces
to the evaluation at `c`.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.Rows

section KernelPairing

open Finset

variable {G C V : Type*} [Fintype C] [AddCommMonoid V] [StarAddMonoid V] [Module ℂ V]
  (kernel : G → C → V →ₗ[ℂ] ℂ)

/-- `kernelClassPairing kernel ζ g = ∑ c, kernel g c (star (ζ c))` pairs each kernel
with the conjugate of its class coordinates. -/
def kernelClassPairing (ζ : C → V) (g : G) : ℂ := ∑ c, kernel g c (star (ζ c))

/-- The conjugate-coordinate sum for `kernelClassPairing` -/
lemma kernelClassPairing_apply (ζ : C → V) (g : G) :
    kernelClassPairing kernel ζ g = ∑ c, kernel g c (star (ζ c)) := rfl

/-- `kernelClassPairing kernel (ζ + η) g = kernelClassPairing kernel ζ g +
kernelClassPairing kernel η g` by additivity in the coordinates. -/
lemma kernelClassPairing_add (ζ η : C → V) (g : G) :
    kernelClassPairing kernel (ζ + η) g =
      kernelClassPairing kernel ζ g + kernelClassPairing kernel η g := by
  simp only [kernelClassPairing, Pi.add_apply, star_add, map_add, sum_add_distrib]

/-- `kernelClassPairing kernel 0 g = 0` for zero coordinates. -/
lemma kernelClassPairing_zero (g : G) : kernelClassPairing kernel 0 g = 0 := by
  simp only [kernelClassPairing, Pi.zero_apply, star_zero, map_zero, sum_const_zero]

open scoped Classical in
/-- `kernelClassPairing kernel (Pi.single c v) g = kernel g c (star v)` when only class
`c` has a nonzero coordinate. -/
lemma kernelClassPairing_single (c : C) (v : V) (g : G) :
    kernelClassPairing kernel (Pi.single c v) g = kernel g c (star v) := by
  rw [kernelClassPairing, Fintype.sum_eq_single c]
  · rw [Pi.single_eq_same]
  · intro c' hc'
    rw [Pi.single_eq_of_ne hc', star_zero, map_zero]

end KernelPairing

end ThetaLift.Rows
