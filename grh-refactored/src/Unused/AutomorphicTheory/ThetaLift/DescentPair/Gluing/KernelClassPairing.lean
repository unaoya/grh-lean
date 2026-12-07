module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ClassKernels

section KernelClassPairing

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.Rows

section KernelPairing

open Finset

variable {G C V : Type*} [Fintype C] [AddCommMonoid V] [StarAddMonoid V] [Module ℂ V]
  (kernel : G → C → V →ₗ[ℂ] ℂ)

/-- `kernelClassPairing kernel (ζ + η) g = kernelClassPairing kernel ζ g +
kernelClassPairing kernel η g` by additivity in the coordinates. -/
lemma kernelClassPairing_add (ζ η : C → V) (g : G) :
    kernelClassPairing kernel (ζ + η) g =
      kernelClassPairing kernel ζ g + kernelClassPairing kernel η g := by
  simp only [kernelClassPairing, Pi.add_apply, star_add, map_add, sum_add_distrib]

end KernelPairing

end ThetaLift.Rows
end

end KernelClassPairing
