module

public import New.ThetaFunction.Vacuum.IntegralVacuumCore

/-!
# The standard lattice in the integrality subgroup

Every vector integral at all finite places stays integral at the specified places after
multiplication by a number field integer.
-/

@[expose] public section

namespace New.Parameters

open Space NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

/-- The standard lattice `Ôⁿ` is contained in `integralAfter δ S`: its vectors stay integral at the
places of `S` after multiplication by the integer `δ`. -/
lemma integralAfter.stdLattice_le {S : FinPlace (P.E s) → Prop} :
    stdLattice (P.E s) n ≤ integralAfter δ S := by
  intro x hx i w _
  exact mem_Ô.1 (mul_mem (coe_mem_Ô (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ)) (hx i)) w

end New.Parameters
