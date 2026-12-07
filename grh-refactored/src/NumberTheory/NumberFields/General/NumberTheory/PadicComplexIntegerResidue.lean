module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # The residue field of the p-adic complex integers -/

@[expose] public section

noncomputable section

namespace PadicComplexInt

open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- A p-adic complex integer reduces to zero exactly when its norm is less than one. -/
theorem residue_eq_zero_iff_norm_lt_one {a : PadicComplexInt p} :
    residue (PadicComplexInt p) a = 0 ↔ ‖(a : ℂ_[p])‖ < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_dvd_one, PadicComplexInt.dvd_iff_norm_le]
  simp

/-- The residue field of the p-adic complex integers has characteristic `p`. -/
instance : CharP (ResidueField (PadicComplexInt p)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (residue (PadicComplexInt p)), residue_eq_zero_iff_norm_lt_one]
  simpa using NumberFields.norm_p_lt_one (F := ℂ_[p]) (p := p)

end PadicComplexInt

end
