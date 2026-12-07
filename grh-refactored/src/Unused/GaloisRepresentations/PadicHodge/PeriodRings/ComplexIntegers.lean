module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexIntegerRing
public import GaloisRepresentations.PadicHodge.PeriodRings.ComplexIntegers
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Valuation.Integral
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

section PadicComplexIntegerRing

@[expose] public section

noncomputable section

namespace NumberFields

open Ideal Padic

variable {p : ℕ} [Fact p.Prime]

/-- The norm condition defining `valRingCp` is the valuation condition of `PadicComplexInt`. -/
theorem valRingCp_eq_padicComplexInt (p : ℕ) [Fact p.Prime] :
    valRingCp p = (PadicComplexInt p).toSubring := by
  ext x
  let v := (PadicComplex.valued p).v
  rw [mem_valRingCp, ValuationSubring.mem_toSubring, PadicComplexInt,
    Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm, Valuation.norm_def,
    ← NNReal.coe_one, NNReal.coe_le_coe, ← map_one (Valuation.RankLeOne.hom' (v := v)),
    (Valuation.RankLeOne.strictMono' (v := v)).le_iff_le, Valuation.restrict_le_one_iff]
  simp only [map_one]

end NumberFields

end
end

end PadicComplexIntegerRing

section ComplexIntegers

open MatrixAlgebra NumberFields

@[expose] public section

namespace PadicHodge

variable {p : ℕ} [ThePrime p]

/-- The carrier of `OC` agrees with the carrier of the p-adic complex integers in Mathlib. -/
theorem OC_eq_padicComplexInt : OC (p := p) = ↥(PadicComplexInt p) :=
  congrArg (fun S : Subring ℂ_[p] ↦ ↥S) (valRingCp_eq_padicComplexInt p)

end PadicHodge
end

end ComplexIntegers
