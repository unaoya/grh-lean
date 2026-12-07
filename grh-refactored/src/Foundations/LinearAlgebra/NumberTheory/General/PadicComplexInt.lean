module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Valuation.Integral

/-! # Norm and flatness of the p-adic complex integers -/

@[expose] public section

noncomputable section

namespace PadicComplexInt

open Ideal

variable {p : ℕ} [Fact p.Prime]

private theorem norm_le_norm_iff {x y : ℂ_[p]} :
    ‖x‖ ≤ ‖y‖ ↔ (PadicComplex.valued p).v x ≤ (PadicComplex.valued p).v y := by
  let v := (PadicComplex.valued p).v
  simp only [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_coe]
  exact (Valuation.RankLeOne.strictMono' (v := v)).le_iff_le.trans v.restrict_le_iff

/-- The p-adic complex integers are the elements of norm at most one. -/
@[simp]
theorem mem_iff_norm_le_one {x : ℂ_[p]} : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff,
    ← map_one (PadicComplex.valued p).v, ← norm_le_norm_iff, norm_one]

/-- Divisibility in the p-adic complex integers reverses the order of norms. -/
theorem dvd_iff_norm_le (x y : PadicComplexInt p) :
    x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by
  rw [(PadicComplexInt.integers (p := p)).dvd_iff_le,
    ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, norm_le_norm_iff]

/-- The p-adic complex integers form a closed subset of the p-adic complex field. -/
theorem isClosed : IsClosed (PadicComplexInt p : Set ℂ_[p]) := by
  have h : (PadicComplexInt p : Set ℂ_[p]) = {x | ‖x‖ ≤ 1} :=
    Set.ext fun _ ↦ mem_iff_norm_le_one
  rw [h]
  exact isClosed_Iic.preimage continuous_norm

instance : Module.Flat (PadicComplexInt p) ℂ_[p] :=
  IsLocalization.flat ℂ_[p] (nonZeroDivisors (PadicComplexInt p))

end PadicComplexInt

end
