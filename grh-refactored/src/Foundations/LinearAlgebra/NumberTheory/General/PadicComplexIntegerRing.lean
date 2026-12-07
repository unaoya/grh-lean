module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Valuation.Integral

/-! # The ring of integers of the p-adic complex field -/

@[expose] public section

noncomputable section

namespace NumberFields

open Ideal Padic

variable {p : ℕ} [Fact p.Prime]

/-- The ring of integers of `ℂ_p`: the elements of norm at most one. It has the same elements as
Mathlib's `PadicComplexInt p`; here membership is the inequality `‖x‖ ≤ 1` by definition. -/
noncomputable def valRingCp (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).integer

@[simp]
lemma mem_valRingCp {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := Iff.rfl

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

@[simp]
lemma valRingCp.algebraMap_apply (x : valRingCp p) : algebraMap (valRingCp p) ℂ_[p] x = x := rfl

lemma valRingCp.dvd_iff_norm_le (x y : valRingCp p) : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).dvd_iff_le

lemma valRingCp.isClosed : IsClosed (valRingCp p : Set ℂ_[p]) :=
  isClosed_Iic.preimage continuous_norm

instance : ValuationRing (valRingCp p) :=
  inferInstanceAs (ValuationRing (NormedField.valuation (K := ℂ_[p])).integer)

instance : IsFractionRing (valRingCp p) ℂ_[p] :=
  inferInstanceAs (IsFractionRing (NormedField.valuation (K := ℂ_[p])).integer ℂ_[p])

instance : IsLocalRing (valRingCp p) := ValuationRing.isLocalRing (valRingCp p)

instance : IsIntegrallyClosed (valRingCp p) :=
  inferInstanceAs (IsIntegrallyClosed (NormedField.valuation (K := ℂ_[p])).integer)

instance : Module.Flat (valRingCp p) ℂ_[p] :=
  IsLocalization.flat ℂ_[p] (nonZeroDivisors (valRingCp p))

end NumberFields

end
