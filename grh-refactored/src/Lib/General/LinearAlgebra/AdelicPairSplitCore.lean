module

public import Lib.General.LinearAlgebra.PairSplit
public import Lib.Adelic.Adeles.Basic

/-! # Explicit pair splitting over valued fields and finite adeles -/

@[expose] public section

namespace New.ValuationPairOps

open Valued NumberField RestrictedProduct

/-- The quotient of inputs in valuation order lies in the valuation subring. -/
lemma quotient_mem {F : Type*} [Field F] (O : ValuationSubring F) {a b : F}
    (h : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  by_cases hb : b = 0
  · simp [hb]
  · obtain ⟨q, hq⟩ := (O.valuation_le_iff a b).1 h
    rw [← hq, mul_div_cancel_right₀ _ hb]
    exact q.property

/-- Multiplying the quotient recovers the smaller input, including a zero denominator. -/
lemma mul_quotient {F : Type*} [Field F] (O : ValuationSubring F) {a b : F}
    (h : O.valuation a ≤ O.valuation b) : b * (a / b) = a := by
  by_cases hb : b = 0
  · obtain ⟨q, hq⟩ := (O.valuation_le_iff a b).1 h
    simpa [hb, eq_comm] using hq
  · rw [mul_comm, div_mul_cancel₀ _ hb]

open scoped Classical in
/-- Split over a valuation subring of a field by comparing valuations and dividing by the input
of larger multiplicative valuation.
Rewritten from `New.isValuationPair_valuationSubring`. -/
noncomputable def ofValuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    ValuationPairOps O.toSubring :=
  fun a b ↦ if h : O.valuation b ≤ O.valuation a then
    ⟨0, 1, ⟨b / a, quotient_mem O h⟩, by simp, by simp,
      by simpa using (mul_quotient O h).symm⟩
  else
    ⟨1, ⟨a / b, quotient_mem O (le_of_not_ge h)⟩, 1, by simp,
      by simpa using (mul_quotient O (le_of_not_ge h)).symm, by simp⟩

variable {E : Type*} [Field E] [NumberField E]

/-- Regard the full product of the local integers as an integral restricted product. -/
noncomputable def integralFamily (f : ∀ w : FinPlace E, LocInt w) : Ô E :=
  ⟨structureMap LocField (fun w ↦ LocInt w) .cofinite f, mem_Ô.2 fun w ↦ (f w).property⟩

/-- Split a pair of finite adeles by applying the field formula at every place. All three
coefficient families are integral at every place and hence define finite adeles.
Rewritten from `New.isValuationPair_Ô`. -/
noncomputable def finAdele : ValuationPairOps (Ô E) :=
  fun a b ↦
    let s (w : FinPlace E) := ofValuationSubring (LocInt w) (a w) (b w)
    ⟨integralFamily (fun w ↦ (s w).e), integralFamily (fun w ↦ (s w).x),
      integralFamily (fun w ↦ (s w).z),
      Subtype.ext (DFunLike.ext _ _ fun w ↦ congrArg Subtype.val (s w).idem),
      DFunLike.ext _ _ fun w ↦ (s w).left_eq,
      DFunLike.ext _ _ fun w ↦ (s w).right_eq⟩

end New.ValuationPairOps
