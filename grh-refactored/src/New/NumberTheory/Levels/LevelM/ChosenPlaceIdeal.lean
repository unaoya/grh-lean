module

public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.NumberTheory.Sizes.ArithmeticScaleBounds -- shake: keep
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-! # The ideal of a squarefree generator -/

open NumberField NumberFields UnitaryGroups

@[expose] public section

namespace NumberFields

open Ideal MatrixAlgebra.Rows

variable {E I : Type*} [Field E] [CMType E] [Fintype I]
  {π : 𝓞 E} (w : I → FinPlace E)
  (hπ : π ≠ 0) (h_range : Set.range w = {v | π ∈ v.asIdeal})
  (hw : w.Injective)
  (h_val : ∀ {v : FinPlace E}, π ∈ v.asIdeal → v.intValuation π = WithZero.exp (-1))

include hπ h_range hw h_val in
/-- The ideal of a generator of order one at every place in its support is the
product of those prime ideals. The former name `New.Rows.span_piM` used the
standard generator of the chosen places. -/
lemma span_singleton_eq_prod_asIdeal :
    Ideal.span {π} = ∏ i, (w i).asIdeal := by
  have h_places (v : FinPlace E) : π ∈ v.asIdeal ↔ v ∈ Set.range w := by
    rw [h_range]
    rfl
  ext x
  rw [Ideal.mem_span_singleton, ← dvd_iff_Ô hπ, dvd_iff_reduceAt_eq_zero h_val,
    mem_prod_finPlace_iff hw]
  simp only [h_places, Set.forall_mem_range]
  exact forall_congr' fun i ↦ by simp

include hπ h_range hw h_val in
/-- The absolute norm of the ideal of a squarefree generator is the product
of the residue field sizes. The former name `New.Data.absNorm_piM` evaluated
this product for the standard chosen places. -/
lemma absNorm_span_singleton_eq_prod_q :
    absNorm (span {π}) = ∏ i, (w i).q := by
  rw [span_singleton_eq_prod_asIdeal w hπ h_range hw h_val]
  simp

end NumberFields

end
