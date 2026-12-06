module

public import Representations.UnitaryGroups.ClassField.Local.AdelesAtPlaces
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import AutomorphicTheory.Weil.DualPair.FiniteAction

/-!
# Norm-one ideles from local units
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AdmissibleData
end AdmissibleData

namespace AutomorphicForm
end AutomorphicForm
namespace AutomorphicForm
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData
open AutomorphicForm

open NumberField Valued

variable {E : Type} [Field E] [CMType E]

/-- In a field of prime cardinality `q`, some natural residue less than `q` has the full
multiplicative order of the unit group. -/
lemma _root_.AdmissibleData.exists_natCast_orderOf_eq_natCard_units {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hq : q.Prime) (h_card : Fintype.card F = q) :
    ∃ a : ℕ, a < q ∧ (a : F) ≠ 0 ∧ orderOf (a : F) = Nat.card Fˣ := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let e := ZMod.ringEquivOfPrime F hq h_card
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  let t := e.symm (u : F)
  have ht : (t.val : F) = u := by
    calc (t.val : F) = e (t.val : ZMod q) := (map_natCast e _).symm
      _ = u := by simp [t]
  exact ⟨t.val, t.val_lt, ht ▸ u.ne_zero, by rw [ht, orderOf_units, hu]⟩

/-- A natural number whose residue at `w` is nonzero defines a local unit with that value. -/
noncomputable def _root_.AdmissibleData.localUnitOfNatResidueNeZero (w : FinPlace E) (a : ℕ) (ha : (a : ResField w) ≠ 0) :
    (LocInt w).unitGroup :=
  let h_unit : IsUnit (a : LocInt w) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by rw [map_natCast]; exact ha)
  (LocInt w).unitGroupMulEquiv.symm h_unit.unit

/-- The image of the natural-number local unit in the residue-field unit group has the order of
the original residue. -/
lemma _root_.AdmissibleData.orderOf_localUnitOfNatResidueNeZero (w : FinPlace E) (a : ℕ) (ha : (a : ResField w) ≠ 0) :
    orderOf ((LocInt w).unitGroupToResidueFieldUnits (localUnitOfNatResidueNeZero w a ha)) =
      orderOf (a : ResField w) := by
  rw [← orderOf_units]
  simp only [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, localUnitOfNatResidueNeZero,
    MulEquiv.apply_symm_apply, IsUnit.unit_spec, map_natCast]
  rfl

/-- Dividing the idele of a local unit by its conjugate gives an integral adele with value one
away from the indicated place and its conjugate. -/
lemma _root_.AdmissibleData.divStar_locIdele_mem_Ô_and_eq_one (w : FinPlace E) (x : (LocInt w).unitGroup) :
    (divStar (locIdele w x)).val ∈ Ô E ∧
      ∀ u : FinPlace E, u ≠ w → star u ≠ w → (divStar (locIdele w x)).val u = 1 := by
  have h_idele {y : (LocField w)ˣ} (hy : v y.val = 1) (u : FinPlace E) :
      v ((locIdele w y).val u) = 1 :=
    mem_idelesUnitOff.1 (locIdele_mem_idelesUnitOff (S := ∅) hy) u (Set.notMem_empty u)
  refine ⟨?_, fun u hu hu_star ↦ ?_⟩
  · simp [coe_divStar, ← map_inv, mem_Ô, h_idele, (v.mem_unitGroup_iff _ _).1 x.property]
  · simp [coe_divStar, ← map_inv, hu, hu_star]

/-- At a split place `w`, the local component of the norm-one idele from `x` has the same order
modulo `w` as the residue of `x`. -/
lemma _root_.AdmissibleData.valuation_divStar_locIdele_pow_sub_one_lt_one_iff (w : FinPlace E)
    (x : (LocInt w).unitGroup) (h_split : star w ≠ w) (i : ℕ) :
    v ((divStar (locIdele w x)).val w ^ i - 1) < 1 ↔
      orderOf ((LocInt w).unitGroupToResidueFieldUnits x) ∣ i := by
  have h_order : v (((x : (LocField w)ˣ) : LocField w) ^ i - 1) < 1 ↔
      orderOf ((LocInt w).unitGroupToResidueFieldUnits x) ∣ i := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h ↦ Units.ext (residue_eq_iff_valuation_sub_lt_one.2 h),
      fun h ↦ residue_eq_iff_valuation_sub_lt_one.1 (Units.ext_iff.1 h)⟩
  simpa [coe_divStar, ← map_inv, h_split, ← WithZero.exp_add] using h_order

end
end AutomorphicForm
namespace AutomorphicForm
end AutomorphicForm

end
