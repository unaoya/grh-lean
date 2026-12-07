module

public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import Representations.FiniteGL.Shintani.LabelCharacters
public import Representations.FiniteGL.Green.HallAlgebra

/-!
# Projection of a rank-one pair lift

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

open FiniteGL

namespace ThetaLift.LValueData

open GoodTwists.Selmer
open Polynomial Fintype Finset

/-- The rank-one lift lies in the range of the projection for the trivial
labels `X - 1`. -/
theorem pairLift_mem_range_typeProjection
    {E n : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    (X : LValueData E n) :
    X.pairLift ∈ (typeProjection X.descentPair (fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1)).range := by
  classical
  -- The label `X - 1` belongs to the trivial character of `GL₁`.
  have h_label (w : FinPlace E) (g : GL Unit (ResField w)) :
      (labelChar (faithfulChar (ResField w))
          (Polynomial.X - C (charName (faithfulChar (ResField w)) 1).1)).evalGL g = 1 := by
    rw [labelChar_X_sub_C]
    exact (ite_eq_left (by simp)).trans ((evalGL_detChar 1 g).trans (MulChar.one_apply_coe g.det))
  have h_isLabel (i : X.descentPair.ChosenIndex) :
      IsLabel (card Unit) (Polynomial.X - 1 : (ResField (X.descentPair.chosenPlace i))[X]) := by
    simp [IsLabel, ← C_1, Monic, -map_one, separable_X_sub_C.squarefree]
  let := Fintype.ofFinite (X.descentPair.ChosenGL Unit)
  have h_coeff (g : X.descentPair.ChosenGL Unit) :
      (tupleIdem Unit (fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1)).coeff g =
        (Nat.card (X.descentPair.ChosenGL Unit) : ℂ)⁻¹ := by
    calc
      _ = (∏ i : X.descentPair.ChosenIndex,
          (Nat.card (GL Unit (ResField (X.descentPair.chosenPlace i))) : ℂ))⁻¹ := by
        simp_all [tupleIdem, labelIdem, prod_inv_distrib, -Hall.evalGL_apply]
      _ = _ := by rw [← Nat.cast_prod, ← Nat.card_pi]
  have h_card : (Nat.card (X.descentPair.ChosenGL Unit) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h_fixed : typeProjection X.descentPair (fun _ ↦ Polynomial.X - 1) X.pairLift = X.pairLift := by
    rw [typeProjection, X.descentPair.groupAlgAction_apply_eq_sum]
    simp only [h_coeff, X.formAction_pairLift, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ h_card, one_smul]
  exact ⟨X.pairLift, h_fixed⟩

end ThetaLift.LValueData
