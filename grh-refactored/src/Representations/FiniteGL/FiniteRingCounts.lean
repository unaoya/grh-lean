module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Foundations.LinearAlgebra.General.Groups.CharacterTheory

/-!
# Invertible matrices under finite ring reduction

A surjective local homomorphism preserves the proportion of invertible matrices. This gives an
exact ratio of general linear group orders in terms of the two ring cardinalities and the rank.
-/

@[expose] public section

namespace MatrixAlgebra

open Fintype Matrix

private lemma finMean_isUnit_indicator {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Fintype R] [DecidablePred fun x : Matrix n n R ↦ IsUnit x] [Fintype (GL n R)] :
    finMean (fun x : Matrix n n R ↦ if IsUnit x then (1 : ℂ) else 0) =
      card (GL n R) / card R ^ card n ^ 2 := by
  simp [finMean, card_congr of.symm, sq, pow_mul, ↓finsum_eq_sum_of_fintype,
    (card_congr (.ofInjective _ Units.val_injective)).trans (card_subtype IsUnit)]

/-- For a surjective local homomorphism of finite commutative rings, the ratio of the orders of
`GL n` over the two rings is the ratio of their cardinalities to the power `(card n) ^ 2`. -/
lemma card_generalLinearGroup_eq_of_surjective_localRingHom {n R S : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    [Fintype (GL n R)] [Fintype (GL n S)] (f : R →+* S) [IsLocalHom f]
    (hf : Function.Surjective f) :
    (card (GL n S) : ℂ) = (card S / (card R : ℂ)) ^ card n ^ 2 * card (GL n R) := by
  classical
  let π := f.mapMatrix (m := n)
  have h_unit (A : Matrix n n R) : IsUnit (π A) ↔ IsUnit A := by
    simp [π, isUnit_iff_isUnit_det, ← RingHom.map_det, -RingHom.mapMatrix_apply]
  have h_share : (card (GL n S) : ℂ) / card S ^ card n ^ 2 =
      card (GL n R) / card R ^ card n ^ 2 := by
    calc
      _ = finMean (fun A : Matrix n n R ↦ if IsUnit (π A) then (1 : ℂ) else 0) :=
        finMean_isUnit_indicator.symm.trans
          (finMean_comp_surjective π.toAddMonoidHom hf.comp_left.comp_left _).symm
      _ = _ := by simpa only [h_unit] using finMean_isUnit_indicator (n := n) (R := R)
  have hS : (card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_pow, div_mul_comm, ← h_share, div_mul_cancel₀ _ (pow_ne_zero _ hS)]

end MatrixAlgebra
