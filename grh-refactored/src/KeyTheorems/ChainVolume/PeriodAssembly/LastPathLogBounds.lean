module

public import AutomorphicTheory.ThetaLift.PathPeriods.PeriodFactors
public import KeyTheorems.ChainVolume.PeriodAssembly.LastPathBounds
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters

/-!
# Logarithmic bounds for last-path periods

The common edge denominator and the terminal branching denominator give the
logarithm of the total denominator. The term count and the two path bounds give
the logarithm of the conjugate norm factor.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace ThetaLift

open Real NumberField in
/-- The last path has the branching denominator and one common lift denominator
for every edge on each of its two rows. -/
private lemma lastPathPeriodDenominator_branching_ne_zero_and_log
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
    (d a m lift : ℕ) (hd : d ≠ 0) (ha : a ≠ 0) (h_lift : lift ≠ 0) :
    lastPathBranchingPeriodDenominator n' κ e l d a m lift ≠ 0 ∧
      Real.log (lastPathBranchingPeriodDenominator n' κ e l d a m lift : ℝ) =
      (∑ τ : InfinitePlace E,
        m * ((branchingLineExponent (n' := n') κ e l τ).natAbs : ℝ) * (Real.log d + Real.log a)) +
        (m * Real.log lift + m * Real.log lift) := by
  dsimp only [lastPathBranchingPeriodDenominator]
  rw [gridPathPeriodDenominator_last_const]
  have h_pairing : branchingPairingDenominator n' κ e l d a m ≠ 0 := by
    simp [branchingPairingDenominator, hd, ha, Finset.prod_eq_zero_iff]
  refine ⟨mul_ne_zero h_pairing (mul_ne_zero (pow_ne_zero _ h_lift) (pow_ne_zero _ h_lift)), ?_⟩
  calc
    _ = log (branchingPairingDenominator n' κ e l d a m : ℝ) +
        (m * log lift + m * log lift) := by
      simp [log_mul, h_pairing, h_lift]
    _ = _ := by
      simp [branchingPairingDenominator, log_prod, log_mul, hd, ha, -Nat.cast_natAbs]

open Real NumberField Matrix in
/-- The branching line exponent is bounded by the number of boxes and the terminal
Harish-Chandra parameter bound. This bounds the logarithm of the last path denominator. -/
private lemma lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_param_bound
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {hσ : (s ⊕ᵥ r) ∘ σ.symm = t}
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ} {C : GInf E t → ℂ}
    (h_branch : IsBranchingPairing hσ e e' l l' B C)
    (hl' : IsHCParam κ e l') {boxBound paramBound : ℕ}
    (h_boxes : boxes κ (Fintype.card n') ≤ boxBound)
    (h_param : ∀ τ a, |l' τ a| ≤ (paramBound : ℤ))
    (d a m lift : ℕ) (hd : d ≠ 0) (ha : a ≠ 0) (h_lift : lift ≠ 0) :
    lastPathBranchingPeriodDenominator n' κ e l d a m lift ≠ 0 ∧
      Real.log (lastPathBranchingPeriodDenominator n' κ e l d a m lift : ℝ) ≤
      (∑ _τ : InfinitePlace E, (m : ℝ) * ((boxBound + paramBound : ℕ) : ℝ) *
        (Real.log d + Real.log a)) + (m * Real.log lift + m * Real.log lift) := by
  have h_exact := lastPathPeriodDenominator_branching_ne_zero_and_log
    (n' := n') κ e l d a m lift hd ha h_lift
  refine ⟨h_exact.1, ?_⟩
  rw [h_exact.2]
  apply add_le_add_left
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have h_exponent :
      (branchingLineExponent (n' := n') κ e l τ).natAbs ≤ boxBound + paramBound :=
    (h_branch.equivariant_spec.2 τ).trans
      (add_le_add h_boxes (DiscreteSeries.Exchange.natAbs_le_of_isHCParam hl' (h_param τ)))
  have h_exponent_real :
      ((branchingLineExponent (n' := n') κ e l τ).natAbs : ℝ) ≤ ((boxBound + paramBound : ℕ) : ℝ) := by
    exact_mod_cast h_exponent
  have h_log_d : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  have h_log_a : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_exponent_real (Nat.cast_nonneg m))
    (add_nonneg h_log_d h_log_a)

/-- The logarithm of the edge denominator has one term for the residue level
and one for the Schur module. -/
lemma log_liftDenominator (M depth f columnRank fieldDegree rowRank : ℕ)
    (hM : M ≠ 0) (hd : fieldDegree ≠ 0) :
    Real.log (liftDenominator M depth f columnRank fieldDegree rowRank : ℝ) =
      2 * f * (2 * (columnRank : ℝ) * (2 * columnRank)) * (depth * Real.log M) +
        depth * (rowRank : ℝ) ^ 4 * (depth * Real.log M + Real.log fieldDegree) := by
  simp [liftDenominator, Real.log_mul, hM, hd]

open Real NumberField Matrix in
/-- The interlacing parameters determine the branching matrix, and the lift
denominator gives the common edge contribution to the last-path bound. -/
lemma lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_liftDenominator
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n]
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} {l' : NumberField.InfinitePlace E → n' → ℤ}
    (hσ : (s ⊕ᵥ r) ∘ σ.symm = t) (ht : t = 1)
    (hl' : IsHCParam κ e l') (hl : IsHCParam κ' e' (-l))
    (h_interlace : ∀ (τ : NumberField.InfinitePlace E) (x : ℤ),
      ((Finset.univ.filter (fun j : n' ↦ x < l' τ j)).card -
        (Finset.univ.filter (fun i : n ↦ x < l τ i)).card : ℤ) ∈ Finset.Icc 0 1)
    {boxBound paramBound : ℕ}
    (h_boxes : boxes κ (Fintype.card n') ≤ boxBound)
    (h_param : ∀ τ a, |l' τ a| ≤ (paramBound : ℤ))
    (M a m depth columnRank fieldDegree rowRank : ℕ) (hM : M ≠ 0) (ha : a ≠ 0) (hd : fieldDegree ≠ 0) :
    lastPathBranchingPeriodDenominator n' κ e l (M ^ depth) a m
        (liftDenominator M depth (Core.numInfPlaces E) columnRank fieldDegree rowRank) ≠ 0 ∧
      Real.log (lastPathBranchingPeriodDenominator n' κ e l (M ^ depth) a m
        (liftDenominator M depth (Core.numInfPlaces E) columnRank fieldDegree rowRank) : ℝ) ≤
      (∑ _τ : NumberField.InfinitePlace E, (m : ℝ) * ((boxBound + paramBound : ℕ) : ℝ) *
        (depth * Real.log M + Real.log a)) +
        (m * Real.log (liftDenominator M depth (Core.numInfPlaces E) columnRank fieldDegree rowRank : ℝ) +
          m * Real.log (liftDenominator M depth (Core.numInfPlaces E) columnRank fieldDegree rowRank : ℝ)) := by
  let : Nonempty n' := ⟨σ (.inr ())⟩
  have h_branch := branchingPairingMatrix_spec hσ ht hl' hl h_interlace
  let lift := liftDenominator M depth (Core.numInfPlaces E) columnRank fieldDegree rowRank
  have h_lift : lift ≠ 0 := by simp [lift, liftDenominator, hM, hd]
  simpa only [Nat.cast_pow, Real.log_pow] using
    lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_param_bound
      h_branch hl' h_boxes h_param (M ^ depth) a m lift (pow_ne_zero _ hM) ha h_lift

/-- Count the powers from all turns, both paths' edge matrices, the endpoint branching
pairing and the class and edge bounds in the last path norm estimate. -/
lemma log_lastPathBranchingNormFactor
    (R : Type*) [Fintype R] [Nonempty R] (m rank boxBound : ℕ)
    (G H : ℝ) (hG : G ≠ 0) (hH : H ≠ 0) :
    Real.log (lastPathBranchingNormFactor m (lastPathBranchingTermCount R m rank) boxBound G H) =
      ((rank : ℝ) * m ^ 2 + 4 * m * (rank : ℝ) ^ 2) * Real.log (Fintype.card R) +
        (2 * (m : ℝ) + 1) * Real.log H + 3 * (boxBound : ℝ) * Real.log boxBound +
        2 * (m : ℝ) * Real.log G := by
  dsimp only [lastPathBranchingNormFactor, lastPathBranchingTermCount]
  rw [gridPathDatumRootCountBound_last]
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h_branch : ((boxBound : ℝ) ^ boxBound) ≠ 0 := by
    cases boxBound with
    | zero => simp
    | succ n => exact pow_ne_zero _ (Nat.cast_ne_zero.2 n.succ_ne_zero)
  push_cast
  simp [Real.log_mul, Real.log_pow, hG, hH, hR, h_branch]
  ring

end ThetaLift

end
