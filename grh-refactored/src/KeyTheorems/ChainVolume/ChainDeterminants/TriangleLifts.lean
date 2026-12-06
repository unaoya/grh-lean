module

public import KeyTheorems.ChainVolume.GridPaths.PathData
public import AutomorphicTheory.Weil.DualPair.Flip

/-!
# Edge families and polynomial involution for triangle lifts

## Relation to the literature

Source: undetermined.
-/

open ClassField Complex ComplexConjugate DiscreteSeries Fintype MatrixAlgebra
  NumberField NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Rows

noncomputable section

namespace AdmissibleData
end AdmissibleData

namespace ThetaLift

open ThetaLift.Exchange WeilData

section RightEdge

variable {E I A : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A] [Nonempty A]
  {r k t m halfGap offset n level : ℕ} (number : A ≃ Fin r) (z : Bool)
  {χ₀ χ : AutChar E} {weight : InfinitePlace E → ℕ}
  {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}

local notation "triIndex" => GridNodeIndex A t z 0
local notation "triSign" => gridSignsAt number k t offset z 0
local notation "triParam" => fun j τ ↦ gridParamAt number t offset z 0 j
  (targetParameterAt k (weight τ) halfGap) (liftWeightAt (weight τ) halfGap)
local notation "rightWeight" => fun j τ ↦
  gridWeightAt (!z) (card (triIndex j)) (liftWeightAt (weight τ) halfGap (n + offset + 1))

/-- The lifts from `GridNodeIndex A t z 0 n` to `GridNodeIndex A t z 0 (n + 1)` form
an `IsEdgeFamily` with the parameter from `gridParamAt` and the character for stage
`n + offset`. The separation bound is for insertion of the last block. -/
lemma isEdgeFamily_gridTriangle_right
    (h₀ : χ₀.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (ϑ : I → TameChar E level)
    (hk : 0 < k) (h_size : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (hr : Odd r) (ht : Odd t) (h_stage : n + 1 + offset ≤ m)
    (h_sep : 500 * (card (GridNodeIndex A t z 0 n) + card (GridNodeIndex A t z 0 (n + 1))) ^ 3 ≤
      2 * halfGap - t - 2) :
    IsEdgeFamily (fun i (J : Type) [Fintype J] ↦ gridLiftChar χ₀ χ (2 * halfGap) (ϑ i) (!z)
        (n + offset) (card J))
      (kernelPair (triParam n) (triSign n)) (kernelPair (triParam (n + 1)) (triSign (n + 1))) false
      (jointHarmonic (rightWeight n) (rightWeight (n + 1)) (triParam n) (triParam (n + 1)) (triSign n) (triSign (n + 1))) := by
  let : Nonempty (triIndex n) := nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z 0 n
  let : Nonempty (triIndex (n + 1)) := nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z 0 (n + 1)
  refine gridLiftChar_isEdgeFamily (n := triIndex n) (n' := triIndex (n + 1)) (l := triParam n) (l' := triParam (n + 1))
    (w := fun τ ↦ liftWeightAt (weight τ) halfGap (n + offset + 1))
    h₀ hχ (2 * halfGap) ϑ (!z) false (n + offset) ?_ ?_
  · intro τ
    simp only [liftWeightAt, shiftedWeightAt]
    ring
  · exact fun τ ↦
      DiscreteSeries.isBlockRule_grid_insert_last (i := 0) (o := offset) (j := n) (weight := weight τ)
        number z hk h_size h_rank hr ht zero_le h_stage (.inr rfl) h_sep

end RightEdge

end ThetaLift

namespace ChainVolume
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

variable {E N N' : Type} [Field E]

/-- Every polynomial `P` is the signed transpose `flipPoly s t` of the polynomial obtained from some
`Q` by conjugating the coefficients. -/
lemma _root_.AdmissibleData.flipPoly_map_conj_involutive (s : N → ℤˣ) (t : N' → ℤˣ)
    (P : MvPolynomial (NumberField.InfinitePlace E × N × N') ℂ) :
    flipPoly s t (MvPolynomial.map conj (flipPoly t s (P.map conj))) = P := by
  -- The same map with the two sign vectors exchanged undoes it, because the signs square to `1`.
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    have h_var : flipPoly s t (.map conj (flipPoly t s (.map conj (.X v)))) = .X v := by
      -- `zsmul_eq_mul` is excluded so that the two signs meet in one scalar
      simp [flipPoly, Int.cast_smul_eq_zsmul, pairSign, -zsmul_eq_mul, smul_smul, ← Units.val_mul,
        mul_comm (t _)]
    simp only [map_mul, hp, h_var]

end
end ChainVolume

end
