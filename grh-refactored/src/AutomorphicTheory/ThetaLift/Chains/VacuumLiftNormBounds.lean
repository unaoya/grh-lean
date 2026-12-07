module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds
public import AutomorphicTheory.ThetaLift.Chains.VacuumDatumCombinations
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

/-!
# Norm bounds for vacuum lifts and branching pairings

The number of boxes of `κ` bounds the Schur growth of the jet for a vacuum datum
supported at a single residue matrix `x`. The resulting estimate bounds the
conjugate Weyl norm of the jet in terms of the norm of its input `v`.
For two chains of length `m` the branching estimate combines the per-lift bound `G`,
the class-count bound `H`, the number `terms`, and the branching bound from `boxBound`.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries FormalSeries MatrixAlgebra NumberFields
  SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace CyclotomicTower.Parameters

open Matrix NumberField Fintype Finset

/-- Bound the conjugate norm of a lift from an indicator at the residue level.
Every row length is at most the total number of boxes, which gives a common
Schur growth bound for the jet. -/
lemma sqrt_weylNormSq_vacuumDatum_indicator_le_of_boxes_le
    {P : Parameters} {s : ℕ} {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {ea eb e : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [ha : a.HasWeight ea ψ] [hb : b.HasWeight eb ψ']
    {𝔪 : Modulus (P.E s)} (hκ : IsLiftWeight n n' κ eb e)
    (K : Subgroup (Gf (P.E s) n)) (x : Matrix n' n 𝔪.ResidueRing)
    (σ : ℂ ≃+* ℂ) {L : ℕ} {G : ℝ} (h_boxes : boxes κ (card n') ≤ L)
    (h_size : P.jetSizeBound s n n' 1 1
      (card (P.Φ s × Fin (card n)) *
        ((L : ℝ) / 1 + Real.log L.factorial + L * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega s)|) / 2) ≤ G)
    (g : Gf (P.E s) n) (h : Gf (P.E s) n') (v : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (P.normalizedThetaKernel hκ 1 ha hb K).jetMap
      ((P.normalizedThetaKernel hκ 1 ha hb K).ω (g, h)
        (P.vacuumScale s ^ card (n' × n) •
          vacuumDatum (stdSpace (P.E s) n) (stdSpace (P.E s) n') 𝔪 (Pi.single x 1))) v)) ≤
      G * √(weylNormSq (σ ∘ v)) := by
  apply (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination (a := a) (b := b)
    (σ := σ) (c := 1) (P.isVacuumCombination_of_isAdmissibleCombination
      (P.isAdmissibleCombination_vacuumDatum_indicator x)) g h 1 hκ v).trans
  let u := Real.log (‖σ 1‖ ^ 2 / P.bigOmega s)
  have h_row (r : P.Φ s × Fin (card n)) :
      diagramWeight (rankAt fun _ : P.Φ s ↦ n') κ (r.1, r.2.val) ≤ L :=
    (Finset.single_le_sum (by simp) (Finset.mem_univ r)).trans
      (hκ.1.sum_diagramWeight_eq_boxes.trans_le h_boxes)
  let w : ℝ := card (P.Φ s × Fin (card n)) *
    ((L : ℝ) / 1 + Real.log L.factorial + L * |u|) / 2
  have h_growth : schurGrowthExponent n n' κ 1 u ≤ w := by
    rw [schurGrowthExponent]
    simp_rw [sum_range, ← sum_prod_type']
    calc
      _ ≤ (∑ _r : P.Φ s × Fin (card n),
          ((L : ℝ) / 1 + Real.log L.factorial + L * |u|)) / 2 := by
          grw [le_abs_self u, h_row]
          simp
      _ = w := by simp only [sum_const, card_univ, nsmul_eq_mul, w]
  have h_jet : P.jetSizeBound s n n' 1 1 (schurGrowthExponent n n' κ 1 u) ≤
      P.jetSizeBound s n n' 1 1 w := by
    unfold Parameters.jetSizeBound
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl h_growth))
      zero_le_one
  exact mul_le_mul_of_nonneg_right (h_jet.trans h_size) (Real.sqrt_nonneg _)

end CyclotomicTower.Parameters

namespace ThetaLift

/-- The factor for two chains of length `m` is
`terms * (H ^ m * H ^ (m + 1)) * (branchBound * G ^ m * G ^ m)`, where
`branchBound = (boxBound ^ boxBound) ^ 3`. -/
def lastPathBranchingNormFactor (m terms boxBound : ℕ) (G H : ℝ) : ℝ :=
  let branchBound : ℕ := (boxBound ^ boxBound) ^ 3
  terms * (H ^ m * H ^ (m + 1)) * (branchBound * G ^ m * G ^ m)

end ThetaLift

end
