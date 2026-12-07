module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses.PrimeLossSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

/-! # PrimeSums -/

section PrimeSums

open ClassField CyclotomicTower Finset Real ThetaFunction

@[expose] public section

open ThetaFunction

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Stirling

variable {P : Parameters} (D : AdmissibleData P)

/-- The main amount satisfies `0 ≤ D.mainAmount` because the logarithm of
the period ratio is at least `4 * log D.x₁`. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := by
  have h_cutoff : 4 * log D.x₁ ≤ D.logB := by
    simpa only [AdmissibleData.WeightScales.x₁, log_exp] using (D.le_of_hasLogBound : 4 * D.logX₁ ≤ D.logB)
  have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_ratio : 4 * log D.x₁ ≤ log ((D.M : ℝ) / P.bigOmega D.towerExp) := calc
    _ ≤ D.logB := h_cutoff
    _ ≤ 20 * D.logB := by linarith
    _ ≤ _ := D.log_M_div_bigOmega_mem_Icc.1
  unfold mainAmount ClassField.mainAmount ClassField.directionAmount
  refine mul_nonneg (by positivity) (sum_nonneg fun τ _ ↦ ?_)
  have h_place := (ThetaFunction.jetRowSize_sub_weightedPrimeSum_mem_Icc P.d D.placeOfInt D.weight
    (a := D.a) (q := (D.M : ℝ) / P.bigOmega D.towerExp) (x₁ := D.x₁) τ
    D.le_of_hasLogBound (fun σ ↦ (D.weight_mem_Icc σ).1)
    (by exact_mod_cast (D.le_of_hasLogBound : (D.weight τ : ℝ) ≤ D.a))).1
  exact (mul_nonneg (Nat.cast_nonneg (D.weight τ)) (sub_nonneg.2 h_ratio)).trans h_place

end AdmissibleData

end
end

end PrimeSums
