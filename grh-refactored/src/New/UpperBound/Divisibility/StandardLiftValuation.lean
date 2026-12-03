module

public import New.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import New.ThetaLift.UpperRow.ChainValuation
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter
public import New.UpperBound.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge

/-!
# Divisibility of a lift with a standard datum
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- At a nonsplit prime, for a datum of `standardData V 1` and a scale
`c * P.jetScale s` with `‖ιₚ c‖ ≤ 1`, the standard kernel multiplies gauges based
at the identity by at most `p ^ (-diagramDivisibilityAt P.d p (P.partner s p) κ (card n') ∅)`.
Here `V` is the standard hom space from rank `n` to rank `n'`. The empty erasure set keeps
every height-one column. -/
theorem mem_raises_neg_divisibilityBound_of_standardData
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ}
    {K : Subgroup (Gf (P.E s) n)} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (hκ : IsLiftWeight n n' κ eb e) (hnonsplit : chiK P.d p ≠ 1)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    {φ : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hφ : φ.val ∈ standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1) :
    φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      ((p : ℝ) ^ (-diagramDivisibilityAt P.d p (P.partner s p) κ (Fintype.card n') ∅)) := by
  simpa only [diagramDivisibilityAt, eraseHeightOne_empty, sub_self, mul_zero, add_zero] using
    (mem_raises_predictedDivisibility_factorialLoss (ha := ha) (hb := hb) (hκ := hκ) (K := K) hnonsplit hc hφ)

end New

end
