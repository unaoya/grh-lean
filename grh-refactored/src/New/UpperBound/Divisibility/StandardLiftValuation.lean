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

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- At a non-split prime `p` (`χ_K(p) ≠ 1`), a standard datum `φ` of level one for the kernel
`D.liftKernel ϑ j` of the lift from `X_j` to `X_{j+1}` multiplies `p`-adic gauges by at most
`p ^ (-D.divisibilityBound p j ∅)`. That is, it raises valuations by the divisibility bound for the
empty set of places. -/
lemma mem_raises_neg_divisibilityBound (D : Data P) (hp_nonsplit : chiK P.d p ≠ 1) (ϑ : D.TameChar)
    {j : ℕ} {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1) :
    φ ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) := by
  have h_exponent : D.divisibilityBound p j ∅ =
      diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (Fintype.card (D.X (j + 1))) ∅ := by
    rw [card_X]
    rfl
  rw [h_exponent, liftKernel]
  exact mem_raises_neg_divisibilityBound_of_standardData _ _ _ hp_nonsplit norm_star_piMBar_le_one hφ

end New.Data

end
