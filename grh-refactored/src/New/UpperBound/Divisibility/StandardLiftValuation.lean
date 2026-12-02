module

public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import Lib.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces
public import New.NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm
public import New.ThetaLift.Chain.ChainValuation
public import New.AutomorphicForm.MarkedHeckeOperators
public import New.ThetaLift.RankTwistSpaceCharacter
public import New.UpperBound.Divisibility.GainComparison
public import New.ThetaLift.Chain.SchurJetGauge

/-!
# Divisibility of a lift with a standard datum
-/

@[expose] public section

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
      predictedDivisibility P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) -
        directionJetFactorialLoss p D.f (D.n (j + 1)) (boxes D.columnCount (D.n (j + 1))) := by
    simp [divisibilityBound, eraseHeightOne_empty]
  simp_rw [h_exponent, ← card_X]
  exact mem_raises_predictedDivisibility_factorialLoss hp_nonsplit norm_star_piMBar_le_one hφ

end New.Data

end
