module

public import AutomorphicTheory.ThetaLift.Kernels.RowCosts
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaFunction.JetEstimates.Size
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaLift.Kernels.RowSize
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import AutomorphicTheory.ThetaFunction.JetScale.SchurJets

/-!
# Conjugate growth exponent for a jet map

The exponent adds the vacuum bound, the variable-count term and the two
row costs for a single translate.
-/

open MatrixAlgebra

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Finset Real

/-- The norm exponent for one translate, from the vacuum bound, the number of jet
variables, and the Schur growth exponent of the rows. -/
def jetMapConjugateExponentAt {Φ : Type} [Fintype Φ]
    (vacuum : ℝ) (sourceRank targetRank a : ℕ) (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ)
    (jetSize : ℕ → ℝ) : ℝ :=
  vacuum +
    Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
    ((∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) +
      rowSizeSumAt sourceRank targetRank columns jetSize) / 2

end ThetaLift

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

open Finset Real in
/-- For a single translate the coefficient bound is one. The Schur term of
the jet size bound then splits into the weighted row lengths and the row costs. -/
private theorem jetSizeBound_eq_exp_jetMapConjugateExponentAt
    (P : Parameters) (s : ℕ) (n n' : Type) [Fintype n] [Fintype n']
    (κ : P.Φ s → ℕ → ℕ) (L : ℕ) (q : ℝ) :
    P.jetSizeBound s n n' 1 (L + 1) (schurGrowthExponent n n' κ (L + 1) (log q)) =
      exp (ThetaLift.jetMapConjugateExponentAt
        (P.vacuumConjugateExponent s (Fintype.card n' * Fintype.card n))
        (Fintype.card n) (Fintype.card n') L (rankAt fun _ : P.Φ s ↦ n') κ (jetRowSize q)) := by
  rw [Parameters.jetSizeBound, schurGrowthExponent, Fintype.card_prod (P.Φ s), Fintype.card_prod]
  have h_rank : rankAt (fun _ : P.Φ s ↦ n') = fun _ ↦ Fintype.card n' := rfl
  rw [jetMapConjugateExponentAt, h_rank]
  simp [rowSizeSumAt, jetRowSize, add_assoc, sum_add_distrib]

open Finset Matrix Real UnitaryGroups.Space in
/-- The conjugate growth exponent of a Schur jet of a translated integral
vacuum is the sum of the vacuum term, the variable count, and the row costs. -/
theorem sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp
    (P : Parameters) (s : ℕ) {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n']
    {ea eb e : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    {κ : P.Φ s → ℕ → ℕ} (hκ : IsLiftWeight n n' κ eb e)
    (σ : ℂ ≃+* ℂ) (c : ℂ) (q : ℝ) (hq : ‖σ c‖ ^ 2 = q) (L : ℕ)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    (ξ : WeylIndex n κ → ℂ) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    let exponent := ThetaLift.jetMapConjugateExponentAt
      (P.vacuumConjugateExponent s (Fintype.card n' * Fintype.card n))
      (Fintype.card n) (Fintype.card n') L (rankAt fun _ : P.Φ s ↦ n') κ
      (ThetaLift.jetRowSize (q / P.bigOmega s))
    √(weylNormSq (σ ∘ (P.normalizedSchurJet κ c
      (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h)
        (V.finHeisenbergOp x (P.intVacuum V))) *ᵥ ξ))) ≤
      exp exponent * √(weylNormSq (σ ∘ ξ)) := by
  intro V exponent
  refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (a := a) (b := b) (c := c) (σ := σ)
    (P.isVacuumCombination_finHeisenbergOp V x) g h L.succPNat hκ ξ).trans_eq ?_
  rw [hq]
  exact congrArg (· * √(weylNormSq (σ ∘ ξ)))
    (jetSizeBound_eq_exp_jetMapConjugateExponentAt P s n n' κ L (q / P.bigOmega s))

end
