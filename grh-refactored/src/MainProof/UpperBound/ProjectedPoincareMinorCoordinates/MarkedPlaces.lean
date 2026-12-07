module

public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.NumberFields.General.Algebra.FrobeniusCycles
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.Sizes.Scales
public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound

/-! # MarkedPlaces -/

section MarkedPlaces

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

open HeckeColength

noncomputable section

namespace AdmissibleData

section MarkedDefs

open Finset

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

end MarkedDefs

section MarkedPrimes

open Finset Parameters Real Nat

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [hq : Fact p.Prime]

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  NumberFields.prime_not_dvd_level_product_of_lt_cutoff D.levelPrime_prime D.N_prime
    h.1 (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound

end MarkedPrimes

end AdmissibleData

end
end

end MarkedPlaces
