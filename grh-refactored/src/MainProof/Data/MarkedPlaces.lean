module

public import MainProof.Data.LevelMChosenPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.NumberFields.General.Algebra.FrobeniusCycles
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import MainProof.Data.PrimeLossBounds
public import MainProof.Data.CyclotomicPlaceOrder
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces

/-!
# Marked sets of finite places and exceptional primes

A choice of p-adic embedding sends each infinite place to a prime above p.
A marked set is disjoint from its conjugate and consists of primes induced by
a-places, for an exceptional prime below the cutoff. A full mark meets each
conjugate pair of primes induced by an a-place.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

open HeckeColength

noncomputable section

namespace AdmissibleData

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

open scoped Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := univ.filterPreimage (inducedPlace (p := p)) Λ

open scoped Classical in
/-- The number `A_𝔩`: the integer `D.a` times the number of a-places (places of class `1` modulo
`q₀`) that induce the prime `𝔩` at `ι`. -/
def heckeScalingExponent (l : FinPlace D.E) : ℕ :=
  D.aPlaces.scaledFiberCard (inducedPlace (p := p)) D.a l

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open Finset Parameters Real Nat

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [hq : Fact p.Prime]

/-- An exceptional prime is inert in `K`: its Legendre symbol `(p/d)` is `-1`. -/
lemma IsExceptional.chiK_eq_neg_one {p : ℕ} (h : D.IsExceptional p) : chiK P.d p = -1 := h.1

/-- For an exceptional prime `p` the order `o₀` of `-p` modulo `q₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} (h : D.IsExceptional p) : Odd (D.o₀ p) :=
  h.2.2.1

/-- At an exceptional prime, the number of lifts divides the order of the
tower class of `-p`. -/
lemma IsExceptional.m_dvd_orderOf (h : D.IsExceptional p) : D.m ∣ orderOf (D.placeOfInt (-p)) := by
  obtain ⟨hm, hs⟩ := D.binaryPowerIndex_spec
  generalize rankPowerIndex 2 D.m = e at hm hs
  obtain ⟨h_inert, h_not_pm_one, -⟩ := h
  obtain ⟨h_sub, h_add⟩ : ¬2 ^ (e + 1) ∣ p - 1 ∧ ¬2 ^ (e + 1) ∣ p + 1 := by
    simpa [IsPlusMinusOneModLifts, hm] using h_not_pm_one
  rw [hm]
  exact CyclotomicTower.Parameters.two_pow_dvd_orderOf_placeOfInt_neg_of_inert
    h_inert (by omega) h_sub h_add

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  NumberFields.prime_not_dvd_level_product_of_lt_cutoff D.levelPrime_prime D.N_prime
    h.1 (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

open scoped Classical in
/-- For each conjugate pair, retain the prime induced by the first a-place
in the order of the cyclotomic labels. -/
def fullMark : Finset (FinPlace D.E) :=
  letI := D.cyclotomicPlaceOrder
  D.aPlaces.firstConjugateImage (inducedPlace (p := p))

end MarkedPrimes

end AdmissibleData

namespace AdmissibleData

section MarkedPrimeBounds

open Fact Finset Real Parameters

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- The colength exponent per dimension of the marked Hecke product across all `m` lifts. -/
abbrev markedColengthLoss (Λ : Finset (FinPlace D.E)) : ℝ :=
  Λ.markedColengthLoss D.heckeScalingExponent D.m D.f p (D.collisionExponent p)

end MarkedPrimeBounds

end AdmissibleData

end
