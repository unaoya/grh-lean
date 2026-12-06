module

public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.NumberFields.General.Algebra.FrobeniusCycles
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import MainProof.Data.PrimeLossBounds
public import New.Setting.Data.CyclotomicPlaceOrder
public import New.Setting.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces

/-!
# Marked sets of finite places and exceptional primes

A choice of p-adic embedding sends each infinite place to a prime above p.
A marked set is disjoint from its conjugate and consists of primes induced by
a-places, for an exceptional prime below the cutoff. A full mark meets each
conjugate pair of primes induced by an a-place.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open HeckeColength

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

open scoped Classical in
/-- A marked set of primes of `E` at `ι`: `Λ` is disjoint from its complex conjugate, and each prime
of `Λ` is induced by an a-place. Moreover `p` is exceptional and below `x₁`. -/
structure IsMarked where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- Each marked prime belongs to the image of the a-places. -/
  subset_inducedPlaces : Λ ⊆ D.aPlaces.image (inducedPlace (p := p))
  /-- `p` is below `x₁`. -/
  lt_x₁ : p < D.x₁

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

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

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

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-! ### Properties of marked sets -/

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  FinPlace.isSplit_of_mem_of_star_notMem hl (h.star_notMem l hl)

end MarkedPrimes

end New.Data

namespace New.Data

section MarkedPrimeBounds

open Fact Finset Real Parameters

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

/-- Let `p` be coprime to the level `ϑ.normQ` of the tame character. A prime of a marked set `Λ` above
`p` contains none of this level, the element `D.piMBar` of norm `D.M`, its conjugate `D.piM`
and the prime `D.N`: it contains `p`, which is prime to `ϑ.normQ` and to `D.M * D.N`. -/
lemma IsMarked.notMem_asIdeal (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ↑ϑ.normQ ∉ l.asIdeal ∧
    D.piM ∉ l.asIdeal ∧
    algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar ∉
      l.asIdeal ∧
    ↑D.N ∉ l.asIdeal := by
  simpa using CyclotomicTower.Parameters.notMem_levelFactors_of_mem_image_of_lt
    (N := D.N) (prime := D.levelPrime) (hΛ.subset_inducedPlaces hl)
    hQ D.piM_mul_star D.levelPrime_prime D.N_prime
    (fun i ↦ by exact_mod_cast hΛ.lt_x₁.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.levelPrime i))
    (by exact_mod_cast hΛ.lt_x₁.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.N))

/-- The colength exponent per dimension of the marked Hecke product across all `m` lifts. -/
abbrev markedColengthLoss (Λ : Finset (FinPlace D.E)) : ℝ :=
  Λ.markedColengthLoss D.heckeScalingExponent D.m D.f p (D.collisionExponent p)

end MarkedPrimeBounds

end New.Data

end
