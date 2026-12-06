module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.SmallNonsplitPrimes
public import MainProof.Data.Sizes.LiftIndices
public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import Mathlib.NumberTheory.Harmonic.Bounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.LevelPrimeLiftLoss

/-!
# Prime gains and loss bounds

The upper-bound estimates compare the jump and the gain at each prime and bound the total
allowed loss.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section SizeEstimates

namespace AdmissibleData

open Nat Finset Real

variable {P : Parameters} (D : AdmissibleData P)

section

variable (p : ℕ)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `NumberFields.chiK`. -/
abbrev IsSmallNonsplit : Prop := ThetaFunction.IsSmallNonsplit P.d D.x₁ p

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`AdmissibleData.aPlaces`, the infinite places of class 1 modulo q₀), s_p is
`ThetaFunction.localPrimeSum` p and F(p) is `ThetaFunction.localPrimeSumTotal` p. -/
abbrev gain : ℝ :=
  ThetaFunction.gainAtPrime P.d p D.m D.k D.a D.aPlaces
    (fun e ↦ D.placeOfInt (-p ^ e)) D.weight

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogLifts : ℕ := p.clog D.m

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `AdmissibleData.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`AdmissibleData.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := ThetaFunction.transferExponent (D.ceilLogLifts p) D.f (D.n D.m)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ThetaFunction.collisionExponent p D.m D.f D.a

/-- The order o₀ in (ℤ/q₀)^× of the class of the infinite place named by −p
(`AdmissibleData.placeOfInt`). The places form the group (ℤ/q₁)^×, where q₁ = q₀ · `CyclotomicTower.towerDeg` s and
s = `D.towerExp`, and `CyclotomicTower.Parameters.placeClass` reduces modulo the divisor q₀ of q₁. For p prime
to q₀, o₀ is the order of −p in (ℤ/q₀)^×. -/
def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

/-- p is exceptional if χ_K(p) = −1, p is not ±1 modulo the number m of lifts, and the order
o₀ = `AdmissibleData.o₀` p is odd and at most 𝔯 = `AdmissibleData.ceilLogLifts` p. Then, for e = o₀, the
infinite place named by −p^e is an a-place. -/
def IsExceptional : Prop :=
  ThetaFunction.IsExceptional P.d p D.m (D.o₀ p)

end

section

variable {D} {p : ℕ} [hq : Fact p.Prime]

/-- The number of powers needed to reach `m` is at most the tower exponent, which is bounded in
order of magnitude by `log (log x₁)`. -/
instance : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) := by
  apply D.hasLogUpper_of_le (A := D.towerExp)
  apply Nat.clog_le_of_le_two_pow hq.out.two_le
  rw [← D.m_pow_eq_two_pow_towerExp]
  exact Nat.le_self_pow (by norm_num) _

end

/-- The set of primes `p < x₁` with Legendre symbol `(p / d) ≠ 1`, that is the primes below `x₁`
that do not split in `K = ℚ(√-d)`. -/
abbrev smallNonsplitPrimes : Finset ℕ := ThetaFunction.smallNonsplitPrimes P.d D.x₁

section

variable {D} {p : ℕ} [hp : Fact p.Prime]

/-- A prime `p` lies in `D.smallNonsplitPrimes` if and only if `p < x₁` and `χ_K(p) ≠ 1`. -/
lemma mem_smallNonsplitPrimes_iff_isSmallNonsplit :
    p ∈ D.smallNonsplitPrimes ↔ D.IsSmallNonsplit p :=
  Nat.mem_filter_prime_range_ceil_iff hp.out

end

end AdmissibleData

end SizeEstimates

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

section

open Nat Parameters

variable {D} {p : ℕ} [q : Fact p.Prime]

/-- Every collision has positive exponent, so the collision exponent pays for them in all lifts. -/
lemma mul_collisionSum_le_collisionExponent :
    D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e)) ≤
      D.collisionExponent p := by
  have h_sum : ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e)) ≤
      2 * D.f * D.a / p := by
    simpa only [pow_one] using ThetaFunction.collisionSum_le_of_exponent_ge P.d p
      (Nat.cast_nonneg D.a) D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e)) (o := 1)
      (fun h ↦ (mem_positivePartnerExponents.1 h.1).1)
  exact (mul_le_mul_of_nonneg_left h_sum (Nat.cast_nonneg D.m)).trans (Nat.le_ceil _)

end

end AdmissibleData

end
