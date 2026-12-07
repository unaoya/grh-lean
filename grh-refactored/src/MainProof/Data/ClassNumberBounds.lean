module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Class counts for admissible data

The explicit genus bound gives a uniform exponential bound for the standard classes.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

open Rows

noncomputable section

section SizeEstimates

open Nat ArithmeticFunction Finset Real NumberField NeZero Subgroup


/-! ## Standard data -/

namespace AdmissibleData

open Space

variable {P : Parameters} (D : AdmissibleData P)

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  have h_log_c : ((4 * f * r ^ 2 : ℕ) : ℝ) * Real.log c ≤ D.x ^ 29 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [r, c, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  simpa only [mul_add, mul_one] using Space.card_stdClasses_le_exp_add_log_of_shortBasis
    (B₀ := D.x ^ 29) (B₁ := D.x ^ 29) P.conductor_mem_differentIdeal G r hn hK
    h_log_c
    (by push_cast; exact h_exponent)

end AdmissibleData

end SizeEstimates

end
