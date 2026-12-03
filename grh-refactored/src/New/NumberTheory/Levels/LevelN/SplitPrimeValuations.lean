module

public import New.NumberTheory.Levels.LevelN.Size
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-!
# Valuations at the split level prime

The level prime and the chosen factor of the level prime have valuation `exp (-1)` at the
places where they vanish.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The level prime N is a uniformiser at each finite place w of E above it: its valuation in the
completion at w is exp(−1). -/
lemma v_N_eq_exp_neg_one (hN_mem : ↑D.N ∈ w.asIdeal) :
    Valued.v (D.N : LocField w) = WithZero.exp (-1) := by
  simpa [← v_algebraMap_eq_intValuation] using
    intValuation_natCast_eq_exp_neg_one hN_mem (not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one)

/-- The equation π π̄ = N for π = `D.piN`, with the cofactor `1` written out, as the lemmas on
primes `≡ 1` modulo `P.q₁ D.towerExp * P.d` take it. -/
lemma piN_mul_star_eq_N_mul_one : D.piN * star D.piN = D.N * (1 : ℕ) := by simp [D.piN_mul_star]

/-- The factor π = `D.piN` of the level N = π π̄ is a uniformiser at each finite place `w` that
divides it: if `D.piN ∈ w`, then `w.intValuation D.piN = exp (-1)`. -/
lemma intValuation_piN (hπ_mem : D.piN ∈ w.asIdeal) : w.intValuation D.piN = WithZero.exp (-1) := by
  -- `π * star π = N`, so `w` lies above `N`, and the cofactor of `N` is `1`.
  refine intValuation_eq_of_mul_star D.N_modEq_one ?_ D.piN_mul_star_eq_N_mul_one
    D.N.coprime_one_right hπ_mem
  simpa [D.piN_mul_star] using w.asIdeal.mul_mem_right (star D.piN) hπ_mem

end New.Data

end
