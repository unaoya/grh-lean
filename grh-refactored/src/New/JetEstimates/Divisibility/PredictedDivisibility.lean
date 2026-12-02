module

public import Lib.CM.FormalGroup.PrimeNotation
public import New.YoungDiagram.TruncatedDiagramCounts

/-! # Predicted divisibility for a truncated diagram -/

@[expose] public section

open Finset

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`.
The former name `deductionTerm` referred to the term's role in the total valuation deduction. -/
noncomputable def New.columnBoxOverlapBound {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := New.heightOneColumns (New.eraseHeightOne κ ev) n' σ
  let r (σ : Φ) : ℕ := New.lowColumnCount κ n' σ
  let B (σ : Φ) : ℕ := New.lowBoxCount κ n' σ
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

namespace New

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The sum of the deduction terms for the couplings of the places `τ` with their partners `pr e τ`,
without marked places; it is zero unless `e` lies in `I_p° = partnerExponents d p`. -/
noncomputable def deductionAt [Fact d.Prime] (e : ℕ) : ℝ :=
  if e ∈ partnerExponents d p then ∑ τ : Φ, columnBoxOverlapBound p κ N ∅ τ (pr e τ) e else 0

/-- Each box of a column of height below `N` gains `gammaPrime d p`. The loss is
`piPrimeValuation d p` times the sum of the column and box overlaps with partner places.
For `p = d` the partner at exponent zero contributes to the deduction. -/
noncomputable def predictedDivisibility [Fact d.Prime] : ℝ :=
  gammaPrime d p * boxes κ N -
    piPrimeValuation d p * ∑' e : ℕ, @deductionAt Φ _ ((fun x y : Φ ↦ Classical.propDecidable (x = y))) d p pr κ N _ e

end New
