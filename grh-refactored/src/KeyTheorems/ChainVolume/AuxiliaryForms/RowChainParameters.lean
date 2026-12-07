module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters

/-!
# Parameters and column multiplicities along a chain

Bounds on the determinant-weight shift and the short columns prescribed by the initial parameter.

## Relation to the literature

Source: undetermined.
-/

open DiscreteSeries MatrixAlgebra NumberFields ThetaLift Weil

@[expose] public section

noncomputable section

namespace Exchange
open DiscreteSeries.Exchange Weil.Exchange

open Fintype
open NumberField (InfinitePlace)

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']

omit [CMType E] in
/-- Let the doubled parameters `l` and `l'` of definite groups (all signs `1`) of ranks `#n < #n'`
correspond under a theta lift with exponents `γ`, `γ'` (`ParamsCorrespond`). This includes that at
each place `w` the shifted entries `l' w j - 2 γ w + #n` are the shifted entries
`l w i - 2 γ' w + #n'` together with a block of `#n' - #n` numbers centred at `0`, and that the
sign of a common entry is determined by the signs of the spaces. Then
`γ' w ≤ l w i / 2 + #n / 2` for every entry of `l`, in integer division, since every shifted entry
of `l` exceeds `#n' - #n`. -/
lemma le_div_two_add_of_paramsCorrespond {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond (n := n) (n' := n') γ γ' l l' 1 1)
    (h_lt : card n < card n') (w : InfinitePlace E) (i : n) :
    γ' w ≤ l w i / 2 + card n / 2 := by
  obtain ⟨r, h_eq, h_outside⟩ :=
    (isBlockRule_iff_isMatch.1 (h_corr w)).exists_row_of_le h_lt.le i
  have h_large : |(card n' : ℤ) - card n| < l w i - 2 * γ' w + card n' := by
    rw [h_eq] at h_outside
    simpa [shiftedEntry, toHCParam] using h_outside
  rw [abs_lt] at h_large
  omega

end Exchange

namespace ThetaLift

open DiscreteSeries.Exchange Fintype

/-- The initial regular parameter determines the short columns. At every later
rank the prescribed column multiplicity is the same step. -/
def lastPathColumnsFromHalves {Φ : Type} (n : ℕ → Type)
    [∀ j, Fintype (n j)] [DecidableEq (n 0)]
    (step : ℕ) (e : Φ → ℤ) (l : Φ → n 0 → ℤ) : Φ → ℕ → ℕ :=
  columnsFromHalves (fun _ ↦ (Set.range fun j ↦ card (n j)).indicator (fun _ ↦ step)) e l

end ThetaLift

end
