module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters

/-!
# Parameters and column multiplicities along a chain

For two definite spaces related by `ParamsCorrespond`, the parameters bound the
determinant exponent `γ' w` by `l w i / 2 + card n / 2`.
For a rank sequence `n`, the initial parameter `l` and exponent `e` determine the column
multiplicities, with contribution `step` at ranks in `Set.range (fun j ↦ card (n j))`.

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
/-- For definite spaces with `card n < card n'` and parameters related by
`ParamsCorrespond γ γ' l l' 1 1`, every entry `l w i` gives
`γ' w ≤ l w i / 2 + card n / 2`. -/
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

/-- The initial character data `e` and `l` determine the short columns.
The multiplicity contribution is `step` on `Set.range (fun j ↦ card (n j))`. -/
def lastPathColumnsFromHalves {Φ : Type} (n : ℕ → Type)
    [∀ j, Fintype (n j)] [DecidableEq (n 0)]
    (step : ℕ) (e : Φ → ℤ) (l : Φ → n 0 → ℤ) : Φ → ℕ → ℕ :=
  columnsFromHalves (fun _ ↦ (Set.range fun j ↦ card (n j)).indicator (fun _ ↦ step)) e l

end ThetaLift

end
