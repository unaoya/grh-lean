module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLatticeConstruction
public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices

/-!
# Glued lattices over the stages

A divided splitting at each stage gives a family of glued lattices.
An upper bound for the number of selected rows also bounds the gluing scale.

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields
open Exchange (CarrierIndex FlatIndex FirstFactorIndex)

@[expose] public section


open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows

noncomputable section

namespace ThetaLift
namespace Rows
namespace DividedSplitting
open ThetaLift.Rows.DividedSplitting
end DividedSplitting
end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
section  -- declarations of `ThetaLift.Rows.DividedSplitting`
open ThetaLift.Rows.DividedSplitting
open ThetaLift.Rows
open ThetaLift.Rows.DividedSplitting

/-- A family of divided splittings admits glued lattices simultaneously for all
stages and all residue matrices. -/
theorem _root_.ThetaLift.Rows.DividedSplitting.exists_isGluedFamily
    {E r n Stage : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {N m a : Stage → Type}
    [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [∀ j, Fintype (a j)]
    {O : Stage → ThetaLift.DescentPair E r n} {z : ∀ j, r ↪ m j}
    (V : ∀ j, DividedSplitting (N j) (m j) (a j) (O j) (z j)) :
    ∃ L : ∀ j, Matrix (a j) (N j) (O j).chosenModulusSq.ResidueRing → DividedLattice (O j),
      ∀ j s, (V j).IsGlued s (L j s) := by
  choose L hL using (fun j ↦ (V j).exists_isGlued)
  exact ⟨L, hL⟩

end
end Rows
end ThetaLift

namespace Exchange

open Fintype NumberField Real

/-- The logarithmic bound `2 * e * log M + (b + 2 * (a + (b + c) + b + (b + log G)))`
for the squared gluing scale. Here `a` counts residue matrices, `c` counts row selections,
`b` bounds the class counts on a logarithmic scale, and `G` bounds stabilizer orders. -/
def gluingScaleLogBound (E R : Type) [Field E] [CMType E] [Fintype R]
    (m j extra M G e k : ℕ) (b : ℝ) : ℝ :=
  let a : ℝ := card (CarrierIndex m) * (card (FirstFactorIndex R m j) * (k * (2 * log M)))
  let c : ℝ := card (InfinitePlace E) * (extra * ((2 * m : ℕ) * log (card (FlatIndex m))))
  2 * (e * log M) + (b + 2 * (a + (b + c) + b + (b + log G)))

end Exchange

open Fintype NumberField Real in
/-- The gluing scale log is bounded by replacing the row-selection exponent by a larger
one and the log of the number of flat rows by the number of flat rows. -/
theorem Exchange.gluingScaleLogBound_le_of_rows_le
    (E R : Type) [Field E] [CMType E] [Fintype R]
    {m j extra upper M G e k : ℕ} {b : ℝ} (h_extra : extra ≤ upper) :
    gluingScaleLogBound E R m j extra M G e k b ≤
      2 * (e * log M) +
        (b + 2 * (card (CarrierIndex m) *
          (card (FirstFactorIndex R m j) * (k * (2 * log M))) +
          (b + card (InfinitePlace E) * (upper * ((2 * m : ℕ) * (card (FlatIndex m) : ℝ)))) +
          b + (b + log G))) := by
  dsimp only [gluingScaleLogBound]
  gcongr
  exact Real.log_le_self (Nat.cast_nonneg _)

alias Exchange.gluingScaleLogBound_le_of_extra_le := Exchange.gluingScaleLogBound_le_of_rows_le

end
