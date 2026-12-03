module

public import New.Setting.Sizes.Magnitudes
public import New.YoungDiagram.General.TowerWeights

/-! # The target parameter of the lift tower -/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open NumberField Set Nat Parameters

variable {P : Parameters} (D : Data P)

/-- The row parameter `(k/2 - 1, k/2 - 2, …; -κ_{1/2}, -κ_{3/2}, …)` at the infinite place `v` of
`E`, the sequence from which the Harish-Chandra parameters at `v` of the unitary groups in the chain
of lifts are read off. Entries are numbered from `0`, with `k - 1` entries before the semicolon.
Here `k = D.k = r + 1 - m` is the rank of the source, for the rank `r = D.r` of the target and the
number `m = D.m` of lifts; `k/2` is integer division; and `κ_s = D.shiftedWeight (2 s) v` is the
shifted weight `κ + (s + 1/2) Δ`. The rank `k` is even (`New.Data.k_even`). -/
def targetParameter (v : D.Φ) (i : ℕ) : ℤ :=
  if i + 1 < D.k then D.k / 2 - 1 - i else -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v

/-- The standard shifted weight is `shiftedWeightAt (D.weight v) D.halfGap i`. -/
lemma shiftedWeight_eq_shiftedWeightAt (v : D.Φ) (i : ℕ) :
    D.shiftedWeight i v = shiftedWeightAt (D.weight v) D.halfGap i :=
  rfl

/-- The standard weight of lift `j` at `v` is `liftWeightAt (D.weight v) D.halfGap j`. -/
lemma liftWeight_eq_liftWeightAt (v : D.Φ) (j : ℕ) :
    D.liftWeight j v = liftWeightAt (D.weight v) D.halfGap j :=
  rfl

/-- The standard target parameter at `v` has entry `targetParameterAt D.k (D.weight v) D.halfGap i`. -/
lemma targetParameter_eq_targetParameterAt (v : D.Φ) (i : ℕ) :
    D.targetParameter v i = targetParameterAt D.k (D.weight v) D.halfGap i :=
  rfl

/-- A formula for entry `i` of the row parameter `D.targetParameter v`, the integer sequence
`(k/2 - 1, k/2 - 2, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at the infinite place `v` of `E = D.E` from
which the Harish-Chandra parameters in the chain of lifts are read off. The entries with
`i < k - 1` are `k/2 - 1 - i`, and entry `i ≥ k - 1` is `Δ / 2 - κ_j` with `j = i + 2 - k`. Here the
rank `k = D.k` of the source is even (`New.Data.k_even`), so the division `k / 2` is exact;
`Δ / 2 = D.halfGap` is half the gap; and `κ_j = D.liftWeight j v = κ + (j + 1/2) Δ` is the shifted
weight, for the weight `κ` of `v`. -/
lemma targetParameter_eq (v : D.Φ) (i : ℕ) :
    D.targetParameter v i =
      if i + 1 < D.k then (D.k / 2 - 1 - i : ℤ) else D.halfGap - D.liftWeight (i + 2 - D.k) v := by
  simpa only [← D.targetParameter_eq_targetParameterAt, ← D.liftWeight_eq_liftWeightAt] using
    targetParameterAt_eq D.k (D.weight v) D.halfGap i

/-- The entry `D.k - 1 + a` of `D.targetParameter τ` is `D.halfGap - D.liftWeight (a + 1) τ`. -/
lemma targetParameter_sub_one_add (τ : D.Φ) (a : ℕ) :
    D.targetParameter τ (D.k - 1 + a) = D.halfGap - D.liftWeight (a + 1) τ := by
  grind [targetParameter_eq, D.k_pos]

end New.Data

end
