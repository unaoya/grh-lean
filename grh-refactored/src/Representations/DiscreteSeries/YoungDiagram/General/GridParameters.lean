module

public import Representations.DiscreteSeries.YoungDiagram.General.Signs
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices

/-!
# Signs and doubled parameters of grid blocks

A node has numbered base entries and positions in two families of blocks.
The signs, the doubled parameters and the weight of each step use the ranks and
the weights at the given place.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

/-- At the base number `n`, the sign is `AdmissibleData.entrySign o j (n + 1 - k)`. Every
index in the two families of added blocks has sign `+1`. -/
def gridSignsOnBlocks (k o j : ℕ) {r : ℕ} {A B : Type*} (x : (Fin r ⊕ A) ⊕ B) : ℤˣ :=
  x.elim (Sum.elim (fun n : Fin r ↦ AdmissibleData.entrySign o j (n.val + 1 - k)) 1) 1

/-- The doubled grid parameter has base entries `2 * targetParameter n` and
blocks centred at `liftWeight (l + 1)` and `-liftWeight (l + 1 + o)`. The flag `z` and
the parity of `i + j` determine the shifts for the two grids. -/
def gridParameterOnBlocks (t o : ℕ) (z : Bool) {r i j : ℕ}
    (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (x : (Fin r ⊕ Fin i × Fin (t + z.toNat)) ⊕ Fin j × Fin (t - z.toNat)) : ℤ :=
  let y : ℤ := x.elim
    (Sum.elim (fun n : Fin r ↦ 2 * targetParameter n.val)
      fun (l, b) ↦ 2 * liftWeight (l + 1) + t - 1 - 2 * b)
    fun (l, b) ↦ t - 1 - 2 * (liftWeight (l + 1 + o) + z.toNat) - 2 * b
  bif z then y + 1 else if (j + i) % 2 = 1 then y - 1 else y

/-- Signs at a grid node, using the given ordering of the initial row basis. -/
def gridSignsAt {I : Type} {r : ℕ} (number : I ≃ Fin r)
    (k t o : ℕ) (z : Bool) (i j : ℕ) : GridNodeIndex I t z i j → ℤˣ :=
  fun x ↦ gridSignsOnBlocks k o j (gridBlockEquivAt number t z i j x)

/-- The doubled parameter at a grid node from the numbered base and the lift weights. -/
def gridParamAt {I : Type} {r : ℕ} (number : I ≃ Fin r)
    (t o : ℕ) (z : Bool) (i j : ℕ)
    (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ) : GridNodeIndex I t z i j → ℤ :=
  fun x ↦ gridParameterOnBlocks t o z targetParameter liftWeight
    (gridBlockEquivAt number t z i j x)

/-- The weight is `(rank + (!c).toNat) / 2 - liftWeight`. The division
rounds down for `c = true` and up for `c = false`. -/
def gridWeightAt (c : Bool) (rank liftWeight : ℕ) : ℤ :=
  (((rank + (!c).toNat) / 2 : ℕ) - liftWeight : ℤ)

/-- The doubled weight parameter at the index `x` is `2 * targetParameter (number x)`. -/
def paramWAt {I : Type*} {r : ℕ} (number : I ≃ Fin r) (targetParameter : ℕ → ℤ) (x : I) : ℤ :=
  2 * targetParameter (number x)

/-- The positive rank at stage `j` for an initial column rank `k`. -/
@[reducible]
def positiveRankAt (k j : ℕ) : ℕ := k + j - 1

/-- The sign of `x` is `-1` for `k + j - 1 ≤ number x`, and `+1` otherwise. -/
def signsWAt {I : Type*} {r : ℕ} (number : I ≃ Fin r) (k j : ℕ) (x : I) : ℤˣ :=
  if positiveRankAt k j ≤ (number x).val then -1 else 1

/-- At a node of the first grid, all doubled entries are lowered by
one exactly when `i + j` is odd. -/
lemma gridParameterOnBlocks_false (t o : ℕ) {r i j : ℕ}
    (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (x : (Fin r ⊕ Fin i × Fin (t + false.toNat)) ⊕ Fin j × Fin (t - false.toNat)) :
    gridParameterOnBlocks t o false targetParameter liftWeight x =
      x.elim (Sum.elim (fun n : Fin r ↦ 2 * targetParameter n.val)
          fun (l, b) ↦ (2 * liftWeight (l + 1) + t - 1 - 2 * b : ℤ))
        (fun (l, b) ↦ (-2 * liftWeight (l + 1 + o) + t - 1 - 2 * b : ℤ)) -
      (if (j + i) % 2 = 1 then 1 else 0) := by
  rw [gridParameterOnBlocks, Bool.cond_false]
  rcases x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- At a node of the second grid, the base entries increase by one
and the two families have lengths `t + 1` and `t - 1`. -/
lemma gridParameterOnBlocks_true (t o : ℕ) {r i j : ℕ}
    (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (x : (Fin r ⊕ Fin i × Fin (t + true.toNat)) ⊕ Fin j × Fin (t - true.toNat)) :
    gridParameterOnBlocks t o true targetParameter liftWeight x =
      x.elim (Sum.elim (fun n : Fin r ↦ 2 * targetParameter n.val + 1)
          fun (l, b) ↦ (2 * liftWeight (l + 1) + (t + 1) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (-2 * liftWeight (l + 1 + o) + (t - 1) - 1 - 2 * b : ℤ) := by
  rw [gridParameterOnBlocks, Bool.cond_true]
  rcases x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

end DiscreteSeries
