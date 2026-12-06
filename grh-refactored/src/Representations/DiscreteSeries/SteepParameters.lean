module

public import Representations.DiscreteSeries.HarishChandra.Parameters

/-!
# Steep parameters for discrete series

The steepness condition describes the signs and the lowest K-type on the two parts of a
finite row index.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields

@[expose] public section


namespace DiscreteSeries
section  -- was `namespace DiscreteSeries`
open MatrixAlgebra.DiscreteSeries

variable {n X : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (l : HCParam ε) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n)

/-- The parameter `l` for the signs `ε` is steep with respect to `B` and the splitting
`e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the weight of the lowest
`K`-type is `0`; on the other `M` coordinates the signs are `+, -, +, …` and the weight decreases
strictly in `[-3 B, -B]`. -/
structure IsSteep : Prop where
  /-- The sign `ε` is `+1` on `X`. -/
  sign_inl (x : X) : ε (e (Sum.inl x)) = 1
  /-- On the other `M` indices the signs alternate, starting with `+1`. -/
  sign_inr (i : Fin M) : ε (e (Sum.inr i)) = (-1) ^ (i : ℕ)
  /-- The weight `l.lowestKType` of the lowest `K`-type is `0` on `X`. -/
  weight_eq_zero (x : X) : l.lowestKType (e (Sum.inl x)) = 0
  /-- On the other `M` indices the weight is strictly decreasing. -/
  weight_strictAnti : StrictAnti fun i : Fin M ↦ l.lowestKType (e (Sum.inr i))
  /-- On the other `M` indices the weight lies between `-3 B` and `-B`. -/
  weight_mem (i : Fin M) : (l.lowestKType (e (Sum.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

end
end DiscreteSeries
