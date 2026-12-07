module

public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Defs

/-! # Sizes -/

section ScaleAndTowerBounds

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

open Real Set Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-- The number `f` of infinite places of the field `E = K(ζ_{q₁})`, `K = ℚ(√-d)`, satisfies
`m ^ 22 ≤ f ≤ q₁`. Here `m` is the number of successive theta lifts, a power of `2` with
`m ^ 22 = 2 ^ s` for `s = D.towerExp`, and `q₁ = 3 l₀ 2 ^ s q₀` is the order of the root of unity,
with `l₀` the least power of `3` above `27 s` and `q₀` the fixed modulus of the parameters. -/
lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) D.q₁ := by
  rw [show D.f = towerDeg D.towerExp * P.q₀.totient from P.numInfPlaces_E D.towerExp]
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ towerDeg D.towerExp * P.q₀.totient := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  · rw [AdmissibleData.TowerRanks.q₁, Parameters.q₁, mul_comm P.q₀]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)

end AdmissibleData
end

end ScaleAndTowerBounds
