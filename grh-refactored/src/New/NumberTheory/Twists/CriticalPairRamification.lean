module

public import New.NumberTheory.Twists.CriticalPairs
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

/-!
# Ramification of the main pairs

A main pair at the stage `1 ≤ j ≤ m` has tame part `ω^j` for `ω = D.chiMLocal`. The character
is nontrivial precisely at the chosen places because its order there exceeds `m`.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. If `p` is a
main pair for `j`, so in particular `1 ≤ j ≤ m` and the tame part is `ω ^ j` for the fixed family
`ω = D.chiMLocal` of residue characters, trivial off the chosen places and of order above `8 m` at
them, then `p` is ramified: its tame part is nontrivial exactly at the chosen places. -/
lemma CriticalPair.IsMainPair.isRamified {D : Data P} {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) :
    p.IsRamified := by
  obtain ⟨hj_pos, hj_le⟩ : 1 ≤ j ∧ j ≤ D.m := hp.j_mem
  rw [CriticalPair.IsRamified, hp.tamePart_eq]
  exact D.chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)

end FitTwists

end New.Data
