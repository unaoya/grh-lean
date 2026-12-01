module

public import New.NumberTheory.Fields.CriticalPairs
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains

/-!
# Chosen places for critical pairs

The place selection used for the critical character data.
-/

@[expose] public section

namespace New.Data

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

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
