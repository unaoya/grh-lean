module

public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import MainProof.Data.RegularTwistLogBounds
public import MainProof.Data.CharacterLiftNorm
public import MainProof.Data.TwistGoodLifts
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Standard data for the regular twist bounds

The normalized main-pair lift and level estimate are shared by the proof of
existence and the normalized chain-volume bound.
-/

open ClassField CyclotomicTower NumberFields ProductFormula ThetaLift GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The normalized lift vector for a main pair at the given stage and tame character. -/
noncomputable abbrev regularMainPairLift (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (j : D.LiftIndex) (a : {pair : D.CriticalPair // pair.IsMainPair j}) :
    (a.val.lValueData a.prop.hasLiftRank ϑ).descentPair.FormV :=
  ClassField.CriticalPair.normalizedPairLiftAtLevel (P := P) (s := D.towerExp)
    (p := a.val) (n := ClassField.RankOneIndex a.val.z) a.prop.hasLiftRank
    ϑ (D.levelPlaces ϑ) (a.val.mul_tamePart_eq_one_off_levelPlaces ϑ) (D.piMBar : ℂ)

/-- The projection denominator and main-pair pairing bounds for the standard
lifts at a given stage, tame character, and p-adic embedding. -/
abbrev HasRegularProjectionAndPairingBoundsAt
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) (ι : PrimePadicIso) : Prop :=
  ThetaLift.Selmer.HasProjectionAndPairingBounds ι.iso
    (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
    (fun a : {p : D.CriticalPair // p.IsMainPair j} ↦
      a.val.lValueData a.prop.hasLiftRank ϑ)
    (D.regularMainPairLift ϑ j)
    (D.regularProjectionLogBound ι.prime)
    (D.mainPairProjectionPairingLogBound ι.prime)

/-- The first level prime exceeds `(2 * k) ^ 2` when `k ≤ 2 * D.n D.m`. -/
lemma two_mul_rank_sq_lt_firstLevelPrime {k : ℕ} (hk : k ≤ 2 * D.n D.m) :
    (2 * k) ^ 2 < D.levelPrime 0 := by
  exact Nat.two_mul_sq_lt_of_le (hk.trans (by omega : 2 * D.n D.m ≤ 4 * D.n D.m))
    D.nat_lt_of_hasLogBound

end AdmissibleData
