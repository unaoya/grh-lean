module

public import New.Setting.Sizes.LiftIndices
public import New.NumberTheory.Levels.LevelN.Size
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import New.NumberTheory.Levels.LevelN.LevelRange
public import New.Setting.Sizes.Weights

/-!
# Tame characters and twists of the lift tower

A tame character has weight zero. Its residue characters are supported at a finite set of
places with norm prime to the levels. A twist is nontrivial at every place of its support,
and the powers of an m-fold twist up to the number of lifts are twists.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

/-!
## The level N and twists

`New.Data.le_of_hasLogBound` proves an inequality by comparing bounds `New.Data.HasLogBound`, so
sizes are recorded here as instances.
-/

section Level

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

/-! ### Tame characters and twists -/

/-- A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. The
places of Q have norm prime to M N, with M = `D.M` and N the level, and Q is disjoint from its
conjugate. -/
structure TameChar where
  /-- The automorphic character `ϑ` of `U(1)(𝔸)`. -/
  toAutChar : AutChar D.E
  /-- The modulus: a finite set of finite places of `E`. -/
  Q : Finset (NumberFields.FinPlace D.E)
  /-- The tame part: one character of the residue field at each finite place. -/
  tamePart : (w : NumberFields.FinPlace D.E) → MulChar (ResField w) ℂ
  /-- The character has weight `0` and tame part `tamePart`. -/
  hasWeight : toAutChar.HasWeight 0 tamePart
  /-- The tame part is trivial outside `Q`. -/
  tamePart_eq_one : ∀ w ∉ Q, tamePart w = 1
  /-- `Q` is disjoint from its complex conjugate. -/
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  /-- The places of `Q` have norm prime to `M N`, where `M = D.M` and `N` is the level. -/
  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.q)

/-- The product of the norms of the places in the finite set Q of the tame character ϑ. -/
abbrev TameChar.normQ {D : Data P} (ϑ : D.TameChar) : ℕ := ∏ w ∈ ϑ.Q, w.q

/-- A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of
its set Q. -/
structure Twist extends D.TameChar where
  /-- The tame part is non-trivial at every place of `Q`. -/
  tamePart_ne_one : ∀ w ∈ Q, tamePart w ≠ 1

/-- The trivial twist, with empty set Q and trivial tame part. -/
instance : One D.Twist where
  one :=
    { toAutChar := 1
      Q := ∅
      tamePart := 1
      hasWeight := .one
      tamePart_eq_one := by simp
      star_notMem := by simp
      coprime := by simp
      tamePart_ne_one := by simp }

/-- A twist is read as its tame character. -/
instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩

/-- The trivial character, as a tame character with empty set Q and trivial tame part. -/
abbrev TameChar.one {D : Data P} : D.TameChar := Twist.toTameChar 1

end Level

/-! ## Powers of tame characters and m-fold twists -/

section MFoldTwists

variable {P : Parameters} (D : Data P)

/-- For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and
tame part `ϑ.tamePart ^ n`. This power can become trivial at some places of Q.
`MFoldTwist.powTwist` uses nontriviality of the allowed powers to keep Q as the exact support. -/
def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  tamePart := ϑ.tamePart ^ n
  hasWeight := by simpa only [zpow_natCast, smul_zero] using ϑ.hasWeight.zpow n
  tamePart_eq_one w hw := by rw [Pi.pow_apply, ϑ.tamePart_eq_one w hw, one_pow]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

/-- An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and
1 ≤ n ≤ m. -/
structure MFoldTwist extends D.Twist where
  /-- For `1 ≤ n ≤ m` the `n`-th power of the tame part is non-trivial at every place of `Q`. -/
  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, tamePart w ^ n ≠ 1

/-- The trivial twist is an m-fold twist, since its set Q is empty. -/
instance : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

/-- An m-fold twist is read as its underlying twist. -/
instance : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

/-- For an m-fold twist ϑ and 1 ≤ n ≤ m, the power ϑⁿ as a twist. -/
def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

end MFoldTwists

end New.Data

end
