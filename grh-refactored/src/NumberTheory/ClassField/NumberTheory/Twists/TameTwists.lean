module

public import NumberTheory.ClassField.HeckeCharacter.Basic

/-!
# Tame characters of weight zero

The weight-zero automorphic character and its residue characters lie in `AutChar.tameChars Q`.
The finite modulus `Q` is disjoint from its complex conjugate and its norm is coprime to a
specified integer. Powers keep the modulus.

## Relation to the literature

Source: variant of known. The weight-zero character and its residue characters are the pair
in `AutChar.tameChars`; the restrictions on the modulus specify the characters used here.
-/

open NumberFields NumberField

@[expose] public section


noncomputable section

namespace ClassField

/-- A weight-zero automorphic character and its residue characters, with finite modulus `Q`
disjoint from its conjugate and of norm coprime to `levelModulus`. -/
structure TameChar (E : Type) [Field E] [CMType E] (levelModulus : ℕ) where
  /-- The allowed finite support of the residue characters. -/
  Q : Finset (FinPlace E)
  /-- The weight-zero automorphic character and its residue characters, trivial off `Q`. -/
  weightZeroWithResidueCharacters : AutChar.tameChars Q
  /-- The modulus and its complex conjugate are disjoint. -/
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  /-- The norm of the modulus is coprime to `levelModulus`. -/
  coprime : levelModulus.Coprime (∏ w ∈ Q, w.q)

namespace TameChar

variable {E : Type} [Field E] [CMType E] {levelModulus : ℕ}

/-- The underlying automorphic character of `U(1)(𝔸)`. -/
abbrev toAutChar (ϑ : TameChar E levelModulus) : AutChar E :=
  ϑ.weightZeroWithResidueCharacters.val.1

/-- The character of the residue field at each finite place. -/
abbrev tamePart (ϑ : TameChar E levelModulus) (w : FinPlace E) : MulChar (ResField w) ℂ :=
  ϑ.weightZeroWithResidueCharacters.val.2 w

/-- The automorphic character has weight zero with the specified residue characters. -/
lemma hasWeight (ϑ : TameChar E levelModulus) : ϑ.toAutChar.HasWeight 0 ϑ.tamePart :=
  ϑ.weightZeroWithResidueCharacters.property.1

/-- The residue character is trivial outside the modulus. -/
lemma tamePart_eq_one (ϑ : TameChar E levelModulus) : ∀ w ∉ ϑ.Q, ϑ.tamePart w = 1 :=
  ϑ.weightZeroWithResidueCharacters.property.2

/-- The product of the norms of the places in the modulus `Q`. -/
abbrev normQ (ϑ : TameChar E levelModulus) : ℕ := ∏ w ∈ ϑ.Q, w.q

/-- The norm of the modulus as a product indexed by its places. -/
lemma normQ_eq_prod_places (ϑ : TameChar E levelModulus) :
    ϑ.normQ = ∏ w : ϑ.Q, FinPlace.q w.val :=
  (ϑ.Q.prod_coe_sort FinPlace.q).symm

/-- A place of the modulus, or its conjugate, contains the norm of the modulus. -/
lemma normQ_mem_of_mem_or_star_mem (ϑ : TameChar E levelModulus)
    {w : FinPlace E} (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :
    (ϑ.normQ : RingOfIntegers E) ∈ w.asIdeal := by
  have h_dvd : w.q ∣ ϑ.normQ := by
    rcases hw with hw | hw
    · exact Finset.dvd_prod_of_mem FinPlace.q hw
    · simpa only [q_star] using Finset.dvd_prod_of_mem FinPlace.q hw
  exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast h_dvd) (Ideal.absNorm_mem _)

/-- A place containing the conductor norm does not contain the coprime level modulus. -/
lemma levelModulus_notMem_of_normQ_mem (ϑ : TameChar E levelModulus)
    {w : FinPlace E} (hw : (ϑ.normQ : RingOfIntegers E) ∈ w.asIdeal) :
    (levelModulus : RingOfIntegers E) ∉ w.asIdeal := by
  have h_coprime : IsCoprime (levelModulus : RingOfIntegers E) (ϑ.normQ : RingOfIntegers E) :=
    ϑ.coprime.cast
  exact w.isPrime.notMem_of_isCoprime_of_mem h_coprime.symm hw

/-- A place in the modulus or its conjugate contains the modulus norm and avoids both
`π` and `N` when the coprime level modulus is `M * N` and `π * star π = M`. -/
lemma normQ_mem_and_notMem_level_factors {M N : ℕ} (ϑ : TameChar E (M * N))
    (π : RingOfIntegers E) (hπ : π * star π = (M : RingOfIntegers E))
    {w : FinPlace E} (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :
    (ϑ.normQ : RingOfIntegers E) ∈ w.asIdeal ∧ π ∉ w.asIdeal ∧
      (N : RingOfIntegers E) ∉ w.asIdeal := by
  have h_mem := ϑ.normQ_mem_of_mem_or_star_mem hw
  have h_notMem : π * star π * N ∉ w.asIdeal := by
    simpa only [hπ, Nat.cast_mul] using ϑ.levelModulus_notMem_of_normQ_mem h_mem
  exact ⟨h_mem, fun h ↦ h_notMem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)),
    fun h ↦ h_notMem (Ideal.mul_mem_left _ _ h)⟩

/-- A finite place containing a divisor of the level modulus is outside the conductor. -/
lemma notMem_Q_of_natCast_mem (ϑ : TameChar E levelModulus)
    {d : ℕ} {w : FinPlace E} (hd : d ∣ levelModulus)
    (hw : (d : RingOfIntegers E) ∈ w.asIdeal) : w ∉ ϑ.Q := by
  intro hQ
  exact ϑ.levelModulus_notMem_of_normQ_mem
    (ϑ.normQ_mem_of_mem_or_star_mem (.inl hQ))
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hd) hw)

/-- The trivial character with empty modulus. -/
abbrev one : TameChar E levelModulus where
  Q := ∅
  weightZeroWithResidueCharacters := 1
  star_notMem := by simp
  coprime := by simp

/-- The trivial character has empty modulus. -/
@[simp] lemma one_Q : (one : TameChar E levelModulus).Q = ∅ := rfl

/-- The trivial tame character has trivial automorphic character. -/
@[simp] lemma one_toAutChar : (one : TameChar E levelModulus).toAutChar = 1 := rfl

/-- The `n`-th power of a tame character, with the same modulus. -/
def pow (ϑ : TameChar E levelModulus) (n : ℕ) : TameChar E levelModulus where
  Q := ϑ.Q
  weightZeroWithResidueCharacters := ϑ.weightZeroWithResidueCharacters ^ n
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

@[simp] lemma pow_Q (ϑ : TameChar E levelModulus) (n : ℕ) : (ϑ.pow n).Q = ϑ.Q := rfl

@[simp] lemma pow_toAutChar (ϑ : TameChar E levelModulus) (n : ℕ) :
    (ϑ.pow n).toAutChar = ϑ.toAutChar ^ n := rfl

@[simp] lemma pow_tamePart (ϑ : TameChar E levelModulus) (n : ℕ) (w : FinPlace E) :
    (ϑ.pow n).tamePart w = ϑ.tamePart w ^ n := rfl

@[simp] lemma one_pow (n : ℕ) : (one : TameChar E levelModulus).pow n = one := by
  unfold pow one
  rw [_root_.one_pow]

end TameChar

/-- A tame character whose residue characters are nontrivial at each place of its modulus. -/
structure Twist (E : Type) [Field E] [CMType E] (levelModulus : ℕ)
    extends TameChar E levelModulus where
  /-- The residue character is nontrivial at every place of the modulus. -/
  tamePart_ne_one : ∀ w ∈ Q, toTameChar.tamePart w ≠ 1

namespace Twist

variable {E : Type} [Field E] [CMType E] {levelModulus : ℕ}

/-- A twist is read as its tame character. -/
instance : Coe (Twist E levelModulus) (TameChar E levelModulus) := ⟨Twist.toTameChar⟩

/-- The trivial twist has trivial character and empty modulus. -/
instance : One (Twist E levelModulus) where
  one := ⟨TameChar.one, by simp⟩

/-- The underlying automorphic character of the twist. -/
abbrev toAutChar (ϑ : Twist E levelModulus) : AutChar E := ϑ.toTameChar.toAutChar

/-- The trivial twist has trivial automorphic character. -/
lemma toAutChar_one : (1 : Twist E levelModulus).toAutChar = 1 := rfl

/-- The modulus of the trivial twist is empty. -/
lemma Q_one : (1 : Twist E levelModulus).Q = ∅ := rfl

/-- The norm of the trivial twist's empty modulus is one. -/
lemma normQ_one : (1 : Twist E levelModulus).normQ = 1 := by
  simpa only [Finset.prod_empty] using
    congrArg (fun Q : Finset (FinPlace E) ↦ ∏ w ∈ Q, w.q)
      (Q_one (E := E) (levelModulus := levelModulus))

/-- The residue characters of the twist. -/
abbrev tamePart (ϑ : Twist E levelModulus) := ϑ.toTameChar.tamePart

/-- The twist has weight zero. -/
lemma hasWeight (ϑ : Twist E levelModulus) : ϑ.toAutChar.HasWeight 0 ϑ.tamePart :=
  ϑ.toTameChar.hasWeight

/-- The residue character of the twist is trivial off the modulus. -/
lemma tamePart_eq_one (ϑ : Twist E levelModulus) : ∀ w ∉ ϑ.Q, ϑ.tamePart w = 1 :=
  ϑ.toTameChar.tamePart_eq_one

/-- The tame character determines the twist. -/
lemma toTameChar_injective : Function.Injective (toTameChar (E := E) (levelModulus := levelModulus)) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

end Twist

/-- A twist whose powers with exponents from `1` to `m` retain the entire modulus as their support. -/
structure MFoldTwist (E : Type) [Field E] [CMType E] (levelModulus m : ℕ)
    extends Twist E levelModulus where
  /-- The power of the residue character remains nontrivial at every place of the modulus. -/
  pow_ne_one : ∀ n ∈ Set.Icc 1 m, ∀ w ∈ Q, toTwist.tamePart w ^ n ≠ 1

namespace MFoldTwist

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- An m-fold twist is read as its underlying twist. -/
instance : CoeOut (MFoldTwist E levelModulus m) (Twist E levelModulus) := ⟨MFoldTwist.toTwist⟩

/-- The trivial twist has empty modulus, so every positive power has the same support. -/
instance : One (MFoldTwist E levelModulus m) :=
  ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

/-- The underlying twist of the trivial m-fold twist is trivial. -/
lemma toTwist_one : (1 : MFoldTwist E levelModulus m).toTwist = 1 := rfl

/-- The underlying automorphic character of the m-fold twist. -/
abbrev toAutChar (ϑ : MFoldTwist E levelModulus m) : AutChar E := ϑ.toTwist.toAutChar

/-- The residue characters of the m-fold twist. -/
abbrev tamePart (ϑ : MFoldTwist E levelModulus m) := ϑ.toTwist.tamePart

/-- The m-fold twist has weight zero. -/
lemma hasWeight (ϑ : MFoldTwist E levelModulus m) : ϑ.toAutChar.HasWeight 0 ϑ.tamePart :=
  ϑ.toTwist.hasWeight

/-- The m-fold twist is trivial off its modulus. -/
lemma tamePart_eq_one (ϑ : MFoldTwist E levelModulus m) : ∀ w ∉ ϑ.Q, ϑ.tamePart w = 1 :=
  ϑ.toTwist.tamePart_eq_one

/-- The power of the m-fold twist at an exponent from `1` to `m`, with the same support. -/
def powTwist (ϑ : MFoldTwist E levelModulus m) (n : ↥(Set.Icc 1 m)) : Twist E levelModulus where
  toTameChar := ϑ.toTwist.toTameChar.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

/-- The tame character of a power is the same power of the original tame character. -/
@[simp] lemma powTwist_toTameChar (ϑ : MFoldTwist E levelModulus m) (n : ↥(Set.Icc 1 m)) :
    (ϑ.powTwist n).toTameChar = ϑ.toTwist.toTameChar.pow n := rfl

end MFoldTwist

end ClassField

end
