module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Twisting norm laws for a grid turn

Residue-ring orders differ from the twisting modulus norm by a constant factor.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields Weil

@[expose] public section


open Exchange

open Rows

open Exchange

noncomputable section

namespace ClassField.CriticalPair

open Finset

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
private lemma L_inv (p : CriticalPair E allowed pointUpper weightUpper) :
    p.character⁻¹.L allowed =
      p.character.L allowed :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- The real norm-ratio product over `1 ≤ i ≤ z` for `p = (ν, z)`, regarded as a complex number,
is the product of `CriticalPair.ratio` at `p.lowerPoint i = (ν, i)` with sign `1`. -/
private lemma ofReal_lValueNormRatioProd (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus) :
    (p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z : ℂ) =
      ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [AutChar.lValueNormRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by
    simp [ratio, AutChar.lValueNormRatio, lowerPoint, mem_Icc.1 hz]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and the square of the product of ratios
of Hecke L-values. -/
private lemma lValueProd_mul_inv_eq (p : CriticalPair E allowed pointUpper weightUpper)
    (ϑ : TameChar E levelModulus) (hAllowed : allowed.Finite)
    (hDisjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd allowed p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z ^ 2 := by
  have h_inv : lValueProd allowed p.character⁻¹ p.z =
      lValueProd allowed p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd allowed p.character p.z *
            (p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lValueNormRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ hAllowed hDisjoint
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- At the powers of the trivial twist the product of the ratios of Hecke values is `1`. -/
private lemma lValueNormRatioProd_one_pow {m : ℕ} (p : CriticalPair E allowed pointUpper weightUpper)
    (n : ℕ) (hAllowed : allowed.Finite) :
    let ξ := (1 : MFoldTwist E levelModulus m).pow n
    p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z = 1 := by
  have h_ne (z : ℕ) (hz : z ∈ Icc 1 p.z) : p.character⁻¹.L allowed z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero hAllowed (neg_ne_zero.2 p.neg_negWeight_ne_zero) (by
      exact_mod_cast (mem_Icc.1 hz).1)
  have hQ : ((1 : MFoldTwist E levelModulus m).pow n).Q = ∅ := rfl
  have h_char : ((1 : MFoldTwist E levelModulus m).pow n).toAutChar = (1 : AutChar E) ^ n := rfl
  dsimp only
  rw [hQ, Finset.coe_empty, h_char, one_pow]
  exact p.character.lValueNormRatioProd_one_empty allowed p.z h_ne

end ClassField.CriticalPair

namespace ClassField.HasAbsUpToNormPower

/-- The exponents add when two norm laws for the same family of twists are multiplied. -/
lemma mul_twistNorm {E : Type} [Field E] [CMType E] {M m : ℕ}
    {c c' : MFoldTwist E M m → ℂ} {f f' : MFoldTwist E M m → ℝ} {k k' : ℤ}
    (hc : HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) c f k)
    (hc' : HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) c' f' k') :
    HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) (c * c') (f * f') (k + k') := by
  obtain ⟨C, h⟩ := hc
  obtain ⟨C', h'⟩ := hc'
  refine ⟨C * C', fun t ↦ ?_⟩
  have ht : (t.normQ : ℝ) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, h, h', _root_.zpow_add₀ ht]
  ring

/-- A common multiplier between residue-ring orders and modulus norms changes only the constant. -/
lemma of_norm_sq_eq_mul_card_zpow {E T : Type} [Field E] [CMType E]
    (M : T → Modulus E) (q : T → ℕ) (a : ℕ)
    (h_card : ∀ i, Fintype.card (M i).ResidueRing = a * q i)
    (C : ℝ) (k : ℤ) {c : T → ℂ}
    (hc : ∀ i, ‖c i‖ ^ 2 = C * Fintype.card (M i).ResidueRing ^ k) :
    ClassField.HasAbsUpToNormPower q c 1 k := by
  refine ⟨C * (a : ℝ) ^ k, fun i ↦ ?_⟩
  simp [hc, h_card, mul_zpow, mul_assoc]

end ClassField.HasAbsUpToNormPower

namespace ClassField

open Finset

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- A ratio attached to a ramified critical pair at a power of each twist. -/
def IsRamifiedRatio (allowed : Set (FinPlace E)) (pointUpper : ℕ) (weightUpper : ℝ)
    (F : MFoldTwist E levelModulus m → ℝ) : Prop :=
  ∃ (p : CriticalPair E allowed pointUpper weightUpper) (n : Set.Icc 1 m), p.IsRamified ∧
    ∀ ϑ : MFoldTwist E levelModulus m,
      let ξ := ϑ.pow n.val
      F ϑ = p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z

variable {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
  {F : MFoldTwist E levelModulus m → ℝ}

/-- The product of ratios of absolute values is nonnegative. -/
lemma IsRamifiedRatio.nonneg (h : IsRamifiedRatio allowed pointUpper weightUpper F)
    (ϑ : MFoldTwist E levelModulus m) : 0 ≤ F ϑ := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, AutChar.lValueNormRatioProd]
  exact prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Ramified ratios are one at the trivial twist. -/
lemma IsRamifiedRatio.apply_one (h : IsRamifiedRatio allowed pointUpper weightUpper F)
    (hAllowed : allowed.Finite) : F 1 = 1 := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq]
  exact p.lValueNormRatioProd_one_pow (m := m) (levelModulus := levelModulus) n.val hAllowed

end ClassField

namespace ClassField.CriticalPair

open Finset Fintype Exchange Rows Modulus MulChar

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- A ramified critical pair remains tame after twisting at the additional level places. -/
private lemma isTameFor_mul (p : CriticalPair E allowed pointUpper weightUpper)
    (hp : p.IsRamified) (ξ : Twist E levelModulus) (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (hChosen : Set.range S.chosenPlace = allowed)
    (hTwist : Set.range S.twistPlace = (ξ.Q : Set (FinPlace E))) (e : ℕ) [NeZero e] :
    IsTameFor (S.levelModulus e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace E ↦ -p.negWeight τ)
      (charOfTamePart (S.levelModulus e) (p.tamePart * ξ.tamePart)) := by
  refine ⟨S.nonempty_levelModulus_places e true, p.tamePart * ξ.tamePart,
    ?_, fun w ↦ ?_, rfl⟩
  · simpa using p.hasWeight.mul ξ.hasWeight
  have h_places : (S.levelModulus e).places = allowed ∪ (ξ.Q : Set (FinPlace E)) := by
    rw [Rows.places_levelModulus, ← hChosen, ← hTwist]
    ext x
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  have h_tame : ξ.tamePart w ≠ 1 ↔ w ∈ ξ.Q :=
    ⟨fun h ↦ not_not.mp fun hw ↦ h (ξ.tamePart_eq_one w hw), ξ.tamePart_ne_one w⟩
  have h_fixed (h : p.tamePart w ≠ 1) : ξ.tamePart w = 1 :=
    S.tamePart_eq_one_of_mem_range_chosenPlace ξ.toTameChar hTwist (hChosen.symm ▸ (hp w).1 h)
  rw [Pi.mul_apply, h_places, Set.mem_union, ← hp w, Finset.mem_coe, ← h_tame]
  by_cases h : p.tamePart w = 1
  · simp [h]
  · simp [h, h_fixed h]

/-- Twisting by an admissible power uses the same places of the twist in the level modulus. -/
lemma isTameFor_inv_mul_pow {m : ℕ} (p : CriticalPair E allowed pointUpper weightUpper)
    (hp : p.IsRamified) (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (hChosen : Set.range S.chosenPlace = allowed)
    (e : ℕ) [NeZero e] (n : Set.Icc 1 m) (ϑ : MFoldTwist E levelModulus m)
    (hTwist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E))) :
    IsTameFor (S.levelModulus e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace E ↦ p.negWeight τ)
      (charOfTamePart (S.levelModulus e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ := by
  have h := (p.isTameFor_mul hp (ϑ.powTwist n) S hChosen hTwist e).inv
  simp only [Pi.neg_def, neg_neg] at h
  exact h

/-- A squared norm expressed by twisted L-values has the modulus exponent of the critical point. -/
lemma hasAbsUpToNormPower_of_norm_sq_eq_lValueProd {m : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (n : ℕ)
    (M : MFoldTwist E levelModulus m → Modulus E)
    (hPlaces : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (hAllowed : allowed.Finite) (hDisjoint : ∀ ϑ : MFoldTwist E levelModulus m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {c : MFoldTwist E levelModulus m → ℂ}
    (hc : ∀ ϑ, ‖c ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E levelModulus m ↦ ϑ.normQ) c
      (fun ϑ ↦ let ξ := ϑ.pow n
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z) ((p.z : ℤ) ^ 2) := by
  refine ⟨C * lValueProd allowed p.character p.z, fun ϑ ↦ ?_⟩
  let ξ := ϑ.pow n
  have h_prod : lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd allowed p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z ^ 2 :=
    p.lValueProd_mul_inv_eq ξ hAllowed (hDisjoint ϑ)
  rw [hc, hPlaces, h_prod, ← Nat.cast_pow (α := ℤ), zpow_natCast]
  ring

end ClassField.CriticalPair

end
