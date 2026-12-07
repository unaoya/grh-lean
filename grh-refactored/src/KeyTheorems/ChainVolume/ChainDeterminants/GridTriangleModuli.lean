module

public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import KeyTheorems.Exchange.Squares.LiftCharacterNormRatios
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import Foundations.Analysis.General.Analysis.FiniteFourier

/-!
# Moduli of the triangle squares

The quotient of two untwisted lift characters determines the critical-value ratio.
The tame character of a squarefree level modulus is primitive.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField Matrix MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open ThetaLift.Exchange

open Exchange

open Rows

noncomputable section

namespace ThetaLift

open Finset

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- The common ratio of untwisted lift characters separated by a fixed number of stages. -/
lemma quotientPair_character [WeilData E] (χ₀ χ : AutChar E) (gap i n : ℕ) :
    (WeilData.upsilonU1 ^ (-gap : ℤ) * χ) ^ n =
      untwistedLiftChar χ₀ χ gap (i + n) / untwistedLiftChar χ₀ χ gap i := by
  rw [untwistedLiftChar_eq, untwistedLiftChar_eq, pow_add, ← mul_assoc, mul_div_cancel_left]

/-- `quotientRatio χ allowed t i j ϑ` is the L-value norm-ratio product for
the character `χ j / χ i` and the twist `ϑ.pow (j - i)`, through the point `t`. -/
noncomputable def quotientRatio (liftCharacter : ℕ → AutChar E) (allowed : Set (FinPlace E))
    (t i j : ℕ) (ϑ : MFoldTwist E levelModulus m) : ℝ :=
  let ξ := ϑ.pow (j - i)
  (liftCharacter j / liftCharacter i).lValueNormRatioProd ξ.toAutChar allowed ξ.Q t

variable {allowed : Set (FinPlace E)} {t : ℕ} {weightUpper : ℝ}
  (liftCharacter : ℕ → AutChar E)

/-- The ratio at stages `i` and `i + n` uses the pair for their quotient character. -/
lemma quotientRatio_add_eq_lValueNormRatioProd (p : CriticalPair E allowed t weightUpper)
    {i n : ℕ} (h_char : p.character = liftCharacter (i + n) / liftCharacter i) (h_z : p.z = t)
    (ϑ : MFoldTwist E levelModulus m) :
    let ξ := ϑ.pow n
    quotientRatio liftCharacter allowed t i (i + n) ϑ =
      p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z := by
  rw [quotientRatio, Nat.add_sub_cancel_left, ← h_char, h_z]

/-- At two increasing stages the ratio is ramified when the quotient pair is ramified. -/
private lemma isRamifiedRatio_quotientRatio
    (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)
    (h_char : ∀ n i, (pairs n).character = liftCharacter (i + n.val) / liftCharacter i)
    (h_z : ∀ n, (pairs n).z = t) (h_ram : ∀ n, (pairs n).IsRamified)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    IsRamifiedRatio allowed t weightUpper (quotientRatio (levelModulus := levelModulus)
      (m := m) liftCharacter allowed t i j) := by
  let dist : Set.Icc 1 m := ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le j i).trans hj⟩
  have h_index : i + dist.val = j := Nat.add_sub_of_le hij.le
  refine ⟨pairs dist, dist, h_ram dist, fun ϑ ↦ ?_⟩
  have h_pair := quotientRatio_add_eq_lValueNormRatioProd (i := i) (n := dist.val)
    liftCharacter (pairs dist) (h_char dist i) (h_z dist) ϑ
  exact (congrArg (fun j' ↦ quotientRatio liftCharacter allowed t i j' ϑ) h_index).symm.trans h_pair

/-- Membership in the triangular index set supplies the bounds for the ramified ratio. -/
lemma isRamifiedRatio_of_mem_sigma
    (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)
    (h_char : ∀ n i, (pairs n).character = liftCharacter (i + n.val) / liftCharacter i)
    (h_z : ∀ n, (pairs n).z = t) (h_ram : ∀ n, (pairs n).IsRamified)
    {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) :
    IsRamifiedRatio allowed t weightUpper (quotientRatio (levelModulus := levelModulus)
      (m := m) liftCharacter allowed t ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio (levelModulus := levelModulus) liftCharacter pairs h_char h_z h_ram h_lt h_le

open WeilData in
/-- The ratio of the characters of two grid edges separated by `n + 1` stages,
with the opposite character at the earlier edge. The parity of the sum of the
ranks accounts for the rounding in the splitting-character exponent. -/
private lemma gridLiftChar_mul_opposite_eq {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (i n p q r : ℕ) (h_card : p + q = r) (h_even : Even r) :
    gridLiftChar base levelChar gap ϑ vertical (n + i + 1) p *
      ((gridLiftChar base levelChar gap ϑ vertical i q)⁻¹ * upsilonU1 ^ q) =
    (((upsilonU1 ^ (-gap : ℤ) * levelChar) ^ (n + 1)) *
      (bif vertical then ϑ.toAutChar else 1) ^ (n + 1)) * upsilonU1 ^ (r / 2) := by
  have h_one : (TameChar.one : TameChar E level).toAutChar = 1 := rfl
  have h_even_rank := Nat.even_iff.mp h_even
  apply_fun Additive.ofMul
  cases vertical <;>
    simp [gridLiftChar, liftChar_eq, untwistedLiftChar_eq, h_one] <;>
    match_scalars <;> ring_nf <;> omega

open WeilData in
/-- The two edge characters with opposite orientation multiply to the rank twist
of the quotient character. The finite index types supply the three ranks. -/
lemma gridLiftChar_mul_oppositeChar_eq_rankTwist
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (twist : TameChar E level)
    (vertical : Bool) (i n : ℕ) (p q r : Type) [Fintype p] [Fintype q] [Fintype r]
    (h_card : Fintype.card p + Fintype.card q = Fintype.card r) (h_even : Even (Fintype.card r)) :
    gridLiftChar base levelChar gap twist vertical (n + i + 1) (Fintype.card p) *
      ThetaLift.oppositeChar
        (fun (K : Type) [Fintype K] ↦ gridLiftChar base levelChar gap twist vertical i (Fintype.card K)) q =
    rankTwist (((upsilonU1 ^ (-gap : ℤ) * levelChar) ^ (n + 1)) *
      (bif vertical then twist.toAutChar else 1) ^ (n + 1)) r :=
  gridLiftChar_mul_opposite_eq base levelChar gap twist vertical i n
    (Fintype.card p) (Fintype.card q) (Fintype.card r) h_card h_even

end ThetaLift

namespace AutomorphicForm.LevelPlaces

open Finset Fintype Exchange Rows Modulus MulChar

/-- For every nonzero `a` modulo `𝔪₀ = ϖQ`, there is a `c` with `χ (1 + c * a) ≠ 0` and
`χ (1 + c * a) ≠ 1`. Tameness gives the product of local characters for `χ`, nontrivial at each
place of the squarefree modulus `𝔪₀`. -/
lemma isPrimitiveMulChar_of_isTameFor {E : Type} [Field E] [CMType E]
    (S : LevelPlaces E) {ν : AutChar E} {γ : NumberField.InfinitePlace E → ℤ}
    {χ : MulChar (S.levelModulus 1).ResidueRing ℂ}
    (h_tame : IsTameFor (S.levelModulus 1) ν γ χ) : IsPrimitiveMulChar χ := by
  -- Some residue of `a` is nonzero, say at `w`, and `ψ w x ≠ 1` for some unit `x`. Choose `c` so
  -- that `1 + c * a` is `x` at `w` and `1` at the other places.
  intro a ha
  obtain ⟨-, ψ, -, hψ, hχ⟩ := h_tame
  obtain ⟨w, hw, ha'⟩ : ∃ᵉ (w : FinPlace E) (hw : w ∈ (S.levelModulus 1).places),
      modulusResidue (S.levelModulus 1) hw a ≠ 0 := by
    -- The modulus is a product of distinct primes: Chinese remainder theorem, for `a` as a
    -- `1 × 1` matrix.
    by_contra! h_zero
    simpa [← Matrix.ext_iff, ha, h_zero] using
      matrix_eq_iff_map_modulusResidue_eq (x := !![a]) (y := 0) S.apart.injective
        S.ideal_levelModulus_one
  obtain ⟨x, hx⟩ : ∃ x : (ResField w)ˣ, ψ w x ≠ 1 := ne_one_iff.1 ((hψ w).2 hw)
  obtain ⟨b, hb⟩ : ∃ b : NumberField.RingOfIntegers E,
      modulusResidue (S.levelModulus 1) hw (Ideal.Quotient.mk (S.levelModulus 1).ideal b) =
        (x - 1) / modulusResidue (S.levelModulus 1) hw a :=
    algebraMap_ResField_surjective w ((x - 1) / modulusResidue (S.levelModulus 1) hw a)
  -- `c` is `b` times the idempotent that is `1` at `w` and `0` elsewhere.
  let c : (S.levelModulus 1).ResidueRing :=
    Modulus.reduction (S.levelModulus 1) ⟨idem {w}, idem_mem_Ô {w}⟩ *
      Ideal.Quotient.mk (S.levelModulus 1).ideal b
  have h_self : modulusResidue (S.levelModulus 1) hw (1 + c * a) = x := by simp [c, hb, ha']
  have h_other (v : (S.levelModulus 1).places) (hv : v ≠ ⟨w, hw⟩) :
      modulusResidue (S.levelModulus 1) v.2 (1 + c * a) = 1 := by
    have h_ne : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
    simp [c, h_ne]
  have h_apply : χ (1 + c * a) = ψ w x := by
    rw [hχ, charOfTamePart_apply, finprod_eq_single _ (Subtype.mk w hw), h_self]
    intro v hv
    simp [h_other v hv]
  exact ⟨c, by simp [h_apply, apply_eq_zero_iff], by rwa [h_apply]⟩

end AutomorphicForm.LevelPlaces

end
