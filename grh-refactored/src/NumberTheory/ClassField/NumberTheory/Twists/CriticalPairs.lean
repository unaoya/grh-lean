module

public import NumberTheory.ClassField.HeckeCharacter.Basic

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Critical pairs with bounded weights and evaluation point

A critical pair consists of an automorphic character of weight `-c` and a point `z` with
`1 ≤ z ≤ c(v)` for every infinite place. Its residue characters are trivial off the allowed set.
The upper bounds restrict the pairs to a finite family when the allowed set is finite.

## Relation to the literature

Source: variant of known. This is the weight and evaluation-point range used for Hecke
L-values of the pairs in the theta lifts.
-/

open NumberFields NumberField

@[expose] public section


namespace ClassField

open Set Finset Fintype AutChar

/-- An automorphic character of weight `-c` with residue characters supported on `allowed`,
and an evaluation point `z` with `1 ≤ z ≤ pointUpper` and `z ≤ c(v) ≤ weightUpper`. -/
structure CriticalPair (E : Type) [Field E] [CMType E]
    (allowed : Set (FinPlace E)) (pointUpper : ℕ) (weightUpper : ℝ) where
  /-- The automorphic character of `U(1)(𝔸)`. -/
  character : AutChar E
  /-- The negative of its weight at the infinite places. -/
  negWeight : InfinitePlace E → ℕ
  /-- The residue character at each finite place. -/
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  /-- The evaluation point of the pair. -/
  z : ℕ
  /-- The weight and residue characters are those of the supplied character. -/
  hasWeight : character.HasWeight (fun v ↦ -(negWeight v : ℤ)) tamePart
  /-- The residue characters are trivial off the allowed set. -/
  tamePart_eq_one (w : FinPlace E) (hw : w ∉ allowed) : tamePart w = 1
  /-- The evaluation point lies in `[1, pointUpper]`. -/
  z_mem : z ∈ Set.Icc 1 pointUpper
  /-- The evaluation point is at most the negative weight at every infinite place. -/
  le_negWeight (v : InfinitePlace E) : z ≤ negWeight v
  /-- The negative weight is bounded by `weightUpper`. -/
  negWeight_le (v : InfinitePlace E) : (negWeight v : ℝ) ≤ weightUpper

variable {E : Type} [Field E] [CMType E]
  {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}

/-- There are finitely many bounded critical pairs if the allowed set of finite places is finite. -/
theorem finite_criticalPair (hAllowed : allowed.Finite) :
    Finite (CriticalPair E allowed pointUpper weightUpper) := by
  let S : Finset (FinPlace E) := hAllowed.toFinset
  let data (p : CriticalPair E allowed pointUpper weightUpper) :
      Set.Iic (fun _ : InfinitePlace E ↦ ⌊weightUpper⌋₊) × Set.Icc 1 pointUpper ×
        ∀ w : S, MulChar (ResField w.val) ℂ :=
    (⟨p.negWeight, fun v ↦ Nat.le_floor (p.negWeight_le v)⟩, ⟨p.z, p.z_mem⟩, S.restrict p.tamePart)
  have h_data {p q : CriticalPair E allowed pointUpper weightUpper} (h_eq : data p = data q) :
      p.negWeight = q.negWeight ∧ p.z = q.z ∧ p.tamePart = q.tamePart := by
    obtain ⟨hc, hz, hψ⟩ : p.negWeight = q.negWeight ∧ p.z = q.z ∧ S.restrict p.tamePart = S.restrict
      q.tamePart := by
      simpa [data, Subtype.ext_iff] using h_eq
    refine ⟨hc, hz, funext fun w ↦ ?_⟩
    by_cases hw : w ∈ allowed
    · exact congrFun hψ ⟨w, by simpa [S] using hw⟩
    · rw [p.tamePart_eq_one w hw, q.tamePart_eq_one w hw]
  rw [← finite_univ_iff]
  refine .of_finite_fibers data (toFinite _) ?_
  rintro _ ⟨p, -, rfl⟩
  refine .of_finite_image (f := CriticalPair.character)
    ((finite_setOf_hasWeight (fun v : InfinitePlace E ↦ -p.negWeight v) p.tamePart).subset ?_) ?_
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    obtain ⟨hc, -, hψ⟩ := h_data hq
    rw [← hc, ← hψ]
    exact q.hasWeight
  · rintro q ⟨-, hq⟩ q' ⟨-, hq'⟩ hν
    obtain ⟨hc, hz, hψ⟩ := h_data (hq.trans hq'.symm)
    cases q
    cases q'
    congr

/-- The rank-one lift index, with four blocks of sizes `12`, `4`, `4` and `2 z - 20`. -/
abbrev RankOneIndex (z : ℕ) : Type := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

namespace CriticalPair

variable (p : CriticalPair E allowed pointUpper weightUpper)

/-- The index set of the lift has `2 z` elements and `z ≥ 2`. -/
abbrev HasLiftRank (n : Type) [Fintype n] : Prop := card n = 2 * p.z ∧ 2 ≤ p.z

/-- Every row is empty and the index set has the rank of the lift. -/
abbrev HasEmptyRow (n : Type) [Fintype n] : Prop :=
  (∀ τ : InfinitePlace E, p.negWeight τ = p.z) ∧ p.HasLiftRank n

/-- An empty row comes with the lift rank. -/
lemma HasEmptyRow.hasLiftRank {p : CriticalPair E allowed pointUpper weightUpper} {n : Type}
    [Fintype n] (h : p.HasEmptyRow n) : p.HasLiftRank n := h.2

/-- The sum of the row lengths `c(τ) - z` over the infinite places. -/
@[simp] noncomputable abbrev rowLengthSum : ℕ := ∑ τ : InfinitePlace E, (p.negWeight τ - p.z)

/-- The residue characters are nontrivial exactly at the allowed places. -/
def IsRamified : Prop := ∀ w : FinPlace E, p.tamePart w ≠ 1 ↔ w ∈ allowed

/-- A main pair for stage `j` of a lift, with the prescribed weight bounds and tame character. -/
structure IsMainPair (j m r : ℕ) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (liftWeightAtJ : InfinitePlace E → ℕ) : Prop where
  /-- The index type has the rank of the lift. -/
  hasLiftRank : p.HasLiftRank (RankOneIndex p.z)
  /-- The evaluation point satisfies `m < z ≤ r`. -/
  z_mem : p.z ∈ Set.Ioc m r
  /-- The stage satisfies `1 ≤ j ≤ m`. -/
  j_mem : j ∈ Set.Icc 1 m
  /-- The residue character is the `j`-th power of `ω`. -/
  tamePart_eq : p.tamePart = ω ^ (j : ℤ)
  /-- The negative weight is bounded above by the lift weight. -/
  negWeight_le (v : InfinitePlace E) : p.negWeight v ≤ liftWeightAtJ v
  /-- The lower weight bound in additive form. -/
  le_negWeight (v : InfinitePlace E) : liftWeightAtJ v + r ≤ p.negWeight v + pointUpper

/-- A main pair is ramified if the prescribed character power has the allowed set as its support. -/
lemma IsMainPair.isRamified {p : CriticalPair E allowed pointUpper weightUpper} {j m r : ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {liftWeightAtJ : InfinitePlace E → ℕ}
    (hp : p.IsMainPair j m r ω liftWeightAtJ)
    (hω : ∀ w : FinPlace E, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed) : p.IsRamified := by
  rw [CriticalPair.IsRamified, hp.tamePart_eq]
  exact hω

/-- The pair with the evaluation point clamped to the interval from `1` to `p.z`. -/
def lowerPoint (z : ℕ) : CriticalPair E allowed pointUpper weightUpper :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

/-- Lowering the evaluation point keeps the character. -/
lemma lowerPoint_character (z : ℕ) : (p.lowerPoint z).character = p.character := rfl

/-- The new point is `z` clamped to the interval from `1` to `p.z`. -/
lemma lowerPoint_z (z : ℕ) : (p.lowerPoint z).z = max 1 (min z p.z) := rfl

/-- A point in the interval is its own clamping. -/
lemma lowerPoint_z_of_mem {z : ℕ} (hz : z ∈ Set.Icc 1 p.z) : (p.lowerPoint z).z = z := by
  rw [p.lowerPoint_z, min_eq_left hz.2, max_eq_right hz.1]

end CriticalPair
end ClassField

end
