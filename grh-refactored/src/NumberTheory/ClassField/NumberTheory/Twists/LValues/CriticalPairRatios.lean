module

public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties

public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios

/-!
# Ratios of Hecke L-values at a critical pair

## Relation to the literature

Source: variant of known. This is `AutChar.lValueNormRatio` at the critical point of the pair,
with the places omitted from the denominator and twist prescribed by the two types.
-/

open NumberFields NumberField

@[expose] public section


namespace ClassField.CriticalPair

/-- The ratio of the norms of the twisted and untwisted L-values. The numerator further omits the
Euler factors at `ϑ.Q` and its conjugate. -/
noncomputable def ratio {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus)
    (s : ℤˣ := 1) : ℂ :=
  (p.character.lValueNormRatio (ϑ.toAutChar ^ (s : ℤ)) allowed ϑ.Q p.z : ℂ)

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- Let `p = (ν, z)` be a pair and `ϑ` a tame character. Without the Euler factors at the allowed
places, the modulus `ϑ.Q` and their conjugates, the `L`-functions of `ν ϑ` and of its inverse
agree. -/
lemma L_inv_mul {p : CriticalPair E allowed pointUpper weightUpper} (ϑ : TameChar E levelModulus) :
    (p.character * ϑ.toAutChar)⁻¹.L (allowed ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L (allowed ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  rw [Pi.mul_apply, p.tamePart_eq_one w fun h ↦ hw (.inl h), ϑ.tamePart_eq_one w fun h ↦
    hw (.inr h), one_mul]

/-- The point of a critical pair is at least one as a real number. -/
lemma one_le_cast_z (p : CriticalPair E allowed pointUpper weightUpper) : (1 : ℝ) ≤ p.z :=
  mod_cast p.z_mem.left

/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on the infinite places, is nonzero since `1 ≤ z ≤ p.negWeight v`
at every infinite place `v`. -/
lemma neg_negWeight_ne_zero (p : CriticalPair E allowed pointUpper weightUpper) :
    (fun v : InfinitePlace E ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace E))
  refine Function.ne_iff.2 ⟨v, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight v)

/-- Let `p = (ν, z)` be a pair and `ϑ` a tame character. The `L`-function of `ν ϑ`, without the
Euler factors at the allowed places, the modulus `ϑ.Q` and their conjugates, is not zero at `z`. -/
lemma L_mul_ne_zero (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus)
    (hAllowed : allowed.Finite) :
    (p.character * ϑ.toAutChar).L (allowed ∪ ϑ.Q) p.z ≠ 0 := by
  -- As `ϑ` has weight zero, `ν ϑ` has the weight `-c` of `ν`, which is not zero.
  refine (p.hasWeight.mul ϑ.hasWeight).L_ne_zero (hAllowed.union ϑ.Q.finite_toSet)
    ?_ p.one_le_cast_z
  simpa using p.neg_negWeight_ne_zero

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus)
    (hAllowed : allowed.Finite) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  -- The weight `-c` of `ν` is not zero and `ϑ` has weight zero, so neither `L`-value vanishes.
  have h_num : (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L (allowed ∪ ϑ.Q) p.z ≠ 0 := by
    refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
      (hAllowed.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
    simpa using p.neg_negWeight_ne_zero
  have h_den : p.character⁻¹.L allowed p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero hAllowed (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      p.one_le_cast_z
  simpa [ratio, AutChar.lValueNormRatio] using And.intro h_num h_den

/-- For a pair `p`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s`, a quotient
of absolute values, is real: complex conjugation fixes it. -/
lemma star_ratio (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus) (s : ℤˣ) :
    star (p.ratio ϑ s) = p.ratio ϑ s := by
  simp [ratio]

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma ratio_lowerPoint (p : CriticalPair E allowed pointUpper weightUpper) (s : ℤˣ)
    (ϑ : TameChar E levelModulus) {z : ℕ}
    (hz : z ∈ Finset.Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L (allowed ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L allowed z‖ := by
  have h_point := p.lowerPoint_z_of_mem (Set.mem_Icc.2 (Finset.mem_Icc.1 hz))
  simp only [ratio, AutChar.lValueNormRatio, Complex.ofReal_div,
    lowerPoint_character, h_point]

end ClassField.CriticalPair

end
