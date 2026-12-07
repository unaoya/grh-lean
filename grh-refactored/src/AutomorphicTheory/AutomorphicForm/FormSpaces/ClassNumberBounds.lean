module

public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-! # Bounds on standard classes at congruence levels -/

open AutomorphicForm NumberFields UnitaryGroups

@[expose] public section


noncomputable section

open Nat ArithmeticFunction Finset Real NumberField NeZero Subgroup

namespace UnitaryGroups.Space

/-- For a CM field with `f` infinite places, a nonzero integer `d` in the different, and a rank
at most `r`, the number of classes at a level containing the principal subgroup of level `G` is
at most `c ^ (4 f r²) * G ^ (2 f r²)`, where `c = 1 + 2 (6 d (f r)²)³`.
The name `AdmissibleData.card_stdClasses_le_shortBasis_mul_pow` referred to the short-basis count at the
actual rank and the power of the level from the congruence index. -/
lemma card_stdClasses_le_shortBasis_mul_pow {E : Type} [Field E] [CMType E]
    {d : ℕ} [NeZero d] (hd : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf E n)} (G r : ℕ) [NeZero G]
    (hn : Fintype.card n ≤ r) (hK : principalLevel n (G : 𝓞 E) ≤ K) :
    let f := Core.numInfPlaces E
    let c := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
    Nat.card (StdClasses K) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := by
  have : Fact ((G : 𝓞 E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 E)).relIndex (stdLevel E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  have h_index : K.relIndex (stdLevel E n) ≤ G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := calc
    _ ≤ (principalLevel n (G : 𝓞 E)).relIndex (stdLevel E n) :=
      relIndex_le_of_le_left hK h_index_ne
    _ ≤ Ideal.absNorm (Ideal.span {(G : 𝓞 E)}) ^ Fintype.card n ^ 2 :=
      relIndex_principalLevel_le NeZero.out
    _ = G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
        ← pow_mul]
  have h_card : Nat.card (StdClasses K) ≤
      (1 + 2 * shortBasisConst E n d ^ 3) ^ (4 * Core.numInfPlaces E * Fintype.card n ^ 2) *
        G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := calc
    Nat.card (StdClasses K)
    _ ≤ Nat.card (StdClasses (stdLevel E n)) * K.relIndex (stdLevel E n) := by
      -- A class at level K is represented by a maximal-level representative times an index coset.
      grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel E n) K),
        card_prod, ← index, ← relIndex]
    _ ≤ _ := mul_le_mul' (card_stdClasses_le hd) h_index
  refine h_card.trans ?_
  simp only [shortBasisConst]
  gcongr <;> exact NeZero.one_le

/-- The count of short-basis classes and the congruence index give separate
bounds for the constant term and the logarithmic term in the exponent. -/
lemma card_stdClasses_le_exp_add_log_of_shortBasis
    {E : Type} [Field E] [CMType E]
    {d : ℕ} [NeZero d] (hd : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf E n)} (G r : ℕ) [NeZero G]
    (hn : Fintype.card n ≤ r) (hK : principalLevel n (G : 𝓞 E) ≤ K)
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
      (4 * f * r ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces E * r ^ 2 : ℕ) ≤ B₁) :
    Nat.card (StdClasses K) ≤ exp (B₀ + B₁ * Real.log G) := by
  let f := Core.numInfPlaces E
  let c := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
  have h_bound : Nat.card (StdClasses K) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) :=
    card_stdClasses_le_shortBasis_mul_pow hd G r hn hK
  have hG : (1 : ℝ) ≤ G := by exact_mod_cast (NeZero.one_le : 1 ≤ G)
  calc
    (Nat.card (StdClasses K) : ℝ) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := by
      exact_mod_cast h_bound
    _ = exp ((4 * f * r ^ 2 : ℕ) * Real.log c + (2 * f * r ^ 2 : ℕ) * Real.log G) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log (cast_pos.2 (NeZero.pos G))]
    _ ≤ exp (B₀ + B₁ * Real.log G) :=
      exp_le_exp.2 (add_le_add h_basis (mul_le_mul_of_nonneg_right h_index (Real.log_nonneg hG)))

end UnitaryGroups.Space

end
