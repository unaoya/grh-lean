module

public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace

/-!
## Relation to the literature

Source: undetermined.

# Ramification projections on forms of last-row congruence level

At a split place dividing the congruence generator, the local residue unit
controls the order of the scalar action. The product of complementary cyclic
averages projects onto the common kernel of the cyclic sums.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open NumberField Matrix Valued

/-- A scalar supported at a place dividing the congruence generator and its
conjugate has one local congruence to check, provided the conjugate lies
outside the places dividing the generator. -/
private theorem scalarFin_pow_mem_lastRowCongruenceLevel_iff
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (w : placesDividingLevelGenerator a ha) {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit)) (z : unitary (𝔸f E))
    (hz : scalarFin (I ⊕ Unit) z ∈ J)
    (h_supp : ∀ u : FinPlace E, u ≠ w.val → star u ≠ w.val → z.val u = 1) (i : ℕ) :
    scalarFin (I ⊕ Unit) z ^ i ∈ lastRowCongruenceLevel J a ↔ v (z.val w ^ i - 1) < 1 := by
  rw [mem_lastRowCongruenceLevel_iff_localValuation hJ, and_iff_right (pow_mem hz i)]
  have h_lt (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ .exp (-1) := by
    simp [← WithZero.lt_mul_exp_iff_le, ← WithZero.exp_add]
  have h_entry (u : FinPlace E) :
      ((scalarFin (I ⊕ Unit) z ^ i).atPlace u).val - 1 =
        Matrix.diagonal fun _ ↦ z.val u ^ i - 1 := by
    simp [← map_pow, scalarFin_atPlace, ← diagonal_one, diagonal_sub]
  simp +contextual only [h_entry, h_val, h_lt]
  refine ⟨fun h_cong ↦ ?_, fun h_cong u hu b ↦ ?_⟩
  · simpa only [diagonal_apply_eq] using h_cong w (mem_placesDividingLevelGenerator.1 w.property) (.inr ())
  obtain rfl | hne := eq_or_ne u w
  · cases b <;> simp [h_cong]
  · have h_star : star u ≠ w := fun h_eq ↦
      h_split.star_notMem u (mem_placesDividingLevelGenerator.2 hu)
        (by simpa only [h_eq] using w.property)
    simp [h_supp u hne h_star]

open NumberField in
/-- On forms fixed by a level, a central translation has trivial (m)-th power
if the (m)-th power of its scalar matrix belongs to that level. -/
private lemma algFormCentralRep_pow_eq_one_of_mem
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)} {z : unitary (𝔸f E)} {m : ℕ}
    (hz : scalarFin n z ^ m ∈ J) :
    (algFormCentralRep (κ := κ) (e := e) (J := J) (χ := 1) z) ^ m = 1 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  rw [← map_pow] at hz ⊢
  rw [coe_algFormCentralRep_apply]
  simpa using mem_levelSpace.1 φ.property ⟨_, hz⟩

/-- A power of the norm-one idele of a local unit meets the last-row
congruence exactly when the residue unit's order divides the exponent. -/
private lemma scalarFin_divStar_locIdele_pow_mem_lastRowCongruenceLevel_iff
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (w : placesDividingLevelGenerator a ha) {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit)) (x : (LocInt w.val).unitGroup)
    (hz : scalarFin (I ⊕ Unit) (divStar (locIdele w.val x)) ∈ J) (i : ℕ) :
    scalarFin (I ⊕ Unit) (divStar (locIdele w.val x)) ^ i ∈ lastRowCongruenceLevel J a ↔
      orderOf ((LocInt w.val).unitGroupToResidueFieldUnits x) ∣ i := by
  have h_star : star w.val ≠ w.val :=
    (ne_of_mem_of_not_mem w.property (h_split.star_notMem w w.property)).symm
  exact (scalarFin_pow_mem_lastRowCongruenceLevel_iff h_split h_val w hJ _ hz
    (AdmissibleData.divStar_locIdele_mem_Ô_and_eq_one w.val x).2 i).trans
    (AdmissibleData.valuation_divStar_locIdele_pow_sub_one_lt_one_iff w.val x h_star i)

/-- `orderOf x̄ ≤ (lastRowCongruenceLevel J a).relIndex K` when `K` contains
the scalar of the local norm-one idele associated to `x`, and the relative index is finite.
Here `x̄` is the image of `x` in the residue-field unit group. -/
lemma orderOf_residueUnit_le_relIndex_lastRowCongruenceLevel
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (w : placesDividingLevelGenerator a ha) {J K : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit)) (x : (LocInt w.val).unitGroup)
    (h_mem_J : scalarFin (I ⊕ Unit) (divStar (locIdele w.val x)) ∈ J)
    (h_mem_K : scalarFin (I ⊕ Unit) (divStar (locIdele w.val x)) ∈ K)
    (h_index : (lastRowCongruenceLevel J a).relIndex K ≠ 0) :
    orderOf ((LocInt w.val).unitGroupToResidueFieldUnits x) ≤
      (lastRowCongruenceLevel J a).relIndex K := by
  obtain ⟨i, hi_pos, hi_le, hi_mem, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h_index h_mem_K
  exact (Nat.le_of_dvd hi_pos
    ((scalarFin_divStar_locIdele_pow_mem_lastRowCongruenceLevel_iff
      h_split h_val w hJ x h_mem_J i).1 hi_mem)).trans hi_le

/-- The residue-field unit group determines a power that acts trivially on
the forms fixed by the last-row congruence level. -/
lemma algFormCentralRep_divStar_locIdele_pow_eq_one
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (w : placesDividingLevelGenerator a ha) {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit)) (x : (LocInt w.val).unitGroup)
    (hz : scalarFin (I ⊕ Unit) (divStar (locIdele w.val x)) ∈ J) :
    (algFormCentralRep (κ := κ) (e := e) (J := lastRowCongruenceLevel J a) (χ := 1)
      (divStar (locIdele w.val x))) ^ (N - 1) = 1 := by
  let residue : (ResField w.val)ˣ := (LocInt w.val).unitGroupToResidueFieldUnits x
  have h_order := _root_.orderOf_dvd_natCard residue
  rw [Nat.card_units, card_ResField, h_split.q_eq w w.property] at h_order
  exact algFormCentralRep_pow_eq_one_of_mem
    ((scalarFin_divStar_locIdele_pow_mem_lastRowCongruenceLevel_iff
      h_split h_val w hJ x hz (N - 1)).2 h_order)

open Finset Module in
/-- The product of the complementary cyclic averages of the local norm-one
scalars projects onto the common kernel of their cyclic sums. -/
lemma isProj_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (h_N : 1 < N) {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit))
    (x : ∀ w : placesDividingLevelGenerator a ha, (LocInt w.val).unitGroup)
    (hx : ∀ w : placesDividingLevelGenerator a ha,
      scalarFin (I ⊕ Unit) (divStar (locIdele w.val (x w))) ∈ J) :
    let ρ := algFormCentralRep (κ := κ) (e := e) (J := lastRowCongruenceLevel J a) (χ := 1)
    let z := fun w : placesDividingLevelGenerator a ha ↦ divStar (locIdele w.val (x w))
    LinearMap.IsProj
      (⨅ w : placesDividingLevelGenerator a ha, LinearMap.ker (∑ i ∈ range (N - 1), ρ (z w) ^ i))
      (cyclicAverageComplementProduct ρ.asAlgebraHom (fun w ↦ MonoidAlgebra.of ℂ _ (z w))
        (fun _ ↦ N - 1)) := by
  intro ρ z
  simpa only [Representation.asAlgebraHom_of] using
    isProj_cyclicAverageComplementProduct ρ.asAlgebraHom
      (fun w ↦ MonoidAlgebra.of ℂ _ (z w)) (fun _ ↦ N - 1)
      (fun _ ↦ Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt h_N))
      (fun w ↦ by
        simpa only [Representation.asAlgebraHom_of, ρ, z] using
          (algFormCentralRep_divStar_locIdele_pow_eq_one (κ := κ) (e := e)
            h_split h_val w hJ (x w) (hx w)))

open Finset Module in
/-- The ramification projection and the product of central differences
have the same range on forms of last-row congruence level. -/
lemma range_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele_eq_range
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {a : 𝓞 E} {ha : a ≠ 0} {N : ℕ}
    (h_split : IsSplitLevel (placesDividingLevelGenerator a ha) N)
    (h_val : ∀ u : FinPlace E, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (h_N : 1 < N) {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit))
    (x : ∀ w : placesDividingLevelGenerator a ha, (LocInt w.val).unitGroup)
    (hx : ∀ w : placesDividingLevelGenerator a ha,
      scalarFin (I ⊕ Unit) (divStar (locIdele w.val (x w))) ∈ J) :
    let ρ := algFormCentralRep (κ := κ) (e := e) (J := lastRowCongruenceLevel J a) (χ := 1)
    let z := fun w : placesDividingLevelGenerator a ha ↦ divStar (locIdele w.val (x w))
    (cyclicAverageComplementProduct ρ.asAlgebraHom (fun w ↦ MonoidAlgebra.of ℂ _ (z w))
        (fun _ ↦ N - 1)).range =
      (ρ.asAlgebraHom (∏ w : placesDividingLevelGenerator a ha, (1 - MonoidAlgebra.of ℂ _ (z w)))).range := by
  intro ρ z
  have h_proj := isProj_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele
    (κ := κ) (e := e) h_split h_val h_N hJ x hx
  exact h_proj.range.trans
    (iInf_ker_sum_pow_eq_range ρ z (Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt h_N))
      (fun w ↦ algFormCentralRep_divStar_locIdele_pow_eq_one (κ := κ) (e := e)
        h_split h_val w hJ (x w) (hx w)))

/-- A norm-one finite idele is a scaling at `w` if it is integral and equals
one off `w` and its conjugate. -/
def IsScalingAt {E : Type} [Field E] [CMType E] (w : FinPlace E) (z : unitary (𝔸f E)) : Prop :=
  z.val ∈ Ô E ∧ ∀ u : FinPlace E, u ≠ w → star u ≠ w → z.val u = 1

/-- An integral scalar supported at a finite place and its conjugate belongs
to the maximal compact subgroup at that place. -/
private lemma IsScalingAt.scalarFin_mem_maxCompactAt
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {w : FinPlace E} {z : unitary (𝔸f E)} (h_scaling : IsScalingAt w z) :
    scalarFin I z ∈ maxCompactAt I w := by
  obtain ⟨h_int, h_supp⟩ := h_scaling
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, Gf.mem_supportedOn.2 fun u hu hu_star ↦ Units.ext ?_⟩
  · simp [scalarFin, diagonal_apply, ite_mem, h_int]
  · rw [scalarFin_atPlace, h_supp u hu hu_star]
    exact diagonal_one

/-- The scalar obtained by dividing a local unit's idele by its conjugate lies
in the maximal compact subgroup at that place. -/
lemma scalarFin_divStar_locIdele_mem_maxCompactAt
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    (w : FinPlace E) (x : (LocInt w).unitGroup) :
    scalarFin I (divStar (locIdele w x)) ∈ maxCompactAt I w := by
  exact IsScalingAt.scalarFin_mem_maxCompactAt (AdmissibleData.divStar_locIdele_mem_Ô_and_eq_one w x)

open scoped Classical in
/-- The least natural representative whose image generates the units of the
residue field at `w`, when the residue field has prime cardinality `N`. -/
noncomputable def leastFullOrderResidue {E : Type} [Field E] [NumberField E]
    (w : FinPlace E) (N : ℕ) (hN : N.Prime)
    (h_card : letI : Fintype (ResField w) := Fintype.ofFinite _; Fintype.card (ResField w) = N) :
    ℕ :=
  letI : Fintype (ResField w) := Fintype.ofFinite _
  Nat.find (AdmissibleData.exists_natCast_orderOf_eq_natCard_units hN h_card)

end AutomorphicForm

end
