module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.AutomorphicForm.Levels.SourceLevelMembership
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

/-!
# The ramified subspace of source forms

The central scalar actions at the primes of the level define the ramifying operator. The complementary cyclic averages give an idempotent projection onto the ramified subspace.

| Notation | Meaning |
|---|---|
| `a` | Generator of the last-row congruence ideal |
| `N` | Rational prime below the places of this congruence |
| `w` | Place dividing `a` |
| `x` | Local unit at `w` |
| `J` | Ambient level for the last-row congruence |
| `K` | Level used in the relative index |
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

open NumberField Matrix Valued

/-- A scalar supported at a place dividing the congruence generator and its
conjugate has one local congruence to check, provided the conjugate lies
outside the places dividing the generator. -/
theorem scalarFin_pow_mem_lastRowCongruenceLevel_iff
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

open Finset Module in
/-- The kernel dimension of the action of a product of factors is at most the
sum of the kernel dimensions of their individual actions. -/
lemma finrank_ker_algHom_prod_le_sum
    {A J V : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : A →ₐ[ℂ] End ℂ V) (f : J → A) (s : Finset J) :
    finrank ℂ (ρ (∏ i ∈ s, f i)).ker ≤ ∑ i ∈ s, finrank ℂ (ρ (f i)).ker := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, map_one, Finset.sum_empty, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
  | cons i s hi ih =>
    rw [Finset.prod_cons, map_mul, Finset.sum_cons]
    exact (finrank_ker_mul_le _ _).trans (Nat.add_le_add_left ih _)

open NumberField in
/-- On forms fixed by a level, a central translation has trivial (m)-th power
if the (m)-th power of its scalar matrix belongs to that level. -/
lemma algFormCentralRep_pow_eq_one_of_mem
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
lemma scalarFin_divStar_locIdele_pow_mem_lastRowCongruenceLevel_iff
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
    (New.Data.divStar_locIdele_mem_Ô_and_eq_one w.val x).2 i).trans
    (New.Data.valuation_divStar_locIdele_pow_sub_one_lt_one_iff w.val x h_star i)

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

open Finset Module in
/-- The kernel dimension lost to a product of complementary operators is at most
the sum of the dimension bounds for the individual kernels. -/
lemma finrank_ker_algHom_prod_one_sub_le
    {A J V : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : A →ₐ[ℂ] End ℂ V) (f : J → A) (s : Finset J)
    (loss : J → ℝ)
    (h_loss : ∀ i ∈ s, (finrank ℂ (1 - ρ (f i)).ker : ℝ) ≤ loss i * finrank ℂ V) :
    (finrank ℂ (ρ (∏ i ∈ s, (1 - f i))).ker : ℝ) ≤
      (∑ i ∈ s, loss i) * finrank ℂ V := by
  have h_prod := finrank_ker_algHom_prod_le_sum ρ (fun i ↦ 1 - f i) s
  calc
    _ ≤ ∑ i ∈ s, (finrank ℂ (ρ (1 - f i)).ker : ℝ) := by exact_mod_cast h_prod
    _ ≤ ∑ i ∈ s, loss i * finrank ℂ V := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [map_sub, map_one]
      exact h_loss i hi
    _ = _ := (sum_mul ..).symm

open NumberField Module in
/-- At free levels, the scalar-fixed forms have dimension equal to the original
dimension divided by the index of the enlarged level. -/
lemma finrank_ker_one_sub_algFormCentralRep_eq_inv_relIndex
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)} (z : unitary (𝔸f E))
    [hJ : IsLevel J] [hK : IsLevel (J ⊔ Subgroup.zpowers (scalarFin n z))]
    (h_free : ∀ g : Gf E n, classAut stdRatPoints J g = ⊥)
    (h_larger_free : ∀ g : Gf E n,
      classAut stdRatPoints (J ⊔ Subgroup.zpowers (scalarFin n z)) g = ⊥) :
    (finrank ℂ (1 - algFormCentralRep (κ := κ) (e := e) (J := J) (χ := 1) z).ker : ℝ) =
      (J.relIndex (J ⊔ Subgroup.zpowers (scalarFin n z)) : ℝ)⁻¹ *
        finrank ℂ (levelSpace (algFormRep κ e) J 1) := by
  have h_index := hK.isCompact.relIndex_ne_zero hJ.isOpen
  rw [← div_eq_inv_mul, eq_div_iff (Nat.cast_ne_zero.mpr h_index), mul_comm]
  exact finrank_ker_one_sub_algFormCentralRep_mul_relIndex z h_free h_larger_free

/-- An integral scalar supported at a finite place and its conjugate belongs
to the maximal compact subgroup at that place. -/
lemma scalarFin_mem_maxCompactAt_of_integral_of_eq_one_off_pair
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    (w : FinPlace E) {z : unitary (𝔸f E)} (h_int : z.val ∈ Ô E)
    (h_supp : ∀ u : FinPlace E, u ≠ w → star u ≠ w → z.val u = 1) :
    scalarFin I z ∈ maxCompactAt I w := by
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
  obtain ⟨h_int, h_supp⟩ := New.Data.divStar_locIdele_mem_Ô_and_eq_one w x
  exact scalarFin_mem_maxCompactAt_of_integral_of_eq_one_off_pair w h_int h_supp

open scoped Classical in
/-- At a divisor of a generator of split prime norm, the least natural residue
of full multiplicative order is a nonzero representative below that prime. -/
lemma find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    {P : CyclotomicTower.Parameters} {s N : ℕ} [hN : Fact N.Prime]
    {a : NumberField.RingOfIntegers (P.E s)} {w : FinPlace (P.E s)}
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N)
    (hw : a ∈ w.asIdeal) :
    letI : Fintype (ResField w) := Fintype.ofFinite _
    let h_card : Fintype.card (ResField w) = N := by
      rw [Fintype.card_eq_nat_card, card_ResField, P.q_eq_of_modEq_one h_mod]
      simpa only [h_norm] using w.asIdeal.mul_mem_right (star a) hw
    let z := Nat.find (New.Data.exists_natCast_orderOf_eq_natCard_units hN.out h_card)
    z < N ∧ (z : ResField w) ≠ 0 ∧ orderOf (z : ResField w) = Nat.card (ResField w)ˣ := by
  intro h_card z
  let : Fintype (ResField w) := Fintype.ofFinite _
  exact Nat.find_spec (New.Data.exists_natCast_orderOf_eq_natCard_units hN.out h_card)

/-- Integral points supported over a split prime larger than both primes in the
norm of the chosen generator reduce to the identity at its divisors. -/
lemma inf_supportedOn_le_levelOf_twoPrimeDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {a : 𝓞 (P.E s)} {N : ℕ} [Fact N.Prime]
    (p : Fin 2 → ℕ) [∀ i, Fact (p i).Prime]
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d])
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_lt : ∀ i, p i < N)
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    {S : Set (FinPlace (P.E s))}
    (h_above : ∀ w ∈ S, (N : 𝓞 (P.E s)) ∈ w.asIdeal) :
    stdLevel (P.E s) n ⊓ Gf.supportedOn n S ≤
      levelOf (n := n) (FinPlace.ofAbovePrimeDividing a p) ⊥ := by
  have h_support (u : FinPlace (P.E s)) (hu : a ∈ u.asIdeal) :
      ∃ i, (p i : 𝓞 (P.E s)) ∈ u.asIdeal := by
    have h_mem : u ∈ Set.range (FinPlace.ofAbovePrimeDividing a p) := by
      rw [FinPlace.range_ofAbovePrimeDividing h_norm]
      exact hu
    obtain ⟨⟨i, v, _, hv⟩, rfl⟩ := h_mem
    exact ⟨i, hv⟩
  have h_free (w : FinPlace (P.E s)) (hw : w ∈ S) : a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal :=
    CyclotomicTower.Parameters.not_mem_and_star_not_mem_of_mem_splitPrime
      (S := {u | a ∈ u.asIdeal}) p h_mod h_split h_lt h_support (h_above w hw)
  exact (inf_supportedOn_le_principalLevel h_free).trans
    (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing a p)
      (fun ⟨_, _, h, _⟩ ↦ h) dvd_rfl)

end AutomorphicForm

/-! ## Standard data -/

namespace New

open NumberField Matrix Finset Fintype Submodule Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace Data

open Representation Module Valued Subgroup

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  AutomorphicForm.inf_supportedOn_le_levelOf_twoPrimeDivisors D.levelPrime
    (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
    D.levelPrime_modEq_one (fun _ ↦ D.nat_lt_of_hasLogBound) D.piM_mul_star hS

/-- The scalings at a prime `w` dividing `π = D.piN`: the integral ideles of norm one that are `1`
off `w` and its conjugate. -/
def IsScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces) (z : unitary (𝔸f D.E)) : Prop :=
  z.val ∈ Ô D.E ∧ ∀ u : FinPlace D.E, u ≠ w.val → star u ≠ w.val → z.val u = 1

open scoped Classical in
/-- The least natural representative modulo `D.N` with full multiplicative order at `w`. -/
noncomputable def scalingResidue {P : Parameters} (D : Data P) (w : D.piNPlaces) : ℕ :=
  letI : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.N := by
    rw [Fintype.card_eq_nat_card, card_ResField, (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).q_eq w w.property]
  Nat.find (exists_natCast_orderOf_eq_natCard_units D.N_prime h_card)

open scoped Classical in
/-- The fixed residue is less than `D.N`, is nonzero at `w`, and generates the residue-field
unit group. -/
lemma scalingResidue_spec {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.scalingResidue w < D.N ∧ (D.scalingResidue w : ResField w.val) ≠ 0 ∧
      orderOf (D.scalingResidue w : ResField w.val) = Nat.card (ResField w.val)ˣ := by
  exact AutomorphicForm.find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
    D.piN_mul_star (mem_placesDividingLevelGenerator.1 w.property)

/-- The norm-one idele from the local unit given by the least residue of full order at `w`.
Its values off `w` and its conjugate are one. -/
def scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  divStar (locIdele w (localUnitOfNatResidueNeZero w.val (D.scalingResidue w)
    (D.scalingResidue_spec w).2.1))

/-- The scaling generator is integral and has component `1` at every place
other than `w` and its conjugate. -/
lemma isScalingAt_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.IsScalingAt w (D.scalingGenerator w) :=
  divStar_locIdele_mem_Ô_and_eq_one w.val _

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := ι) w.val
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel := by
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  exact D.inf_supportedOn_le_chosenLevel (by simp [h_split.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- Let `D` be admissible data (`New.Data`), with CM field `E = D.E`, prime `N = D.N` and integer
`π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The chosen scaling
`z_w = D.scalingGenerator w` is an integral finite idele with `z_w z̄_w = 1` that is `1` off `w` and
its conjugate and has order `N - 1` modulo `w`; `scalarFin (D.X j) z_w` is its scalar matrix with
rows indexed by `D.X j`. The `i`-th power of this matrix lies in the level `D.levelX j` if and only
if `N - 1` divides `i`. -/
lemma scalarFin_scalingGenerator_pow_mem_levelX_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (i : ℕ) :
    scalarFin (D.X j) (D.scalingGenerator w) ^ i ∈ D.levelX j ↔ D.N - 1 ∣ i := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split := isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h := AutomorphicForm.scalarFin_divStar_locIdele_pow_mem_lastRowCongruenceLevel_iff
    (I := D.InitIndex j) (J := (D.chosenLevel : Subgroup (Gf D.E (D.X j)))) h_split
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel (j := j) w) i
  rw [orderOf_localUnitOfNatResidueNeZero] at h
  have h_order := (D.scalingResidue_spec w).2.2
  rw [Nat.card_units, card_ResField, h_split.q_eq w w.property] at h_order
  exact h.trans (by rw [h_order])

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : Data P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- On `D.SourceForm` at stage zero, the central action of `scalingGenerator w` has
`(N - 1)`-th power equal to the identity. -/
lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact AutomorphicForm.algFormCentralRep_divStar_locIdele_pow_eq_one
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- Since `D.N` is prime, `D.N - 1` is nonzero in the complex numbers. -/
lemma cast_N_sub_one_ne_zero {P : Parameters} (D : Data P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

/-- The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first
`N - 1` powers of the central action of `D.scalingGenerator w`. The factors commute because
they are images of elements of the commutative group algebra. -/
def ramifiedSourceProjection {P : Parameters} (D : Data P) : Module.End ℂ D.SourceForm :=
  cyclicAverageComplementProduct D.centralRep.asAlgebraHom
    (fun w : D.piNPlaces ↦ MonoidAlgebra.of ℂ _ (D.scalingGenerator w))
    (fun _ ↦ D.N - 1)

/-- The product `∏ w, (1 - q_w)` projects onto the common kernel of the cyclic sums. -/
private lemma ramifiedSourceProjection_isProj {P : Parameters} (D : Data P) :
    LinearMap.IsProj (⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
      D.centralRep (D.scalingGenerator w) ^ i)) D.ramifiedSourceProjection := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact AutomorphicForm.isProj_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- The projection `q = D.ramifiedSourceProjection` satisfies `q * q = q`. -/
lemma ramifiedSourceProjection_isIdempotentElem {P : Parameters} (D : Data P) :
    IsIdempotentElem D.ramifiedSourceProjection :=
  (ramifiedSourceProjection_isProj D).isIdempotentElem

/-- The ramified source forms, cut out in the level `D.levelX 0` by the projection
`∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. -/
def RamifiedSourceForm {P : Parameters} (D : Data P) : Submodule ℂ D.SourceForm :=
  projectedLevelSpace (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) (D.levelX 0) 1
    D.ramifiedSourceProjection D.ramifiedSourceProjection_isIdempotentElem

/-- The ramified source forms are exactly the vectors killed by every cyclic sum at `w ∣ π`. -/
lemma ramifiedSourceForm_eq_iInf_ker {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm =
      ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
        D.centralRep (D.scalingGenerator w) ^ i) :=
  (ramifiedSourceProjection_isProj D).range

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForm_eq_range {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm = (D.ramifyingOp univ).range := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact AutomorphicForm.range_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele_eq_range
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split := isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_order := (D.scalingResidue_spec w).2.2
  rw [Nat.card_units, card_ResField, h_split.q_eq w w.property] at h_order
  have h := AutomorphicForm.orderOf_residueUnit_le_relIndex_lastRowCongruenceLevel
    (I := D.InitIndex 0) (J := D.chosenLevel) (K := K) h_split
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel w) h_mem
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen)
  rw [orderOf_localUnitOfNatResidueNeZero, h_order] at h
  exact h

/-- The level generated by the source level and the scalar at the selected place. -/
def scalingLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) : Subgroup (Gf D.E (D.X 0)) :=
  D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))

/-- Both the source level and the selected scalar are contained in the chosen level. -/
lemma scalingLevel_le_chosenLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.scalingLevel w ≤ D.chosenLevel :=
  sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))

instance isLevel_scalingLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    IsLevel (D.scalingLevel w) :=
  ⟨(D.scalingLevel_le_chosenLevel w).trans levelOf_le_stdLevel,
    isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩

/-- The relative index of the original source level in the level enlarged by the selected scalar. -/
def scalingRelIndex {P : Parameters} (D : Data P) (w : D.piNPlaces) : ℕ :=
  (D.levelX 0).relIndex (D.scalingLevel w)

/-- The relative index is at least the order of the selected scalar modulo the source level. -/
lemma N_sub_one_le_scalingRelIndex {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.N - 1 ≤ D.scalingRelIndex w :=
  D.N_sub_one_le_relIndex_levelX w (K := D.scalingLevel w) (zpowers_le.1 le_sup_right)

/-- Replacing the relative index by `N - 1` increases its reciprocal. -/
lemma inv_scalingRelIndex_le_inv_N_sub_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    (D.scalingRelIndex w : ℝ)⁻¹ ≤ (D.N - 1 : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have h_index : (D.N - 1 : ℝ) ≤ D.scalingRelIndex w :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 (D.N_sub_one_le_scalingRelIndex w))
  exact (inv_le_inv₀ (hN.trans_le h_index) hN).2 h_index

/-- The source forms fixed by the selected scalar have dimension equal to the original dimension
divided by the index of the source level in the level generated with that scalar. -/
lemma finrank_ker_one_sub_scalingGenerator_eq {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    (finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker : ℝ) =
      (D.scalingRelIndex w : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  let : IsLevel (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))) :=
    D.isLevel_scalingLevel w
  exact AutomorphicForm.finrank_ker_one_sub_algFormCentralRep_eq_inv_relIndex
    (D.scalingGenerator w) D.classAut_levelX_zero_eq_bot
    (D.classAut_eq_bot_of_le_chosenLevel (D.scalingLevel_le_chosenLevel w) h_rank)

/-- The kernel of the ramifying operator loses at most the sum of the proportions fixed by the
individual scalar actions. -/
lemma finrank_ker_ramifyingOp_le_sum {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤
      (∑ w ∈ s, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm := by
  refine AutomorphicForm.finrank_ker_algHom_prod_one_sub_le D.centralRep.asAlgebraHom
    (fun w ↦ MonoidAlgebra.of ℂ _ (D.scalingGenerator w)) s
    (fun w ↦ (D.scalingRelIndex w : ℝ)⁻¹) fun w _ ↦ ?_
  rw [Representation.asAlgebraHom_of, D.finrank_ker_one_sub_scalingGenerator_eq]

end Data

end New

end
