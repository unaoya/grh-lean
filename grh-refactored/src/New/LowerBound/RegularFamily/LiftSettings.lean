module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.RegularFamily.SelmerHypothesesData
public import New.AutomorphicForm.FormSpaces.GoodTypes
public import KeyTheorems.GoodTwists.LiftRepresentations.AttachedRepresentations
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import New.NumberTheory.Twists.CriticalPairRamification
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.ThetaLift.LowerRow.RowLiftData
public import New.YoungDiagram.Indices.RowIndices

/-!
# Lift settings and type projections for the regular family
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

namespace GoodTwists.Selmer

open Polynomial Fintype Finset

variable {E r n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
  [Fintype r] [DecidableEq r] [Fintype n]
  {q : Fin 2 → ℕ} {places : Set (FinPlace E)}
  {χ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {count maxRank maxString exponentOrder : ℕ} {L : LevelPlaces E}

/-- Allowed labels that include a primitive one above each level prime give a
lift setting when the tame character has the prescribed order.
Formerly `New.Selmer.isLiftSetting_descentPair`. -/
theorem isLiftSetting_of_allowedLabels {O : DescentPair E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_level : O.toLevelPlaces = L) (h_places : Set.range O.chosenPlace = places)
    (h_twist : ∀ w ∈ places, ψ w = 1)
    (h_exp : ∃ j ∈ Set.Icc 1 count, O.tamePart = χ ^ (j : ℤ) * ψ)
    (h_odd : Odd (card r) ∧ Odd O.rankDiff) (h_rank : card r = maxRank)
    (h_string : O.rankDiff ≤ maxString)
    (h_allowed : ∀ i, IsAllowedPolynomial exponentOrder (card r) (c i))
    (h_primitive : ∀ k : Fin 2, ∃ i : O.ChosenIndex,
      ↑(q k) ∈ (O.chosenPlace i).asIdeal ∧ IsPrimitivePolynomial (card r) (c i))
    (h_order : ∀ i : O.ChosenIndex, (O.tamePart (O.chosenPlace i)) ^ exponentOrder = 1) :
    IsLiftSetting q places χ count maxRank maxString O c L ψ := by
  refine
    { toLevelPlaces_eq := h_level
      chosenPlaces_eq := h_places
      twist_eq_one := h_twist
      tameExponent_spec := h_exp
      odd := h_odd
      rank_le := ⟨h_rank.le, h_string⟩
      isLabel i := (h_allowed i).isLabel
      primeIndex_spec k := ?_
      not_isRoot_scaledTypePoly i := ?_ }
  · obtain ⟨i, hi, h_prim⟩ := h_primitive k
    exact ⟨i, hi, .inl ⟨h_rank, h_prim⟩⟩
  · let v := O.chosenPlace i
    let x := charName (faithfulChar (ResField v)) (O.tamePart v)
    have h_not_root : ¬(c i).IsRoot x.val :=
      (h_allowed i).not_isRoot (charName_pow_eq_one (k := ResField v) (h_order i))
    show ¬((c i).scaleRoots
      (charName (faithfulChar (ResField v)) (O.tamePart v)⁻¹).val).IsRoot 1
    rw [map_inv]
    exact not_isRoot_one_scaleRoots_inv h_not_root

/-- Labels grouped by the two level primes give a lift setting if each group contains
a primitive label and the original tame character is killed by the prescribed power.
The twist is trivial on the chosen places because its support lies in the other family.
Formerly `New.Selmer.exists_isMainSummand_descentPair` and
`New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` supplied these facts separately. -/
theorem isLiftSetting_of_groupedAllowedLabels {O : DescentPair E r n} {a : ℕ}
    {I : Fin 2 → Type} {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (index : (Σ k, I k) ≃ O.ChosenIndex) (ϑ : ClassField.TameChar E a)
    (h_level : O.toLevelPlaces = L) (h_places : Set.range O.chosenPlace = places)
    (h_support : Set.range L.twistPlace = (ϑ.Q : Set (FinPlace E)))
    (j : Set.Icc 1 count) (h_exp : O.tamePart = χ ^ (j.val : ℤ) * ϑ.tamePart)
    (h_odd : Odd (card r) ∧ Odd O.rankDiff) (h_rank : card r = maxRank)
    (h_string : O.rankDiff ≤ maxString)
    (h_prime : ∀ k x, ↑(q k) ∈ (O.chosenPlace (index ⟨k, x⟩)).asIdeal)
    (h_labels : ∀ k, (∀ x, IsAllowedPolynomial exponentOrder (card r) (c (index ⟨k, x⟩))) ∧
      ∃ x, IsPrimitivePolynomial (card r) (c (index ⟨k, x⟩)))
    (h_order : ∀ i : O.ChosenIndex, χ (O.chosenPlace i) ^ exponentOrder = 1) :
    IsLiftSetting q places χ count maxRank maxString O c L ϑ.tamePart := by
  have h_twist : ∀ w ∈ places, ϑ.tamePart w = 1 := by
    intro w hw
    apply L.tamePart_eq_one_of_mem_range_chosenPlace ϑ h_support
    rwa [← h_level, h_places]
  refine isLiftSetting_of_allowedLabels (exponentOrder := exponentOrder)
    h_level h_places h_twist ⟨j.val, j.property, h_exp⟩ h_odd h_rank h_string ?_ ?_ ?_
  · intro i
    obtain ⟨⟨k, x⟩, rfl⟩ := index.surjective i
    exact (h_labels k).1 x
  · intro k
    obtain ⟨x, hx⟩ := (h_labels k).2
    exact ⟨index ⟨k, x⟩, h_prime k x, hx⟩
  · intro i
    have h_at : O.tamePart (O.chosenPlace i) = χ (O.chosenPlace i) ^ j.val := by
      simpa [h_twist _ (h_places ▸ Set.mem_range_self i)] using congrFun h_exp (O.chosenPlace i)
    rw [h_at, ← pow_mul, mul_comm j.val exponentOrder, pow_mul, h_order i, one_pow]

/-- Labels `X - 1` give a lift setting in rank one if the tame character is
nontrivial at each chosen place. Formerly `New.Selmer.isLiftSetting_mainPair`. -/
theorem isLiftSetting_of_degreeOneLabels {O : DescentPair E Unit n}
    (h_level : O.toLevelPlaces = L) (h_places : Set.range O.chosenPlace = places)
    (h_twist : ∀ w ∈ places, ψ w = 1)
    (h_exp : ∃ j ∈ Set.Icc 1 count, O.tamePart = χ ^ (j : ℤ) * ψ)
    (h_odd : Odd O.rankDiff) (h_rank : 1 ≤ maxRank) (h_string : O.rankDiff ≤ maxString)
    (h_prime : ∀ k : Fin 2, ∃ i : O.ChosenIndex, ↑(q k) ∈ (O.chosenPlace i).asIdeal)
    (h_nontrivial : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ≠ 1) :
    IsLiftSetting q places χ count maxRank maxString O (fun _ ↦ X - 1) L ψ := by
  refine
    { toLevelPlaces_eq := h_level
      chosenPlaces_eq := h_places
      twist_eq_one := h_twist
      tameExponent_spec := h_exp
      odd := ⟨by simp, h_odd⟩
      rank_le := ⟨by simpa using h_rank, h_string⟩
      isLabel i := by simp [IsLabel, ← C_1, Monic, -map_one, separable_X_sub_C.squarefree]
      primeIndex_spec k := ?_
      not_isRoot_scaledTypePoly i := ?_ }
  · obtain ⟨i, hi⟩ := h_prime k
    exact ⟨i, hi, .inr ⟨by simp, rfl⟩⟩
  · simp [MulEquiv.map_eq_one_iff, scaledTypePoly, ← C_1, -map_one, sub_eq_zero, h_nontrivial i]

/-- Rank-one labels give a lift setting when the original tame power is nontrivial at
each chosen place and the twist is supported on the other family. Formerly
`New.Selmer.mainPairSummandRep_spec` and `New.Selmer.denominatorLe_span_normalizedPairLift`
verified the conditions separately. -/
theorem isLiftSetting_of_ramified_degreeOneLabels {O : DescentPair E Unit n} {a : ℕ}
    (ϑ : ClassField.TameChar E a) (h_level : O.toLevelPlaces = L)
    (h_places : Set.range O.chosenPlace = places)
    (h_support : Set.range L.twistPlace = (ϑ.Q : Set (FinPlace E)))
    (j : Set.Icc 1 count) (h_exp : O.tamePart = χ ^ (j.val : ℤ) * ϑ.tamePart)
    (h_odd : Odd O.rankDiff) (h_rank : 1 ≤ maxRank) (h_string : O.rankDiff ≤ maxString)
    (h_prime : ∀ k : Fin 2, ∃ i : O.ChosenIndex, ↑(q k) ∈ (O.chosenPlace i).asIdeal)
    (h_nontrivial : ∀ i : O.ChosenIndex, χ (O.chosenPlace i) ^ (j.val : ℤ) ≠ 1) :
    IsLiftSetting q places χ count maxRank maxString O (fun _ ↦ X - 1) L ϑ.tamePart := by
  have h_twist : ∀ w ∈ places, ϑ.tamePart w = 1 := by
    intro w hw
    apply L.tamePart_eq_one_of_mem_range_chosenPlace ϑ h_support
    rwa [← h_level, h_places]
  refine isLiftSetting_of_degreeOneLabels h_level h_places h_twist ⟨j, j.property, h_exp⟩
    h_odd h_rank h_string h_prime fun i ↦ ?_
  have h_at := congrFun h_exp (O.chosenPlace i)
  change O.tamePart (O.chosenPlace i) =
    χ (O.chosenPlace i) ^ (j.val : ℤ) * ϑ.tamePart (O.chosenPlace i) at h_at
  rw [h_twist _ (h_places ▸ Set.mem_range_self i), mul_one] at h_at
  rw [h_at]
  exact h_nontrivial i


private lemma range_chosenPlace_of_levelGeneratorIndex
    {E r n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    [Fintype r] [DecidableEq r] [Fintype n] {O : DescentPair E r n}
    {q : Fin 2 → ℕ} {generator : NumberField.RingOfIntegers E}
    (h_norm : generator * star generator = (q 0 * q 1 : ℕ))
    (index : (Σ k : Fin 2, FinPlace.AbovePrimeDividing generator (q k)) ≃ O.ChosenIndex)
    (h_index : ∀ i, O.chosenPlace (index i) = FinPlace.ofAbovePrimeDividing generator q i) :
    Set.range O.chosenPlace = {w | w.Divides generator} := by
  calc
    Set.range O.chosenPlace = Set.range (FinPlace.ofAbovePrimeDividing generator q) := by
      ext w
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨index.symm i, (h_index (index.symm i)).symm.trans
          (congrArg O.chosenPlace (index.apply_symm_apply i))⟩
      · rintro ⟨i, rfl⟩
        exact ⟨index i, h_index i⟩
    _ = _ := FinPlace.range_ofAbovePrimeDividing h_norm

/-- Allowed labels grouped above the divisors of a level generator give a lift setting with its
residue character. Each prime index comes from the corresponding fibre of chosen places, and the
residue character has the prescribed order there.
Formerly `New.Selmer.isLiftSetting_of_goodTupleFamilies` checked these facts for the standard level. -/
theorem isLiftSetting_of_levelGeneratorAllowedLabels
    {E r n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    [Fintype r] [DecidableEq r] [Fintype n]
    {a count maxRank maxString order : ℕ} [NeZero order]
    {O : DescentPair E r n} {L : LevelPlaces E} {q : Fin 2 → ℕ}
    {generator : NumberField.RingOfIntegers E}
    (h_prime : ∀ k, Nat.Prime (q k))
    (h_norm : generator * star generator = (q 0 * q 1 : ℕ))
    (h_residue : ∀ w : FinPlace E, w.Divides generator → w.q = q (w.firstLevelPrimeIndex q))
    (h_dvd : ∀ k, order ^ 2 ∣ q k - 1)
    (index : (Σ k : Fin 2, FinPlace.AbovePrimeDividing generator (q k)) ≃ O.ChosenIndex)
    (h_index : ∀ i, O.chosenPlace (index i) = FinPlace.ofAbovePrimeDividing generator q i)
    (ϑ : ClassField.TameChar E a) (h_level : O.toLevelPlaces = L)
    (h_support : Set.range L.twistPlace = (ϑ.Q : Set (FinPlace E)))
    (j : Set.Icc 1 count)
    (h_exp : O.tamePart =
      (fun w : FinPlace E ↦ w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd) ^
        (j.val : ℤ) * ϑ.tamePart)
    (h_odd : Odd (card r) ∧ Odd O.rankDiff) (h_rank : card r = maxRank)
    (h_string : O.rankDiff ≤ maxString)
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_labels : ∀ k,
      (∀ x, IsAllowedPolynomial order (card r) (c (index ⟨k, x⟩))) ∧
        ∃ x, IsPrimitivePolynomial (card r) (c (index ⟨k, x⟩))) :
    IsLiftSetting q {w | w.Divides generator}
      (fun w ↦ w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd)
      count maxRank maxString O c L ϑ.tamePart := by
  refine isLiftSetting_of_groupedAllowedLabels index ϑ h_level
    (range_chosenPlace_of_levelGeneratorIndex h_norm index h_index) h_support j h_exp
    h_odd h_rank h_string ?_ h_labels ?_
  · intro k x
    rw [h_index]
    exact x.2.2
  · intro i
    obtain ⟨⟨k, x⟩, rfl⟩ := index.surjective i
    rw [h_index]
    let w := FinPlace.ofAbovePrimeDividing generator q ⟨k, x⟩
    have h_order : orderOf (w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd) =
        order := FinPlace.orderOf_residueCharOnDivisors x.2.1
    simpa only [h_order] using
      pow_orderOf_eq_one (w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd)

/-- For rank-one labels, the residue character comes from a split level
generator. The two prime fibres are nonempty, and an exponent strictly between
zero and the residue character order is nontrivial on every chosen place.
Formerly `New.Selmer.isLiftSetting_of_mainPair` checked both facts on the standard data. -/
theorem isLiftSetting_of_splitLevelDegreeOneLabels
    {P : Parameters} {s a count maxRank maxString order : ℕ} [NeZero order]
    {n : Type} [Fintype n] {O : DescentPair (P.E s) Unit n} {L : LevelPlaces (P.E s)}
    {q : Fin 2 → ℕ} {generator : NumberField.RingOfIntegers (P.E s)}
    (h_prime : ∀ k, Nat.Prime (q k)) (h_injective : Function.Injective q)
    (h_split : ∀ k, q k ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : generator * star generator = (q 0 * q 1 : ℕ))
    (h_residue : ∀ w : FinPlace (P.E s), w.Divides generator → w.q = q (w.firstLevelPrimeIndex q))
    (h_dvd : ∀ k, order ^ 2 ∣ q k - 1)
    (index : (Σ k : Fin 2, FinPlace.AbovePrimeDividing generator (q k)) ≃ O.ChosenIndex)
    (h_index : ∀ i, O.chosenPlace (index i) = FinPlace.ofAbovePrimeDividing generator q i)
    (ϑ : ClassField.TameChar (P.E s) a) (h_level : O.toLevelPlaces = L)
    (h_support : Set.range L.twistPlace = (ϑ.Q : Set (FinPlace (P.E s))))
    (j : Set.Icc 1 count) (h_j : j.val < order)
    (h_exp : O.tamePart =
      (fun w : FinPlace (P.E s) ↦ w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd) ^
        (j.val : ℤ) * ϑ.tamePart)
    (h_odd : Odd O.rankDiff) (h_rank : 1 ≤ maxRank) (h_string : O.rankDiff ≤ maxString) :
    IsLiftSetting q {w | w.Divides generator}
      (fun w ↦ w.residueCharOnDivisors generator q order h_prime (h_residue w) h_dvd)
      count maxRank maxString O (fun _ ↦ X - 1) L ϑ.tamePart := by
  have h_range := range_chosenPlace_of_levelGeneratorIndex h_norm index h_index
  refine isLiftSetting_of_ramified_degreeOneLabels ϑ h_level h_range h_support j h_exp
    h_odd h_rank h_string ?_ ?_
  · intro k
    let : Fact (Nat.Prime (q k)) := ⟨h_prime k⟩
    have h_factor := mul_star_eq_prime_mul_coprime h_norm h_prime h_injective k
    obtain ⟨equiv⟩ := CyclotomicTower.Parameters.nonempty_infinitePlace_equiv_finPlace
      (h_split k) h_factor.1 h_factor.2
    let w := equiv 1
    refine ⟨index ⟨k, w⟩, ?_⟩
    rw [h_index]
    exact w.2.2
  · intro i
    have hw : (O.chosenPlace i).Divides generator := by
      show O.chosenPlace i ∈ {w : FinPlace (P.E s) | w.Divides generator}
      rw [← h_range]
      exact Set.mem_range_self i
    rw [Ne, ← orderOf_dvd_iff_zpow_eq_one, FinPlace.orderOf_residueCharOnDivisors hw, Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt j.prop.1 h_j

end GoodTwists.Selmer

namespace ThetaLift.LValueData

open GoodTwists.Selmer
open Polynomial Fintype Finset

/-- The rank-one lift lies in the range of the projection for the trivial
labels `X - 1`. Formerly `New.Selmer.pairLift_mem_range_typeProjection`. -/
theorem pairLift_mem_range_typeProjection
    {E n : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    (X : LValueData E n) :
    X.pairLift ∈ (typeProjection X.descentPair (fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1)).range := by
  classical
  -- The label `X - 1` belongs to the trivial character of `GL₁`.
  have h_label (w : FinPlace E) (g : GL Unit (ResField w)) :
      (labelChar (faithfulChar (ResField w))
          (Polynomial.X - C (charName (faithfulChar (ResField w)) 1).1)).evalGL g = 1 := by
    rw [labelChar_X_sub_C]
    exact (ite_eq_left (by simp)).trans ((evalGL_detChar 1 g).trans (MulChar.one_apply_coe g.det))
  have h_isLabel (i : X.descentPair.ChosenIndex) :
      IsLabel (card Unit) (Polynomial.X - 1 : (ResField (X.descentPair.chosenPlace i))[X]) := by
    simp [IsLabel, ← C_1, Monic, -map_one, separable_X_sub_C.squarefree]
  let := Fintype.ofFinite (X.descentPair.ChosenGL Unit)
  have h_coeff (g : X.descentPair.ChosenGL Unit) :
      (tupleIdem Unit (fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1)).coeff g =
        (Nat.card (X.descentPair.ChosenGL Unit) : ℂ)⁻¹ := by
    calc
      _ = (∏ i : X.descentPair.ChosenIndex,
          (Nat.card (GL Unit (ResField (X.descentPair.chosenPlace i))) : ℂ))⁻¹ := by
        simp_all [tupleIdem, labelIdem, prod_inv_distrib, -Hall.evalGL_apply]
      _ = _ := by rw [← Nat.cast_prod, ← Nat.card_pi]
  have h_card : (Nat.card (X.descentPair.ChosenGL Unit) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h_fixed : typeProjection X.descentPair (fun _ ↦ Polynomial.X - 1) X.pairLift = X.pairLift := by
    rw [typeProjection, X.descentPair.groupAlgAction_apply_eq_sum]
    simp only [h_coeff, X.formAction_pairLift, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ h_card, one_smul]
  exact ⟨X.pairLift, h_fixed⟩

end ThetaLift.LValueData

/-! ## Standard data -/

open GoodTwists.Selmer Fintype Polynomial in
/-- A standard good tuple family gives an admissible lift setting for any twist. -/
lemma New.Selmer.isLiftSetting_of_goodTupleFamilies {P : Parameters} {D : Data P}
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (j : D.LiftIndex)
    {c : ∀ i : (D.descentPair ϑ j).ChosenIndex, (ResField ((D.descentPair ϑ j).chosenPlace i))[X]}
    (hc : c ∈ D.goodTupleFamilies) :
    IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t
      (D.descentPair ϑ j) c (D.levelPlaces ϑ) ϑ.tamePart := by
  classical
  have h_card : card (RowBasisIndex (D.n 0) D.m) = D.r := D.card_rowIndex
  have h_string : (D.descentPair ϑ j).rankDiff = D.t := by
    simp only [DescentPair.rankDiff, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel_left, h_card]
  refine isLiftSetting_of_levelGeneratorAllowedLabels (order := P.q₂ D.towerExp)
    D.levelPrime_prime D.piM_mul_star
    (fun w hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one (Equiv.refl (Σ k : Fin 2, D.ChosenPlace k)) (fun _ ↦ rfl)
    ϑ.toTameChar rfl Subtype.range_coe j rfl
    ⟨by simpa only [h_card] using D.r_odd, h_string.symm ▸ D.t_odd⟩ h_card h_string.le ?_
  intro k
  exact mem_goodTuples.1 (D.mem_goodTupleFamilies.1 hc k)

open GoodTwists.Selmer Fintype Polynomial in
/-- A standard main pair has the rank-one lift setting for any twist. -/
lemma New.Selmer.isLiftSetting_of_mainPair {P : Parameters} {D : Data P}
    (ϑ : ClassField.Twist D.E (D.M * D.N)) {pair : D.CriticalPair} {j : ℕ}
    (hp : pair.IsMainPair j) :
    IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t
      (pair.lValueData hp.hasLiftRank ϑ).descentPair (fun _ ↦ X - 1) (D.levelPlaces ϑ) ϑ.tamePart := by
  have h_fit : pair.HasLiftRank (Data.RankOneIndex pair.z) := hp.hasLiftRank
  have hz : pair.z ∈ Set.Ioc D.m D.r := hp.z_mem
  have h_size : 8 * D.m < P.q₁ D.towerExp * P.d := D.nat_lt_of_hasLogBound
  have h_order : j < P.q₂ D.towerExp := by
    exact (hp.j_mem.2.trans (by omega : D.m ≤ 8 * D.m)).trans_lt
      (h_size.trans_le (Nat.le_of_dvd (NeZero.pos _) P.q₁_mul_d_dvd_q₂))
  exact GoodTwists.Selmer.isLiftSetting_of_splitLevelDegreeOneLabels
    D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one D.piM_mul_star
    (fun w hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one (Equiv.refl _) (fun _ ↦ rfl) ϑ.toTameChar
    rfl Subtype.range_coe ⟨j, hp.j_mem⟩ h_order (congrArg (· * ϑ.tamePart) hp.tamePart_eq)
    (by grind [Fintype.card_unique]) (by grind [Fintype.card_unique]) (by grind [Fintype.card_unique])
