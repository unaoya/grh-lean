module

public import New.LowerBound.AuxiliaryFormSpanning
public import New.LowerBound.ChainVolumeBounds
public import New.LowerBound.RegularFamily
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.ChainDeterminants.TargetLatticeVolume
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.ThetaLift.LowerRow.RowChainLift
public import NumberTheory.ProductFormula.ProductFormula
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Theorem C: normalized volumes of the lift chain

The chain reciprocal is formed from the comparison operators and a vacuum point
that are shared across the finite places. Auxiliary forms span the target and
their lifts satisfy the integrality and size bounds for the normalized first-path
scalar. The main inequality applies these bounds to a completed basis.

## Relation to the literature

Source: undetermined. The bounds use the normalized Rallis determinants and
the first-path period formula.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil
open New.Rows

@[expose] public section

namespace ThetaLift

open AutChar Finset Real SchurModule

/-- The inverse squared norm of a scalar with the turn-ratio product formula
is bounded by the sum of the pointwise inverse-ratio bounds.
Formerly `New.Data.norm_padic_inv_sq_le_of_norm_eq_turnRatio` supplied standard lift data. -/
lemma norm_padic_inv_sq_le_of_turnRatio_product
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m t halfGap : ℕ}
    {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ allowed, ω w = 1)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_cap : ∀ i < m, ∀ j < m, ∀ v,
      ((liftWeightAt (κ v) halfGap (j + 1) + liftWeightAt (κ v) halfGap (i + 1) : ℕ) : ℝ) ≤
        weightUpper)
    (h_ramified : ∀ a : ℕ, 0 < a → a ≤ 2 * m →
      ∀ w, (ω ^ (a : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    {γ : MFoldTwist E levelModulus m → ℂ} {k : ℤ}
    (hγ_norm : ∀ ϑ, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) *
      ∏ i ∈ range m, ∏ j ∈ range m, turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ)
    {θ : PrimePadicIso → MFoldTwist E levelModulus m} {ratioBound : ℕ → ℝ}
    (hθ : ClassField.HasCoprimeModuliAndInverseRatioBounds allowed t weightUpper θ ratioBound)
    (ι : PrimePadicIso) :
    ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ exp (2 * (m * m * (t * ratioBound ι.prime))) := by
  have h_point (ij : ℕ × ℕ) (hij : ij ∈ range m ×ˢ range m) (z : ℕ) (hz : z ∈ Icc 1 t) :
      ‖ι.iso (((untwistedLiftChar χ₀ χ (2 * halfGap) (ij.1 + 1) *
        untwistedLiftChar χ₀ χ (2 * halfGap) (ij.2 + 1)).lValueNormRatio
        ((θ ι).toAutChar ^ (ij.2 + 1)) allowed (θ ι).Q z : ℂ)⁻¹)‖ ≤
        exp (ratioBound ι.prime) := by
    have hi := mem_range.1 (mem_product.1 hij).1
    have hj := mem_range.1 (mem_product.1 hij).2
    let j : ↥(Set.Icc 1 m) := ⟨ij.2 + 1, by omega, by omega⟩
    let p := squarePair halfGap t ij.1 ij.2 allowed weightUpper h₀ hχ hOff ht h_half
      (h_cap ij.1 hi ij.2 hj)
    have h_ram : p.IsRamified := by
      simpa only [ClassField.CriticalPair.IsRamified, p, squarePair, Nat.cast_add, Nat.cast_one] using
        h_ramified (ij.1 + 1 + (ij.2 + 1)) (by omega) (by omega)
    have hz' : z ∈ Set.Icc 1 p.z := mem_Icc.1 hz
    have h_char : p.character =
        untwistedLiftChar χ₀ χ (2 * halfGap) (ij.1 + 1) *
          untwistedLiftChar χ₀ χ (2 * halfGap) (ij.2 + 1) := rfl
    have h_ratio := p.lowerPoint_ratio_powTwist_one (θ ι) j hz'
    rw [h_char] at h_ratio
    rw [← h_ratio]
    exact hθ.norm_inv_ratio_le ι j (p.lowerPoint z) 1 h_ram
  have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι
    (range m ×ˢ range m) (θ ι).toAutChar
    (fun ij ↦ untwistedLiftChar χ₀ χ (2 * halfGap) (ij.1 + 1) *
      untwistedLiftChar χ₀ χ (2 * halfGap) (ij.2 + 1))
    allowed (θ ι).Q (fun ij ↦ ij.2 + 1) (fun _ ↦ t) k
    (fun _ _ ↦ ratioBound ι.prime) (hθ.coprime ι) h_point
  have hγ_inv : ‖ι.iso (‖γ (θ ι)‖ : ℂ)⁻¹‖ ≤ exp (m * m * (t * ratioBound ι.prime)) := by
    simpa only [hγ_norm, turnRatio, ClassField.TameChar.pow_toAutChar, ClassField.TameChar.pow_Q,
      ClassField.MFoldTwist.toAutChar, ClassField.Twist.toAutChar,
      ClassField.TameChar.normQ, prod_product, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_product, card_range, Nat.cast_mul] using h
  rw [← inv_pow, map_pow, norm_pow]
  calc
    _ ≤ exp (m * m * (t * ratioBound ι.prime)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hγ_inv 2
    _ = _ := by rw [← exp_nat_mul]; norm_num

/-- A weight-zero character whose tame part is nontrivial at every allowed
place gives a ramified critical pair with an empty row. -/
lemma emptyRowPair_hasEmptyRow_and_isRamified
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_allowed : allowed.Finite) (h_bound : (pointUpper : ℝ) ≤ weightUpper)
    (n : Type) [Fintype n] (h_four : 4 ≤ Fintype.card n) (h_card : Fintype.card n ≤ pointUpper)
    (h_even : 2 ∣ Fintype.card n) (χ : tameChars h_allowed.toFinset)
    (h_ramified : ∀ w ∈ allowed, χ.val.2 w ≠ 1) :
    let p := emptyRowPair h_allowed h_bound n h_four h_card χ
    p.HasEmptyRow n ∧ p.IsRamified := by
  intro p
  obtain ⟨⟨_, h_tame⟩, h_empty⟩ :=
    emptyRowPair_spec h_allowed h_bound n h_four h_card h_even χ
  refine ⟨h_empty, fun w ↦ ⟨?_, ?_⟩⟩
  · exact fun hw ↦ of_not_not fun hw_off ↦ hw (p.tamePart_eq_one w hw_off)
  · have hp_tame : p.tamePart = χ.val.2 := h_tame
    rw [hp_tame]
    exact h_ramified w

/-- A weight-zero character with tame support exactly the allowed set
gives an empty-row critical pair ramified at precisely those places.
Formerly `New.Data.exists_normalizedChainVolume_at_goodTwists` assembled this
pair using the standard character and the chosen places. -/
lemma emptyRowPair_hasEmptyRow_and_isRamified_of_support
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_allowed : allowed.Finite) (h_bound : (pointUpper : ℝ) ≤ weightUpper)
    (n : Type) [Fintype n] (h_four : 4 ≤ Fintype.card n) (h_card : Fintype.card n ≤ pointUpper)
    (h_even : 2 ∣ Fintype.card n)
    {χ : AutChar E} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_weight : χ.HasWeight 0 ω) (h_support : ∀ w, ω w ≠ 1 ↔ w ∈ allowed) :
    let χ₀ : tameChars h_allowed.toFinset :=
      ⟨(χ, ω), h_weight, fun w hw ↦ not_ne_iff.mp fun h ↦ hw (h_allowed.mem_toFinset.2 ((h_support w).1 h))⟩
    let p := emptyRowPair h_allowed h_bound n h_four h_card χ₀
    p.HasEmptyRow n ∧ p.IsRamified := by
  intro χ₀ p
  exact emptyRowPair_hasEmptyRow_and_isRamified h_allowed h_bound n h_four h_card h_even χ₀
    (fun w hw ↦ (h_support w).2 hw)

open Finset Real in
/-- Sum the inverse squared auxiliary-scalar bounds using the geometric
ramification allowance and the product of the residue group orders.
Formerly `New.Data.sum_auxiliaryScalarInverseLocalLogBound_le` used the standard level. -/
lemma sum_auxiliaryScalarInverseLocalLogBound_le_of_level
    {P : Parameters} {s rank : ℕ} {a : NumberField.RingOfIntegers (P.E s)}
    {q : Fin 2 → ℕ}
    (h_prime : ∀ i, Nat.Prime (q i)) (h_injective : Function.Injective q)
    (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ s * P.d])
    (h_product : a * star a = (q 0 * q 1 : ℕ))
    (h_rank : 1 ≤ rank) {coefficient budget : ℝ} (h_coeff : 8 ≤ coefficient)
    (h_budget : coefficient * log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) + 2 ≤
      budget)
    (m t : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 * ((m : ℝ) * m * (t * GoodTwists.Selmer.inverseRatioLogAtPrime p q ((1 / 2) ^ p))) ≤
      auxiliaryScalarInverseNormSqLogBound m t budget := by
  have h_ratio := (GoodTwists.Selmer.sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    h_prime h_injective h_split h_product h_rank h_coeff T hT).trans h_budget
  simp only [auxiliaryScalarInverseNormSqLogBound, ← mul_sum]
  gcongr

end ThetaLift

namespace New.Data

open AutChar Finset Module Real Submodule LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- The primewise bound for the inverse squared norm of the first path scalar. -/
noncomputable def auxiliaryScalarInverseLocalLogBound (D : Data P) (p : ℕ) : ℝ :=
  2 * (D.m * D.m * (D.t * D.regularRatioLogBound p))

/-- Sum the primewise allowances for the inverse auxiliary scalar. -/
lemma sum_auxiliaryScalarInverseLocalLogBound_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, auxiliaryScalarInverseLocalLogBound D p ≤ ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁ := by
  have h_coeff : (8 : ℝ) ≤ (4 * D.f + 3) * D.r := by
    exact_mod_cast (D.nat_le_of_hasLogBound : 8 ≤ (4 * D.f + 3) * D.r)
  have h_budget : ((4 * D.f + 3 : ℝ) * D.r) * log D.chosenGroupOrder + 2 ≤ D.x₁ :=
    D.le_of_hasLogBound
  exact ThetaLift.sum_auxiliaryScalarInverseLocalLogBound_le_of_level
    D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one D.piM_mul_star
    (rank := D.r * D.t) D.nat_le_of_hasLogBound h_coeff h_budget D.m D.t T hT

open scoped ComplexOrder in
/-- The normalized reciprocal is obtained from the same comparison data at
every twist. Its archimedean and finite estimates use the chain log bounds. -/
theorem exists_normalizedChainVolume_at_goodTwists
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    {θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m)}
    (hθ : ThetaLift.Selmer.HasPrimewiseTwistBounds
      (Pair := fun j ↦ {pair : D.CriticalPair // pair.IsMainPair j})
      (pairRank := fun _ a ↦ ClassField.RankOneIndex a.1.z)
      {w | D.IsChosen w} D.t (4 * D.b) θ (fun ϑ j ↦ D.descentPair ϑ j)
      (fun _ _ ↦ D.e₀) (fun ϑ j ↦ (D.goodLift ϑ j).range)
      (fun ϑ _ a ↦ a.1.lValueData a.2.hasLiftRank ϑ)
      (fun ϑ _ a ↦ New.Data.CriticalPair.normalizedPairLift a.2.hasLiftRank ϑ)
      D.regularRatioLogBound D.regularProjectionLogBound D.mainPairProjectionPairingLogBound) :
    ∃ F : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ℂ,
      (∀ ϑ, F ϑ * D.targetLattice.volume ϑ = F 1 * D.targetLattice.volume 1) ∧
      F 1 ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp (ThetaLift.chainReciprocalArchLogBound D.m D.targetDim
          (3 * (D.f * D.m * D.b * D.logB ^ 2))
          (D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
            2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))))) ∧
      ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (θ ι).normQ ∧
        ‖ι.iso (F (θ ι))‖ ≤ exp (ThetaLift.chainReciprocalLocalLogBound D.targetDim D.m D.t (D.regularRatioLogBound ι.prime)
          (ThetaLift.liftReciprocalLocalLogBound D.targetDim D.r D.k D.m
            (D.regularProjectionLogBound ι.prime) (D.mainPairProjectionPairingLogBound ι.prime)
            (D.regularRatioLogBound ι.prime) ((ThetaFunction.localPrimeSumTotal P.d ι.prime (fun e ↦ D.placeOfInt (-ι.prime ^ e)) D.weight) * log ι.prime))) := by
  -- Use the same bases, gluing lattices and vacuum point for all finite places.
  obtain ⟨bases, h_bases⟩ := UnitaryGroups.Space.exists_shortBasisFamily
    (UnitaryGroups.principalLevel (Exchange.FlatIndex D.m) (D.piM ^ 2))
    P.conductor_mem_differentIdeal
  have h_gluing (j : D.LiftIndex) :
      ∃ L : GluingLattices j, ∀ s, (splittingV j 1).IsGlued s (L s) := exists_gluingLattices j
  choose L hL using h_gluing
  let U (j : D.LiftIndex) (ϑ : (ClassField.Twist D.E (D.M * D.N))) :=
    (D.descentPair ϑ j).comparisonOperator (glue (bases := bases) j ϑ (L j))
      D.chosenGroupOrder (hookNumberMinus j)
  have h_source (j : D.LiftIndex) : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0 :=
    (D.targetDim_eq_finrank_goodForm_spaceW j).symm.trans_ne h_target
  have h_comparison (j : D.LiftIndex) :=
    comparisonOp_pairing_and_isOrthogonalToFalseLifts (D := D) bases j (h_source j) (L j) (hL j)
  have h_norm (j : D.LiftIndex) (σ : ℂ ≃+* ℂ) (z : (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j).range) :
      (U j 1 z).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * z.1.normSqAt σ :=
    normSqAt_comparisonOp_le (D := D) bases h_bases j (L j) z σ
  have h_integral (ι : PrimePadicIso) (j : D.LiftIndex) :
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range, (z : (D.descentPair ϑ j).FormV) ∈ IntegralForm ι.place →
        U j ϑ z ∈ IntegralForm ι.place := by
    intro ϑ z hz
    exact comparisonOp_mem_integralForm (D := D) bases h_bases (j := j) (ϑ := ϑ)
      (L j) (hL j) ι.place (hθ.coprime ι) hz
  obtain ⟨y₀, hy₀⟩ := Parameters.exists_intVacuum_ne_zero (V := ThetaFunction.V₁₂ P D.towerExp)
  have h_four_le : Fintype.card (Fin 4) ≤ D.t :=
    (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  have h_support (w : FinPlace D.E) : D.chiMLocal w ≠ 1 ↔ D.IsChosen w := by
    have hm := D.ten_thousand_le_m
    simpa only [zpow_one] using D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega) w
  obtain ⟨hq₂, hq₂_ram⟩ := ThetaLift.emptyRowPair_hasEmptyRow_and_isRamified_of_support
    (pointUpper := D.t) (weightUpper := 4 * D.b)
    D.finite_isChosen D.le_of_hasLogBound (Fin 4) (by simp) h_four_le (by simp)
    D.chiM_hasWeight h_support
  let chainExponent := ThetaLift.chainModulusExponent D.m D.t (ThetaLift.lastLevelIndexExponent D.RowIndex (Fin D.t) D.m)
  let F := chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U
  have hF := chainVolumeReciprocalAtVacuumPoint_mul_volume_of_target_ne_zero D hq₂ y₀
    (U := U) h_target (fun j ↦ (h_comparison j).1.1) (fun j ↦ (h_comparison j).1.2.2)
  have hF_ne : F 1 ≠ 0 :=
    chainVolumeReciprocalAtVacuumPoint_one_ne_zero hq₂ y₀ chainExponent
      (U := U) hy₀ (fun j ↦ (h_comparison j).1.2.1)
  have hF_arch (σ : ℂ ≃+* ℂ) :=
    norm_map_chainVolumeReciprocalAtVacuumPoint_one_le hq₂ y₀ chainExponent (U := U) hy₀ σ
      (fun j ↦ (h_comparison j).2 1) (fun j ↦ h_norm j σ)
  refine ⟨F, hF, hF_ne, hF_arch, fun ι ↦ ?_⟩
  exact norm_padic_chainVolumeReciprocalAtVacuumPoint_le hq₂ y₀ chainExponent (U := U) hy₀ hq₂_ram hθ ι
    (fun j ↦ (h_comparison j).2 ((θ ι).powTwist j)) (h_integral ι)

/-! ## Standard data -/

/-- Bound the inverse squared modulus of a first-path scalar ratio by its
turn ratios at a twist of coprime modulus. -/
lemma norm_padic_inv_sq_le_of_norm_eq_turnRatio
    {γ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ℂ} {k : ℤ}
    (hγ_norm : ∀ ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m), ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) *
      ∏ i ∈ range D.m, ∏ j ∈ range D.m, ThetaLift.turnRatio D.chiZero D.chiM D.gap {w | w.Divides D.piM} D.t i j ϑ)
    {θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m)}
    (hθ : ClassField.HasCoprimeModuliAndInverseRatioBounds
      {w | D.IsChosen w} D.t (4 * D.b) θ D.regularRatioLogBound) (ι : PrimePadicIso) :
    ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ exp (auxiliaryScalarInverseLocalLogBound D ι.prime) := by
  refine ThetaLift.norm_padic_inv_sq_le_of_turnRatio_product (κ := D.weight)
    D.chiZero_hasWeight D.chiM_hasWeight (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
    (by have := D.r_add_six_le_t; omega) (by have := D.k_add_t_add_one_le_halfGap; omega)
    ?_ (fun a ha hle ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (a : ℤ) (by exact_mod_cast ha.ne') (by simpa using (show a ≤ 8 * D.m by omega)))
    hγ_norm hθ ι
  intro i hi j hj v
  push_cast
  change (D.liftWeight (j + 1) v : ℝ) + D.liftWeight (i + 1) v ≤ _
  linarith [D.liftWeight_le_two_mul_b (j := i + 1) (by omega) v,
    D.liftWeight_le_two_mul_b (j := j + 1) (by omega) v]

/-- The normalized first-path scalar gives a spanning set of auxiliary forms.
Its inverse squared modulus is bounded at each of the supplied good twists. -/
theorem exists_spanningAuxiliaryForms_at_goodTwists
    {θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m)}
    (hθ : ClassField.HasCoprimeModuliAndInverseRatioBounds
      {w | D.IsChosen w} D.t (4 * D.b) θ D.regularRatioLogBound) :
    ∃ γ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ℂ,
      (∀ ϑ, γ ϑ ≠ 0) ∧
      span ℂ {z : D.TargetForm | ThetaLift.HasAuxiliaryLiftBounds
        (fun ϑ ↦ D.Θ ϑ) 1 γ (fun ι ϑ ↦ Nat.Coprime ι.prime ϑ.normQ)
        (fun _ ↦ exp (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b)) z} = ⊤ ∧
      ∀ ι : PrimePadicIso, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤
        exp (auxiliaryScalarInverseLocalLogBound D ι.prime) := by
  obtain ⟨scalar, ⟨e, h_modulus⟩, β, h_transfer⟩ := D.exists_firstPathPeriodTransfer
  obtain ⟨hγ_ne, -, hγ_norm, h_span⟩ :=
    span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer h_modulus h_transfer
  exact ⟨ThetaLift.firstPathScalarRatio scalar, hγ_ne, h_span,
    norm_padic_inv_sq_le_of_norm_eq_turnRatio (k := e) hγ_norm hθ⟩

end New.Data
