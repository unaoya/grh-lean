module

public import New.LowerBound.RegularFamily.TwistAtOnePrime

/-!
# Families of good twists
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open ProductFormula

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

open ClassField.Selmer CyclotomicTower.Selmer GoodTwists.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
  PadicHodge.Selmer ThetaLift.Selmer Space in
/-- At every prime and embedding, the members of the family satisfy the specified
local allowances for inverse ratios, projections to all lifts and main-pair pairings.
Construct a common twist for the two families of main summands at each prime and embedding,
then read off the projection and pairing estimates. Formerly `exists_mFoldTwist_hasDenominatorsLe`
gave the construction at one prime. -/
lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m),
      ThetaLift.Selmer.HasPrimewiseTwistBounds
        (Pair := fun j ↦ {pair : D.CriticalPair // pair.IsMainPair j})
        (pairRank := fun _ a ↦ ClassField.RankOneIndex a.1.z)
        {w | D.IsChosen w} D.t (4 * D.b) θ (fun ϑ j ↦ D.descentPair ϑ j)
        (fun _ _ ↦ D.e₀) (fun ϑ j ↦ (D.goodLift ϑ j).range)
        (fun ϑ _ a ↦ a.1.lValueData a.2.hasLiftRank ϑ)
        (fun ϑ _ a ↦ New.Data.CriticalPair.normalizedPairLift a.2.hasLiftRank ϑ)
        D.regularRatioLogBound D.regularProjectionLogBound D.mainPairProjectionPairingLogBound := by
  have h_twist (place : PrimePadicIso) :
      let p : ℕ := place.prime
      let ι : PadicIso p := ⟨place.iso⟩
      ∃ τ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m), p.Coprime τ.normQ ∧
        (∀ (j : D.LiftIndex) (pair : D.CriticalPair) (s : ℤˣ), pair.IsRamified →
          ‖ι.ιℓ (pair.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (D.regularRatioLogBound p)) ∧
        ∀ j : D.LiftIndex,
          let ϑ := τ.powTwist j
          ThetaLift.Selmer.HasProjectionAndPairingBounds
            (Pair := {pair : D.CriticalPair // pair.IsMainPair j})
            (pairRank := fun a ↦ ClassField.RankOneIndex a.1.z)
            ι.ιℓ (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
            (fun a ↦ a.1.lValueData a.2.hasLiftRank ϑ)
            (fun a ↦ CriticalPair.normalizedPairLift a.2.hasLiftRank ϑ)
            (D.regularProjectionLogBound p) (D.mainPairProjectionPairingLogBound p) := by
    intro p ι
    let : ThePrime p := ⟨⟩
    -- There are finitely many main summands: one for each `j` and each eigensystem of good forms on
    -- `W_m`, one for each main pair. The twisting theorem gives a twist for whose powers all of them
    -- have short Selmer groups, and these bound the denominators.
    have h_factors := NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective
    let level : LiftLevel D.E := ⟨D.levelPrime, {w | D.IsChosen w}⟩
    let ranks : LiftRankBounds := ⟨D.r, D.t, D.m, D.k⟩
    let weights : LiftWeightSchedule D.E := ⟨D.halfGap, D.liftWeight⟩
    have h_groupOrder : level.IsCommonInertiaOrder ranks.r D.chosenGroupOrder :=
      ⟨Nat.pos_of_ne_zero (NeZero.ne _), fun _ _ hd hd_le ↦
        GoodTwists.Selmer.levelPrime_pow_sub_one_dvd_residueLinearGroupOrder
          D.levelPrime_modEq_one h_factors (rank := D.r * D.t)
          ⟨hd, hd_le.trans (D.nat_le_of_hasLogBound : D.r ≤ D.r * D.t)⟩⟩
    have h_split := liftLevel_isSplit_of_generator D.levelPrime_modEq_one h_factors D.levelPrime_injective
    have h_order : HasLiftTameOrder level D.chiMLocal (P.q₂ D.towerExp) :=
      hasLiftTameOrder_of_orderOf_eq (P := P) (stage := D.towerExp)
        (fun _ hw ↦ FinPlace.orderOf_residueCharOnDivisors hw) D.dvd_levelPrime_sub_one
    have h_rank : ∃ a : ℕ, D.r = 3 ^ (a + 1) := ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩
    have h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m :=
      avoidsShortTamePowers_of_mul_lt D.nat_lt_of_hasLogBound
    let systems : Set (FinPlace D.E × ℕ → ℂ) :=
      {q | D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
    have : Finite systems := D.finite_setOf_inf_eigenPart_ne_bot _ _
    have h_summands (a : D.LiftIndex × systems) : ∃ T : GalRep p D.E D.RowIndex,
        GoodTwists.Selmer.IsConjSelfDualLiftTraceSummand (GoodTwists.Selmer.placesAbovePrimes D.E D.levelPrime)
          ⟨D.levelPrime, {w | D.IsChosen w}⟩ D.chosenGroupOrder
          ⟨D.r, D.t, D.m, D.k⟩ ⟨D.halfGap, D.liftWeight⟩ (D.descentPair ClassField.TameChar.one a.1) (fun w i ↦ a.2.val (w, i)) T := by
      classical
      let j := a.1
      set W : Space D.E D.RowIndex (D.signsW D.m) := D.spaceW D.m
      obtain ⟨z, ⟨hz_good, hz_eig⟩, hz_ne : z ≠ 0⟩ := (Submodule.ne_bot_iff _).1 a.2.prop
      have hκ := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
      set d := Exchange.regularParameterColumns D.paramW
      set κ := Exchange.regularParameterDetExp D.paramW
      let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair .one j
      let chosenDecEq : DecidableEq O.ChosenIndex := Classical.decEq _
      have h_fixed : (D.principalRep W).asAlgebraHom D.e₀ z = z :=
        (LinearMap.IsIdempotentElem.mem_range_iff
          (D.isCentralProj_e₀.1.map (D.principalRep W).asAlgebraHom)).1 hz_good
      refine exists_isMainSummand_of_principal_eigenform
        (O := O) (chosenDecEq := chosenDecEq) (level := level) (ranks := ranks) (weights := weights)
        (ω := D.chiMLocal) (order := P.q₂ D.towerExp) (groupOrder := D.chosenGroupOrder)
        (places := D.levelPlaces ClassField.TameChar.one) (κ := (d, κ))
        (C := D.goodTupleFamilies) (z := z) (b := fun w i ↦ a.2.val (w, i))
        ι W hκ hz_ne h_fixed (fun w i ↦ (D.mem_eigenPart _).1 hz_eig (w, i))
        (fun _ hc ↦ isLiftSetting_of_goodTupleFamilies (1 : ClassField.Twist D.E (D.M * D.N)) j hc)
        h_split h_order h_rank h_short h_groupOrder
        (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
        (parameter := fun v ↦ targetParameterAt D.k (D.weight v) D.halfGap)
        (j := j) (card_rowIndex D) (by simp [DescentPair.rankDiff, ranks]) D.t_odd (fun _ ↦ rfl)
        (targetParameterAt_eq_hcDiagram hκ)
        (fun v q ↦ targetParameterAt_eq D.k (D.weight v) D.halfGap q) ?_
        D.r_add_one D.k_add_t_add_one_le_halfGap
        (D.k_le_r.trans (Nat.le_of_add_right_le D.r_add_six_le_t))
        D.nat_le_of_hasLogBound D.k_pos D.k_le_r j.property ?_
        (fun _ ↦ D.nat_lt_of_hasLogBound)
      · intro i v
        simpa only [zero_add, Data.gap] using D.liftWeight_add 0 v i
      · exact (D.nat_le_of_hasLogBound : 2 * D.m * D.gap ≤ 2 * D.halfGap ^ 2)
    choose R hR using h_summands
    let R₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) : GalRep p D.E Unit :=
      mainSummandRep ι
        (pair.val.1.lValueData pair.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair 1
    have hR₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) :
      IsConjSelfDualLiftTraceSummand (placesAbovePrimes D.E D.levelPrime)
        ⟨D.levelPrime, {w | D.IsChosen w}⟩ D.chosenGroupOrder
        ⟨D.r, D.t, D.m, D.k⟩ ⟨D.halfGap, D.liftWeight⟩ (pair.val.1.lValueData pair.prop.hasLiftRank (1 : (ClassField.Twist D.E (D.M * D.N)))).descentPair 1
        (R₁ pair) := by
      obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := pair
      let O := (q.lValueData hq.hasLiftRank (1 : (ClassField.Twist D.E (D.M * D.N)))).descentPair
      have h_lift := isLiftSetting_of_mainPair (1 : ClassField.Twist D.E (D.M * D.N)) hq
      obtain ⟨h_card, hz_large⟩ : Fintype.card (New.Data.RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
        hq.hasLiftRank
      have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
        grind [q.le_negWeight v]
      have hzt : 2 * q.z - 1 ≤ D.t := by
        have ht : D.t = 5 * D.r := rfl
        have hzr := hq.z_mem.2
        omega
      refine mainSummandRep_one_spec (z := q.z) (j := j) (O := O) (level := level)
        (ranks := ranks) (weights := weights) ι h_lift
        h_split h_order h_rank h_short h_groupOrder
        (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
        (by omega) (by simp [DescentPair.rankDiff, h_card])
        hq.z_mem.2 hzt (Nat.le_of_add_right_le D.r_add_six_le_t) hq.j_mem.2
        (c := q.negWeight) (fun v ↦ by simp only [O, h_card, h_weight])
        hq.negWeight_le hq.le_negWeight (fun _ ↦ D.nat_lt_of_hasLogBound)
    let : PadicIso p := ι
    -- Apply the general theorem for the bad places and the tame generator at a chosen place `w₀`
    -- that is prime to `p`, with `ε = 2 ^ (-p)`.
    let w₀ := GoodTwists.Selmer.offPrimeChosenPlace D.levelPrime_modEq_one h_factors p
    have ⟨hw₀, hw₀ℓ, hq⟩ := GoodTwists.Selmer.offPrimeChosenPlace_spec D.levelPrime_modEq_one
      h_factors p (D.levelPrime_injective.ne (by decide))
    have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
    let ε := twistRamificationAllowance p
    have hε : 0 < ε := by unfold ε twistRamificationAllowance; positivity
    obtain ⟨τ, hτ⟩ := GoodTwists.Selmer.exists_mFoldTwist_for_two_families_at_splitLevel
      (s := D.towerExp) (modulus := D.M * D.N) (R₀ := R) (R₁ := R₁)
      (level := ⟨D.levelPrime, {w | D.IsChosen w}⟩)
      (allowed := {w | D.IsChosen w}) (pointUpper := D.t) (weightUpper := 4 * D.b)
      hm hε (fun a ↦ ⟨_, (hR a).left⟩) (fun b ↦ ⟨_, (hR₁ b).left⟩)
      (a := D.piMBar) (by simpa only [Nat.cast_mul] using D.piMBar_mul_star)
      D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one rfl D.t_odd.pos hw₀ hw₀ℓ
      (fun _ h ↦ mem_placesAbovePrimes_of_mem_factor D.levelPrime D.piM_mul_star h)
      hw₀ (New.Data.IsChosen.not_star (D := D) hw₀)
      (fun pair hz ↦ New.Data.CriticalPair.integralAlgebraicPart
        (show pair.HasLiftRank (Fin (2 * pair.z)) from ⟨Fintype.card_fin _, hz⟩))
      (fun pair hz ↦ ⟨_, New.Data.CriticalPair.integralAlgPartMultiplier_spec
        (show pair.HasLiftRank (Fin (2 * pair.z)) from ⟨Fintype.card_fin _, hz⟩)⟩)
      (fun _ _ ϑ ↦ by
        rw [New.Data.CriticalPair.integralAlgebraicPart, New.Data.CriticalPair.algPart]
        simp)
      (fun pair hz ϑ ↦ New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart
        (show pair.HasLiftRank (Fin (2 * pair.z)) from ⟨Fintype.card_fin _, hz⟩) ϑ)
      D.finite_isChosen (fun ϑ ↦ D.twistModulus ϑ 2)
      (fun ϑ ↦ New.Data.places_twistModulus (D := D) ϑ) (fun ϑ ϑ' hQ ↦ by
        rcases ϑ with ⟨Q, μ, h_star, h_coprime⟩
        rcases ϑ' with ⟨Q', μ', h_star', h_coprime'⟩
        change Q' = Q at hQ
        subst Q'
        rfl)
      (fun _ ↦ D.normQ_mul_M_pow_mem_modulus)
      (fun x ↦ D.card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl x)
      (fun i ↦ dvd_mul_of_dvd_left (by fin_cases i <;> simp [Data.M]) D.N)
      (placesDividing_union_subset_badPlaces p D.levelPrime D.N)
    have h_aux (j : D.LiftIndex) := (hτ j).1
    have h_selmer (j : D.LiftIndex) := (hτ j).2.1
    have h_selmer₁ (j : D.LiftIndex) := (hτ j).2.2.1
    have h_ratio (j : D.LiftIndex) (pair : D.CriticalPair) (s : ℤˣ) (hp : pair.IsRamified) :
        ‖ι.ιℓ (pair.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (D.regularRatioLogBound p) := by
      have h := (hτ j).2.2.2 pair s hp
      have hq' : w₀.q = D.levelPrime (offPrimeLevelIndex D.levelPrime p) := hq
      rw [hq'] at h
      exact h
    have h_coprime : p.Coprime τ.normQ :=
      GoodTwists.Selmer.coprime_normQ_of_powTwist_isAuxiliary τ
        ⟨1, le_rfl, D.nat_le_of_hasLogBound⟩ (h_aux _).1
    have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
      D.classAut_eq_bot_of_le_chosenLevel le_rfl
        (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
    let sel := twistedSelmerLengthBudget p D.f D.r D.chosenGroupOrder (twistRamificationAllowance p)
    let error := ribetErrorAtGroupVal D.t D.f
      (padicValNat p (oddClassLengthBoundingInteger D.t (P.algebraMap_mem_cycloField (s := D.towerExp))))
      (padicValNat p D.chosenGroupOrder) D.halfGap
    have h_inf : 4 ≤ D.f :=
      calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
        _ ≤ D.f := D.f_mem_Icc.1
    let windows : LiftJumpWindows D.E :=
      ⟨D.bPlaces, D.offWeight, D.natB, fun i ↦ i * D.gap + D.halfGap - 2 * D.t⟩
    have h_three_t : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
    have h_sq : 2 ≤ D.halfGap ^ 2 := by nlinarith [D.t_odd.pos]
    have h_weight (i : ℕ) (_hi : i ≤ D.m) (σ : D.E →+* ℂ) :
        D.liftWeight i (.mk σ) = windows.start i σ + 2 * D.t := by
      simp only [Data.liftWeight_eq, Data.weight_eq_ite, windows, LiftJumpWindows.start]
      split_ifs <;> omega
    have h_far (i : ℕ) (_hi : i ≤ D.m) (σ : D.E →+* ℂ) :
        D.halfGap / 2 + D.t < D.liftWeight i (.mk σ) := by
      have hw : D.halfGap ≤ D.liftWeight i (.mk σ) := by grind
      have ht := D.t_odd.pos
      omega
    have h_large (n : Fin 2) (i : ℕ) (hi : i ≤ D.m) (σ : D.E →+* ℂ) :
        windows.start i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
          D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
      dsimp only [windows, LiftJumpWindows.start]
      grw [Nat.sub_le, hi]
      split_ifs <;> exact D.nat_lt_of_hasLogBound
    have h_sizes (i : ℕ) (hi : i ≤ D.m) :
        CrystallineSizes (D.k * D.t) D.m D.halfGap windows.otherBase windows.highBase
          (windows.shift i) (D.halfGap ^ 2 + 1) (4 * D.t) :=
      crystallineSizes_of_shift_bound hi D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
        D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.lt_of_hasLogBound
        D.nat_lt_of_hasLogBound D.nat_le_of_hasLogBound
    refine ⟨τ, h_coprime, h_ratio, fun j ↦ ?_⟩
    let ϑ := τ.powTwist j
    refine HasProjectionAndPairingBounds.of_lift_summands
      (F := D.E) (p := p) (ι := ι)
      (Pair := {pair : D.CriticalPair // pair.IsMainPair j})
      (pairRank := fun a ↦ ClassField.RankOneIndex a.val.z)
      (O := D.descentPair ϑ j) (e₀ := D.e₀) (Z := (D.goodLift ϑ j).range)
      (pairData := fun a ↦ a.val.lValueData a.prop.hasLiftRank ϑ)
      (liftVector := fun a ↦ CriticalPair.normalizedPairLift a.prop.hasLiftRank ϑ)
      (level := level) (ranks := ranks) (weights := weights) (ω := D.chiMLocal)
      (groupOrder := D.chosenGroupOrder) (ram := twistRamificationAllowance p)
      (chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (sel := sel) ϑ (D.levelPlaces ϑ).apart
      h_split h_groupOrder (fun _ h ↦ D.chiMLocal_eq_one_of_not_isChosen h)
      (placesDividing_union_subset_badPlaces p D.levelPrime D.N)
      (fun T hT ↦ GoodTwists.Selmer.card_le_of_subset_placesAbovePrimes
        D.levelPrime_modEq_one h_factors (T := T) hT) (h_aux j) ENNReal.coe_ne_top
      windows h_weight h_far ?_ (primary := D.M) (NeZero.ne _) ?_ ?_ h_large
      D.t_odd.pos D.k_pos h_three_t h_sq D.nat_le_of_hasLogBound h_sizes
      (P.algebraMap_mem_cycloField (s := D.towerExp))
      D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.nat_lt_of_hasLogBound ?_ h_inf
      (oddClassLengthBoundingInteger_ne_zero D.t (P.algebraMap_mem_cycloField (s := D.towerExp)))
      (GoodTwists.Selmer.eventually_length_shaOdd_le (lengthBound := D.t) p
        (P.algebraMap_mem_cycloField (s := D.towerExp)))
      (O₀ := D.descentPair ClassField.TameChar.one j)
      (occurs := fun q ↦ q ∈ systems)
      (pairRef := fun a ↦ (a.val.lValueData a.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair)
      (R := fun a ↦ R₁ ⟨(a.val, j), a.prop⟩)
      (bound := projectionDenominatorValuationBound D p)
      ?_ (range_goodLift_le_span_hasLiftHeckePolynomial j ϑ)
      (fun q hq ↦ ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer j (j, ⟨q, hq⟩)⟩)
      ?_ (fun a ↦ New.Selmer.isLiftSetting_of_mainPair ϑ a.prop)
      (fun a ↦ hR₁ ⟨(a.val, j), a.prop⟩) (fun a ↦ h_selmer₁ j ⟨(a.val, j), a.prop⟩)
      (fun a ↦ span_normalizedPairLift_eq_span_pairLift a.prop.hasLiftRank ϑ.toTameChar)
      (fun _ ↦ h_free) ?_ ?_ ?_ ?_ ?_
    · intro Γ _ _ _ e h_group
      exact eventually_exists_lettersReadThick_of_cyclotomicPlaces h_group D.sparse D.placeClass_of_mem_bPlaces
        (by simpa [NumberField.Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
          (D.nat_le_of_hasLogBound : 2 * D.f ≤ D.halfGap))
        D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
    · intro i
      fin_cases i <;> simp [level, Data.M]
    · intro Γ _ _ _ e h_group i hi g
      exact mem_range_of_modEq_one h_group (hi.symm ▸ D.levelPrime_modEq_one i) g
    · intro i d hd
      exact GoodTwists.Selmer.levelPrime_pow_sub_one_dvd_residueLinearGroupOrder
        D.levelPrime_modEq_one h_factors (rank := D.r * D.t)
        ⟨hd.1, (Nat.le_of_lt hd.2).trans D.nat_le_of_hasLogBound⟩
    · have h_one : (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).toAutChar = 1 := rfl
      simp [descentPair, ThetaLift.liftChar_eq, h_one]
    · intro a
      simp [ClassField.toAutChar_one_and_toTwist_one_and_Q_one
        (E := D.E) (levelModulus := D.M * D.N) (m := D.m)]
    · exact le_rfl
    · intro a
      have h_level : (a.val.lValueData a.prop.hasLiftRank ϑ).chosenLevel = D.chosenLevel := rfl
      rw [h_level, Data.mainPairProjectionPairingLogBound, GoodTwists.Selmer.projectionPairingLogAtPrime_eq_add]
    · intro i k _ _ _ _ Q e U v d hd
      have hc := hd.type_spec.2.1
      rw [hc.toLevelPlaces_eq]
      exact D.card_GL_dvd_chosenGroupOrder (hc.rank_le.left.trans D.nat_le_of_hasLogBound)
    · intro i k _ _ _ _ Q e U v d hd K hK g
      have h_card : Fintype.card k ≤ 2 * D.n D.m :=
        hd.type_spec.2.1.card_target_le_add_rank_bounds.trans (by
          grind [Data.n_apply, mul_le_mul_left D.ten_thousand_le_m D.t])
      exact D.card_classAut_dvd_chosenGroupOrder h_card hK g
    · dsimp only
      intro i k _ _ _ _ Q e U v d hd
      have hc := hd.type_spec.2.1
      exact liftValuationBound_add_stabilizer_le hc.odd.1.pos hc.rank_le.2 le_rfl le_rfl
        (localDefectBound D p) error (padicValNat p D.chosenGroupOrder)
  choose θ h_coprime h_ratio h_denominators using h_twist
  exact ⟨θ,
    { coprime := h_coprime
      norm_inv_ratio_le := h_ratio
      hasDenominatorsLe j ι := h_denominators ι j }⟩
