module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.RegularFamily.ProjectionForLifts
public import New.LowerBound.RegularFamily.MainSummands
public import New.LowerBound.RegularFamily.Twisting.TwistingTheorem
public import New.ThetaLift.PairLifts.CentralAction
public import New.LowerBound.RegularFamily.LocalExponents

/-!
# Families of good twists

| Symbol | Meaning |
| --- | --- |
| `p`, `ι` | Coefficient prime and the embedding of `ℂ` into `PadicAlgCl p`. |
| `v`, `w₀` | A finite place and the chosen finite place above a level prime distinct from `p`. |
| `σ` | An embedding into `ℂ`, with infinite place `InfinitePlace.mk σ`. |
| `τ`, `ϑ`, `j` | A multi-fold twist, its `j`-th power, and the lift index. |
| `O`, `O.columnCount` | A descent pair and its column counts for the Harish–Chandra weights. |
| `ranks.t`, `weights.halfGap` | The bound on the rank difference and half the step between successive lift weights. |
| `windows` | Two base weights with a common shift at each lift index, giving the starts of the far jump windows. |
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open ProductFormula

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- The regular twist bounds control the inverse ratios, lift projections and main-pair
pairings at every prime and embedding for the standard lift data. -/
abbrev New.Data.HasRegularTwistBounds {P : Parameters} (D : Data P)
    (θ : PrimePadicIso → ClassField.MFoldTwist D.E (D.M * D.N) D.m) : Prop :=
  ThetaLift.Selmer.HasPrimewiseTwistBounds
    (Pair := fun j ↦ {pair : D.CriticalPair // pair.IsMainPair j})
    (pairRank := fun _ a ↦ ClassField.RankOneIndex a.1.z)
    {w | D.IsChosen w} D.t (4 * D.b) θ (fun ϑ j ↦ D.descentPair ϑ j)
    (fun _ _ ↦ D.e₀) (fun ϑ j ↦ (D.goodLift ϑ j).range)
    (fun ϑ _ a ↦ a.1.lValueData a.2.hasLiftRank ϑ)
    (fun ϑ _ a ↦ New.Data.CriticalPair.normalizedPairLift a.2.hasLiftRank ϑ)
    D.regularRatioLogBound D.regularProjectionLogBound D.mainPairProjectionPairingLogBound

open ClassField.Selmer CyclotomicTower.Selmer GoodTwists.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
  PadicHodge.Selmer ThetaLift.Selmer Space in
/-- There is a family `θ` satisfying `D.HasRegularTwistBounds θ`.
At each prime and embedding, the twist bounds the Selmer lengths of the two families of main
summands, giving the bounds for inverse ratios, lift projections and main-pair pairings. -/
lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m),
      D.HasRegularTwistBounds θ := by
  refine ThetaLift.Selmer.HasPrimewiseTwistBounds.exists_iff_pointwise.mpr ?_
  · intro place
    let p : ℕ := place.prime
    let ι : PadicIso p := ⟨place.iso⟩
    let : ThePrime p := ⟨⟩
    -- There are finitely many main summands: one for each `j` and each eigensystem of good forms on
    -- `W_m`, one for each main pair. The twisting theorem gives a twist for whose powers all of them
    -- have short Selmer groups, and these bound the denominators.
    have h_factors := NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective
    let level : LiftLevel D.E := ⟨D.levelPrime, {w | D.IsChosen w}⟩
    let ranks : LiftRankBounds := ⟨D.r, D.t, D.m, D.k⟩
    let weights : LiftWeightSchedule D.E := ⟨D.halfGap, D.liftWeight⟩
    have h_rank_le_groupRank : D.r ≤ D.r * D.t := D.nat_le_of_hasLogBound
    have h_projectionOrder : level.IsCommonInertiaOrder (max ranks.r (ranks.t - 1)) D.chosenGroupOrder :=
      liftLevel_commonInertiaOrder_of_generator D.levelPrime_modEq_one h_factors
        (max_le h_rank_le_groupRank ((Nat.sub_le D.t 1).trans D.nat_le_of_hasLogBound))
    have h_groupOrder : level.IsCommonInertiaOrder ranks.r D.chosenGroupOrder :=
      h_projectionOrder.of_le (le_max_left _ _)
    have h_split := liftLevel_isSplit_of_generator D.levelPrime_modEq_one h_factors D.levelPrime_injective
    have h_order : HasLiftTameOrder level D.chiMLocal (P.q₂ D.towerExp) :=
      hasLiftTameOrder_of_orderOf_eq (P := P) (stage := D.towerExp)
        (fun _ hw ↦ FinPlace.orderOf_residueCharOnDivisors hw) D.dvd_levelPrime_sub_one
    have h_mainLevel : level.HasMainSummandLevel ranks D.chiMLocal (P.q₂ D.towerExp)
        D.chosenGroupOrder :=
      ⟨h_split, h_order, h_groupOrder, fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw⟩
    have h_rank : ∃ a : ℕ, D.r = 3 ^ (a + 1) := ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩
    have h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m :=
      avoidsShortTamePowers_of_mul_lt D.nat_lt_of_hasLogBound
    let systems : Set (FinPlace D.E × ℕ → ℂ) :=
      {q | D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
    have : Finite systems :=
      AutomorphicForm.finite_setOf_inf_iInf_eigenspace_ne_bot
        (fun x ↦ (heckeOperatorAtChosenLevel
          (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.paramW x).val (D.spaceW D.m))
        (D.GoodForm (D.spaceW D.m))
    have h_summands (a : D.LiftIndex × systems) : ∃ T : GalRep p D.E D.RowIndex,
        IsConjSelfDualLiftTraceSummand level.placesAboveLevel level D.chosenGroupOrder ranks weights
          (D.descentPair ClassField.TameChar.one a.1) (fun w i ↦ a.2.val (w, i)) T := by
      classical
      let j := a.1
      set W : Space D.E D.RowIndex (D.signsW D.m) := D.spaceW D.m
      have hκ := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
      set d := Exchange.regularParameterColumns D.paramW
      set κ := Exchange.regularParameterDetExp D.paramW
      let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair .one j
      let chosenDecEq : DecidableEq O.ChosenIndex := Classical.decEq _
      refine exists_isMainSummand_of_principal_eigenform
        (O := O) (chosenDecEq := chosenDecEq) (level := level) (ranks := ranks) (weights := weights)
        (ω := D.chiMLocal) (order := P.q₂ D.towerExp) (groupOrder := D.chosenGroupOrder)
        (places := D.levelPlaces ClassField.TameChar.one) (κ := (d, κ))
        (C := D.goodTupleFamilies) (b := fun w i ↦ a.2.val (w, i))
        ι W hκ a.2.prop
        (fun _ hc ↦ isLiftSetting_of_goodTupleFamilies (1 : ClassField.Twist D.E (D.M * D.N)) j hc)
        h_mainLevel h_rank h_short ?_
      refine isMainSummandWeights_of_numberedPiecewiseHCParam
        (parameter := fun v ↦ targetParameterAt D.k (D.weight v) D.halfGap) (j := j)
        D.basisNumber hκ D.targetParameter_strictAnti
        (by simp [DescentPair.rankDiff, ranks]) D.t_odd (fun _ ↦ rfl)
        (fun v q ↦ targetParameterAt_eq D.k (D.weight v) D.halfGap q) ?_
        D.r_add_one D.k_add_t_add_one_le_halfGap
        (D.k_le_r.trans (Nat.le_of_add_right_le D.r_add_six_le_t))
        D.k_pos j.property ?_
        (fun _ ↦ D.nat_lt_of_hasLogBound)
      · intro i v
        simpa only [zero_add, Data.gap] using D.liftWeight_add 0 v i
      · exact (D.nat_le_of_hasLogBound : 2 * D.m * D.gap ≤ 2 * D.halfGap ^ 2)
    choose R hR using h_summands
    let R₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) : GalRep p D.E Unit :=
      mainSummandRep ι
        (pair.val.1.lValueData pair.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair 1
    have h_room : 2 * ranks.r ≤ ranks.t + 1 := by
      change 2 * D.r ≤ D.t + 1
      have ht : D.t = 5 * D.r := rfl
      omega
    have hR₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) :=
      mainSummandRep_one_spec_of_mainPair (modulus := D.M * D.N) (j := pair.val.2.val)
        (ranks := ranks) (weights := weights) ι (D.levelPlaces ClassField.TameChar.one) pair.prop
        (isLiftSetting_of_mainPair (1 : ClassField.Twist D.E (D.M * D.N)) pair.prop)
        h_mainLevel h_rank h_short h_room (fun v ↦
          (D.nat_lt_of_hasLogBound : 2 * D.halfGap ^ 2 + D.t < D.liftWeight pair.val.2 v))
    let : PadicIso p := ι
    have h_small {k : ℕ} (hk : k ≤ 2 * D.n D.m) : (2 * k) ^ 2 < D.levelPrime 0 := by
      have hk' : k ≤ 4 * D.n D.m := hk.trans (by omega)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk') 2).trans_lt D.nat_lt_of_hasLogBound
    have h_stab {k : Type} [Fintype k] [DecidableEq k] (hk : Fintype.card k ≤ 2 * D.n D.m)
        {K : Subgroup (Gf D.E k)} (hK : K ≤ stdLevel D.E k) (g : Gf D.E k) :
        Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder :=
      AutomorphicForm.card_classAut_dvd_residueLinearGroupOrder_of_twoPrimeDivisors D.levelPrime 0
        (D.levelPrime_modEq_one 0) (h_factors 0) (h_small hk) (hk.trans D.nat_le_of_hasLogBound) hK g
    have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
      AutomorphicForm.classAut_eq_bot_of_le_levelOf_twoPrimeDivisors D.levelPrime 0
        (D.levelPrime_modEq_one 0) (h_factors 0)
        (h_small (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)) le_rfl
    let H (pair : D.CriticalPair) (hz : 2 ≤ pair.z) : pair.HasLiftRank (Fin (2 * pair.z)) :=
      ⟨Fintype.card_fin _, hz⟩
    have h_measures (pair : D.CriticalPair) (hz : 2 ≤ pair.z) :=
      pair.integralAlgebraicPartAtLevel_measure_spec (H pair hz)
        (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.range_chosenPlace
        (fun χ ↦ (D.levelPlaces χ).apart) (D.piMBar : ℂ) (by simp)
        D.M D.chosenGroupOrder
        (fun χ ↦ by
          simpa only [ClassField.TameChar.normQ, Data.M, pow_one] using
            LevelPlaces.mul_twistNorm_mem_levelModulus_of_splitDivisors D.levelPrime
              D.levelPrime_injective D.piM_ne_zero D.piM_mul_star D.levelPrime_modEq_one
              χ.Q (D.levelPlaces χ).apart 1) h_free
        (fun _ hK g ↦ h_stab
          ((H pair hz).1.trans_le (Nat.mul_le_mul_left 2
            (pair.z_mem.2.trans D.nat_le_of_hasLogBound))) hK g)
        (fun _ _ _ ↦ norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
    have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
    let ε := twistRamificationAllowance p
    have hε : 0 < ε := by unfold ε twistRamificationAllowance; positivity
    obtain ⟨τ, h_coprime, hτ⟩ := GoodTwists.Selmer.exists_mFoldTwist_for_two_families_of_generator
      (s := D.towerExp) (modulus := D.M * D.N) (R₀ := R) (R₁ := R₁)
      (level := level)
      (allowed := {w | D.IsChosen w}) (pointUpper := D.t) (weightUpper := 4 * D.b)
      hm hε (fun a ↦ ⟨_, (hR a).left⟩) (fun b ↦ ⟨_, (hR₁ b).left⟩)
      (a := D.piMBar) (by simpa only [Nat.cast_mul] using D.piMBar_mul_star)
      D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one rfl D.t_odd.pos rfl rfl
      (fun pair hz ↦ New.Data.CriticalPair.integralAlgebraicPart (H pair hz))
      h_measures
      (fun x ↦ h_stab (by simpa using D.nat_le_of_hasLogBound) le_rfl x)
      (fun i ↦ dvd_mul_of_dvd_left (by fin_cases i <;> simp [level, Data.M]) D.N)
    let sel := twistedSelmerLengthBudget p D.f D.r D.chosenGroupOrder (twistRamificationAllowance p)
    let error := ribetErrorAtGroupVal D.t D.f
      (padicValNat p (oddClassLengthBoundingInteger D.t (P.algebraMap_mem_cycloField (s := D.towerExp))))
      (padicValNat p D.chosenGroupOrder) D.halfGap
    have h_inf : 4 ≤ D.f :=
      calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
        _ ≤ D.f := D.f_mem_Icc.1
    let windows := LiftJumpWindows.ofLiftWeights D.bPlaces D.offWeight D.natB D.halfGap D.t
    have h_three_t : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
    have h_windows : windows.HasWeightEndpoints ranks weights := by
      refine LiftJumpWindows.hasWeightEndpoints_ofLiftWeights (ranks := ranks) (weights := weights)
        D.bPlaces D.offWeight D.natB D.t_odd.pos h_three_t ?_
      intro i _ σ
      by_cases hσ : NumberField.InfinitePlace.mk σ ∈ D.bPlaces <;>
        simp [weights, Data.liftWeight, Data.weight_eq_ite, hσ]
    have h_large (n : Fin 2) (i : ℕ) (hi : i ≤ D.m) (σ : D.E →+* ℂ) :
        windows.start i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
          D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact LiftJumpWindows.start_ofLiftWeights_add_lt D.bPlaces hi σ
        D.nat_lt_of_hasLogBound D.nat_lt_of_hasLogBound
    have h_sizes (i : ℕ) (hi : i ≤ D.m) :
        CrystallineSizes (D.k * D.t) D.m D.halfGap windows.otherBase windows.highBase
          (windows.shift i) (D.halfGap ^ 2 + 1) (4 * D.t) :=
      crystallineSizes_of_shift_bound (G := D.offWeight) (b := D.natB) (gap := D.gap)
        hi D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
        D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.lt_of_hasLogBound
        D.nat_lt_of_hasLogBound D.nat_le_of_hasLogBound
    have h_projectionLevel : level.HasProjectionLevel ranks D.chiMLocal D.chosenGroupOrder :=
      ⟨h_split, h_projectionOrder, fun _ h ↦ D.chiMLocal_eq_one_of_not_isChosen h,
        fun T hT ↦ GoodTwists.Selmer.card_le_of_subset_placesAbovePrimes
          D.levelPrime_modEq_one h_factors (T := T) hT⟩
    refine ⟨τ, h_coprime, fun j ↦ (hτ j).2.2.2, fun j ↦ ?_⟩
    obtain ⟨h_aux, h_selmer, h_selmer₁, _⟩ := hτ j
    let ϑ := τ.powTwist j
    refine HasProjectionAndPairingBounds.of_lift_summands_at_cyclotomicTower
      (P := P) (stage := D.towerExp) (p := p) (ι := ι)
      (Pair := {pair : D.CriticalPair // pair.IsMainPair j})
      (pairRank := fun a ↦ ClassField.RankOneIndex a.val.z)
      (O := D.descentPair ϑ j) (e₀ := D.e₀) (Z := (D.goodLift ϑ j).range)
      (pairData := fun a ↦ a.val.lValueData a.prop.hasLiftRank ϑ)
      (liftVector := fun a ↦ CriticalPair.normalizedPairLift a.prop.hasLiftRank ϑ)
      (level := level) (ranks := ranks) (weights := weights) (ω := D.chiMLocal)
      (groupOrder := D.chosenGroupOrder) (ram := twistRamificationAllowance p)
      (chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (sel := sel) ϑ (D.levelPlaces ϑ).apart
      h_projectionLevel (placesDividing_union_subset_badPlaces p D.levelPrime D.N)
      h_aux ENNReal.coe_ne_top windows h_windows D.sparse D.placeClass_of_mem_bPlaces
      (by simpa [NumberField.Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
        (D.nat_le_of_hasLogBound : 2 * D.f ≤ D.halfGap))
      D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
      (primary := D.M) (NeZero.ne _) ?_ D.levelPrime_modEq_one h_large
      h_three_t D.nat_le_of_hasLogBound h_sizes D.nat_lt_of_hasLogBound h_inf
      (O₀ := D.descentPair ClassField.TameChar.one j)
      (occurs := fun q ↦ q ∈ systems)
      (pairRef := fun a ↦ (a.val.lValueData a.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair)
      (R := fun a ↦ R₁ ⟨(a.val, j), a.prop⟩)
      (bound := projectionDenominatorValuationBound D p)
      ?_ (by
        let _ : Module.Finite ℂ ((D.descentPair ϑ j).PrincipalFormW D.paramW) :=
          inferInstanceAs (Module.Finite ℂ (D.PrincipalForm (D.spaceW j)))
        refine range_thetaLiftAtPrincipalLevel_le_span_hasLiftHeckePolynomial
          (level := level) (ranks := ranks) (D.descentPair ϑ j)
          (chosenDecEq := Classical.decEq _)
          (D.fitsParams_descentPair ϑ j) (D.singleLift ϑ j) (dite_eq_left j.property) (D.GoodForm (D.spaceW D.m))
          (D.eigenPart (D.spaceW D.m)) D.goodTupleFamilies rfl
          (fun _ hc ↦ isLiftSetting_of_goodTupleFamilies ϑ j hc) ?_
        intro q hq h_bot
        exact hq (D.goodForm_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW D.m) h_bot))
      (fun q hq ↦ ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer (j, ⟨q, hq⟩)⟩)
      ?_ (fun a ↦ New.Selmer.isLiftSetting_of_mainPair ϑ a.prop)
      (fun a ↦ hR₁ ⟨(a.val, j), a.prop⟩) (fun a ↦ h_selmer₁ ⟨(a.val, j), a.prop⟩)
      (fun a ↦ a.val.span_liftNormalization_smul_pairLift_eq (generator := (D.piMBar : ℂ)) (by simp)
        (a.val.lValueData a.prop.hasLiftRank ϑ))
      (fun _ ↦ h_free) ?_ ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [level, Data.M]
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
      exact NumberFields.card_GL_dvd_residueLinearGroupOrder
        (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        (hc.rank_le.left.trans D.nat_le_of_hasLogBound)
    · intro i k _ _ _ _ Q e U v d hd K hK g
      have h_card : Fintype.card k ≤ 2 * D.n D.m :=
        hd.type_spec.2.1.card_target_le_add_rank_bounds.trans (by
          grind [Data.n_apply, mul_le_mul_left D.ten_thousand_le_m D.t])
      exact h_stab h_card hK g
    · dsimp only
      intro i k _ _ _ _ Q e U v d hd
      have hc := hd.type_spec.2.1
      exact liftValuationBound_add_stabilizer_le hc.odd.1.pos hc.rank_le.2 le_rfl le_rfl
        (localDefectBound D p) error (padicValNat p D.chosenGroupOrder)
