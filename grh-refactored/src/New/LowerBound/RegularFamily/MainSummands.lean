module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.GoodTwists.LiftRepresentations.MainPairSummands
public import KeyTheorems.GoodTwists.LiftRepresentations.JumpBounds
public import New.LowerBound.RegularFamily.RepresentationData
public import New.LowerBound.RegularFamily.LiftSettings
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.ThetaLift.LowerRow.RowLiftData
public import New.ThetaLift.SingleLifts.ParamWOrdering
public import New.YoungDiagram.Indices.RowIndices
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Main summands for the standard family of lifts
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open PoincareMap

open FiniteGL

namespace GoodTwists.Selmer

open ClassField.GaloisRep Polynomial Fintype Filter

/-- The split level, tame characters and common inertia order used to attach
a main summand. The tame characters are trivial off the chosen places. -/
structure LiftLevel.HasMainSummandLevel {E : Type} [Field E] [CMType E]
    (level : LiftLevel E) (ranks : LiftRankBounds)
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ) (order groupOrder : ℕ) : Prop where
  isSplit : level.IsSplit
  hasTameOrder : HasLiftTameOrder level ω order
  isCommonInertiaOrder : level.IsCommonInertiaOrder ranks.r groupOrder
  tamePart_eq_one_off : ∀ w ∉ level.chosenPlaces, ω w = 1

/-- A nonzero function with the specified Hecke polynomial at each split place off a
finite family and its conjugates is an eigenform for those polynomials. -/
theorem isEigenform_of_hasHeckePolyAt_off_family
    {F : Type} [Field F] [CMType F] [HasPrimitiveRoot5040 F]
    {r I M : Type} [Fintype r] [DecidableEq r] [Fintype I] (chosen : I → FinPlace F)
    {f : Gf F r → M → ℂ} (hf : f ≠ 0) {Q : FinPlace F → ℂ[X]}
    (h_hecke : ∀ (v : FinPlace F) (hv : IsSplitOffLevel (Set.range chosen) v),
      HasHeckePolyAt f v hv.isSplit (Q v)) : IsEigenform f Q := by
  classical
  refine ⟨hf, (eventually_notMem_star_notMem 1 (Finset.image chosen ⊤)).mono ?_⟩
  exact fun v h_off h_prime ↦ ⟨_, h_hecke v ⟨isSplit_of_q_prime h_prime, by simp_all⟩⟩

open scoped Classical in
/-- A nonzero vector fixed by the sum of the allowed tensor idempotents has a tuple of
one-block local labels in that family. -/
lemma exists_productLabel_of_sum_tupleIdem
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} [chosenDecEq : DecidableEq O.ChosenIndex]
    {V M : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (O.ChosenGL r) V) (L : V →ₗ[ℂ] Gf F r → M → ℂ)
    (hL : Function.Injective L)
    {C : Finset (∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])} {z : V}
    (hz : z ≠ 0) (h_fixed : π.asAlgebraHom (∑ c ∈ C, tupleIdem r c) z = z)
    (h_type : ∀ i : O.ChosenIndex, HasParahoricType (L z)
      (O.isConjApart_chosenPlace.star_ne i i) (.refl r) 0 1
      (1 : Fin 0 → MulChar (ResField (O.chosenPlace i)) ℂ)
      (fun x ↦ L (π (Pi.mulSingle i x) z))) :
    ∃ c ∈ C, ∀ i : O.ChosenIndex,
      HasProductLabel (L z) (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1
        (fun l : Fin 0 ↦ Fintype.card {_a : r // (0 : Fin 1) = l.succ}) := by
  classical
  obtain ⟨c, hc, hcz_ne⟩ : ∃ c ∈ C, π.asAlgebraHom (tupleIdem r c) z ≠ 0 :=
    C.exists_ne_zero_of_sum_ne_zero (by simpa using h_fixed.trans_ne hz)
  refine ⟨c, hc, fun i ↦ ?_⟩
  let T := faithfulChar (ResField (O.chosenPlace i))
  have h_scaled : HasProductLabel (L z) (O.isConjApart_chosenPlace.star_ne i i) T
      (card r) ((c i).scaleRoots (charName T 1).val) 1
      (fun l : Fin 0 ↦ Fintype.card {_a : r // (0 : Fin 1) = l.succ}) :=
    HasParahoricType.hasProductLabel _ hL
      (fun h_zero ↦ hcz_ne (piTensorElem_apply_eq_zero i h_zero)) (h_type i) nofun nofun
  have h_name : charName T (1 : MulChar (ResField (O.chosenPlace i)) ℂ) = 1 := map_one _
  rw [h_name, Units.val_one, scaleRoots_one] at h_scaled
  exact h_scaled

open scoped Classical in
/-- A nonzero principal-level vector in the image of the sum of the allowed label
idempotents gives a main summand for its Hecke eigensystem. The selected places and the
one-block local actions determine the labels used for the attached representation.
The standard eigensystems are handled in `New.exists_isRegularFamily`. -/
theorem exists_isMainSummand_of_sum_tupleIdem
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {p : ℕ} [ThePrime p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} [chosenDecEq : DecidableEq O.ChosenIndex] {level : LiftLevel F} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule F} {ω : (w : FinPlace F) → MulChar (ResField w) ℂ}
    {order groupOrder : ℕ} {places : LevelPlaces F} {κ : Weight F}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ι : PadicIso p)
    -- Principal-level form and its local actions
    (π : Representation ℂ (O.ChosenGL r) V)
    (L : V →ₗ[ℂ] Gf F r → WeylIndex r κ.1 → ℂ) (hL : Function.Injective L)
    {C : Finset (∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])} {z : V}
    (hz : z ≠ 0) (h_fixed : π.asAlgebraHom (∑ c ∈ C, tupleIdem r c) z = z)
    (h_type : ∀ i : O.ChosenIndex, HasParahoricType (L z)
      (O.isConjApart_chosenPlace.star_ne i i) (.refl r) 0 1
      (1 : Fin 0 → MulChar (ResField (O.chosenPlace i)) ℂ)
      (fun x ↦ L (π (Pi.mulSingle i x) z)))
    (hf : L z ∈ (stdSpace F r).AlgebraicForm κ)
    (h_principal : L z ∈ levelSpace (rightRegular ℂ (Gf F r) _) (levelOf O.chosenPlace ⊥))
    {b : FinPlace F → ℕ → ℂ}
    (h_hecke : ∀ (v : FinPlace F) (hv : IsSplitOffLevel (Set.range O.chosenPlace) v) (i : ℕ),
      heckeSplit (rightRegular ℂ (Gf F r) _) hv.isSplit i (L z) = b v i • L z)
    -- Lift setting and weights
    (h_setting : ∀ c ∈ C, level.IsLiftSetting ranks ω O c places 1)
    (h_level : level.HasMainSummandLevel ranks ω order groupOrder)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight (card r) O.rankDiff
      fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    ∃ T : GalRep p F r, IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O b T := by
  classical
  obtain ⟨c, hc, h_label⟩ := exists_productLabel_of_sum_tupleIdem π L hL hz h_fixed h_type
  have h_sph (v : FinPlace F) (hv : v ∉ (Set.range O.chosenPlace).conjClosure) :
      L z ∈ sphericalAt (rightRegular ℂ (Gf F r) (WeylIndex r κ.1 → ℂ)) v :=
    levelSpace_anti (maxCompactAt_le_levelOf hv) h_principal
  have h_eig : IsEigenform (L z) (fun v ↦ heckePoly v.q (card r) (b v)) := by
    refine isEigenform_of_hasHeckePolyAt_off_family O.chosenPlace
      (fun h ↦ hz (hL (h.trans L.map_zero.symm))) ?_
    exact fun v hv ↦ ⟨h_sph v hv.notMem_conjClosure, b v, rfl, h_hecke v hv⟩
  exact exists_isMainSummand_of_eigenform ι (h_setting c hc) h_level.isSplit h_level.hasTameOrder
    h_rank h_short h_level.isCommonInertiaOrder h_level.tamePart_eq_one_off hf h_eig h_sph h_label hJ

/-- The jumps of the form, after the shift by the descent weight and rank
difference, satisfy the main-summand window for a piecewise Harish–Chandra parameter. -/
lemma isMainSummandWeights_of_piecewiseHCParam
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {κ : Weight F}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {parameter : NumberField.InfinitePlace F → ℕ → ℤ} {j : ℕ}
    (h_card : card r = ranks.r) (h_diff : O.rankDiff = ranks.t) (h_odd : Odd ranks.t)
    (h_weight : ∀ v, O.weight v = -(weights.weight j v : ℤ))
    (h_diagram : ∀ v q, q < ranks.r → 2 * parameter v q =
      2 * (κ.2 v + ∑ i ∈ Finset.Ioo q ranks.r, (κ.1 v i : ℤ)) + ranks.r - 1 - 2 * q)
    (h_parameter : ∀ v q, parameter v q =
      if q + 1 < ranks.k then (ranks.k / 2 - 1 - q : ℤ)
      else weights.halfGap - weights.weight (q + 2 - ranks.k) v)
    (h_step : ∀ i v, weights.weight i v = weights.weight 0 v + i * (2 * weights.halfGap))
    (h_ranks : ranks.r + 1 = ranks.k + ranks.m) (h_gap : ranks.k + ranks.t + 1 ≤ weights.halfGap)
    (hkt : ranks.k ≤ ranks.t) (hk : 0 < ranks.k)
    (hj : j ∈ Set.Icc 1 ranks.m)
    (h_window : 2 * ranks.m * (2 * weights.halfGap) ≤ 2 * weights.halfGap ^ 2)
    (h_above : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
  have hkr : ranks.k ≤ ranks.r := by
    have := hj.1
    have := hj.2
    omega
  rw [h_card, h_diff]
  convert isMainSummandWeights_of_piecewiseParameter h_parameter h_step h_ranks h_gap hkt
    (hk.trans_le hkr) hk hkr hj h_window h_above using 1
  funext σ
  simp only [h_weight, mul_neg, sub_neg_eq_add]
  exact map_jumps_sub_eq_map_parameter h_odd parameter h_diagram σ _

open scoped Classical in
/-- A nonzero intersection of the label projection image and a Hecke eigenspace
gives `∃ T, IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O b T`.
The shifted Hodge–Tate jumps satisfy the main-summand weight condition. -/
theorem exists_isMainSummand_of_principal_eigenform
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {p : ℕ} [ThePrime p] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} [chosenDecEq : DecidableEq O.ChosenIndex]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ}
    {order groupOrder : ℕ} {places : LevelPlaces F} {κ : Weight F}
    {s : r → ℤˣ} {l : NumberField.InfinitePlace F → r → ℤ}
    -- Analytic form, weights and Hecke eigensystem
    (ι : PadicIso p) (W : Space F r s) [W.IsStd] (hκ : IsHCParam κ.1 κ.2 l)
    {C : Finset (∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])}
    {b : FinPlace F → ℕ → ℂ}
    (h_occurs :
      let π := levelRep (w := O.chosenPlace) (H := ⊥) (W.formRep (typeKernel l s)) 1
        (MonoidHom.id (O.ChosenGL r)) (by simp)
      (π.asAlgebraHom (∑ c ∈ C, tupleIdem r c)).range ⊓
        (⨅ x : FinPlace F × ℕ, ((heckeOperatorAtChosenLevel O.chosenPlace l x).val W).eigenspace
          (b x.1 x.2)) ≠ ⊥)
    -- Lift setting and jumps
    (h_setting : ∀ c ∈ C, level.IsLiftSetting ranks ω O c places 1)
    (h_level : level.HasMainSummandLevel ranks ω order groupOrder)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    ∃ T : GalRep p F r, IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O b T := by
  let π := levelRep (w := O.chosenPlace) (H := ⊥) (W.formRep (typeKernel l s)) 1
    (MonoidHom.id (O.ChosenGL r)) (by simp)
  obtain ⟨z, ⟨hz_range, hz_eigen⟩, hz⟩ := (Submodule.ne_bot_iff _).1 h_occurs
  have h_idem := (isCentralProj_sum_tupleIdem (n := r) (s := C)).1.map π.asAlgebraHom
  have h_fixed := (LinearMap.IsIdempotentElem.mem_range_iff h_idem).1 hz_range
  have h_eigen (v : FinPlace F) (i : ℕ) :
      (heckeOperatorAtChosenLevel O.chosenPlace l (v, i)).val W z = b v i • z :=
    Module.End.mem_eigenspace_iff.1 (((Submodule.mem_iInf _).1 hz_eigen) (v, i))
  let L : W.Form (typeKernel l s) →ₗ[ℂ] Gf F r → WeylIndex r κ.1 → ℂ :=
    (AlgForm r κ.1 κ.2).subtype ∘ₗ (W.toAlgForm hκ).toLinearMap
  have h_equiv (g : Gf F r) (y : W.Form (typeKernel l s)) :
      L (W.formRep _ g y) = rightRegular ℂ _ _ g (L y) :=
    congrArg Subtype.val (Space.toAlgForm_formRep hκ g y)
  refine exists_isMainSummand_of_sum_tupleIdem ι π (L.domRestrict _) (fun _ ↦ by simp [L])
    hz h_fixed ?_ (W.toAlgForm hκ z.val).property ?_ ?_ h_setting h_level h_rank h_short hJ
  · intro i
    refine ⟨by simp, fun k x _ hx ↦ ?_⟩
    obtain rfl : reduceGL k = x := Units.ext hx
    have h_lift := apply_liftResidue_eq
      (π := W.formRep (typeKernel l s)) (χ := (1 : (⊥ : Subgroup (O.ChosenGL r)) →* ℂ)) z _
      (reduceFamily_ofSplitPlace (w := O.chosenPlace) i k)
    simp only [LinearMap.domRestrict_apply]
    simpa [-Matrix.GeneralLinearGroup.val_det_apply] using!
      ((congrArg L h_lift).trans (h_equiv _ z.val)).symm
  · simp [← h_equiv, mem_levelSpace.1 z.property]
  · intro v hv i
    have h_scalar : heckeSplit (W.formRep _) hv.isSplit i z.val = b v i • z.val := by
      rw [← coe_heckeOperatorAtChosenLevel_apply O.chosenPlace l W hv, h_eigen, Submodule.coe_smul]
    simp only [LinearMap.domRestrict_apply]
    rw [← map_heckeSplit hv.isSplit i L (fun g _ ↦ h_equiv g z.val), h_scalar, map_smul]

open ClassField.GaloisRep in
/-- For a rank-one descent pair with rank difference `2 * z - 1`, the trivial
representation gives a main summand with Hecke eigenvalues one when its character
weight lies in the window of the reference weight. Formerly
`New.Selmer.isMainSummandWeights_mainPair` supplied the shifted-jump bound. -/
lemma mainSummandRep_one_spec
    {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
    {O : DescentPair E Unit n} {z j : ℕ}
    {level : LiftLevel E} {ranks : LiftRankBounds} {weights : LiftWeightSchedule E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {order groupOrder : ℕ} {L : LevelPlaces E}
    (ι : PadicIso p)
    (hO : level.IsLiftSetting ranks ω O (fun _ ↦ Polynomial.X - 1) L 1)
    (h_level : level.HasMainSummandLevel ranks ω order groupOrder)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (hz : 1 ≤ z) (h_diff : O.rankDiff = 2 * z - 1)
    -- Rank and reference weight window for the single shifted jump.
    (hzr : z ≤ ranks.r) (hzt : 2 * z - 1 ≤ ranks.t) (hrt : ranks.r ≤ ranks.t) (hj : j ≤ ranks.m)
    {c : NumberField.InfinitePlace E → ℕ} (h_weight : ∀ v, O.weight v = -(c v : ℤ))
    (hc : ∀ v, c v ≤ weights.weight j v) (hc_ge : ∀ v, weights.weight j v + ranks.r ≤ c v + ranks.t)
    (hB_lt : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O 1
      (mainSummandRep ι O 1) := by
  let : PadicIso p := ι
  refine mainSummandRep_spec ι hO h_level.isSplit h_level.hasTameOrder
    h_rank h_short h_level.isCommonInertiaOrder h_level.tamePart_eq_one_off
    1 (fun _ ↦ {0}) 1 (isRepOfType_one level.placesAboveLevel O) (by simp) ?_
  have h_shift : ((1 : ℕ) - (2 * z - 1 : ℕ) : ℤ) / 2 = 1 - z := by omega
  have h_jump (a : ℤ) : 0 - (1 - z - a) = z - 1 + a := by ring
  have hJ := isMainSummandWeights_of_rankOne (k := ranks.k) hz hzr hzt hrt hj c hc hc_ge hB_lt
  simp only [Fintype.card_unit, h_diff, h_shift, Multiset.map_singleton, h_jump]
  simpa only [h_weight, mul_neg, sub_eq_add_neg] using hJ


/-- For the untwisted lift of a main critical pair, `mainSummandRep ι O 1` is a
conjugate self-dual lift trace summand with Hecke eigenvalues one.
The lift rank and character weight give the shifted Hodge–Tate jump window. -/
lemma mainSummandRep_one_spec_of_mainPair
    {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
    {p modulus : ℕ} [ThePrime p] {j : ℕ}
    {level : LiftLevel E} {ranks : LiftRankBounds} {weights : LiftWeightSchedule E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {order groupOrder : ℕ}
    {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    {q : CriticalPair E allowed ranks.t weightUpper}
    (ι : PadicIso p) (places : LevelPlaces E)
    (hp : q.IsMainPair j ranks.m ranks.r ω (weights.weight j))
    {h_unramified : ∀ w ∉ places.places, q.tamePart w * (TameChar.one : TameChar E modulus).tamePart w = 1}
    (hO : level.IsLiftSetting ranks ω
      (q.lValueData hp.hasLiftRank (TameChar.one : TameChar E modulus) places h_unramified).descentPair
      (fun _ ↦ X - 1) places 1)
    -- Split level and rank bounds.
    (h_level : level.HasMainSummandLevel ranks ω order groupOrder)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (h_room : 2 * ranks.r ≤ ranks.t + 1)
    (h_above : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    let O := (q.lValueData hp.hasLiftRank (TameChar.one : TameChar E modulus) places h_unramified).descentPair
    IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O 1
      (mainSummandRep ι O 1) := by
  dsimp only
  obtain ⟨h_card, hz_large⟩ := hp.hasLiftRank
  have hzr := hp.z_mem.2
  have h_weight (v : NumberField.InfinitePlace E) :
      q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  exact mainSummandRep_one_spec (z := q.z) (j := j) ι hO h_level h_rank h_short (by omega) (by simp [DescentPair.rankDiff, h_card])
    hzr (by omega) (by omega) hp.j_mem.2 (c := q.negWeight)
    (fun v ↦ by simp only [h_card, h_weight]) hp.negWeight_le hp.le_negWeight h_above

end GoodTwists.Selmer

namespace DiscreteSeries

/-- `2 * parameter v q = hcParameter d κ r v q` for a numbered parameter that
decreases strictly with the number. -/
lemma twice_param_eq_hcParameter_of_strictAnti
    {Φ I : Type} [Fintype Φ] [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) {parameter : Φ → ℕ → ℤ} {d : Φ → ℕ → ℕ} {κ : Φ → ℤ}
    (hκ : IsHCParam d κ (fun v ↦ paramWAt number (parameter v)))
    (v : Φ) (h_anti : StrictAnti (parameter v)) (q : ℕ) (hq : q < r) :
    2 * parameter v q = hcParameter d κ r v q := by
  let i := number.symm ⟨q, hq⟩
  have h_number : (number i : ℕ) = q := by simp [i]
  have h_position := decreasingPosition_paramWAt number (parameter v) h_anti i
  have h_entry := hκ.eq_hcParameter v i
  rw [h_position, h_number, Fintype.card_congr number, Fintype.card_fin] at h_entry
  simpa only [paramWAt, h_number] using h_entry

end DiscreteSeries

namespace GoodTwists.Selmer

open Fintype

/-- A numbering in decreasing order reads the piecewise Harish–Chandra
parameter from its diagram and gives the shifted weights of the main summand. -/
lemma isMainSummandWeights_of_numberedPiecewiseHCParam
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {κ : Weight F}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {parameter : NumberField.InfinitePlace F → ℕ → ℤ} {j : ℕ}
    (number : r ≃ Fin ranks.r)
    (hκ : IsHCParam κ.1 κ.2 (fun v ↦ paramWAt number (parameter v)))
    (h_anti : ∀ v, StrictAnti (parameter v))
    (h_diff : O.rankDiff = ranks.t) (h_odd : Odd ranks.t)
    (h_weight : ∀ v, O.weight v = -(weights.weight j v : ℤ))
    (h_parameter : ∀ v q, parameter v q =
      if q + 1 < ranks.k then (ranks.k / 2 - 1 - q : ℤ)
      else weights.halfGap - weights.weight (q + 2 - ranks.k) v)
    (h_step : ∀ i v, weights.weight i v = weights.weight 0 v + i * (2 * weights.halfGap))
    (h_ranks : ranks.r + 1 = ranks.k + ranks.m) (h_gap : ranks.k + ranks.t + 1 ≤ weights.halfGap)
    (hkt : ranks.k ≤ ranks.t) (hk : 0 < ranks.k)
    (hj : j ∈ Set.Icc 1 ranks.m)
    (h_window : 2 * ranks.m * (2 * weights.halfGap) ≤ 2 * weights.halfGap ^ 2)
    (h_above : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
  refine isMainSummandWeights_of_piecewiseHCParam
    (by simpa only [Fintype.card_fin] using Fintype.card_congr number)
    h_diff h_odd h_weight ?_ h_parameter h_step h_ranks h_gap hkt hk hj h_window h_above
  intro v q hq
  simpa only [hcParameter, diagramWeight_apply, Nat.cast_sum] using
    DiscreteSeries.twice_param_eq_hcParameter_of_strictAnti number hκ v (h_anti v) q hq

end GoodTwists.Selmer

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

open NumberField Data

variable {P : Parameters} {D : Data P}

/-- For the standard descent pair, the doubled target parameter equals the corresponding
entry of the Harish–Chandra diagram in decreasing order.
Formerly `map_jumps_sub_eq_map_targetParameter` combined this computation with the shift of the jumps. -/
lemma targetParameterAt_eq_hcDiagram {d : D.Φ → ℕ → ℕ} {κ : D.Φ → ℤ}
    (hκ : IsHCParam d κ D.paramW) (v : D.Φ) (q : ℕ) (hq : q < D.r) :
    2 * targetParameterAt D.k (D.weight v) D.halfGap q =
      2 * (κ v + ∑ i ∈ Finset.Ioo q D.r, (d v i : ℤ)) + D.r - 1 - 2 * q := by
  simpa only [hcParameter, diagramWeight_apply, Nat.cast_sum] using
    DiscreteSeries.twice_param_eq_hcParameter_of_strictAnti D.basisNumber
      (parameter := fun v ↦ targetParameterAt D.k (D.weight v) D.halfGap)
      hκ v (D.targetParameter_strictAnti v) q hq


end New.Selmer
