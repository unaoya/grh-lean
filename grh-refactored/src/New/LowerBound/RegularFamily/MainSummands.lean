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

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

section RowJumps

open NumberField Multiset Data Int

variable {P : Parameters} {D : Data P}

/-- Let `1 ≤ j ≤ m` (`D.LiftIndex`, `m = D.m`). At a complex embedding `σ`, over the infinite place
`v`, take as jumps (Hodge–Tate weights) the `r = D.r` integers `t / 2 - ε (λ_q + w_j)`, `q < r`, of
the `j`-th descent pair. Here `t = D.t`, `ε = cmSign σ` is `1` on the CM type and `-1` off it,
`λ_q = D.targetParameter v q` is the fixed parameter of the rank `r` group, and
`w_j = D.liftWeight j v` is minus the weight of the character of the lift. These jumps satisfy
`IsMainSummandWeights`. -/
lemma isMainSummandWeights_descentPair {j : ℕ} (hj : j ∈ D.LiftIndex) :
    IsMainSummandWeights D.r D.t D.m D.k D.halfGap D.liftWeight D.r D.t fun σ : D.E →+* ℂ ↦ (Multiset.range D.r).map fun q : ℕ ↦
      D.t / 2 -
      cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j
        (InfinitePlace.mk σ)) := by
  have hStep (i : ℕ) (v : D.Φ) :
      D.liftWeight i v = D.liftWeight 0 v + i * (2 * D.halfGap) := by
    simpa only [zero_add, Data.gap] using D.liftWeight_add 0 v i
  refine isMainSummandWeights_of_piecewiseParameter D.targetParameter_eq hStep D.r_add_one
    D.k_add_t_add_one_le_halfGap (D.k_le_r.trans (Nat.le_of_add_right_le D.r_add_six_le_t))
    D.nat_le_of_hasLogBound D.k_pos D.k_le_r hj ?_ ?_
  · exact (D.nat_le_of_hasLogBound : 2 * D.m * D.gap ≤ 2 * D.halfGap ^ 2)
  · intro v
    exact D.nat_lt_of_hasLogBound

/-- Let `pair` be a main pair for `j` (`IsMainPair`): an integer `z = pair.z` and a character of `U(1)` of
weight `-c`, `c = pair.negWeight`, with in particular `m < z ≤ r` and `w_j + r - t ≤ c ≤ w_j`, where
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. At a complex
embedding `σ` over the infinite place `v`, take the single jump (Hodge–Tate weight)
`z - 1 - ε c v`, with `ε = cmSign σ` equal to `1` on the CM type and `-1` off it. These jumps
satisfy `IsMainSummandWeights`, the conditions on the jumps of a rank one
representation that is paired with `2 z - 1` consecutive powers of the inverse cyclotomic character:
each is low or within `t` of `-ε w_j`, few are small, and at most one at `σ` and its conjugate is
negative. -/
lemma isMainSummandWeights_mainPair {pair : D.CriticalPair} {j : ℕ} (hp : pair.IsMainPair j) :
    IsMainSummandWeights D.r D.t D.m D.k D.halfGap D.liftWeight 1 (2 * pair.z - 1) fun σ : D.E →+* ℂ ↦
      {(pair.z - 1 - cmSign σ * pair.negWeight (InfinitePlace.mk σ) : ℤ)} := by
  obtain ⟨hz_gt : D.m < pair.z, hz_le : pair.z ≤ D.r⟩ := hp.z_mem
  have hzt : 2 * pair.z - 1 ≤ D.t := by
    have ht : D.t = 5 * D.r := rfl
    omega
  apply isMainSummandWeights_of_rankOne (z := pair.z) (j := j) (by omega) hz_le hzt
    (Nat.le_of_add_right_le D.r_add_six_le_t) hp.j_mem.2 pair.negWeight hp.negWeight_le hp.le_negWeight
  intro v
  exact D.nat_lt_of_hasLogBound

end RowJumps

/-! ## One main summand for all twists, and main summands from eigensystems of good forms -/

section DescentPairs

open Matrix Polynomial Fintype Filter Data GaloisRep AutChar LinearMap Space Subtype
  SiegelWeil Finset

variable {P : Parameters} {D : Data P}

/-- Let the weight `(d, κ)` give at each infinite place `v` of the CM field `D.E` (the type `D.Φ`) a
shape `d v` and an integer `κ v`, and suppose that its doubled Harish-Chandra parameter is
`D.paramW`, twice the target parameter `λ_q = D.targetParameter v q` in rank `r = D.r`. Put
`t = D.t`, and at a complex embedding `σ` over `v` let `ε = cmSign σ` be `1` on the CM type and
`-1` off it. Then the jumps (Hodge–Tate weights) of `(d, κ)` at `σ`, lowered by
`(r - t) / 2 + ε w` for any integer `w`, are the numbers `t / 2 - ε (λ_q + w)` for `q < r`. -/
lemma map_jumps_sub_eq_map_targetParameter {d : D.Φ → ℕ → ℕ} {κ : D.Φ → ℤ}
    (hκ : IsHCParam d κ D.paramW) (σ : D.E →+* ℂ) (w : ℤ) :
    (jumps (d, κ) D.r σ).map (fun u : ℤ ↦ u - ((D.r - D.t) / 2 + cmSign σ * w)) =
      (Multiset.range D.r).map fun q : ℕ ↦
        (D.t / 2 - cmSign σ * (D.targetParameter (NumberField.InfinitePlace.mk σ) q + w) : ℤ) := by
  refine map_jumps_sub_eq_map_parameter D.t_odd D.targetParameter ?_ σ w
  intro v q hq
  have h_entry := hκ.eq_hcParameter v (D.rowIndexOfNumber q)
  simp only [card_rowIndex, hcParameter, diagramWeight_apply, Nat.cast_sum] at h_entry
  grind [Data.rowIndexOfNumber, paramW, decreasingPosition_paramW]

/-- A nonzero function with Hecke polynomial `Q w` at every split place `w` off the chosen places
and their conjugates is an eigenform for the system `Q`. -/
theorem _root_.New.Data.isEigenform_of_hasHeckePolyAt
    {n : Type} [Fintype n] [DecidableEq n] (D : Data P) {M : Type}
    {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]}
    (h_eig : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w), HasHeckePolyAt f w hw.isSplit (Q w)) :
    IsEigenform f Q := by
  classical
  -- Almost every `w` has `w` and `star w` off `chosenPlace`; if its norm is prime it is also split.
  refine ⟨hf, (eventually_notMem_star_notMem 1 (Finset.image D.chosenPlace ⊤)).mono ?_⟩
  exact fun w h_off h_prime ↦ ⟨_, h_eig w ⟨isSplit_of_q_prime h_prime, by simp_all⟩⟩

-- Keeps definitional checks from unfolding the finite sums.
/-- Let the Hecke eigenvalues `eigenvalues (w, i)` occur in a nonzero good form on `D.spaceW D.m`: a form of
principal level at the chosen places, in the image of the idempotent `D.e₀`. Let `O` be the `j`-th
descent pair of the trivial twist, `1 ≤ j ≤ m = D.m`: its two spaces have dimensions `r = D.r` and
`r + t`, `t = D.t`, and its character has weight `-D.liftWeight j`. Then some `r`-dimensional
`p`-adic Galois representation `T` of `D.E` has `IsConjSelfDualLiftTraceSummand O` for `eigenvalues`. -/
theorem exists_isMainSummand_descentPair {p : ℕ} [ThePrime p] (ι : PadicIso p)
    {eigenvalues : FinPlace D.E × ℕ → ℂ}
    (h_ne_bot : D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) eigenvalues ≠ ⊥) (j : D.LiftIndex) :
    ∃ T : GalRep p D.E D.RowIndex,
      AdmissibleMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ eigenvalues (w, i))
        T := by
  classical
  -- A nonzero good form `z` with system `eigenvalues` is not killed by the idempotent of some good tuple `c`.
  -- Its algebraic form `L z` is an eigenform with labels `c`; `mainSummandRep_spec`
  -- makes the main summand out of the attached representation.
  set W : Space D.E D.RowIndex (D.signsW D.m) := D.spaceW D.m
  obtain ⟨z, ⟨hz_good, hz_eig⟩, hz_ne : z ≠ 0⟩ := (Submodule.ne_bot_iff _).1 h_ne_bot
  have hκ := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  set d := Exchange.regularParameterColumns D.paramW
  set κ := Exchange.regularParameterDetExp D.paramW
  -- `L` sends a form on `W` to its algebraic form of weight `(d, κ)`, a function on `Gf`
  let L : W.Form (typeKernel D.paramW _) →ₗ[ℂ] Gf D.E D.RowIndex → WeylIndex D.RowIndex d → ℂ :=
    (AlgForm D.RowIndex d κ).subtype ∘ₗ (W.toAlgForm hκ).toLinearMap
  have L_equiv (g : Gf D.E D.RowIndex) (y : W.Form (typeKernel D.paramW _)) :
      L (W.formRep _ g y) = rightRegular ℂ _ _ g (L y) :=
    congrArg Subtype.val (toAlgForm_formRep hκ g y)
  -- the action of the product of the finite groups at the chosen places
  let π : Representation ℂ D.chosenGL (D.PrincipalForm W) := D.principalRep W
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair .one j
  -- `e₀` fixes `z` and is the sum of the `tupleIdem c` over the good tuples `c`
  have h_fixed : π.asAlgebraHom D.e₀ z = z := (D.isCentralProj_e₀.1.map _).mem_range_iff.1 hz_good
  obtain ⟨c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X], hc_good, hcz_ne⟩ :
      ∃ c ∈ D.goodTupleFamilies, π.asAlgebraHom (tupleIdem D.RowIndex c) z ≠ 0 :=
    D.goodTupleFamilies.exists_ne_zero_of_sum_ne_zero (by simpa [e₀] using h_fixed.trans_ne hz_ne)
  have h_setting : AdmissibleLiftSetting O c 1 := isLiftSetting_descentPair D 1 j hc_good
  have h_level : L z ∈ levelSpace (rightRegular ℂ (Gf D.E D.RowIndex) _) D.chosenLevel := by
    simp [← L_equiv, mem_levelSpace.1 z.property]
  have h_form : L z ∈ (stdSpace D.E D.RowIndex).AlgebraicForm (d, κ) := (toAlgForm _ hκ z.val).property
  have h_eig : IsEigenform (L z) fun w : FinPlace D.E ↦
      heckePoly w.q (card D.RowIndex) fun i : ℕ ↦ eigenvalues (w, i) := by
    refine D.isEigenform_of_hasHeckePolyAt (by simpa [L]) fun w hw ↦
      ⟨levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) h_level,
        fun i ↦ eigenvalues (w, i), rfl, fun i ↦ ?_⟩
    -- `L` commutes with the Hecke operators, and these act on `z` by the scalars `eigenvalues`
    have h_scalar : heckeSplit (W.formRep _) hw.isSplit i z.val = eigenvalues (w, i) • z.val := by
      rw [← D.coe_heckeOperator_apply _ hw, (D.mem_eigenPart _).1 hz_eig, Submodule.coe_smul]
    rw [← map_heckeSplit hw.isSplit i L, h_scalar, map_smul]
  -- at a chosen place, `GL_r(O_w)` acts on `L z` through `π`: a parahoric type with one block
  have h_type (i : O.ChosenIndex) : HasParahoricType (L z) (O.isConjApart_chosenPlace.star_ne i i)
      (.refl D.RowIndex) 0 1 (1 : Fin 0 → MulChar (ResField (O.chosenPlace i)) ℂ)
      fun x ↦ L (π (Pi.mulSingle i x) z) := by
    refine ⟨by simp, fun k x hk hx ↦ ?_⟩
    obtain rfl : reduceGL k = x := Units.ext hx
    -- on `z`, the lift of the reduction of `k` that defines `π` acts as `k` itself
    have h_lift := apply_liftResidue_eq
      (π := W.formRep (typeKernel D.paramW (D.signsW D.m)))
      (χ := (1 : (⊥ : Subgroup D.chosenGL) →* ℂ)) z _
      (reduceFamily_ofSplitPlace (w := D.chosenPlace) i k)
    simpa [-GeneralLinearGroup.val_det_apply] using!
      ((congrArg L h_lift).trans (L_equiv _ z.val)).symm
  have L_inj : Function.Injective (L.domRestrict (D.PrincipalForm W)) := fun _ ↦ by simp [L]
  have h_label (i : O.ChosenIndex) : HasProductLabel (L z)
      (O.isConjApart_chosenPlace.star_ne i i) (faithfulChar (ResField (O.chosenPlace i)))
      (card D.RowIndex) (c i) 1
      (fun l : Fin 0 ↦ Fintype.card {a : D.RowIndex // (0 : Fin 1) = l.succ}) := by
    let T := faithfulChar (ResField (O.chosenPlace i))
    have h_scaled : HasProductLabel (L z) (O.isConjApart_chosenPlace.star_ne i i) T
        (card D.RowIndex) ((c i).scaleRoots (charName T 1).val) 1
        (fun l : Fin 0 ↦ Fintype.card {a : D.RowIndex // (0 : Fin 1) = l.succ}) :=
      HasParahoricType.hasProductLabel _ L_inj
        (fun h_zero ↦ hcz_ne (piTensorElem_apply_eq_zero i h_zero)) (h_type i) nofun nofun
    have h_name : charName T (1 : MulChar (ResField (O.chosenPlace i)) ℂ) = 1 := map_one _
    rw [h_name, Units.val_one, scaleRoots_one] at h_scaled
    exact h_scaled
  have h_setting' : D.liftLevel.IsLiftSetting D.liftRankBounds D.chiMLocal O c (D.levelPlaces TameChar.one) 1 :=
    h_setting
  refine exists_isMainSummand_of_eigenform ι h_setting' D.liftLevel_isSplit D.hasLiftTameOrder
    D.liftRank_pow_three (D.avoidsShortTamePowers p)
    D.liftLevel_commonInertiaOrder (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw) h_form h_eig
    (fun v hv ↦ levelSpace_anti (maxCompactAt_le_levelOf hv) h_level) h_label ?_
  have h_weight (v : D.Φ) : O.weight v = -D.liftWeight j v := rfl
  have h_rankDiff : O.rankDiff = D.t := by simp [DescentPair.rankDiff]
  simpa only [card_rowIndex, h_rankDiff, h_weight, mul_neg, sub_neg_eq_add,
    map_jumps_sub_eq_map_targetParameter hκ, liftRankBounds, liftWeightSchedule] using
    isMainSummandWeights_descentPair j.property

end DescentPairs

end New.Selmer

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- The representation for a main pair is the rank-one twist of the trivial representation. -/
noncomputable def New.Selmer.mainPairSummandRep {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    (ι : PadicIso p) (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) :
    GalRep p D.E Unit :=
  mainSummandRep ι (pair.val.1.lValueData pair.prop.hasLiftRank (1 : D.Twist)).descentPair 1

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- A critical pair `(ν, z)` is a main pair for an index `1 ≤ j ≤ m` if `m < z ≤ r`, the tame part
of `ν` is `D.chiMLocal ^ j`, and the weight `-c` of `ν` has `w + r - t ≤ c ≤ w` at each infinite
place, for `w = D.liftWeight j`. Here `m` is the number of lifts, `r = D.r`, `t = D.t`, and
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places. The
data `lValueData` describe the theta lift of `ν`, untwisted, from `U(1)` to `U(2 z)`. Then there is
an `p`-adic representation `T` of rank one that is a main summand (`IsConjSelfDualLiftTraceSummand`) for this lift
and the constant system `1` of Hecke eigenvalues: `T` satisfies `IsConjSelfDualWithInertiaBounds`, and for every
twist of the lift the Galois representations attached to lifted eigenforms have, up to
normalisation, the trace of the twisted `T` plus a string of characters. -/
lemma New.Selmer.mainPairSummandRep_spec {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    {ι : PadicIso p} (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) :
    AdmissibleMainSummand (pair.val.1.lValueData pair.prop.hasLiftRank (1 : D.Twist)).descentPair 1
      (mainPairSummandRep ι pair) := by
  obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := pair
  -- the main summand comes from the trivial representation, whose only jump is `0`
  let O := (q.lValueData hq.hasLiftRank (1 : D.Twist)).descentPair
  have h_lift : D.liftLevel.IsLiftSetting D.liftRankBounds D.chiMLocal O (fun _ ↦ Polynomial.X - 1) (D.levelPlaces TameChar.one) 1 :=
    isLiftSetting_mainPair 1 hq
  refine mainSummandRep_spec ι h_lift D.liftLevel_isSplit D.hasLiftTameOrder
    D.liftRank_pow_three (D.avoidsShortTamePowers p)
    D.liftLevel_commonInertiaOrder (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw) 1 (fun _ ↦ {0}) 1
    (isRepOfType_one (placesAboveM D) _) (by simp) ?_
  -- the shifted jump is that of `isMainSummandWeights_mainPair`
  obtain ⟨h_card, hz_large⟩ : Fintype.card (RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
    hq.hasLiftRank
  have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  have h_shift : ((1 : ℕ) - (2 * q.z - 1 : ℕ) : ℤ) / 2 = 1 - q.z := by omega
  have h_jump (s c z : ℤ) : 0 - (1 - z - s * -c) = z - 1 - s * c := by ring
  simpa only [DescentPair.rankDiff, Fintype.card_unit, h_card, h_weight, h_shift,
    Multiset.map_singleton, h_jump, O, liftRankBounds, liftWeightSchedule] using isMainSummandWeights_mainPair hq
