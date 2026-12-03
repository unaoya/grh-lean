module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import New.LowerBound.AuxiliaryForms.LastPathBounds
public import New.LowerBound.AuxiliaryForms.DiagonalTurns
public import New.LowerBound.AuxiliaryForms.FirstPath
public import AutomorphicTheory.AutomorphicForm.GLn.DualPairingBounds
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair

/-!
# Lower-chain pairings from the last-path period

The transfers along the grid turn the first-path period into a multiple of the
last-path period. Pairing a lifted form with a delta form reads its value at a
finite point. The resulting formula expresses this value against a test vector
by the last-path period, with one coefficient for all twists, forms and points.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

noncomputable section

namespace New.Data

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function

variable {P : Parameters} (D : Data P)

/-! ### Going back through the turns -/

/-- The last-path datum obtained by transferring the fixed first-path datum
through all the turns of the grid. -/
def lastPathDatumFromFirst (D : Data P) : ((ϑ : D.MFoldTwist) → ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ) :=
  ThetaLift.applyGridPathTurns
    (ThetaLift.numberedGridTurnDatum (R := fun ϑ : D.MFoldTwist ↦ (gridModulus ϑ).ResidueRing)
      D.basisNumber D.t D.diagonalCorner
      (fun j ↦ ThetaLift.gridSquareEquivAt D.basisNumber D.t false j j)
      (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
        (gridLiftTamePart D.chiMLocal ϑ.tamePart)) D.columnLineChar)
    (D.m ^ 2) (.first D.m) firstPathDatum

/-- The proportionality at the fixed restriction point after the period transfer. -/
def IsFirstPathPeriodTransfer (D : Data P) (c : D.MFoldTwist → ℂˣ) (β : ℂ) : Prop :=
  ∀ x : D.PeriodTriple, gridPeriod (.first D.m) firstPathDatum D.gridRestrictionPoint x =
    β * (lastPathPeriod (D.lastPathDatumFromFirst x.1) (fun z ↦ z.rec x.2.1 x.2.2) /
      triangleGLCard false x.1 D.m / c x.1)

/-- The analytic period transfer provides the factors and the proportionality at the restriction
point. -/
lemma exists_firstPathPeriodTransfer (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ β : ℂ, D.IsFirstPathPeriodTransfer c β := by
  obtain ⟨c, hc, h_turns⟩ :=
    ThetaLift.exists_transfersGridPeriods_first_last_of_modulusNormPowers
      (admissible := fun ϑ Γ N Ψ ↦ ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N Γ.edges Ψ)
      (period := gridPeriod) (twist := Prod.fst) (k := vectorCountBound)
      (q := fun ϑ : D.MFoldTwist ↦ ϑ.normQ) (f := fun s ↦ D.turnRatio s.1 s.2)
      (turn := ThetaLift.numberedGridTurnDatum (R := fun ϑ : D.MFoldTwist ↦ (gridModulus ϑ).ResidueRing)
        D.basisNumber D.t D.diagonalCorner
        (fun j ↦ ThetaLift.gridSquareEquivAt D.basisNumber D.t false j j)
        (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
          (gridLiftTamePart D.chiMLocal ϑ.tamePart)) D.columnLineChar)
      (fun ϑ ↦ by simp [prod_eq_zero_iff])
      (fun _ hs ↦ exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
        (mem_range.1 (mem_product.1 hs).2))
  have h_back := (h_turns _ firstPathDatum isPathDatum_firstPathDatum).2
  rw [prod_product' (range D.m) (range D.m) D.turnRatio] at hc
  exact ⟨c, hc, h_back _ (D.gridPeriodsProportionalTo_lastPathPeriod D.lastPathDatumFromFirst) D.gridRestrictionPoint⟩

/-- The indexed integral of the lower chain is the period of the computed last-path data with the
explicit first-path integral factor. -/
lemma integral_lowerChainUpTo_eq_lastPathPeriod (D : Data P) {c : D.MFoldTwist → ℂˣ} {β : ℂ}
    (hβ : D.IsFirstPathPeriodTransfer c β) (ϑ : D.MFoldTwist)
    (y' : D.GridForm false 0 D.m) (φ : D.GridLevelForm D.m) :
    let r := D.transposedChainPeterssonMap D.gridRestrictionPoint
    stdLevelIndex (D.levelY ϑ D.m) *
        ∫ x : UnitaryGroups.G D.E (D.signsY D.m), y' x * D.lowerChainUpTo ϑ D.m (r φ) x
          ∂(D.spaceY D.m).quotMeasure =
      (firstPathIntegralFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y β) *
        (lastPathPeriod (D.lastPathDatumFromFirst ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  intro r
  change _ = (ThetaLift.firstPathLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y * β) * _
  have hr := D.transposedChainPeterssonMap_spec D.gridRestrictionPoint
  rw [hr.integral_eq_firstPathPeriod, hβ (ϑ, y', φ.val), ← triangleGLCard_false_eq_stdLevelIndex]
  field [triangleGLCard_cast_ne_zero]
  apply (div_eq_iff (triangleGLCard_cast_ne_zero false ϑ D.m)).2
  ring

/-! ### Values of a form from its pairings -/

/-- The space of values of the algebraic forms on `Y_m` of the dual weight. -/
abbrev DualVector : Type := WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℂ

/-- The integer matrix of the invariant pairing of the dual weight on `Y_m`, that of the conjugate
forms, with the weight on `Y_m`. -/
def dualPairing : Matrix (WeylIndex (D.Y D.m) (D.lastPathColumns false))
    (WeylIndex (D.Y D.m) D.columnsY) ℤ :=
  dualPairingMatrix D.isHCParam_paramY (D.isHCParam_lastPathColumns false zero_le)

/-- The matrix `dualPairing` is a duality between the weight `(columnsY, lastEntry m)` on `Y_m` and
its dual weight `(lastPathColumns false, lastPathDetExp false 0)` (columns of the diagram, exponent
of the determinant), normalised at the highest vector of the parameter `paramY m` of `Y_m`. -/
lemma isDualPairing_dualPairing : IsDualPairing D.columnsY (D.lastPathColumns false)
    (D.lastEntry D.m) (D.lastPathDetExp false 0) (D.paramY D.m) D.dualPairing :=
  dualPairingMatrix_spec D.isHCParam_paramY (D.isHCParam_lastPathColumns false zero_le)

/-- The hook number of the dual of the weight on `Y_m`: the square norm of the highest weight
polynomial for the pairing by differentiation, a positive integer. -/
def dualHook : ℤ := hookNumber (D.lastPathColumns false) (rankAt fun _ : D.Φ ↦ D.Y D.m)

/-- The hook number of the dual weight on the last path is positive. -/
lemma dualHook_pos : 0 < D.dualHook := hookNumber_pos

/-- The product of the hook number of the dual weight, `exp (x ^ 99 * b ^ 2)` and
`exp (x ^ 200 * b ^ 2)` is at most `exp (x ^ 201 * b ^ 2)`.
The factor with exponent `99` bounds the denominator and the factor with exponent `200` bounds
the last-path period. The exponent `201` absorbs both factors and the hook number. -/
lemma dualHook_mul_exp_le :
    D.dualHook * exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) ≤
      exp (D.x ^ 201 * D.b ^ 2) := by
  have h_hook : (D.dualHook : ℝ) ≤ (((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3 : ℕ) := by
    unfold dualHook
    exact_mod_cast hookNumber_le (boxes_lastPathColumns_le_natB_mul false zero_le)
  grw [h_hook, ← le_exp_of_log_le]
  simpa [log_mul, NeZero.ne] using D.le_of_hasLogBound

section Delta

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) (x : Gf D.E (D.Y D.m)) (v : D.DualVector)

/-- Let `ϑ` be an `m`-fold twist, `x` a finite point of `Y_m`, `v` a vector of the dual weight,
`δ_x(v)` the automorphic delta form on `Y_m` with value `v` on the class of `x`, and `φ` a
form in `GridLevelForm`. Then the pair `(δ, φ)` satisfies `FixedByOuterLevels ϑ`: as algebraic
forms, `δ` is fixed by the integral points of `Y_m` congruent to `1` modulo `gridModulus ϑ`, and `φ`
by the level at the upper starting node of `Ỹ^m_0`, the integral points congruent to `1` modulo the
part of that modulus that does not depend on `ϑ`. -/
lemma fixedByOuterLevels_lastPathConjDelta (φ : D.GridLevelForm D.m) :
    FixedByOuterLevels ϑ fun z : Bool ↦
      z.rec (Space.automorphicDeltaForm (D.spaceY D.m)
        (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v) φ.val := by
  -- the level at the lower starting node is the principal level of `gridModulus ϑ`, which lies in `levelY`.
  have h_level : gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (false, 0, D.m) ≤ D.levelY ϑ D.m := by
    refine Subgroup.map_mono fun k hk ↦ funext fun i ↦ Units.ext ?_
    -- Reduction modulo the place of index `i` factors through reduction modulo `gridModulus ϑ`.
    have h_red : (gridModulus ϑ).reductionGL k = 1 := hk
    have h_place : (D.levelPlaces ϑ.toTameChar).placeAt i ∈ (gridModulus ϑ).places :=
      places_levelModulus.ge ⟨i, rfl⟩
    simpa using! congrArg (fun u ↦ u.1.map (modulusResidue _ h_place)) h_red
  let e := (D.gridSpace 0 true 0 D.m).algFormEquiv (D.isHCParam_lastPathColumns true zero_le)
    (principalLevel (D.LastPathIndex true 0) D.gridLevelGen)
  have h_symm : (e.symm φ).1 =
      (D.gridSpace 0 true 0 D.m).toAlgForm (D.isHCParam_lastPathColumns true zero_le) φ.1 := rfl
  refine Bool.forall_bool.2 ⟨?_, ?_⟩
  · let delta := deltaForm (K := D.levelY ϑ D.m) stdEmbFin
      ((stdSpace D.E (D.Y D.m)).weightRep (D.lastPathColumns false) (D.lastPathDetExp false 0)) 1 x v
    show (D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le)
      (Space.automorphicDeltaForm (D.spaceY D.m)
        (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v) ∈ _
    erw [Space.toAlgForm_automorphicDeltaForm (D.spaceY D.m)
      (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v]
    exact levelSpace_anti h_level delta.2
  · show (D.gridSpace 0 true 0 D.m).toAlgForm (D.isHCParam_lastPathColumns true zero_le) φ.1 ∈ _
    rw [← h_symm]
    exact levelSpace_anti (gridNodeLevel_le_principalLevel (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true) (gridModulus_one_ideal (D := D))
        (true, 0, D.m)) (e.symm φ).2

-- Keep the analytic type kernel sealed while comparing the two form models.
seal HCParam.dsKernel in
/-- Pairing with a delta form reads a value. Let `ϑ` be an `m`-fold twist, `x` a finite point of
`Y_m`, `v` a vector of the dual weight and `y` a form on `Y₀`. The index of the level times the
integral of the automorphic delta form `δ_x(v)` against the chain of lifts
`lowerChainUpTo ϑ m y` is the pairing of `v` with the value at `x` of `lowerChain ϑ y`, the same
chain with values in algebraic forms, divided by the dimension of the weight.

The division by the dimension of the weight is the factor in Schur's orthogonality relations for
matrix coefficients of irreducible representations of compact groups, here for the weight on `Y_m`
paired with its dual. -/
lemma integral_lastPathConjDelta_mul (y : D.PrincipalForm (D.spaceY 0)) :
    stdLevelIndex (D.levelY ϑ D.m) *
        ∫ g : UnitaryGroups.G D.E (D.signsY D.m),
          (Space.automorphicDeltaForm (D.spaceY D.m)
            (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v).val g *
              D.lowerChainUpTo ϑ D.m y g ∂(D.spaceY D.m).quotMeasure =
      (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).val x) /
        card (WeylIndex (D.Y D.m) D.columnsY) := by
  have h_fix (k : Gf D.E (D.Y D.m)) (hk : k ∈ D.levelY ϑ D.m) :
      algFormRep D.columnsY (D.lastEntry D.m) k (D.lowerChain ϑ y) = D.lowerChain ϑ y :=
    (D.lowerChainAtLevel ϑ y).algFormRep_eq_self_of_mem hk
  -- The integral is a class sum, which the delta form reduces to its term at `x`.
  let L (g : Gf D.E (D.Y D.m)) : D.DualVector →+ ℂ :=
    .mk' (fun w ↦ w ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).1 g) fun w w' ↦
      add_dotProduct w w' _
  let delta := deltaForm (K := D.levelY ϑ D.m) stdEmbFin
    ((stdSpace D.E (D.Y D.m)).weightRep (D.lastPathColumns false) (D.lastPathDetExp false 0)) 1 x v
  let automorphicDelta := Space.automorphicDeltaForm (D.spaceY D.m)
    (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v
  let f (g : Gf D.E (D.Y D.m)) : ℂ := L g (delta.1.1 g)
  have h_integral : ∫ g : UnitaryGroups.G D.E (D.signsY D.m),
      automorphicDelta.val g * D.lowerChainUpTo ϑ D.m y g ∂(D.spaceY D.m).quotMeasure =
        (card (WeylIndex (D.Y D.m) D.columnsY) * stdLevelIndex (D.levelY ϑ D.m) : ℂ)⁻¹ *
          classIntegral stdRatPoints (D.levelY ϑ D.m) f := by
    let δ := delta.1
    let B (g : Gf D.E (D.Y D.m)) :=
      (dotProductBilin ℂ ℂ).compl₂ (D.dualPairing.map (↑)).mulVecLin (δ.val g)
    have h_readback :
        (D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le)
          automorphicDelta = δ :=
      Space.toAlgForm_automorphicDeltaForm (D.spaceY D.m)
        (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v
    have h_delta : ofAlgForm (-(D.paramY D.m)) (D.signsY D.m) δ = automorphicDelta.val :=
      (congrArg (ofAlgForm (-(D.paramY D.m)) (D.signsY D.m)) h_readback).symm.trans
        (ofAlgForm_toAlgForm (V := D.spaceY D.m)
          (D.isHCParam_lastPathColumns false zero_le) automorphicDelta)
    have h_chain : ofAlgForm (D.paramY D.m) (D.signsY D.m) (D.lowerChain ϑ y) =
        (D.lowerChainUpTo ϑ D.m y).val :=
      ofAlgForm_toAlgForm D.isHCParam_paramY (D.lowerChainUpTo ϑ D.m y)
    have h_auto : (D.spaceY D.m).IsAutomorphic (ofAlgForm (-(D.paramY D.m)) (D.signsY D.m) δ) :=
      isAutomorphic_algFormCoeff (L := gramForm (highestVector (D.lastPathColumns false)
        (-(D.paramY D.m)))) δ
    have h_pair := integral_mul_eq_classIntegral (V := D.spaceY D.m)
      (φ := D.lowerChain ϑ y) D.isHCParam_paramY (D.levelY ϑ D.m) h_auto B
      (D.isDualPairing_dualPairing.ofAlgForm_eq_bilin (D.signsY D.m) δ)
    have h_product := congrArg₂ (fun a b : UnitaryGroups.G D.E (D.signsY D.m) → ℂ ↦
      ∫ g, a g * b g ∂(D.spaceY D.m).quotMeasure) h_delta h_chain
    exact h_product.symm.trans h_pair
  have h_sum : classSum stdRatPoints (D.levelY ϑ D.m) f = L x v := by
    refine classSum_deltaForm L fun γ k ↦ ?_
    have h_value : (D.lowerChain ϑ y).1 ((stdSpace D.E (D.Y D.m)).embFin γ * x * k.1) =
        (stdSpace D.E (D.Y D.m)).weightRep D.columnsY (D.lastEntry D.m) γ
          ((D.lowerChain ϑ y).1 x) := by
      have h_right : (D.lowerChain ϑ y).1 ((stdSpace D.E (D.Y D.m)).embFin γ * x * k.1) =
          (D.lowerChain ϑ y).1 ((stdSpace D.E (D.Y D.m)).embFin γ * x) :=
        congrFun (congrArg Subtype.val (h_fix k.1 k.2)) _
      exact h_right.trans ((D.lowerChain ϑ y).property.2 γ x)
    simpa [L, h_value] using! D.isDualPairing_dualPairing.invariant ..
  rw [h_integral, classIntegral_eq_classSum, h_sum]
  · simp [L, field, -Fintype.card_pi]
  · intro k hk g
    have h_left : delta.1.1 (g * k) = delta.1.1 g := by
      simpa using! congrFun (congrArg Subtype.val (delta.2 ⟨k, hk⟩)) g
    have h_right : (D.lowerChain ϑ y).1 (g * k) = (D.lowerChain ϑ y).1 g :=
      congrFun (congrArg Subtype.val (h_fix k hk)) g
    simp only [f, L, AddMonoidHom.mk'_apply, h_left, h_right]

/-- If `x` is integral above `p` and `w` is an integer vector, then the delta form `δ_x(w)` has
`p`-adic gauge at most `1` at every point. -/
lemma weylGauge_lastPathConjDelta_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hx : x ∈ integralAbove (D.Y D.m) p)
    (w : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ) (g : Gf D.E (D.Y D.m)) :
    weylGauge (D.lastPathColumns false) (D.lastPathDetExp false 0) g
      (((D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le)
        (Space.automorphicDeltaForm (D.spaceY D.m)
          (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x fun i ↦ w i)).val g) ≤ 1 := by
  erw [Space.toAlgForm_automorphicDeltaForm (D.spaceY D.m)
      (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x (fun i ↦ w i)]
  refine (weylGauge_deltaForm_le (n := D.Y D.m) (by simp)).trans ?_
  simp [IsUltrametricDist.norm_intCast_le_one, weylGauge_le_one_iff, hx]

/-- The conjugates of the values of the delta form `δ_x(v)` are no longer than those of `v`, because
the level `levelY ϑ m` is sufficiently small. -/
lemma weylNormSq_lastPathConjDelta_le (σ : ℂ ≃+* ℂ) (g : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ ((D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le)
      (Space.automorphicDeltaForm (D.spaceY D.m)
        (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v)).val g) ≤
      weylNormSq (σ ∘ v) := by
  erw [Space.toAlgForm_automorphicDeltaForm (D.spaceY D.m)
      (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v]
  refine (weylNormSq_deltaForm_le (n := D.Y D.m) (by simp) σ x v g).trans ?_
  simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..)
    (card_lastPathIndex_le false zero_le : card (D.LastPathIndex false 0) ≤ 2 * D.n D.m)]

end Delta

/-- The pairing at a point is the last-path period with the explicit dimension and level factors. -/
lemma dualPairing_eq_mul_lastPathPeriod (D : Data P) {c : D.MFoldTwist → ℂˣ} {β : ℂ}
    (hβ : D.IsFirstPathPeriodTransfer c β)
    (ϑ : D.MFoldTwist) (φ : D.GridLevelForm D.m) (x : Gf D.E (D.Y D.m)) (v : D.DualVector) :
    let r := D.transposedChainPeterssonMap D.gridRestrictionPoint
    v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ((c ϑ / c 1 : ℂ) • D.lowerChain ϑ (r φ)).val x =
      lowerChainPairingFactor (D.Y D.m) D.columnsY
        (firstPathIntegralFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y β) (c 1) *
        lastPathPeriod (D.lastPathDatumFromFirst ϑ) (fun z : Bool ↦
          z.rec (Space.automorphicDeltaForm (D.spaceY D.m)
            (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v) φ.val) := by
  intro r
  have h_value :
      (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ (r φ)).1 x) /
          card (WeylIndex (D.Y D.m) D.columnsY) =
        (firstPathIntegralFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y β) *
          (lastPathPeriod (D.lastPathDatumFromFirst ϑ) (fun z ↦
            z.rec (Space.automorphicDeltaForm (D.spaceY D.m)
              (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) x v) φ.1) / c ϑ) :=
    (integral_lastPathConjDelta_mul ϑ x v (r φ)).symm.trans
      (D.integral_lowerChainUpTo_eq_lastPathPeriod hβ ϑ _ φ)
  simpa [lowerChainPairingFactor, field, mul_comm (c ϑ : ℂ), mulVec_smul, -Fintype.card_pi] using h_value

end New.Data

end
