module

public import New.LowerBound.GridPaths.PathData
public import New.LowerBound.Chain.Moduli
public import New.LowerBound.ComparisonGeometry.GluedLattices
public import New.AutomorphicForm.Levels.TwistLevelContainment
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import New.LowerBound.ComparisonGeometry.ComparisonData
public import New.AutomorphicForm.Levels.ExchangeModuli
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import New.ThetaLift.UpperRow.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks

/-!
# Diagonal periods of the first columns

A simultaneous block translation of two forms leaves the diagonal period unchanged.
At the origin this period is represented by the diagonal Petersson map into the space
of forms fixed by the chosen level. The equivariance of the first-column form maps
gives the effect of translating the tuple in the diagonal period of those maps.

The comparison of the two residue-ring levels in the columns uses the share of
invertible matrices, which is preserved by the surjective local reduction map.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

noncomputable section

namespace New.Data

/-!
## Periods on the diagonal and translates along the first column

The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` does not see a common translation.
-/
section GridStart

open Function Matrix Fintype Finset Exchange Rows Ideal Quotient Space Gf LevelPlaces

variable {P : Parameters}

/-- The mean of the indicator of the invertible matrices over a finite ring is the share of
invertible matrices. -/
lemma finMean_isUnit_indicator {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype R]
    [DecidablePred fun x : Matrix n n R ↦ IsUnit x] [Fintype (GL n R)] :
    finMean (fun x : Matrix n n R ↦ if IsUnit x then (1 : ℂ) else 0) =
      card (GL n R) / card R ^ card n ^ 2 := by
  simp [finMean, card_congr of.symm, sq, pow_mul, ↓finsum_eq_sum_of_fintype,
    (card_congr (.ofInjective _ Units.val_injective)).trans (card_subtype IsUnit)]

/-- The edges of a first column in the two grids are disjoint. -/
lemma disjoint_edges_column {D : Data P} {b : ℕ} (hb : b ≤ D.m) :
    Disjoint ((GridPath.column hb).edges false) ((GridPath.column hb).edges true) := by
  rw [disjoint_left]
  rintro ⟨u, v⟩ h_false h_true
  have hu_false : u.1 = false := (GridPath.eq_and_le_of_mem_edges h_false).1
  have hu_true : u.1 = true := (GridPath.eq_and_le_of_mem_edges h_true).1
  simp [hu_false] at hu_true

/-- Reduction modulo `𝔪₀ = π_M Q` from the residue ring of `𝔪 = 𝔟Q` (`reduceToTriangle ϑ false`, for
the grid of the `Y`) is a local homomorphism, because the two moduli have the same primes. -/
instance (D : Data P) (ϑ : D.MFoldTwist) : IsLocalHom (reduceToTriangle ϑ false) where
  -- A unit modulo an ideal `I` is a unit modulo `I ^ D.natB`, which lies in the ideal of `𝔪`.
  map_nonunit := Quot.ind fun _ h ↦
    ((isUnit_mk_pow_iff_isUnit_mk _ (NeZero.ne D.natB)).2 h).map
      (factor (by simp [levelModulus, mul_pow, mul_mono, pow_le_self NeZero.out]))

/-- The ratio of residue-ring sizes at the trivial twist, raised to the dimension of the
matrix space on `Y j`, namely the square of the dimension of `Y j`. -/
def triangleLevelFactor (D : Data P) (j : ℕ) : ℂ :=
  ((card (D.triangleModulus false 1).ResidueRing : ℂ) / card (D.gridModulus 1).ResidueRing) ^
    card (D.Y j) ^ 2

/-- Let `π_M = D.piM`, let `Q` be the product of the places of a twist `ϑ`, and put `𝔪₀ = π_M Q` and
`𝔪 = π_M ^ D.natB * Q` (`gridModulus ϑ`). For the space `Y_j` at the node `(false, 0, j)`, the order
`triangleGLCard false ϑ j` of `GL(Y_j)` modulo `𝔪₀` is `triangleLevelFactor D j` times
`levelIndex ϑ false 0 j`. -/
lemma triangleGLCard_eq_mul_levelIndex (D : Data P) (j : ℕ) (ϑ : D.MFoldTwist) :
    D.triangleGLCard false ϑ j = D.triangleLevelFactor j * levelIndex ϑ false 0 j := by
  let R₀ : Type := (D.triangleModulus false ϑ).ResidueRing
  let R : Type := (gridModulus ϑ).ResidueRing
  have h_index : levelIndex ϑ false 0 j = card (GL (D.Y j) R) :=
    levelIndex_eq_card_GL_twisted (ϑ := ϑ) j
  -- The reduction from `𝔪` to `𝔪₀` is onto and local, so it keeps the share of invertible
  -- matrices, which is the mean of their indicator.
  have h_share : (D.triangleGLCard false ϑ j : ℂ) / card R₀ ^ card (D.Y j) ^ 2 =
      card (GL (D.Y j) R) / card R ^ card (D.Y j) ^ 2 := by
    let π := (reduceToTriangle ϑ false).mapMatrix (m := D.Y j)
    have h_surj : Surjective (reduceToTriangle ϑ false) := factor_surjective _
    have h_unit (x : Matrix (D.Y j) (D.Y j) R) : IsUnit (π x) ↔ IsUnit x := by
      simp [π, isUnit_iff_isUnit_det, ← RingHom.map_det, -RingHom.mapMatrix_apply]
    calc _ = finMean fun x ↦ if IsUnit (π x) then (1 : ℂ) else 0 :=
        finMean_isUnit_indicator.symm.trans (finMean_comp_surjective π.toAddMonoidHom
          h_surj.comp_left.comp_left fun x ↦ if IsUnit x then 1 else 0).symm
      _ = _ := by simpa only [h_unit] using finMean_isUnit_indicator
  -- In the ratio of the norms of `𝔪₀` and `𝔪` the factor from the primes of `ϑ` cancels.
  have h_ratio : (card (D.triangleModulus false 1).ResidueRing / card
    (D.gridModulus 1).ResidueRing : ℂ) =
      card R₀ / card R := by simp [R₀, R, card_residueRing_twistModulus, mul_div_mul_right,
        prod_eq_zero_iff]
  rw [triangleLevelFactor, h_index, h_ratio, div_pow, div_mul_comm, ← h_share, div_mul_cancel₀ _ (by simp)]

/-- The period of a conjugate form `y` on `Y^j_j` (grid `false`) and a form `φ` on `Ỹ^j_j` (grid
`true`) at the real point `g` does not change when `y` is translated by a finite adelic point `u` of
the unitary group and `φ` by the block matrix `diag(u, 1)`. -/
lemma diagonalPeriodForm_formRep (D : Data P) (ϑ : D.MFoldTwist) {j : ℕ} {hj : j ≤ D.m}
    {g : GInf D.E (D.gridSigns true 0 j j)} (u : Gf D.E (D.GridIndex false j j))
    (y : D.GridForm false j j) (φ : D.GridForm true j j) :
    diagonalPeriodForm ϑ hj g
        ((D.gridSpace 0 false j j).formRep (D.gridKernel false j j true) u y)
        ((D.gridSpace 0 true j j).formRep (D.gridKernel true j j true)
          (U.block (D.gridDiagEquiv j) (u, 1)) φ) =
      diagonalPeriodForm ϑ hj g y φ := by
  -- Both periods are integrals of `F`, the left one translated by `u`; `F` is invariant under the
  -- rational points, so its integral does not change.
  let ι (x : UnitaryGroups.G D.E (D.gridSigns false 0 j j)) : UnitaryGroups.G D.E (D.gridSigns true 0 j j) :=
    .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj)
      (.sum (x, 1, (gridModulus ϑ).flipScalar ^ j))
  let F (x : UnitaryGroups.G D.E (D.gridSigns false 0 j j)) : ℂ := y.1 x * φ.1 (ι x * (g, 1))
  have h_rat : (gridSpace 0 false j j).Γ.FixesLeft F := fun γ hγ x ↦ by
    let γ' : UnitaryGroups.G D.E (D.gridSigns true 0 j j) :=
      .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj) (.sum (γ, 1))
    -- Membership in `Γ` is rationality; the block sum with `1` keeps it.
    have hγ' : γ' ∈ (gridSpace 0 true j j).Γ := by
      simp_all [γ', gridSpace_diag hj, mem_Gamma_iff_range, Space.reindex, Space.sum, ← map_inv,
        reindex_equiv (D.gridDiagEquiv j), -coe_units_inv, -RingHom.mem_range, fromBlocks_multiply]
    have h_mul : ι (γ * x) = γ' * ι x := by simp [ι, γ', ← map_mul]
    simp only [F, h_mul, mul_assoc, y.2.rat_mul _ hγ, φ.2.rat_mul _ hγ']
  have h_cont : Continuous F := y.2.continuous.mul (φ.2.continuous.comp (by fun_prop))
  have h_int (y : D.GridForm false j j) (φ : D.GridForm true j j) : diagonalPeriodForm ϑ hj g y φ =
      ∫ x, y.1 x * φ.1 (ι x * (g, 1)) ∂(D.gridSpace 0 false j j).quotMeasure := by
    exact diagonalPeriodForm_apply ϑ hj g y φ
  have h_mul (x) : ι (x * (1, u)) = ι x * (1, U.block (D.gridDiagEquiv j) (u, 1)) := by
    refine Prod.ext ?_ ?_
    · simp [ι, Prod.mul_def]
      rfl
    · refine .trans ?_ ((U.block _).map_mul (x.2, (gridModulus ϑ).flipScalar Unit ^ j) (u, 1))
      simp
      rfl
  rw [h_int, h_int, ← (integral_comp_mul_right u h_rat h_cont).1]
  simp only [F, h_mul] -- before `Prod.mul_def` takes the product in `h_mul` apart
  simp [Prod.mul_def]

/-- Let `𝔟` be `D.gridLevelGen = D.piM ^ D.natB`. A form `φ` in `D.GridLevelForm 0`, that is of
level `𝔟` on `Ỹ^0_0`, is fixed under `formRep` by the block matrix
`U.block (D.gridDiagEquiv 0) (u, 1)`, written `diag(u, 1)`, for every `u` on `Y₀` in
`principalLevel` of `𝔟`. -/
lemma formRep_block_one_eq_self (D : Data P) (φ : D.GridLevelForm 0)
    {u : Gf D.E (D.GridIndex false 0 0)}
    (hu : u ∈ principalLevel (D.GridIndex false 0 0) D.gridLevelGen) :
    (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true)
      (U.block (D.gridDiagEquiv 0) (u, 1)) φ.val = φ.val := by
  have h_mem : U.block (D.gridDiagEquiv 0) (u, 1) ∈
      principalLevel (D.GridIndex true 0 0) D.gridLevelGen := by
    obtain ⟨hu_Kf, hu_entry⟩ := hu
    refine ⟨by simp_all [mem_stdLevel, reindex_equiv (D.gridDiagEquiv 0), Matrix.one_apply],
      (D.gridDiagEquiv 0).surjective.forall₂.2 ?_⟩
    -- Off the block of `u` the entries are those of the identity, so there the witness is `0`.
    rintro (i | i) (j | j) <;> simp_all [Matrix.one_apply]
    all_goals exact ⟨0, by simp⟩
  exact (φ.2 ⟨_, h_mem⟩).trans (one_smul ℂ φ.1)

/-- At the node `Y^0_0` of grid `Y`, the kernel `gridKernel false 0 0 true`, that of the conjugate
forms `GridForm false 0 0`, is the complex conjugate (`star`) of `gridKernel false 0 0 false`, the
kernel of the forms on `Y^0_0`. -/
lemma gridKernel_zero_true_eq_star (D : Data P) :
    D.gridKernel false 0 0 true = star (D.gridKernel false 0 0 false) :=
  (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).right

/-- The conjugate of the trivial-twist diagonal period, with the form on the added line's
space supplied first. It is conjugate-linear in that form and linear in the form on `Y₀`. -/
noncomputable def conjugateDiagonalPeriod (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    D.GridForm true 0 0 →ₗ⋆[ℂ]
      ((D.gridSpace 0 false 0 0).Form (D.gridKernel false 0 0 false) →ₗ[ℂ] ℂ) :=
  (diagonalPeriodForm 1 zero_le g ∘ₛₗ conjForm D.gridKernel_zero_true_eq_star).flip.compr₂ₛₗ
    (starLinearEquiv ℂ).toLinearMap

/-- For the trivial twist, Petersson pairing after translation of the restriction is the diagonal
period of the conjugate form on `Y₀`. -/
lemma petersson_gridRestriction_eq_diagonalPeriodForm (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0))
    (y : (D.gridSpace 0 false 0 0).Form (D.gridKernel false 0 0 false))
    (F : D.GridForm true 0 0) :
    (D.spaceY 0).petersson y.val
      (fun x : G D.E (D.signsY 0) ↦ F
        (Mul.mul (α := G D.E (D.gridSigns true 0 0 0))
          (G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm (.sum (x, 1))) (g, 1))) =
    diagonalPeriodForm 1 zero_le g (conjForm D.gridKernel_zero_true_eq_star y) F := by
  simp [petersson, diagonalPeriodForm_apply]
  rfl

/-- Every form has an open level, so the finite adelic representation at the origin is smooth. -/
lemma isSmoothRep_gridFormAtOrigin (D : Data P) :
    IsSmoothRep ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)) :=
  ⟨fun y ↦ by
    obtain ⟨K, hK⟩ := y.2.exists_level
    filter_upwards [K.mem_nhds_one] with k hk using Subtype.ext (funext (hK k hk))⟩

/-- The space of forms at the origin fixed by the chosen level is finite-dimensional, since the
kernel is cuspidal and that level is open. -/
lemma finite_gridFormAtChosenLevel (D : Data P) :
    Module.Finite ℂ (D.PrincipalForm (D.spaceY 0)) :=
  finite_levelSpace (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).left
    ⟨D.chosenLevel, isOpen_levelOf⟩

/-- The period with a form `φ` on `Ỹ^0_0`, as a functional of the forms `y` on `Y₀`, is a Petersson
product. The chosen places are the prime divisors of `π_M = D.piM`, and `J_M = D.chosenLevel` is the
group of integral points that reduce to `1` at them. The family `(D.levelPlaces ϑ).placeAt` adds the
places of the modulus `Q` of a twist `ϑ`, so its level `levelOf … ⊥` is the level `𝔪₀ = π_M Q`. The
space `GridLevelForm 0` consists of the forms on `Ỹ^0_0` of principal level `𝔟 = π_M ^ D.natB`. At
a real point `g` there is a linear map `periodRepr` from it to the forms on `Y₀` of level `J_M` such
that, for every `ϑ` and every form `y` on `Y₀` of level `𝔪₀`, the Petersson product of `y` and
`periodRepr φ` is the period at `g` of the conjugate of `y` and `φ`.
The former name `diagonalPeterssonFunctional` referred to the functional of the form on `Y₀`
represented by this map. -/
noncomputable def diagonalPeterssonMap (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    D.GridLevelForm 0 →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  let ρ := (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)
  letI : IsSmoothRep ρ := isSmoothRep_gridFormAtOrigin D
  letI : Module.Finite ℂ (levelSpace ρ D.chosenLevel) :=
    finite_gridFormAtChosenLevel D
  LinearMap.applyₗ 1 ∘ₗ LinearMap.adjoint.toLinearMap ∘ₛₗ
    (D.conjugateDiagonalPeriod g).domRestrict₁₂ (D.GridLevelForm 0) (D.PrincipalForm (D.spaceY 0))

/-- At the chosen level the inner product against the diagonal Petersson map is the conjugate
diagonal period. This is the adjoint evaluation defining the map. -/
lemma diagonalPeterssonMap_inner (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) (φ : D.GridLevelForm 0)
    (y : D.PrincipalForm (D.spaceY 0)) :
    innerₛₗ ℂ (D.diagonalPeterssonMap g φ).val y.val = D.conjugateDiagonalPeriod g φ y.val := by
  let ρ := (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)
  have : IsSmoothRep ρ := isSmoothRep_gridFormAtOrigin D
  have : Module.Finite ℂ (levelSpace ρ D.chosenLevel) :=
    finite_gridFormAtChosenLevel D
  simpa [diagonalPeterssonMap] using!
    ((D.conjugateDiagonalPeriod g φ).domRestrict (levelSpace ρ D.chosenLevel)).adjoint_inner_left y 1

/-- The Petersson product with `D.diagonalPeterssonMap g φ` is the diagonal period
at `g` of the conjugate of `y` and `φ`, for each twist whose level fixes `y`. -/
lemma diagonalPeterssonMap_spec (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    let periodRepr := D.diagonalPeterssonMap g
    ∀ (φ : D.GridLevelForm 0) (ϑ : D.MFoldTwist),
        ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
          (levelOf (D.levelPlaces ϑ).placeAt ⊥),
        (D.gridSpace 0 false 0 0).petersson y (periodRepr φ).val =
          diagonalPeriodForm ϑ zero_le g (conjForm D.gridKernel_zero_true_eq_star y) φ := by
  -- Averaging over the chosen level leaves both pairings unchanged.
  let ρ := (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)
  have he_star := D.gridKernel_zero_true_eq_star
  have : IsSmoothRep ρ := isSmoothRep_gridFormAtOrigin D
  let conjPeriod := D.conjugateDiagonalPeriod g
  have conjPeriod_apply (φ : D.GridForm true 0 0) (y) :
      conjPeriod φ y = star (diagonalPeriodForm 1 zero_le g (conjForm he_star y) φ) := rfl
  let periodRepr : D.GridLevelForm 0 →ₗ[ℂ] levelSpace ρ D.chosenLevel :=
    D.diagonalPeterssonMap g
  refine fun φ ϑ y hy ↦ star_injective ?_
  have h_petersson (u : Gf D.E (D.GridIndex false 0 0)) (hu : u ∈ D.chosenLevel) :
      innerₛₗ ℂ (periodRepr φ).1 (ρ u y) =
        star ((D.gridSpace 0 false 0 0).petersson y (periodRepr φ).val) := by
    have h_fix : ρ u (periodRepr φ).1 = (periodRepr φ).1 :=
      ((periodRepr φ).2 ⟨u, hu⟩).trans (one_smul ℂ (periodRepr φ).1)
    simpa [ρ, h_fix] using! inner_formRep u (periodRepr φ).1 y
  -- Translation by `J_M` does not change the period of the conjugate of `y` and `φ`.
  have h_period (u : Gf D.E (D.GridIndex false 0 0)) (hu : u ∈ D.chosenLevel) :
      conjPeriod φ (ρ u y) = star (diagonalPeriodForm ϑ zero_le g (conjForm he_star y) φ) := by
    lift u to stdLevel D.E (D.GridIndex false 0 0) using levelOf_le_stdLevel hu
    -- Take `v` supported on the places of `𝔟` and their conjugates, with `u * v` of level `𝔟`.
    -- Then `v` lies in `J_M` and is trivial at the places of `ϑ`, so it has level `𝔪₀` and fixes
    -- `y`, and `(u * v, 1)` fixes `φ`.
    obtain ⟨v, hv_supp, hv_red⟩ := exists_reductionGL_eq ((D.gridModulus 1).reductionGL u)⁻¹
    have huv : (u * v).1 ∈ principalLevel (D.GridIndex false 0 0) D.gridLevelGen :=
      (Modulus.mem_principalLevel_iff gridModulus_one_ideal (u * v)).2 (by simp [hv_red])
    have hv_chosen : v.1 ∈ D.chosenLevel := (D.chosenLevel.mul_mem_cancel_left hu).1
      (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen huv)
    have hv : v.1 ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥ := by
      refine D.chosenLevel_inf_trivialOn_le ϑ ⟨hv_chosen, ?_⟩
      -- At the primes of `ϑ` it is trivial: they are none of those on which it is supported.
      simp_all [places_twistModulus, IsChosen, mem_supportedOn.1 hv_supp,
        toAutChar_one_and_toTwist_one_and_Q_one,
        normQ_mem_and_notMem_of_mem_Q _ ϑ.1.1]
    calc conjPeriod φ (ρ u y)
      _ = star (diagonalPeriodForm ϑ zero_le g ((D.gridSpace 0 false 0 0).formRep
            (D.gridKernel false 0 0 true) (u * v).1 (conjForm he_star y)) φ) := by
        simp [conjPeriod_apply, ρ, diagonalPeriodForm_apply, ← mem_levelSpace_formRep_iff.1 hy v hv (_ * u.1)]
      _ = _ := by rw [← diagonalPeriodForm_formRep D ϑ (u * v).1 (conjForm he_star y),
        formRep_block_one_eq_self D φ huv]
  calc
    _ = innerₛₗ ℂ (periodRepr φ).1 (compactMean ρ D.chosenLevel y) :=
      (map_compactMean_of_const _ h_petersson).symm
    _ = conjPeriod φ (compactMean ρ D.chosenLevel y) :=
      D.diagonalPeterssonMap_inner g φ
        ⟨_, compactMean_mem_levelSpace (ρ := ρ) (H := D.chosenLevel) y⟩
    _ = _ := map_compactMean_of_const _ h_period

/-- Put `m = D.m` and `𝔪 = gridModulus ϑ`. Let `S` be a tuple of matrices modulo `𝔪`, one for each
pair of nodes, and `F` a form at the end `(z, 0, m)` of the first column. Let the family `g` of
invertible matrices modulo `𝔪` be `1` at that end, and let `k` be an integral lift of `g (z, 0, b)`,
equal to `1` if `b = m`. Translate `S` by `g`, map `F` down the column to `(z, 0, b)` by `formMap`,
and translate the image on the right by `k`. The result is the image of `F` for `S` times
`edgeCharProd g`, the product over the edges from `p` to `q` of the column of their characters at
`det (g q) / det (g p)`. -/
lemma formRep_formMap_column_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    {z : Bool} {b : ℕ} (hb : b ≤ D.m)
    (hg_end : g (z, 0, D.m) = 1) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m)
    (k : stdLevel D.E (D.NodeIndex (z, 0, b))) (hk : g (z, 0, b) = (gridModulus ϑ).reductionGL k)
    (hk_end : b = D.m → k = 1) :
    (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.val
        ((GridPath.column hb).formMap (tupleAction g S) z F) =
      edgeCharProd g ((GridPath.column hb).edges z) • (GridPath.column hb).formMap S z F := by
  -- Downward induction on `b`: across the edge from `(0, b)` to `(0, b + 1)` the translation by
  -- `k` becomes one by a lift `u` of `g (z, 0, b + 1)`, at the price of the character of the edge.
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.formMap, GridPath.edges, edgeCharProd, hk_end rfl]
  | of_succ b hb ih =>
    let u : stdLevel D.E (D.NodeIndex (z, 0, b + 1)) :=
      if b + 1 = D.m then 1 else Rows.liftMod (g (z, 0, b + 1))
    have hu : g (z, 0, b + 1) = (gridModulus ϑ).reductionGL u := by grind [reductionGL_liftMod]
    have h_edge (x : D.GridForm z 0 (b + 1)) :
        (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.1
            (transposedMove (tupleAction g S (columnEdge z 0 b)) x) =
          edgeCharProd g {columnEdge z 0 b} • transposedMove (S (columnEdge z 0 b))
            ((D.gridSpace 0 z 0 (b + 1)).formRep (D.gridKernel z 0 (b + 1) true) u.1 x) := by
      simp only [tupleAction, hk, hu]
      -- The Weil representation moves the translations from the matrix to the two forms.
      refine ((D.isEdgeFamily_grid_succ_right (z := z) id zero_le hb).isArrow_modDatum.2
        |>.formRep_formLift_of_eq_smul (pairWeil_modDatum_single k u) _).trans ?_
      simp [gridChar_det, edgeCharProd, edgeChar, hk, hu, div_eq_mul_inv]
      rfl -- Both sides are the transposed lift that defines `transposedMove`.
    have he : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by
      intro h_mem
      obtain ⟨-, -, h_le, -⟩ := GridPath.eq_and_le_of_mem_edges h_mem
      simp at h_le
    simp only [GridPath.column_of_lt hb, GridPath.formMap, GridPath.edges, LinearMap.comp_apply]
    rw [h_edge, ih u hu (ite_eq_left ·), map_smul, smul_smul]
    simp [edgeCharProd, prod_insert he]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, that is `1`
at the ends `(z, 0, D.m)` of both first columns and is the block matrix `diag(g (false, 0, 0), 1)`
at `(true, 0, 0)`. Map a conjugate form `y'` on `Y_m` and a form `φ` on `Ỹ^m_0` down these columns
by the matrices `S`, and take the period at the real point `gInf`. Replacing the matrix from `p` to
`q` by `(g q)⁻¹ * S (p, q) * g p` multiplies this period by `edgeCharProd`, the product over the
edges of both columns of their characters at `det (g q) / det (g p)`. -/
lemma diagonalPeriodForm_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg_end : ∀ z : Bool, g (z, 0, D.m) = 1)
    (hg_diag : g (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (g (false, 0, 0)))
    (gInf : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
    (φ : D.GridForm true 0 D.m) (S : EdgeTuple ϑ) :
    diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) false y')
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) true φ) =
      edgeCharProd g (TwoGridPath.first D.m).edges * diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap S false y')
        ((GridPath.column D.m.zero_le).formMap S true φ) := by
  -- A lift `u` of `g (false, 0, 0)` translates both forms, and the period does not see it.
  let u : stdLevel D.E (D.NodeIndex (false, 0, 0)) := Rows.liftMod (g (false, 0, 0))
  have hu : (gridModulus ϑ).reductionGL u = g (false, 0, 0) := reductionGL_liftMod _
  have h_block := block_mem_stdLevel (D.gridDiagEquiv 0) u 1
  have h_red := map_stdLevel_block (gridModulus ϑ).reduction (D.gridDiagEquiv 0) u 1
  let u' : stdLevel D.E (D.NodeIndex (true, 0, 0)) :=
    ⟨U.block (D.gridDiagEquiv 0) (u.1, 1), h_block⟩
  have hu' : g (true, 0, 0) = (gridModulus ϑ).reductionGL u' := by
    refine hg_diag.trans (.trans ?_ h_red.symm)
    simp [← hu, Modulus.reductionGL]
  have hm : 0 ≠ D.m := by simp [m_eq_two_mul_varrho_add_two]
  let p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_char : edgeCharProd g (TwoGridPath.first D.m).edges =
      edgeCharProd g (p.edges false) * edgeCharProd g (p.edges true) :=
    prod_union (disjoint_edges_column _)
  have h_false : (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) u.1
        (p.formMap (tupleAction g S) false y') =
      edgeCharProd g (p.edges false) • p.formMap S false y' :=
    formRep_formMap_column_tupleAction _ (hg_end false) S y' u hu.symm (absurd · hm)
  have h_true : (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true) u'.1
        (p.formMap (tupleAction g S) true φ) =
      edgeCharProd g (p.edges true) • p.formMap S true φ :=
    formRep_formMap_column_tupleAction _ (hg_end true) S φ u' hu' (absurd · hm)
  calc
    _ = diagonalPeriodForm ϑ zero_le gInf
          ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) u.1
            (p.formMap (tupleAction g S) false y'))
          ((D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true) u'.1
            (p.formMap (tupleAction g S) true φ)) :=
      (diagonalPeriodForm_formRep D ϑ u.1 _ _).symm
    _ = _ := by
      rw [h_false, h_true, h_char, LinearMap.map_smul₂, map_smul, smul_smul, smul_eq_mul]

end GridStart

end New.Data
