module

public import New.LowerBound.GridPaths.PathData
public import New.LowerBound.Chain.Moduli
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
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
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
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
public import AutomorphicTheory.AutomorphicForm.General.PrincipalLevelBlocks
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ApartLevelPlaces
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces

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

namespace AutomorphicForm.LevelPlaces

open Ideal Quotient

/-- Reduction from the residue modulus with chosen exponent `b > 0` to exponent
`1` is local because the moduli have the same prime factors. -/
lemma isLocalHom_factor_levelModulus_one {E : Type} [Field E] [CMType E]
    (S : LevelPlaces E) (b : ℕ) [NeZero b]
    (h : (S.levelModulus b).ideal ≤ (S.levelModulus 1).ideal) :
    IsLocalHom (Ideal.Quotient.factor h) where
  map_nonunit := Quot.ind fun _ hu ↦
    ((isUnit_mk_pow_iff_isUnit_mk _ (NeZero.ne b)).2 hu).map
      (factor (by simp [levelModulus, mul_pow, mul_mono, pow_le_self NeZero.out]))

end AutomorphicForm.LevelPlaces

namespace UnitaryGroups.Space

/-- The finite adelic action on forms is smooth, since each form has an open level. -/
lemma isSmoothRep_formRep {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (e : GInf E s → ℂ) : IsSmoothRep (V.formRep e) :=
  ⟨fun y ↦ by
    obtain ⟨K, hK⟩ := y.2.exists_level
    filter_upwards [K.mem_nhds_one] with k hk using Subtype.ext (funext (hK k hk))⟩

open Function Matrix in
/-- Simultaneous right translation by `u` and its block inclusion preserves the
period integral of two forms along the inclusion with an added line. -/
lemma integral_blockRestriction_mul_formRep
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (V : Space E n s) (W : Space E n' t)
    (ε : ℤˣ) (σ : n ⊕ Unit ≃ n') (hs : Sum.elim s (fun _ : Unit ↦ ε) ∘ σ.symm = t)
    (hW : W = (V.sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ hs)
    (a : Gf E Unit) (g : GInf E t) (u : Gf E n)
    {e : GInf E s → ℂ} {f : GInf E t → ℂ} (y : V.Form e) (φ : W.Form f) :
    (∫ x, (V.formRep e u y).1 x *
      (W.formRep f (U.block σ (u, 1)) φ).1
        (G.reindex σ hs (G.sum (x, 1, a)) * (g, 1)) ∂V.quotMeasure) =
    ∫ x, y.1 x * φ.1 (G.reindex σ hs (G.sum (x, 1, a)) * (g, 1)) ∂V.quotMeasure := by
  let ι (x : G E s) : G E t := .reindex σ hs (.sum (x, 1, a))
  let F (x : G E s) : ℂ := y.1 x * φ.1 (ι x * (g, 1))
  have h_rat : V.Γ.FixesLeft F := fun γ hγ x ↦ by
    let γ' : G E t := .reindex σ hs (.sum (γ, 1))
    have hγ' : γ' ∈ W.Γ := by
      rw [hW]
      simp_all [γ', mem_Gamma_iff_range, Space.reindex, Space.sum, ← map_inv,
        reindex_equiv σ, -coe_units_inv, -RingHom.mem_range, Matrix.fromBlocks_multiply]
    have h_mul : ι (γ * x) = γ' * ι x := by simp [ι, γ', ← map_mul]
    simp only [F, h_mul, mul_assoc, y.2.rat_mul _ hγ, φ.2.rat_mul _ hγ']
  have h_cont : Continuous F := y.2.continuous.mul (φ.2.continuous.comp (by fun_prop))
  have h_mul (x) : ι (x * (1, u)) = ι x * (1, U.block σ (u, 1)) := by
    refine Prod.ext ?_ ?_
    · simp [ι, Prod.mul_def]
      rfl
    · refine .trans ?_ ((U.block σ).map_mul (x.2, a) (u, 1))
      simp
      rfl
  refine Eq.trans ?_ (integral_comp_mul_right (1, u) h_rat h_cont).1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  refine (congrArg₂ (· * ·) (Space.formRep_apply u y x)
    (Space.formRep_apply (U.block σ (u, 1)) φ (ι x * (g, 1)))).trans ?_
  simp only [F, h_mul]
  simp [Prod.mul_def]

/-- Reverse the inputs and conjugate the diagonal period after passing the first
form through the conjugation map. -/
noncomputable def conjugateDiagonalPeriod
    {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {e e' : GInf E s → ℂ} {f : GInf E t → ℂ}
    (he : e' = star e) (period : V.Form e' →ₗ[ℂ] W.Form f →ₗ[ℂ] ℂ) :
    W.Form f →ₗ⋆[ℂ] V.Form e →ₗ[ℂ] ℂ :=
  (period ∘ₛₗ conjForm he).flip.compr₂ₛₗ (starLinearEquiv ℂ).toLinearMap

section PeterssonMap

variable {E n n' : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
  {e : GInf E s → ℂ} {f : GInf E t → ℂ}
  (A : Submodule ℂ (V.Form e)) (B : Submodule ℂ (W.Form f)) [Module.Finite ℂ A]
  (period : W.Form f →ₗ⋆[ℂ] V.Form e →ₗ[ℂ] ℂ)

/-- Represent the conjugate diagonal period as a Petersson product on the finite
dimensional subspace `A`. For each input in `B`, this is the adjoint of the period
functional evaluated at one. This represents the functional formerly called
`diagonalPeterssonFunctional`. -/
noncomputable def diagonalPeterssonMap : B →ₗ[ℂ] A :=
  LinearMap.applyₗ 1 ∘ₗ LinearMap.adjoint.toLinearMap ∘ₛₗ period.domRestrict₁₂ B A

/-- On the chosen subspace, the Petersson product with the representing form gives
the conjugate period functional. -/
lemma diagonalPeterssonMap_inner (φ : B) (y : A) :
    innerₛₗ ℂ (diagonalPeterssonMap A B period φ).val y.val = period φ.val y.val := by
  simpa [diagonalPeterssonMap] using! ((period φ.val).domRestrict A).adjoint_inner_left y 1

end PeterssonMap

end UnitaryGroups.Space

namespace ThetaLift

open Exchange Finset Matrix Rows

/-- Along a column, equivariance of the individual downward maps multiplies
the form transported along the path by the product of its edge characters. -/
lemma formRep_formMap_column_tupleAction
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {𝔪 : Modulus E} {z : Bool} {m : ℕ} {s : ∀ a b : ℕ, ι (z, a, b) → ℤˣ}
    (V : ∀ a b, Space E (ι (z, a, b)) (s a b))
    (κ : ∀ a b, GInf E (s a b) → ℂ)
    (down : ∀ a b, Matrix (ι (z, a, b + 1)) (ι (z, a, b)) 𝔪.ResidueRing →
      (V a (b + 1)).Form (κ a (b + 1)) →ₗ[ℂ] (V a b).Form (κ a b))
    (right : ∀ a b, Matrix (ι (z, a + 1, b)) (ι (z, a, b)) 𝔪.ResidueRing →
      (V a b).Form (κ a b) →ₗ[ℂ] (V (a + 1) b).Form (κ (a + 1) b))
    (χ : GridNode × GridNode → MulChar 𝔪.ResidueRing ℂ)
    (g : GridNodeFamily 𝔪.ResidueRing ι) (hg_end : g (z, 0, m) = 1)
    (S : GridEdgeTuple 𝔪.ResidueRing ι)
    (h_edge : ∀ b < m, ∀ (k : stdLevel E (ι (z, 0, b))) (u : stdLevel E (ι (z, 0, b + 1))),
      g (z, 0, b) = 𝔪.reductionGL k → g (z, 0, b + 1) = 𝔪.reductionGL u →
      ∀ x, (V 0 b).formRep (κ 0 b) k.val (down 0 b (gridTupleAction g S (columnEdge z 0 b)) x) =
        gridEdgeCharProd χ g {columnEdge z 0 b} •
          down 0 b (S (columnEdge z 0 b)) ((V 0 (b + 1)).formRep (κ 0 (b + 1)) u.val x))
    {b : ℕ} (hb : b ≤ m) (F : (V 0 m).Form (κ 0 m))
    (k : stdLevel E (ι (z, 0, b))) (hk : g (z, 0, b) = 𝔪.reductionGL k)
    (hk_end : b = m → k = 1) :
    let map (T : GridEdgeTuple 𝔪.ResidueRing ι) :=
      gridPathFormMap V κ (fun a b ↦ down a b (T (columnEdge z a b)))
        (fun a b ↦ right a b (T (rowEdge z a b))) (GridPath.column hb)
    (V 0 b).formRep (κ 0 b) k.val (map (gridTupleAction g S) F) =
      gridEdgeCharProd χ g ((GridPath.column hb).edges z) • map S F := by
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, gridPathFormMap, GridPath.edges, gridEdgeCharProd, hk_end rfl]
  | of_succ b hb ih =>
    let u : stdLevel E (ι (z, 0, b + 1)) :=
      if b + 1 = m then 1 else Rows.liftMod (g (z, 0, b + 1))
    have hu : g (z, 0, b + 1) = 𝔪.reductionGL u := by grind [reductionGL_liftMod]
    have he : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by
      intro h_mem
      obtain ⟨-, -, h_le, -⟩ := GridPath.eq_and_le_of_mem_edges h_mem
      simp at h_le
    simp only [GridPath.column_of_lt hb, gridPathFormMap, GridPath.edges, LinearMap.comp_apply]
    rw [h_edge b hb k u hk hu, ih u hu (ite_eq_left ·), map_smul, smul_smul]
    simp [gridEdgeCharProd, prod_insert he]

/-- Applying an invertible matrix family to the tuple of edge matrices multiplies
the period of the transported forms by the product of the two column characters.
The two lifts at the origins are related by the block inclusion. -/
lemma diagonalPeriodForm_tupleAction
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {𝔪 : Modulus E} {m : ℕ} {s : ∀ z : Bool, ι (z, 0, 0) → ℤˣ}
    (V : ∀ z, Space E (ι (z, 0, 0)) (s z))
    (κ : ∀ z, GInf E (s z) → ℂ)
    (σ : ι (false, 0, 0) ⊕ Unit ≃ ι (true, 0, 0))
    (period : (V false).Form (κ false) →ₗ[ℂ] (V true).Form (κ true) →ₗ[ℂ] ℂ)
    (h_period : ∀ u y φ, period ((V false).formRep (κ false) u y)
      ((V true).formRep (κ true) (U.block σ (u, 1)) φ) = period y φ)
    (χ : GridNode × GridNode → MulChar 𝔪.ResidueRing ℂ)
    (g : GridNodeFamily 𝔪.ResidueRing ι)
    (hg_diag : g (true, 0, 0) = blockInlGL σ (g (false, 0, 0)))
    (S : GridEdgeTuple 𝔪.ResidueRing ι)
    (F : ∀ z, GridEdgeTuple 𝔪.ResidueRing ι → (V z).Form (κ z))
    (h_form : ∀ z (u : stdLevel E (ι (z, 0, 0))), g (z, 0, 0) = 𝔪.reductionGL u →
      (V z).formRep (κ z) u.val (F z (gridTupleAction g S)) =
        gridEdgeCharProd χ g ((GridPath.column (m := m) m.zero_le).edges z) • F z S) :
    period (F false (gridTupleAction g S)) (F true (gridTupleAction g S)) =
      gridEdgeCharProd χ g (TwoGridPath.first m).edges * period (F false S) (F true S) := by
  let u : stdLevel E (ι (false, 0, 0)) := Rows.liftMod (g (false, 0, 0))
  have hu : 𝔪.reductionGL u = g (false, 0, 0) := reductionGL_liftMod _
  let u' : stdLevel E (ι (true, 0, 0)) :=
    ⟨U.block σ (u.1, 1), block_mem_stdLevel σ u 1⟩
  have hu' : g (true, 0, 0) = 𝔪.reductionGL u' := by
    refine hg_diag.trans (.trans ?_ (map_stdLevel_block 𝔪.reduction σ u 1).symm)
    simp [← hu, Modulus.reductionGL]
  let p : GridPath 0 m 0 0 := .column m.zero_le
  have h_char : gridEdgeCharProd χ g (TwoGridPath.first m).edges =
      gridEdgeCharProd χ g (p.edges false) * gridEdgeCharProd χ g (p.edges true) :=
    prod_union (GridPath.disjoint_edges_of_ne _ _ Bool.false_ne_true)
  calc
    _ = period ((V false).formRep (κ false) u.1 (F false (gridTupleAction g S)))
          ((V true).formRep (κ true) u'.1 (F true (gridTupleAction g S))) :=
      (h_period u.1 _ _).symm
    _ = _ := by
      rw [h_form false u hu.symm, h_form true u' hu', h_char,
        LinearMap.map_smul₂, map_smul, smul_smul, smul_eq_mul]

end ThetaLift

namespace UnitaryGroups.Space

open AutomorphicForm.LevelPlaces Gf Ideal Weil.Rows

/-- The period along a positive line is represented on the chosen level. A lift of
the inverse reduction modulo the principal modulus can be supported away from
the twist places, so averaging over the chosen level preserves the period.
Formerly `New.Data.diagonalPeterssonMap_spec`. -/
lemma diagonalPeterssonMap_eq_diagonalLinePeriod
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {k : Bool → GInf E s → ℂ} {k' : GInf E t → ℂ}
    (hK : IsConjKernelPair k) (e : n ⊕ Unit ≃ n')
    (h_sign : Sum.elim s 1 ∘ e.symm = t)
    (h_sum : W = (V.sum (signedSpace E (1 : Unit → ℤˣ))).reindex e h_sign)
    (S : LevelPlaces E) {depth : ℕ} [NeZero depth] {a : NumberField.RingOfIntegers E}
    (h_ideal : (S.levelModulus depth false).ideal = Ideal.span {a})
    (g : GInf E t) :
    let ρ := V.formRep (k false)
    let A := levelSpace ρ (levelOf S.chosenPlace ⊥)
    let B := levelSpace (W.formRep k') (principalLevel n' a)
    have : Module.Finite ℂ A := V.finite_levelSpace (hK false).left ⟨_, isOpen_levelOf⟩
    let period := ThetaLift.diagonalLinePeriod (d := true) (k' := k') hK 1 e h_sign h_sum 1 g
    let periodRepr := diagonalPeterssonMap A B (conjugateDiagonalPeriod (hK false).right period)
    ∀ (φ : B), ∀ y ∈ levelSpace ρ (levelOf S.placeAt ⊥),
      V.petersson y (periodRepr φ).val = period (conjForm (hK false).right y) φ := by
  let ρ := V.formRep (k false)
  let A := levelSpace ρ (levelOf S.chosenPlace ⊥)
  let B := levelSpace (W.formRep k') (principalLevel n' a)
  let : Module.Finite ℂ A := V.finite_levelSpace (hK false).left ⟨_, isOpen_levelOf⟩
  have h_smooth : IsSmoothRep ρ := isSmoothRep_formRep _ _
  let M := S.levelModulus depth false
  have h_supported : M.places = Set.range S.chosenPlace := New.Rows.places_levelModulus_false
  have h_chosen (i : S.ChosenIndex) : a ∈ (S.chosenPlace i).asIdeal := by
    have hi : S.chosenPlace i ∈ M.places := h_supported ▸ ⟨i, rfl⟩
    have h_le : M.ideal ≤ (S.chosenPlace i).asIdeal := hi
    exact h_le (h_ideal.symm ▸ Ideal.subset_span (by simp))
  let period := ThetaLift.diagonalLinePeriod (d := true) (k' := k') hK 1 e h_sign h_sum 1 g
  let conjPeriod := conjugateDiagonalPeriod (hK false).right period
  let periodRepr := diagonalPeterssonMap A B conjPeriod
  have h_apply (f : V.Form (k true)) (φ : W.Form k') :=
    ThetaLift.diagonalLinePeriod_apply (d := true) hK 1 e h_sign h_sum 1 g f φ
  have h_conjPeriod_apply (φ : W.Form k') (y : V.Form (k false)) :
      conjPeriod φ y = star (period (conjForm (hK false).right y) φ) := rfl
  refine fun φ y hy ↦ star_injective ?_
  have h_petersson (u : Gf E n) (hu : u ∈ levelOf S.chosenPlace ⊥) :
      innerₛₗ ℂ (periodRepr φ).val (ρ u y) = star (V.petersson y (periodRepr φ).val) := by
    have h_fix := ((periodRepr φ).2 ⟨u, hu⟩).trans (one_smul ℂ (periodRepr φ).val)
    simpa [ρ, h_fix] using! inner_formRep u (periodRepr φ).val y
  have h_period (u : Gf E n) (hu : u ∈ levelOf S.chosenPlace ⊥) :
      conjPeriod φ (ρ u y) = star (period (conjForm (hK false).right y) φ) := by
    lift u to stdLevel E n using levelOf_le_stdLevel hu
    obtain ⟨v, hv_supp, hv_red⟩ := exists_reductionGL_eq (M.reductionGL u)⁻¹
    dsimp only [M] at hv_red
    have huv : (u * v).val ∈ principalLevel n a :=
      (Modulus.mem_principalLevel_iff h_ideal (u * v)).2 (by simp [hv_red])
    have hv_chosen : v.val ∈ levelOf S.chosenPlace ⊥ :=
      (levelOf S.chosenPlace ⊥).mul_mem_cancel_left hu |>.1
        (principalLevel_le_levelOf_of_dvd h_chosen dvd_rfl huv)
    have hv : v.val ∈ levelOf S.placeAt ⊥ := by
      refine S.levelOf_chosen_inf_trivialOn_twist_le ⟨hv_chosen, mem_trivialOn.2 ?_⟩
      rintro _ ⟨i, rfl⟩
      exact New.Rows.atPlace_twistPlace_eq_one (S := S) (h_supported ▸ hv_supp) i
    have h_fix : W.formRep k' (U.block e ((u * v).val, 1)) φ.val = φ.val :=
      (φ.2 ⟨_, block_mem_principalLevel e huv (one_mem _)⟩).trans (one_smul ℂ φ.val)
    calc
      _ = star (period (V.formRep (k true) (u * v).val (conjForm (hK false).right y)) φ) := by
        refine (h_conjPeriod_apply φ.val (ρ u.val y)).trans (congrArg star ?_)
        refine (h_apply _ _).trans (Eq.trans ?_ (h_apply _ _).symm)
        simp [ρ, ← mem_levelSpace_formRep_iff.1 hy v hv (_ * u.val)]
      _ = _ := by
        apply congrArg star
        refine (congrArg (period _) h_fix.symm).trans ?_
        exact (h_apply _ _).trans
          ((integral_blockRestriction_mul_formRep _ _ 1 e h_sign h_sum 1 g
            (u * v).val (conjForm (hK false).right y) φ.val).trans (h_apply _ _).symm)
  calc
    _ = innerₛₗ ℂ (periodRepr φ).val (compactMean ρ (levelOf S.chosenPlace ⊥) y) :=
      (map_compactMean_of_const _ h_petersson).symm
    _ = conjPeriod φ (compactMean ρ (levelOf S.chosenPlace ⊥) y) :=
      diagonalPeterssonMap_inner A B conjPeriod φ ⟨_, compactMean_mem_levelSpace (ρ := ρ) (H := levelOf S.chosenPlace ⊥) y⟩
    _ = _ := map_compactMean_of_const _ h_period

end UnitaryGroups.Space

/-! ## Standard data -/

namespace New.Data

open Function Matrix Fintype Finset Exchange Rows Ideal Quotient Space Gf LevelPlaces

variable {P : Parameters}

/-- The Petersson product against the representing form is the diagonal period
at `g` of the conjugate of `y` and `φ`, for each twist whose level fixes `y`. -/
lemma diagonalPeterssonMap_spec (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    have : Module.Finite ℂ (D.PrincipalForm (D.spaceY 0)) :=
      finite_levelSpace (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).left
        ⟨D.chosenLevel, isOpen_levelOf⟩
    let periodRepr := Space.diagonalPeterssonMap
      (D.PrincipalForm (D.spaceY 0)) (D.GridLevelForm 0)
      (Space.conjugateDiagonalPeriod
        (isConjKernelPair_gridKernel (D := D) (z := false) ⟨D.m.zero_le, D.m.zero_le⟩ false).right
        (diagonalPeriodForm 1 zero_le g))
    ∀ (φ : D.GridLevelForm 0) (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m),
        ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (kernelPair (fun (τ : D.Φ) (x : D.GridIndex false 0 0) ↦
            gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 false 0 0
              (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x) (D.gridSigns false 0 0 0) false))
          (levelOf (LevelPlaces.ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
            ϑ.Q (D.levelPlaces ϑ.toTameChar).apart).placeAt ⊥),
        (D.gridSpace 0 false 0 0).petersson y (periodRepr φ).val =
          diagonalPeriodForm ϑ zero_le g (conjForm (isConjKernelPair_gridKernel (D := D) (z := false) ⟨D.m.zero_le, D.m.zero_le⟩ false).right y) φ := by
  refine fun φ ϑ y hy ↦ ?_
  exact Space.diagonalPeterssonMap_eq_diagonalLinePeriod
    (V := D.gridSpace 0 false 0 0) (W := D.gridSpace 0 true 0 0)
    (isConjKernelPair_gridKernel ⟨zero_le, zero_le⟩) (D.gridDiagEquiv 0)
    (D.sumElim_gridSigns_comp_gridDiagEquiv_symm zero_le)
    (ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
      (fun _ _ ↦ rfl) 0 zero_le D.gridDiagEquiv
      (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h))
    (D.levelPlaces ϑ.toTameChar) (depth := D.natB) D.ideal_untwistedModulus_eq_span g φ y hy

end New.Data
