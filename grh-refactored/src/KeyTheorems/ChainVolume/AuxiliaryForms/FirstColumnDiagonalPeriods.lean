module

public import KeyTheorems.ChainVolume.AuxiliaryForms.DiagonalPeterssonPairings
public import KeyTheorems.ChainVolume.Chain.Moduli
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.AutomorphicForm.General.PrincipalLevelBlocks
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ApartLevelPlaces
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridLevelFactors
public import KeyTheorems.ChainVolume.GridPaths.PathData
import all KeyTheorems.ChainVolume.AuxiliaryForms.DiagonalPeterssonPairings

/-!
# Diagonal periods of the first columns

A simultaneous block translation of two forms leaves the diagonal period unchanged.
At the origin this period is represented by the diagonal Petersson map into the space
of forms fixed by the chosen level. The equivariance of the first-column form maps
gives the effect of translating the tuple in the diagonal period of those maps.

The comparison of the two residue-ring levels in the columns uses the share of
invertible matrices, which is preserved by the surjective local reduction map.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift GoodTwists

@[expose] public section


open Selmer

open ThetaLift.Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open GoodTwists

open Exchange

noncomputable section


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
  intro map
  let u (i : ℕ) : stdLevel E (ι (z, 0, i)) :=
    if h : i = b then h.symm ▸ k else if i = m then 1 else Rows.liftMod (g (z, 0, i))
  have hu (i : ℕ) : g (z, 0, i) = 𝔪.reductionGL (u i) := by
    by_cases hi : i = b
    · subst i
      simpa [u] using hk
    · by_cases hm : i = m
      · subst i
        simp [u, hi, hg_end]
      · simp [u, hi, hm, reductionGL_liftMod]
  have hu_end : u m = 1 := by
    by_cases hmb : m = b
    · subst m
      simp [u, hk_end rfl]
    · simp [u, hmb]
  let act (i : ℕ) (Y : Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) 𝔪.ResidueRing) :=
    ((g (z, 0, i + 1))⁻¹).val * Y * (g (z, 0, i)).val
  let rep (i : ℕ) := (V 0 i).formRep (κ 0 i) (u i).val
  let char (i : ℕ) := gridEdgeCharProd χ g {columnEdge z 0 i}
  let X (i : ↥(Ico b m)) := S (columnEdge z 0 i.val)
  have h_step (i : ↥(Ico b m)) :
      (rep i.val).comp (down 0 i.val (act i.val (X i))) =
        char i.val • ((down 0 i.val (X i)).comp (rep (i.val + 1))) := by
    ext x : 1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    exact h_edge i.val (mem_Ico.mp i.property).2 (u i.val) (u (i.val + 1))
      (hu i.val) (hu (i.val + 1)) x
  have h_map (T : GridEdgeTuple 𝔪.ResidueRing ι) : map T =
      LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (z, 0, i))
        (F := fun i ↦ (V 0 i).Form (κ 0 i)) (fun i ↦ down 0 i)
        (fun i : ↥(Ico b m) ↦ T (columnEdge z 0 i.val)) :=
    GridPath.column_formMap_eq_descendingChainWithMatrices hb T z V κ down right
  have h_char : (∏ i ∈ Ico b m, char i) = gridEdgeCharProd χ g ((GridPath.column hb).edges z) := by
    rw [GridPath.edges_column, gridEdgeCharProd, Finset.prod_image]
    · simp [char, gridEdgeCharProd]
    · intro i _ j _ hij
      exact congrArg (fun e : GridNode × GridNode ↦ e.1.2.2) hij
  have h_eq := LinearMap.descendingChain_matrix_equivariance (n := fun i ↦ ι (z, 0, i))
    (F := fun i ↦ (V 0 i).Form (κ 0 i)) hb (fun i ↦ down 0 i) act rep char X h_step
  have h_rep_start : rep b = (V 0 b).formRep (κ 0 b) k.val := by simp [rep, u]
  have h_rep_end : rep m = LinearMap.id := by
    simp [rep, hu_end]
    rfl
  have h_eval := LinearMap.congr_fun h_eq F
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, h_rep_start, h_rep_end,
    LinearMap.id_apply, h_char] at h_eval
  rw [h_map (gridTupleAction g S), h_map S]
  exact h_eval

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
the twist places, so averaging over the chosen level preserves the period. -/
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
  have h_supported : M.places = Set.range S.chosenPlace := ThetaLift.Rows.places_levelModulus_false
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
      exact ThetaLift.Rows.atPlace_twistPlace_eq_one (S := S) (h_supported ▸ hv_supp) i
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
