module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import New.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelPeterssonRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.OrbitalUnfolding
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.CuspOscillation
public import Representations.DiscreteSeries.StationaryPeriod
public import New.LowerBound.SpanningAuxiliaryForms.SteepNumbering
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PrincipalLevelPeriods
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.QuotientPeriods
public import Representations.DiscreteSeries.SteepParameters
public import MainProof.Data.RowIndices
public import MainProof.Data.ChosenLevel
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import New.Setting.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.LowerBound.SpanningAuxiliaryForms.Parameters
public import MainProof.Data.GridPathData
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import MainProof.Data.RowLiftData
public import MainProof.Data.Forms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.TargetParameter
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.Setting.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import KeyTheorems.ChainVolume.AuxiliaryForms.DeepLevelRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint
public import NumberTheory.NumberFields.General.NumberTheory.CMEmbeddingNorms
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import KeyTheorems.ChainVolume.AuxiliaryForms.DeepLevelVanishing
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridFirstColumns
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms

/-!
# The maps `Θ^♭` and `res^♭`, and the first path

The first path consists of the spaces `Ỹ^m_0, …, Ỹ^0_0` and `Y₀, …, Y_m`, which are hermitian spaces
over the CM field `D.E`. These are the nodes `(z, 0, i)`, the first columns of the two grids:
`(false, 0, i)` is `Y_i` and `(true, 0, i)` is `Ỹ^i_0`. The iterated transposed lifts
`LinearMap.descendingChain` along such a column are the transposes of the chain of theta lifts
`MatrixAlgebra.Exchange.weightedChain`. In the grid of the `Ỹ` the composite of all `m` of them is
`Θ^♭`. The letter `ϑ` stands for an `m`-fold twist (`ClassField.MFoldTwist D.E (D.M * D.N) D.m`): a
tame character whose powers up to the `m`-th are non-trivial at each place of its modulus `Q`.

Notions from other files:
* `New.Data.GridForm` and `New.Data.TriangleForm`: in the grid of the `Y` (the Boolean `false`) the
  conjugate forms and the forms at a node; in the grid of the `Ỹ` (the Boolean `true`) the forms and
  the conjugate forms.
* `New.Data.triangleModulus`: the modulus of the point data along the first column of a grid. It is
  `𝔪₀ = π_M Q` for the `Y` and `𝔟 = π_M ^ b` for the `Ỹ`, with `π_M = D.piM`.
* The order of the general linear group over the residue ring gives the index `n_𝔪₀(Y_i)` or
  `n_𝔟(Ỹ^i_0)` of the level. Each lift and each transposed lift along the column is multiplied by
  the index of its smaller space.
* `New.Data.PrincipalForm`: the forms of the level `J_M = D.chosenLevel`, here on `Y₀`.
* `compUpTo` applied to the level-normalised theta lifts is the chain from `Y₀` to `Y_j`.
  At `j = m` it is the analytic form of `Θ_ϑ`.

## Main definitions and results

* `Exchange.IsTriangle.eq_zero_of_weightedChain_eq_zero`,
  `ThetaLift.levelSpace_eq_map_descendingChain_of_reductionGL_eq_one_and_triangle`: the chain of the `Ỹ` is injective on level `𝔟`,
  and its transpose `Θ^♭` is onto that level.
* `UnitaryGroups.Space.HasPeterssonDiagonalPeriodFormula`: the map `res^♭`, given by its pairings.
* `ThetaLift.integral_compUpTo_eq_firstPathPeriod_of_levelPlaces`: the pairing with the lifts of a restriction is a
  constant multiple of a period of path data on the first path.

## Relation to the literature

See `New.LowerBound.AuxiliaryForms.DeepLevelVanishing` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

namespace ThetaLift

open Matrix Modulus Space

/-- A character with tame part supported on the modulus is trivial on the determinant of an
integral point reducing to the identity. -/
private lemma _root_.ClassField.AutChar.HasWeight.apply_det_eq_one_of_reductionGL_eq_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {χ : AutChar E} {weight : NumberField.InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} {M : Modulus E}
    (h_weight : χ.HasWeight weight ψ) (h_unramified : ∀ w ∉ M.places, ψ w = 1)
    (s : n → ℤˣ) {u : stdLevel E n} (hu : M.reductionGL u = 1) :
    χ.val (detFin s u.val) = 1 := by
  have h_value : (χ.val (detFin s u.val) : ℂ) = M.charOfTamePart ψ (M.reductionGL u).val.det :=
    h_weight.apply_det_eq_charOfTamePart h_unramified u
  ext
  simp [h_value, hu]

/-- Integral points trivial modulo `M` fix the datum if the modulus contains the support of the
base character and, when the twist is present, the support of the twist. -/
private lemma HasGridTameCharacters.pairWeil_modDatum_eq_self
    {E I n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
    {M : Modulus E} {chosen Q : Set (FinPlace E)}
    {direction : I → Bool} {stage : I → ℕ} {a b : I → AutChar E}
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {weightA weightB : I → NumberField.InfinitePlace E → ℤ}
    (h_chars : HasGridTameCharacters M direction stage a b base twist chosen Q weightA weightB)
    (i : I)
    {u : stdLevel E n} (hu : M.reductionGL u = 1)
    {u' : stdLevel E n'} (hu' : M.reductionGL u' = 1)
    (Ψ : Matrix n' n M.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s')))) :
    pairWeil S T (a i) (b i) ((1, u.val), 1, u'.val) (modDatum S T M Ψ v) =
      modDatum S T M Ψ v := by
  have h_unramified (w : FinPlace E) (hw : w ∉ M.places) :
      gridLiftTamePart base twist (direction i) (stage i) w = 1 := by
    have h_base := h_chars.base_eq_one w (fun h ↦ hw (h_chars.places_subset i (Or.inl h)))
    cases h : direction i with
    | false => simp [gridLiftTamePart, h_base]
    | true =>
      have h_twist := h_chars.twist_eq_one w (fun hwQ ↦
        hw (h_chars.places_subset i (Or.inr (by simpa only [h, ite_true] using hwQ))))
      simp [gridLiftTamePart, h_base, h_twist]
  refine (pairWeil_modDatum_stdLevel S T (a i) (b i) M u u' Ψ v).trans ?_
  rw [(h_chars.source_hasWeight i).apply_det_eq_one_of_reductionGL_eq_one h_unramified s' hu',
    (h_chars.target_hasWeight i).apply_det_eq_one_of_reductionGL_eq_one h_unramified s hu, hu, hu']
  simp

/-- A residue basis change transports a point mass. On a transposed lift the
resulting character is the quotient of the target and source residue determinants. -/
private lemma Exchange.formRep_modTransposedLift_single_of_residue_determinants
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
    (a : ∀ (I : Type) [Fintype I], AutChar E) (M : Modulus E) (χ : MulChar M.ResidueRing ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {X Y : Matrix n' n M.ResidueRing}
    (u : stdLevel E n) (v : stdLevel E n')
    (h_matrix : X = (M.reductionGL v)⁻¹.val * Y * (M.reductionGL u).val)
    (h_source : (a n').val (G.det (s := s) (1, u.val)) = χ (M.reductionGL u).val.det)
    (h_target : (a n).val (G.det (s := t) (1, v.val)) = χ (M.reductionGL v).val.det)
    (h_arrow : IsArrow (pairThetaKer S T (a n) (a n')).swap e' e
      (modDatum S T M (Pi.single X 1) (Fock.polyVector (realSigns E (homSigns s t)) P)))
    (f : T.Form e') :
    S.formRep e u.val (modTransposedLift S T a P (Pi.single X 1) e' e f) =
      (χ.toUnitHom ((M.reductionGL v).det / (M.reductionGL u).det) : ℂ) •
        modTransposedLift S T a P (Pi.single Y 1) e' e (T.formRep e' v.val f) := by
  have h_char : pairChar (s := s) (s' := t) (a n) (a n') ((1, u.val), (1, v.val)) =
      (χ.toUnitHom ((M.reductionGL v).det / (M.reductionGL u).det) : ℂ) := by
    simp [pairChar_apply, h_source, h_target, div_eq_mul_inv]
  simpa only [h_char] using h_arrow.formRep_formLift_of_eq_smul
    (pairWeil_modDatum_single u v h_matrix) f

/-- Moving the datum on an edge gives the corresponding determinant character in the transposed lift. -/
private lemma Exchange.formRep_modTransposedLift_edge_of_residue_determinants
    {E : Type} [Field E] [CMType E] [WeilData E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {p q : GridNode}
    {s : ι p → ℤˣ} {t : ι q → ℤˣ} (V : Space E (ι p) s) (W : Space E (ι q) t)
    (a : ∀ (I : Type) [Fintype I], AutChar E) (M : Modulus E)
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × ι q × ι p) ℂ)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    (g : GridNodeFamily M.ResidueRing ι) (S : GridEdgeTuple M.ResidueRing ι)
    (u : stdLevel E (ι p)) (v : stdLevel E (ι q))
    (h_p : g p = M.reductionGL u) (h_q : g q = M.reductionGL v)
    (h_source : (a (ι q)).val (G.det (s := s) (1, u.val)) = χ (p, q) (M.reductionGL u).val.det)
    (h_target : (a (ι p)).val (G.det (s := t) (1, v.val)) = χ (p, q) (M.reductionGL v).val.det)
    (h_arrow : IsArrow (pairThetaKer V W (a (ι p)) (a (ι q))).swap e' e
      (modDatum V W M (Pi.single (gridTupleAction g S (p, q)) 1)
        (Fock.polyVector (realSigns E (homSigns s t)) P)))
    (f : W.Form e') :
    V.formRep e u.val (modTransposedLift V W a P (Pi.single (gridTupleAction g S (p, q)) 1) e' e f) =
      gridEdgeCharProd χ g {(p, q)} •
        modTransposedLift V W a P (Pi.single (S (p, q)) 1) e' e (W.formRep e' v.val f) := by
  have h_matrix : gridTupleAction g S (p, q) =
      (M.reductionGL v)⁻¹.val * S (p, q) * (M.reductionGL u).val := by
    simp [gridTupleAction, h_p, h_q]
  simpa only [gridEdgeCharProd, Finset.prod_singleton, h_p, h_q] using
    formRep_modTransposedLift_single_of_residue_determinants V W a M (χ (p, q)) P u v
      h_matrix h_source h_target h_arrow f

/-- Expand a step of the weighted transposed chain at the finer residue modulus. -/
private lemma Exchange.descendingChain_eq_comp_sum_reducedPointDatum
    {E : Type} [Field E] [CMType E] [WeilData E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) (κ : ∀ i, GInf E (s i) → ℂ)
    (α : ℕ → (N : Type) → [Fintype N] → AutChar E)
    {T M : Modulus E} (h : M.ideal ≤ T.ideal)
    (point : ∀ i, Matrix (n (i + 1)) (n i) T.ResidueRing)
    (P : ∀ i, MvPolynomial (NumberField.InfinitePlace E × n (i + 1) × n i) ℂ)
    {m j : ℕ} (hj : j < m) :
    let step (i : ℕ) : (V (i + 1)).Form (κ (i + 1)) →ₗ[ℂ] (V i).Form (κ i) :=
      (Fintype.card (GL (n i) T.ResidueRing) : ℂ) •
        modTransposedLift (V i) (V (i + 1)) (α i) (𝔪 := T) (P i) (Pi.single (point i) 1) (κ (i + 1)) (κ i)
    LinearMap.descendingChain (F := fun i ↦ (V i).Form (κ i)) step m j =
      ((Fintype.card (GL (n j) T.ResidueRing) : ℂ) •
        ∑ Y : Matrix (n (j + 1)) (n j) M.ResidueRing,
          reducedPointDatum (Ideal.Quotient.factor h) (point j) Y •
            modTransposedLift (V j) (V (j + 1)) (α j) (𝔪 := M) (P j) (Pi.single Y 1) (κ (j + 1)) (κ j)).comp
          (LinearMap.descendingChain (F := fun i ↦ (V i).Form (κ i)) step m (j + 1)) := by
  intro step
  refine (LinearMap.descendingChain_of_lt (F := fun i ↦ (V i).Form (κ i)) step hj).trans ?_
  refine congrArg (fun L : (V (j + 1)).Form (κ (j + 1)) →ₗ[ℂ] (V j).Form (κ j) ↦
    L.comp (LinearMap.descendingChain (F := fun i ↦ (V i).Form (κ i)) step m (j + 1))) ?_
  exact congrArg ((Fintype.card (GL (n j) T.ResidueRing) : ℂ) • ·)
    (ThetaLift.modTransposedLift_eq_sum_reducedPointDatum (V j) (V (j + 1))
      (α j) h (point j) (P j) (κ (j + 1)) (κ j))

/-- Block translation preserves the diagonal line period. -/
private lemma diagonalLinePeriod_formRep_block
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {k : Bool → GInf E s → ℂ} {d : Bool} {k' : GInf E t → ℂ}
    (hK : IsConjKernelPair k) (ε : ℤˣ) (σ : n ⊕ Unit ≃ n')
    (hs : Sum.elim s (fun _ : Unit ↦ ε) ∘ σ.symm = t)
    (hW : W = (V.sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ hs)
    (a : Gf E Unit) (g : GInf E t) (u : Gf E n)
    (y : V.Form (k d)) (φ : W.Form k') :
    diagonalLinePeriod hK (fun _ ↦ ε) σ hs hW a g
      (V.formRep (k d) u y) (W.formRep k' (U.block σ (u, 1)) φ) =
        diagonalLinePeriod hK (fun _ ↦ ε) σ hs hW a g y φ := by
  simp only [diagonalLinePeriod_apply]
  exact Space.integral_blockRestriction_mul_formRep V W ε σ hs hW a g u y φ

end ThetaLift

namespace ThetaLift

open MeasureTheory Space Submodule

/-- The weighted lift chain and the weighted transposed chain can be paired at any common stage.
At each step the same scalar weights the lift and the transposed lift. -/
private lemma integral_descendingChain_mul_compUpTo
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (y : (V 0).Form (e 0)) (x : (V m).Form (e' m)) :
    let up (i : ℕ) := w i • lift i
    ∀ i ≤ m,
      ∫ g : G E (s i), LinearMap.descendingChain (F := fun b ↦ (V b).Form (e' b)) descent m i x g *
          compUpTo (M := fun b ↦ (V b).Form (e b)) up i y g ∂(V i).quotMeasure =
        ∫ g : G E (s 0), LinearMap.descendingChain (F := fun b ↦ (V b).Form (e' b)) descent m 0 x g * y g
          ∂(V 0).quotMeasure := by
  intro up i hi
  induction i with
  | zero => rfl
  | succ i ih => ?_
  obtain ⟨h_lift, h_swap⟩ := h_edge i hi
  have h_transpose (z : (V (i + 1)).Form (e' (i + 1))) (u : (V i).Form (e i)) :
      ∫ g, z g * up i u g ∂(V (i + 1)).quotMeasure =
        ∫ g, descent i z g * u g ∂(V i).quotMeasure := by
    simp only [up, h_lift_eq i hi, h_descent_eq i hi, LinearMap.smul_apply]
    rw [← map_smul]
    refine (h_lift.integral_mul_formLift_swap h_swap (w i • u) z).trans ?_
    congr 1 with g
    exact mul_right_comm (w i) (u g) _
  rw [MatrixAlgebra.compUpTo_succ_apply, h_transpose, ← ih (Nat.le_of_succ_le hi),
    LinearMap.descendingChain_of_lt (F := fun b ↦ (V b).Form (e' b)) descent hi, LinearMap.comp_apply]

/-- The transposed chain maps onto the lower level when the weighted lift is injective
on the conjugate level and its conjugate lies in the upper level. -/
private theorem levelSpace_eq_map_descendingChain_of_injective_weightedLift
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} {J : Subgroup (Gf E (n 0))} {H : Subgroup (Gf E (n m))}
    [Module.Finite ℂ (levelSpace ((V m).formRep (e' m)) H)]
    (h_conj₀ : e 0 = star (e' 0)) (h_conjₘ : e' m = star (e m))
    (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_map : (levelSpace ((V m).formRep (e' m)) H).map
      (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) ≤ levelSpace ((V 0).formRep (e' 0)) J)
    (h_lift_level : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) J,
      conjForm h_conjₘ (compUpTo (fun i ↦ w i • lift i) m y) ∈
        levelSpace ((V m).formRep (e' m)) H)
    (h_lift_zero : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) J,
      compUpTo (fun i ↦ w i • lift i) m y = 0 → y = 0) :
    levelSpace ((V 0).formRep (e' 0)) J =
      (levelSpace ((V m).formRep (e' m)) H).map (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) := by
  let lower := levelSpace ((V 0).formRep (e' 0)) J
  let upper := levelSpace ((V m).formRep (e' m)) H
  let A := LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0
  change lower = upper.map A
  have h_le : upper.map A ≤ lower := h_map
  suffices h_orth : (upper.map A)ᗮ ⊓ lower ≤ ⊥ by
    simpa [le_bot_iff.1 h_orth] using (sup_orthogonal_inf_of_hasOrthogonalProjection h_le).symm
  rintro z ⟨h_orth, h_level⟩
  let y := conjForm h_conj₀ z
  have hy : y ∈ levelSpace ((V 0).formRep (e 0)) J :=
    mem_levelSpace_formRep_iff.2 fun k hk g ↦
      congrArg star (mem_levelSpace_formRep_iff.1 h_level k hk g)
  let U := compUpTo (fun i ↦ w i • lift i) m y
  let x := conjForm h_conjₘ U
  have hx : x ∈ upper := h_lift_level y hy
  have h_pair : ∫ g, x g * U g ∂(V m).quotMeasure =
      ∫ g, y g * A x g ∂(V 0).quotMeasure := by
    simpa only [A, U, LinearMap.descendingChain_self, LinearMap.id_apply,
      mul_comm (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0 x _)] using
      integral_descendingChain_mul_compUpTo V K datum w lift descent h_edge h_lift_eq h_descent_eq y x m le_rfl
  have h_inner : inner ℂ U U = inner ℂ z (A x) := h_pair
  have hU : U = 0 := by
    simpa [inner_eq_zero_symm.1 (h_orth _ ⟨x, hx, rfl⟩)] using h_inner
  have hy_zero := h_lift_zero y hy hU
  exact Subtype.ext (star_eq_zero.1 (congrArg Subtype.val hy_zero))

end ThetaLift

namespace ThetaLift.IsArrow

open Space

/-- A finite point that fixes the datum on the target side fixes each scalar multiple of its
lift. -/
private lemma formRep_smul_formLift_eq_self_of_datum_fixed
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {S : Space E n s} {T : Space E n' t}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K : ThetaKernel X S T} {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {φ : X}
    (hφ : IsArrow K e e' φ) {k' : Gf E n'} (h_fix : K.ω ((1, 1), 1, k') φ = φ)
    (w : ℂ) (y : S.Form e) :
    T.formRep e' k' (w • formLift K e e' φ y) = w • formLift K e e' φ y := by
  rw [map_smul]
  refine congrArg (w • ·) ?_
  simpa only [map_one, Module.End.one_apply, one_smul] using
    hφ.formRep_formLift_of_eq_smul (k := 1) (k' := k') (c := 1)
      (h_fix.trans (one_smul ℂ φ).symm) y

end ThetaLift.IsArrow

namespace UnitaryGroups.Space

/-- A linear map lands in the level subspace if its images are fixed by the level subgroup. -/
private lemma map_le_levelSpace_of_formRep_fixed
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ} {K : Subgroup (Gf E n)}
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (A : Submodule ℂ X) (L : X →ₗ[ℂ] V.Form e)
    (h_fixed : ∀ f ∈ A, ∀ k ∈ K, V.formRep e k (L f) = L f) :
    A.map L ≤ levelSpace (V.formRep e) K := by
  rintro _ ⟨f, hf, rfl⟩
  exact mem_levelSpace_formRep_iff.2 fun k hk g ↦
    congrArg (fun y : V.Form e ↦ y g) (h_fixed f hf k hk)

end UnitaryGroups.Space

namespace UnitaryGroups.Space

open MeasureTheory

variable {E n n' Θ : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
  {e e' : GInf E s → ℂ} {κ : GInf E t → ℂ}
  {X : Type*} [AddCommGroup X] [Module ℂ X] {A : Submodule ℂ (V.Form e)}

/-- A restriction has the diagonal period formula on the given test spaces. The pairing uses
conjugation on the test form and the descent of the form being restricted. -/
def HasPeterssonDiagonalPeriodFormula (test : Θ → Submodule ℂ (V.Form e))
    (he : e' = star e) (period : Θ → V.Form e' →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ)
    (descent : X →ₗ[ℂ] W.Form κ) (r : X →ₗ[ℂ] A) : Prop :=
  ∀ (φ : X) (θ : Θ), ∀ y ∈ test θ,
    V.petersson y (r φ) = period θ (conjForm he y) (descent φ)

/-- In the bilinear period, one tests the formula with the conjugate of the first form. -/
private lemma HasPeterssonDiagonalPeriodFormula.integral_mul
    {test : Θ → Submodule ℂ (V.Form e)} {he : e' = star e}
    {period : Θ → V.Form e' →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ}
    {descent : X →ₗ[ℂ] W.Form κ} {r : X →ₗ[ℂ] A}
    (hr : HasPeterssonDiagonalPeriodFormula test he period descent r)
    (h_back : e = star e') {θ : Θ} {y : V.Form e'} (hy : conjForm h_back y ∈ test θ) (φ : X) :
    ∫ x, y x * (r φ).1 x ∂V.quotMeasure = period θ y (descent φ) := by
  have h_conj : conjForm he (conjForm h_back y) = y := by
    apply Subtype.ext
    funext x
    exact star_star _
  simpa [petersson] using! (hr φ θ (conjForm h_back y) hy).trans
    (congrArg (fun f ↦ period θ f (descent φ)) h_conj)

end UnitaryGroups.Space

namespace ThetaLift.IsArrow

open Space

/-- If the last step of a descending chain is a weighted lift, a finite point fixing the
last datum fixes the value of the chain. -/
private lemma formRep_descendingChain_eq_self_of_datum_fixed
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    {V : ∀ i, Space E (n i) (s i)} {e : ∀ i, GInf E (s i) → ℂ} {m i : ℕ}
    {step : ∀ i, (V (i + 1)).Form (e (i + 1)) →ₗ[ℂ] (V i).Form (e i)} (hi : i < m)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K : ThetaKernel X (V (i + 1)) (V i)} {φ : X}
    (hφ : IsArrow K (e (i + 1)) (e i) φ) {k : Gf E (n i)}
    (h_fix : K.ω ((1, 1), 1, k) φ = φ) {w : ℂ}
    (h_step : step i = w • formLift K (e (i + 1)) (e i) φ) (y : (V m).Form (e m)) :
    let chain := LinearMap.descendingChain (F := fun j ↦ (V j).Form (e j)) step m
    (V i).formRep (e i) k (chain i y) = chain i y := by
  dsimp only
  rw [LinearMap.descendingChain_of_lt (F := fun j ↦ (V j).Form (e j)) step hi,
    LinearMap.comp_apply, h_step, LinearMap.smul_apply]
  exact hφ.formRep_smul_formLift_eq_self_of_datum_fixed h_fix w _

end ThetaLift.IsArrow

namespace ThetaLift

open MeasureTheory Space

/-- If the last datum is fixed by the terminal level, the conjugate of the
weighted lift chain lies in that level subspace. -/
private lemma conjForm_weightedChain_mem_levelSpace_of_fixed_datum
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i)
    (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (H : ∀ i, Subgroup (Gf E (n i))) {m : ℕ} (hm : 0 < m)
    {e' : GInf E (s m) → ℂ} (h_conj : e' = star (e m))
    (h_arrow : ∀ i < m, IsArrow (K i) (e i) (e (i + 1)) (datum i))
    (h_lift : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_fixed : ∀ i < m, ∀ u ∈ H (i + 1), (K i).ω ((1, 1), 1, u) (datum i) = datum i)
    (y : (V 0).Form (e 0)) :
    conjForm h_conj (compUpTo (fun i ↦ w i • lift i) m y) ∈
      levelSpace ((V m).formRep e') (H m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [MatrixAlgebra.compUpTo_succ_apply, LinearMap.smul_apply, h_lift i (Nat.lt_succ_self _)]
  refine mem_levelSpace_formRep_iff.2 fun k hk g ↦ ?_
  have h_invariant := (h_arrow i (Nat.lt_succ_self _)).formRep_smul_formLift_eq_self_of_datum_fixed
    (h_fixed i (Nat.lt_succ_self _) k hk) (w i) (compUpTo (fun i ↦ w i • lift i) i y)
  exact congrArg star (congrFun (congrArg Subtype.val h_invariant) g)

/-- Fixed endpoint data put the two chains at the required levels, so injectivity of the lift yields surjectivity of its transpose. -/
private theorem levelSpace_eq_map_descendingChain_of_fixed_datum_and_injective
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    (H : ∀ i, Subgroup (Gf E (n i))) {m : ℕ} (hm : 0 < m)
    [Module.Finite ℂ (levelSpace ((V m).formRep (e' m)) (H m))]
    (h_conj₀ : e 0 = star (e' 0)) (h_conjₘ : e' m = star (e m))
    (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_first : ∀ k ∈ H 0, (K 0).swap.ω ((1, 1), 1, k) (datum 0) = datum 0)
    (h_last : ∀ i < m, ∀ k ∈ H (i + 1), (K i).ω ((1, 1), 1, k) (datum i) = datum i)
    (h_lift_zero : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) (H 0),
      compUpTo (fun i ↦ w i • lift i) m y = 0 → y = 0) :
    levelSpace ((V 0).formRep (e' 0)) (H 0) =
      (levelSpace ((V m).formRep (e' m)) (H m)).map
        (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) := by
  refine levelSpace_eq_map_descendingChain_of_injective_weightedLift V K datum w lift descent
    h_conj₀ h_conjₘ h_edge h_lift_eq h_descent_eq ?_ ?_ h_lift_zero
  · refine Space.map_le_levelSpace_of_formRep_fixed _ _ fun y _ k hk ↦ ?_
    exact (h_edge 0 hm).2.formRep_descendingChain_eq_self_of_datum_fixed
      (step := descent) hm (h_first k hk) (h_descent_eq 0 hm) y
  · intro y _
    exact conjForm_weightedChain_mem_levelSpace_of_fixed_datum V K datum w lift H hm h_conjₘ
      (fun i hi ↦ (h_edge i hi).1) h_lift_eq h_last y

/-- The triangle makes its weighted first row injective on the initial level,
so the descending chain reaches every form at that level. -/
theorem levelSpace_eq_map_descendingChain_of_reductionGL_eq_one_and_triangle
    {E I : Type} [Field E] [CMType E] [WeilData E] {n : ℕ → Type}
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] {s : ℕ → (k : ℕ) → n k → ℤˣ}
    (V : ∀ i k, Space E (n k) (s i k)) {e : ∀ i k, GInf E (s i k) → ℂ}
    {e' : ∀ k, GInf E (s 0 k) → ℂ}
    (M : Modulus E) (a b : ℕ → AutChar E)
    (Ψ : ∀ k, Matrix (n (k + 1)) (n k) M.ResidueRing → ℂ)
    (v : ∀ k, Heisenberg.IsVacuum.Model
      (Fock.realHeisenberg (realSigns E (homSigns (s 0 k) (s 0 (k + 1))))))
    (H : ∀ k, Subgroup (Gf E (n k))) {m : ℕ} (hm : 0 < m)
    [Module.Finite ℂ (levelSpace ((V 0 m).formRep (e' m)) (H m))]
    {w : I → ℕ → ℕ} [∀ t k, NeZero (w t k)] (t : I)
    {lift : I → ∀ i k, (V i k).Form (e i k) →ₗ[ℂ] (V i (k + 1)).Form (e i (k + 1))}
    {down : I → ∀ i k, (V i (k + 1)).Form (e i (k + 1)) →ₗ[ℂ] (V (i + 1) k).Form (e (i + 1) k)}
    {j : ∀ i, levelSpace ((V 0 0).formRep (e 0 0)) (H 0) →ₗᵢ[ℂ] (V i 0).Form (e i 0)}
    (h_triangle : IsTriangle m w lift down j) (h_j : ∀ y, j 0 y = y.val)
    (descent : ∀ k, (V 0 (k + 1)).Form (e' (k + 1)) →ₗ[ℂ] (V 0 k).Form (e' k))
    (h_conj₀ : e 0 0 = star (e' 0)) (h_conjₘ : e' m = star (e 0 m))
    (h_H : ∀ k, ∀ g ∈ H k, ∃ u : stdLevel E (n k), u.val = g ∧ M.reductionGL u = 1)
    {chosen Q : Set (FinPlace E)} {c : Bool}
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {weightA weightB : ℕ → NumberField.InfinitePlace E → ℤ}
    (h_chars : HasGridTameCharacters M (fun _ ↦ c) id a b base twist chosen Q weightA weightB) :
    let K (k : ℕ) := pairThetaKer (V 0 k) (V 0 (k + 1)) (a k) (b k)
    let datum (k : ℕ) := modDatum (V 0 k) (V 0 (k + 1)) M (Ψ k) (v k)
    (∀ k < m, IsArrow (K k) (e 0 k) (e 0 (k + 1)) (datum k) ∧
      IsArrow (K k).swap (e' (k + 1)) (e' k) (datum k)) →
    (∀ k < m, lift t 0 k = formLift (K k) (e 0 k) (e 0 (k + 1)) (datum k)) →
    (∀ k < m, descent k = (w t k : ℂ) • formLift (K k).swap (e' (k + 1)) (e' k) (datum k)) →
    levelSpace ((V 0 0).formRep (e' 0)) (H 0) =
      (levelSpace ((V 0 m).formRep (e' m)) (H m)).map
        (LinearMap.descendingChain (F := fun k ↦ (V 0 k).Form (e' k)) descent m 0) := by
  intro K datum h_edge h_lift_eq h_descent_eq
  refine levelSpace_eq_map_descendingChain_of_fixed_datum_and_injective (V 0) K datum
    (fun k ↦ w t k) (lift t 0) descent H hm h_conj₀ h_conjₘ h_edge h_lift_eq h_descent_eq ?_ ?_ ?_
  · intro g hg
    obtain ⟨u, rfl, hu⟩ := h_H 0 g hg
    exact HasGridTameCharacters.pairWeil_modDatum_eq_self (V 0 0) (V 0 1)
      h_chars 0 hu (u' := 1) (map_one _) (Ψ 0) (v 0)
  · intro i _ g hg
    obtain ⟨u, rfl, hu⟩ := h_H (i + 1) g hg
    exact HasGridTameCharacters.pairWeil_modDatum_eq_self (V 0 i) (V 0 (i + 1))
      h_chars i (u := 1) (map_one _) hu (Ψ i) (v i)
  · intro y hy h_zero
    let z : levelSpace ((V 0 0).formRep (e 0 0)) (H 0) := ⟨y, hy⟩
    have hz : weightedChain w lift t 0 m (j 0 z) = 0 := by
      rw [h_j]
      exact h_zero
    exact congrArg Subtype.val (h_triangle.eq_zero_of_weightedChain_eq_zero m 0 (by simp) z hz)

/-- Transposing the weighted lift chain gives the diagonal period when the
first transposed datum is fixed by the group of the test level. -/
private lemma integral_compUpTo_eq_diagonalPeriod_of_fixed_datum
    {E q Θ : Type} [Field E] [CMType E] [Fintype q] [DecidableEq q]
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {s : ∀ i, n i → ℤˣ} {t : q → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {W : Space E q t}
    {e e' : ∀ i, GInf E (s i) → ℂ} {κ : GInf E t → ℂ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Submodule ℂ ((V 0).Form (e 0))}
    {J : Θ → Subgroup (Gf E (n 0))} {he : e' 0 = star (e 0)}
    {period : Θ → (V 0).Form (e' 0) →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ}
    {descent : M →ₗ[ℂ] W.Form κ} {r : M →ₗ[ℂ] A}
    (h_period : Space.HasPeterssonDiagonalPeriodFormula
      (fun θ ↦ levelSpace ((V 0).formRep (e 0)) (J θ)) he period descent r)
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (down : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} (hm : 0 < m) (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_down_eq : ∀ i < m, down i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (θ : Θ) (h_fixed : ∀ k ∈ J θ, (K 0).swap.ω ((1, 1), 1, k) (datum 0) = datum 0)
    (y : (V m).Form (e' m)) (φ : M) :
    ∫ x, y x * compUpTo (fun i ↦ w i • lift i) m (r φ).val x ∂(V m).quotMeasure =
      period θ (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) down m 0 y) (descent φ) := by
  let y₀ := LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) down m 0 y
  have h_back : e 0 = star (e' 0) := by rw [he, star_star]
  have h_level : conjForm h_back y₀ ∈ levelSpace ((V 0).formRep (e 0)) (J θ) := by
    refine mem_levelSpace_formRep_iff.2 fun k hk x ↦ ?_
    have h_fix : (V 0).formRep (e' 0) k y₀ = y₀ :=
      IsArrow.formRep_descendingChain_eq_self_of_datum_fixed hm (h_edge 0 hm).2
        (h_fixed k hk) (h_down_eq 0 hm) y
    exact congrArg (fun v : (V 0).Form (e' 0) ↦ star (v x)) h_fix
  calc
    _ = ∫ x, y₀ x * (r φ).val x ∂(V 0).quotMeasure := by
      simpa only [y₀, LinearMap.descendingChain_self, LinearMap.id_apply] using
        integral_descendingChain_mul_compUpTo V K datum w lift down
          h_edge h_lift_eq h_down_eq (r φ).val y m le_rfl
    _ = _ := h_period.integral_mul h_back h_level φ

open NumberField Matrix Fintype in
/-- For the diagonal line period, simultaneous block translation preserves the
pairing of the two transposed chains. The period therefore expands in the
first-path residue data with the same comparison factor. -/
private lemma diagonalLinePeriod_transposedChain_eq
    {E : Type} [Field E] [CMType E] [WeilData E]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m : ℕ}
    (M₀ T₀ M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (h_ratio : (card T₀.ResidueRing : ℂ) / card M₀.ResidueRing =
      card (T false).ResidueRing / (card M.ResidueRing : ℂ))
    (hm : 0 < m)
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, GInf E (sign z i j) → ℂ)
    (σ : ι (false, 0, 0) ⊕ Unit ≃ ι (true, 0, 0))
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (reference : ∀ z j, Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T z).ResidueRing)
    (α : Bool → ℕ → ℕ → (N : Type) → [Fintype N] → AutChar E)
    (poly : ∀ z i j, MvPolynomial (InfinitePlace E × ι (z, i, j + 1) × ι (z, i, j)) ℂ)
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    {k₀ : GInf E (sign false 0 0) → ℂ}
    (hK : IsConjKernelPair (fun b : Bool ↦ if b then κ false 0 0 else k₀))
    (ε : ℤˣ)
    (h_sign : Sum.elim (sign false 0 0) (fun _ : Unit ↦ ε) ∘ σ.symm = sign true 0 0)
    (h_space : V true 0 0 = ((V false 0 0).sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ h_sign)
    (a : Gf E Unit) (g : GInf E (sign true 0 0))
    (h_source : ∀ z j, j < m → ∀ u : stdLevel E (ι (z, 0, j)),
      (α z 0 j (ι (z, 0, j + 1))).val (G.det (s := sign z 0 j) (1, u.val)) =
        χ (columnEdge z 0 j) (M.reductionGL u).val.det)
    (h_target : ∀ z j, j < m → ∀ v : stdLevel E (ι (z, 0, j + 1)),
      (α z 0 j (ι (z, 0, j))).val (G.det (s := sign z 0 (j + 1)) (1, v.val)) =
        χ (columnEdge z 0 j) (M.reductionGL v).val.det)
    (h_arrow : ∀ z j, j < m → ∀ X : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) M.ResidueRing,
      IsArrow (pairThetaKer (V z 0 j) (V z 0 (j + 1)) (α z 0 j (ι (z, 0, j)))
        (α z 0 j (ι (z, 0, j + 1)))).swap (κ z 0 (j + 1)) (κ z 0 j)
        (modDatum (V z 0 j) (V z 0 (j + 1)) M (Pi.single X 1)
          (Fock.polyVector (realSigns E (homSigns (sign z 0 j) (sign z 0 (j + 1)))) (poly z 0 j))))
    (y : (V false 0 m).Form (κ false 0 m)) (φ : (V true 0 m).Form (κ true 0 m)) :
    let P := diagonalLinePeriod (d := true) hK (fun _ ↦ ε) σ h_sign h_space a g
    let down (z : Bool) (i j : ℕ) (X : Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (α z i j) (poly z i j)
        (Pi.single X 1) (κ z i (j + 1)) (κ z i j)
    let step (z : Bool) (j : ℕ) :=
      (card (GL (ι (z, 0, j)) (T z).ResidueRing) : ℂ) •
        modTransposedLift (V z 0 j) (V z 0 (j + 1)) (α z 0 j) (poly z 0 j)
          (Pi.single (reference z j) 1) (κ z 0 (j + 1)) (κ z 0 j)
    let chain (z : Bool) := LinearMap.descendingChain (F := fun j ↦ (V z 0 j).Form (κ z 0 j)) (step z) m
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (κ z) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    P (chain false 0 y) (chain true 0 φ) =
      firstPathLevelFactor T₀ M₀ m (fun i ↦ ι (false, 0, i)) *
        ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
          firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
            P (map S false y) (map S true φ) := by
  intro P down step chain ρ level p map
  refine diagonalPeriodForm_transposedChain_eq M₀ T₀ M T h h_local h_ratio hm V κ σ χ reference down right
    P (diagonalLinePeriod_formRep_block (d := true) hK ε σ h_sign h_space a g)
    ?_ chain (fun z ↦ LinearMap.descendingChain_self
      (F := fun j ↦ (V z 0 j).Form (κ z 0 j)) (step z) m) ?_ y φ
  · intro z gr S j hj u v hu hv f
    exact Exchange.formRep_modTransposedLift_edge_of_residue_determinants
      (ι := ι) (p := (z, 0, j)) (q := (z, 0, j + 1))
      (V z 0 j) (V z 0 (j + 1)) (α z 0 j) M χ (poly z 0 j) gr S u v hu hv
      (h_source z j hj u) (h_target z j hj v) (h_arrow z j hj _) f
  · intro z j hj
    exact Exchange.descendingChain_eq_comp_sum_reducedPointDatum (V z 0) (κ z 0) (α z 0)
      (h z) (reference z) (poly z 0) hj

open NumberField Matrix Fintype in
/-- The Petersson pairing transposes the weighted lower column, and the common
edge data then expand the pairing of the two columns as the first grid period. -/
private lemma integral_compUpTo_eq_firstPathPeriod_of_peterssonFormula
    {E X : Type} [Field E] [CMType E] [WeilData E] [AddCommGroup X] [Module ℂ X]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m : ℕ}
    (M₀ T₀ M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (h_ratio : (card T₀.ResidueRing : ℂ) / card M₀.ResidueRing =
      card (T false).ResidueRing / (card M.ResidueRing : ℂ))
    (hm : 0 < m)
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, GInf E (sign z i j) → ℂ)
    (β : ∀ z j, GInf E (sign z 0 j) → ℂ)
    (σ : ι (false, 0, 0) ⊕ Unit ≃ ι (true, 0, 0))
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (reference : ∀ z j, Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T z).ResidueRing)
    (α : Bool → ℕ → ℕ → (L : Type) → [Fintype L] → AutChar E)
    (poly : ∀ z i j, MvPolynomial (InfinitePlace E × ι (z, i, j + 1) × ι (z, i, j)) ℂ)
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    (hK : IsConjKernelPair (fun b : Bool ↦ if b then κ false 0 0 else β false 0))
    (ε : ℤˣ)
    (h_sign : Sum.elim (sign false 0 0) (fun _ : Unit ↦ ε) ∘ σ.symm = sign true 0 0)
    (h_space : V true 0 0 = ((V false 0 0).sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ h_sign)
    (a : Gf E Unit) (g : GInf E (sign true 0 0))
    (h_source : ∀ z j, j < m → ∀ u : stdLevel E (ι (z, 0, j)),
      (α z 0 j (ι (z, 0, j + 1))).val (G.det (s := sign z 0 j) (1, u.val)) =
        χ (columnEdge z 0 j) (M.reductionGL u).val.det)
    (h_target : ∀ z j, j < m → ∀ v : stdLevel E (ι (z, 0, j + 1)),
      (α z 0 j (ι (z, 0, j))).val (G.det (s := sign z 0 (j + 1)) (1, v.val)) =
        χ (columnEdge z 0 j) (M.reductionGL v).val.det)
    {J : Subgroup (Gf E (ι (false, 0, 0)))}
    (h_J : ∀ k ∈ J, ∃ u : stdLevel E (ι (false, 0, 0)), u.val = k ∧ (T false).reductionGL u = 1)
    {chosen Q : Set (FinPlace E)}
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {weightA weightB : InfinitePlace E → ℤ}
    (h_chars : HasGridTameCharacters (T false) (fun _ : Unit ↦ true) (fun _ ↦ 0)
      (fun _ ↦ α false 0 0 (ι (false, 0, 0))) (fun _ ↦ α false 0 0 (ι (false, 0, 1)))
      base twist chosen Q (fun _ ↦ weightA) (fun _ ↦ weightB))
    {A : Submodule ℂ ((V false 0 0).Form (β false 0))}
    (r : X →ₗ[ℂ] A) (toForm : X →ₗ[ℂ] (V true 0 m).Form (κ true 0 m)) :
    let P := diagonalLinePeriod (d := true) hK (fun _ ↦ ε) σ h_sign h_space a g
    let kernel z j := pairThetaKer (V z 0 j) (V z 0 (j + 1))
      (α z 0 j (ι (z, 0, j))) (α z 0 j (ι (z, 0, j + 1)))
    let vacuum z j := Fock.polyVector (realSigns E (homSigns (sign z 0 j) (sign z 0 (j + 1)))) (poly z 0 j)
    let datum z j (L : Modulus E) (X : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) L.ResidueRing) :=
      modDatum (V z 0 j) (V z 0 (j + 1)) L (Pi.single X 1) (vacuum z j)
    let down (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (α z i j) (poly z i j)
        (Pi.single Y 1) (κ z i (j + 1)) (κ z i j)
    let weight (z : Bool) (j : ℕ) := (card (GL (ι (z, 0, j)) (T z).ResidueRing) : ℂ)
    let step (z : Bool) (j : ℕ) :=
      weight z j • modTransposedLift (V z 0 j) (V z 0 (j + 1)) (α z 0 j) (poly z 0 j)
        (Pi.single (reference z j) 1) (κ z 0 (j + 1)) (κ z 0 j)
    let ascend (j : ℕ) :=
      modLift (V false 0 j) (V false 0 (j + 1)) (α false 0 j) (poly false 0 j)
        (Pi.single (reference false j) 1) (β false j) (β false (j + 1))
    let chain (z : Bool) := LinearMap.descendingChain (F := fun j ↦ (V z 0 j).Form (κ z 0 j)) (step z) m 0
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (κ z) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    (∀ z j, j < m → ∀ (L : Modulus E) (X : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) L.ResidueRing),
      IsArrow (kernel z j) (β z j) (β z (j + 1)) (datum z j L X) ∧
      IsArrow (kernel z j).swap (κ z 0 (j + 1)) (κ z 0 j) (datum z j L X)) →
    Space.HasPeterssonDiagonalPeriodFormula (Θ := Unit)
      (fun _ ↦ levelSpace ((V false 0 0).formRep (β false 0)) J)
      (hK false).right (fun _ ↦ P) ((chain true).comp toForm) r →
    ∀ (y : (V false 0 m).Form (κ false 0 m)) (φ : X),
      ∫ x, y x * compUpTo (fun j ↦ weight false j • ascend j) m (r φ).val x ∂(V false 0 m).quotMeasure =
        firstPathLevelFactor T₀ M₀ m (fun i ↦ ι (false, 0, i)) *
          ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
            firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
              P (map S false y) (map S true (toForm φ)) := by
  intro P kernel vacuum datum down weight step ascend chain ρ level p map h_arrows h_period y φ
  have h_fixed : ∀ k ∈ J,
      (kernel false 0).swap.ω ((1, 1), 1, k) (datum false 0 (T false) (reference false 0)) =
        datum false 0 (T false) (reference false 0) := by
    intro k hk
    obtain ⟨u, rfl, hu⟩ := h_J k hk
    exact HasGridTameCharacters.pairWeil_modDatum_eq_self (V false 0 0) (V false 0 1)
      h_chars () hu (u' := 1) (map_one _) (Pi.single (reference false 0) 1) (vacuum false 0)
  have h_integral := integral_compUpTo_eq_diagonalPeriod_of_fixed_datum
    (V false 0) (e := β false) (e' := κ false 0) h_period (kernel false)
    (fun j ↦ datum false j (T false) (reference false j)) (weight false)
    ascend (step false) hm (fun j hj ↦ h_arrows false j hj (T false) (reference false j))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) () h_fixed y φ
  exact h_integral.trans (diagonalLinePeriod_transposedChain_eq
    M₀ T₀ M T h h_local h_ratio hm V κ σ χ reference α poly right hK ε h_sign h_space a g
    h_source h_target (fun z j hj X ↦ (h_arrows z j hj M X).2) y (toForm φ))

open NumberField Matrix Fintype in
/-- The chosen and twisting places give the comparison of a lifted Petersson
integral with the first grid period. -/
theorem integral_compUpTo_eq_firstPathPeriod_of_levelPlaces
    {E I A X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [AddCommGroup X] [Module ℂ X]
    {levelModulus m t depth : ℕ} [NeZero depth] (hm : 0 < m)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m, IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (ϑ : MFoldTwist E levelModulus m)
    {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (k : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    {χ₀ χ : AutChar E} {w₀ : InfinitePlace E → ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (gap : ℕ) (h₀ : χ₀.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1) (hχ : χ.HasWeight 0 ω)
    (hOff : ∀ w ∉ Set.range chosen, ω w = 1)
    (σ : GridNodeIndex I t false 0 0 ⊕ Unit ≃ GridNodeIndex I t true 0 0)
    (ε : ℤˣ)
    (h_sign : Sum.elim (sgn false 0 0) (fun _ : Unit ↦ ε) ∘ σ.symm = sgn true 0 0)
    (h_space : V true 0 0 = ((V false 0 0).sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ h_sign)
    (a : Gf E Unit) (g : GInf E (sgn true 0 0))
    (pDown : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
    (pRight : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ)
    {A₀ : Submodule ℂ ((V false 0 0).Form (k false 0 0 false))}
    (r : X →ₗ[ℂ] A₀) (toForm : X →ₗ[ℂ] (V true 0 m).Form (k true 0 m true)) :
    let Θ := MFoldTwist E levelModulus m
    let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
    let levels (θ : Θ) := LevelPlaces.ofFamilyAndFinset chosen θ.Q (apart θ)
    let M (θ : Θ) := (levels θ).levelModulus depth
    let T (θ : Θ) (z : Bool) := bif z then (levels θ).levelModulus depth false else (levels θ).levelModulus 1
    let h (z : Bool) := gridModulusIdeal_le_triangleIdeal (levels ϑ) (depth := depth) NeZero.one_le (T ϑ) rfl rfl z
    let α (θ : Θ) (z : Bool) (j : ℕ) (L : Type) [Fintype L] :=
      gridLiftChar χ₀ χ gap θ.toTameChar z j (card L)
    let χM := gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart)
    let reference (z : Bool) (j : ℕ) : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T ϑ z).ResidueRing := inclMatrix _ .inl
    let weight (z : Bool) (j : ℕ) := (card (GL (ι (z, 0, j)) (T ϑ z).ResidueRing) : ℂ)
    let step (z : Bool) (j : ℕ) := weight z j •
      modTransposedLift (V z 0 j) (V z 0 (j + 1)) (α ϑ (!z) j) (pDown z 0 j) (Pi.single (reference z j) 1)
        (k z 0 (j + 1) true) (k z 0 j true)
    let ascend (j : ℕ) := modLift (V false 0 j) (V false 0 (j + 1)) (α ϑ true j)
      (pDown false 0 j) (Pi.single (reference false j) 1) (k false 0 j false) (k false 0 (j + 1) false)
    let down (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i, j + 1)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (α ϑ (!z) j) (pDown z i j) (Pi.single Y 1)
        (k z i (j + 1) true) (k z i j true)
    let right (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i + 1, j)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (α ϑ z i) (pRight z i j) (Pi.single Y 1)
        (k z i j true) (k z (i + 1) j true)
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple (M ϑ).ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (fun i j ↦ k z i j true) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    ∀ (h_edge : ∀ z j, j < m → IsEdgeFamily (fun θ ↦ α θ (!z) j)
      (k z 0 j) (k z 0 (j + 1)) false (pDown z 0 j)),
    let J := levelOf (n := ι (false, 0, 0)) (levels ϑ).placeAt ⊥
    let hK := (h_edge false 0 hm).isConjKernelPair_source
    let P := diagonalLinePeriod (d := true) hK (fun _ ↦ ε) σ h_sign h_space a g
    Space.HasPeterssonDiagonalPeriodFormula (Θ := Unit)
      (fun _ ↦ levelSpace ((V false 0 0).formRep (k false 0 0 false)) J)
      (hK false).right (fun _ ↦ P) ((LinearMap.descendingChain (F := fun j ↦ (V true 0 j).Form (k true 0 j true)) (step true) m 0).comp toForm) r →
    ∀ (y : (V false 0 m).Form (k false 0 m true)) (φ : X),
      ∫ x, y x * compUpTo (fun j ↦ weight false j • ascend j) m (r φ).val x ∂(V false 0 m).quotMeasure =
        firstPathLevelFactor (T 1 false) (M 1) m (fun i ↦ ι (false, 0, i)) *
          ∑ S ∈ gridTuplesOn (M ϑ).ResidueRing ι (TwoGridPath.first m).edges,
            firstPathDatum m level (blockInlGL σ) χM (firstPointDatum ρ m reference) S *
              P (map S false y) (map S true (toForm φ)) := by
  intro Θ ι levels M T h α χM reference weight step ascend down right ρ level p map h_edge J hK P hr y φ
  have h_places (θ : Θ) : (M θ).places = Set.range chosen ∪ (θ.Q : Set (FinPlace E)) := by
    rw [Weil.Rows.places_levelModulus (S := levels θ), Set.Sum.elim_range]
    exact congrArg (Set.range chosen ∪ ·) Subtype.range_coe
  have h_triangle : ((levels ϑ).levelModulus 1).places = Set.range chosen ∪ (ϑ.Q : Set (FinPlace E)) := by
    rw [Weil.Rows.places_levelModulus (S := levels ϑ), Set.Sum.elim_range]
    exact congrArg (Set.range chosen ∪ ·) Subtype.range_coe
  have h_ratio : (card (T 1 false).ResidueRing : ℂ) / card (M 1).ResidueRing =
      card (T ϑ false).ResidueRing / (card (M ϑ).ResidueRing : ℂ) :=
    LevelPlaces.card_levelModulus_div_eq_of_same_chosen_places chosen (apart 1) (apart ϑ) 1 depth
  have h_det (c : Bool) (j : ℕ) (n : Type) [Fintype n] {n' : Type}
      [Fintype n'] [DecidableEq n'] :=
    gridLiftChar_apply_det (n := n') (M ϑ) (h_places ϑ).ge
      (gridLiftChar_hasWeight h₀ hχ gap ϑ.toTameChar c j (card n)) hOff ϑ.tamePart_eq_one
  have h_char (z : Bool) (j : ℕ) :
      χM (columnEdge z 0 j) =
        (M ϑ).charOfTamePart (gridLiftTamePart ω ϑ.tamePart (!z) j) := by
    cases z <;> rfl
  have hK' : IsConjKernelPair (fun b : Bool ↦ if b then k false 0 0 true else k false 0 0 false) := by
    convert hK using 1
    funext b
    cases b <;> rfl
  exact integral_compUpTo_eq_firstPathPeriod_of_peterssonFormula (ι := ι) (sign := sgn)
    (M 1) (T 1 false) (M ϑ) (T ϑ) h (LevelPlaces.isLocalHom_factor_levelModulus_one
      (levels ϑ) depth (h false)) h_ratio hm V (fun z i j ↦ k z i j true)
    (fun z j ↦ k z 0 j false) σ χM reference (fun z _ j ↦ α ϑ (!z) j) pDown right hK' ε h_sign h_space a g
    (fun z j _ u ↦ (h_char z j).symm ▸ h_det (!z) j (ι (z, 0, j + 1)) _ u)
    (fun z j _ v ↦ (h_char z j).symm ▸ h_det (!z) j (ι (z, 0, j)) _ v)
    (J := J)
    (fun k hk ↦ by
      let u : stdLevel E (ι (false, 0, 0)) := ⟨k, (mem_levelOf.1 hk).1⟩
      exact ⟨u, rfl, (LevelPlaces.ker_reductionGL_eq _).ge (mem_levelOf.1 hk).2⟩)
    (chosen := Set.range chosen) (Q := ↑ϑ.Q) (base := ω) (twist := ϑ.tamePart)
    ⟨fun _ ↦ by
      simp only [ite_true]
      exact h_triangle.ge,
      hOff, ϑ.tamePart_eq_one, fun _ ↦ gridLiftChar_hasWeight h₀ hχ gap ϑ.toTameChar true 0 (card (ι (false, 0, 0))),
      fun _ ↦ gridLiftChar_hasWeight h₀ hχ gap ϑ.toTameChar true 0 (card (ι (false, 0, 1)))⟩
    r toForm
    (fun z j hj L X ↦ (h_edge z j hj).isArrow_modDatum
      (i := ϑ) (S := V z 0 j) (T := V z 0 (j + 1)) (𝔪 := L) (Ψ := Pi.single X 1)) hr y φ

end ThetaLift
