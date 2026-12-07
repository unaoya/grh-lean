module

public import AutomorphicTheory.ThetaLift.Chains.PeterssonChainPairings
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelPeterssonRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.OrbitalUnfolding
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.CuspOscillation
public import Representations.DiscreteSeries.StationaryPeriod
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PrincipalLevelPeriods
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.QuotientPeriods
public import Representations.DiscreteSeries.SteepParameters
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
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
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PoincareRestrictionEstimate
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint
public import NumberTheory.NumberFields.General.NumberTheory.CMEmbeddingNorms
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelVanishing
public import KeyTheorems.ChainVolume.PeriodAssembly.GridFirstColumns
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
import all AutomorphicTheory.ThetaLift.Chains.PeterssonChainPairings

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
* `AdmissibleData.GridForm` and `AdmissibleData.TriangleForm`: in the grid of the `Y` (the Boolean `false`) the
  conjugate forms and the forms at a node; in the grid of the `Ỹ` (the Boolean `true`) the forms and
  the conjugate forms.
* `AdmissibleData.triangleModulus`: the modulus of the point data along the first column of a grid. It is
  `𝔪₀ = π_M Q` for the `Y` and `𝔟 = π_M ^ b` for the `Ỹ`, with `π_M = D.piM`.
* The order of the general linear group over the residue ring gives the index `n_𝔪₀(Y_i)` or
  `n_𝔟(Ỹ^i_0)` of the level. Each lift and each transposed lift along the column is multiplied by
  the index of its smaller space.
* `AdmissibleData.PrincipalForm`: the forms of the level `J_M = D.chosenLevel`, here on `Y₀`.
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

See `AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelVanishing` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil GoodTwists

@[expose] public section


open Selmer

open ThetaLift.Exchange Exchange Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open GoodTwists

open Exchange

namespace ThetaLift

open Matrix Modulus Space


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

open MeasureTheory Space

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


open NumberField Matrix Fintype Finset in
/-- The weighted matrix-chain pairings for the diagonal line period write
back to the first grid period. -/
private lemma firstPathMatrixPairings_eq_firstPathPeriod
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
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (κ z) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    (∏ z : Bool, ∏ i ∈ Ico 0 m, (card (GL (ι (z, 0, i)) (T z).ResidueRing) : ℂ)) *
      (∑ Y : ∀ z (i : ↥(Ico 0 m)), Matrix (ι (z, 0, i.val + 1)) (ι (z, 0, i.val)) M.ResidueRing,
        (∏ z : Bool, ∏ i : ↥(Ico 0 m), reducedPointDatum (ρ z) (reference z i.val) (Y z i)) *
          P (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (false, 0, i))
              (F := fun i ↦ (V false 0 i).Form (κ false 0 i)) (down false 0) (Y false) y)
            (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (true, 0, i))
              (F := fun i ↦ (V true 0 i).Form (κ true 0 i)) (down true 0) (Y true) φ)) =
      firstPathLevelFactor T₀ M₀ m (fun i ↦ ι (false, 0, i)) *
        ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
          firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
            P (map S false y) (map S true φ) := by
  intro P down ρ level p map
  rw [← sum_firstPointDatum_eq_sum_descendingChainPairings m V κ ρ reference down right P y φ]
  refine firstPointPeriod_mul_levelOrders_eq_firstPathPeriod M₀ T₀ M T h h_local h_ratio hm
    V κ σ χ reference down right P (diagonalLinePeriod_formRep_block (d := true) hK ε σ h_sign h_space a g)
    ?_ y φ
  intro z gr S j hj u v hu hv f
  exact Exchange.formRep_modTransposedLift_edge_of_residue_determinants
    (ι := ι) (p := (z, 0, j)) (q := (z, 0, j + 1))
    (V z 0 j) (V z 0 (j + 1)) (α z 0 j) M χ (poly z 0 j) gr S u v hu hv
    (h_source z j hj u) (h_target z j hj v) (h_arrow z j hj _) f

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
  let edgeWeight (z : Bool) (j : ℕ) := reducedPointDatum (ρ z) (reference z j)
  have h_step (z : Bool) (j : ℕ) : step z j =
      weight z j • ∑ Y, edgeWeight z j Y • down z 0 j Y :=
    congrArg (fun L : (V z 0 (j + 1)).Form (κ z 0 (j + 1)) →ₗ[ℂ]
        (V z 0 j).Form (κ z 0 j) ↦ weight z j • L)
      (modTransposedLift_eq_sum_reducedPointDatum (V z 0 j) (V z 0 (j + 1))
        (α z 0 j) (h z) (reference z j) (poly z 0 j) (κ z 0 (j + 1)) (κ z 0 j))
  have h_upper : chain true = LinearMap.descendingChain
      (F := fun j ↦ (V true 0 j).Form (κ true 0 j))
      (fun j ↦ weight true j • ∑ Y, edgeWeight true j Y • down true 0 j Y) m 0 :=
    LinearMap.descendingChain_congr_on (F := fun j ↦ (V true 0 j).Form (κ true 0 j))
      (step true) (fun j ↦ weight true j • ∑ Y, edgeWeight true j Y • down true 0 j Y)
      m.zero_le (fun j _ ↦ h_step true j)
  rw [h_upper] at h_period
  have h_integral := integral_compUpTo_eq_weighted_descending_chain_pairings
    (n := fun z j ↦ ι (z, 0, j)) (fun z j ↦ V z 0 j) (fun z j ↦ κ z 0 j) (β false)
    hm P r toForm (kernel false) (fun j ↦ datum false j (T false) (reference false j))
    weight ascend (fun z j ↦ down z 0 j) edgeWeight h_period
    (fun j hj ↦ h_arrows false j hj (T false) (reference false j)) (fun _ _ ↦ rfl)
    (fun j _ ↦ (h_step false j).symm) h_fixed y φ
  exact h_integral.trans (firstPathMatrixPairings_eq_firstPathPeriod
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
  have h_trivialAt (w : FinPlace E) (hw : w ∉ (M ϑ).places) :
      ω w = 1 ∧ ϑ.tamePart w = 1 :=
    ⟨hOff w (fun hw' ↦ hw ((h_places ϑ).ge (Or.inl hw'))),
      ϑ.tamePart_eq_one w (fun hw' ↦ hw ((h_places ϑ).ge (Or.inr hw')))⟩
  have h_det (c : Bool) (j : ℕ) (n : Type) [Fintype n] {n' : Type}
      [Fintype n'] [DecidableEq n'] (s : n' → ℤˣ) (u : stdLevel E n') :
      (α ϑ c j n).val (G.det (s := s) (1, u.val)) =
        (M ϑ).charOfTamePart (gridLiftTamePart ω ϑ.tamePart c j) ((M ϑ).reductionGL u).val.det := by
    refine (gridLiftChar_hasWeight h₀ hχ gap ϑ.toTameChar c j (card n)).apply_det_eq_charOfTamePart
      (fun w hw ↦ ?_) u
    obtain ⟨h_base, h_twist⟩ := h_trivialAt w hw
    cases c <;> simp [gridLiftTamePart, h_base, h_twist]
  have h_char (z : Bool) (j : ℕ) :
      χM (columnEdge z 0 j) =
        (M ϑ).charOfTamePart (gridLiftTamePart ω ϑ.tamePart (!z) j) := by
    cases z <;> rfl
  have hK' : IsConjKernelPair (fun b : Bool ↦ if b then k false 0 0 true else k false 0 0 false) := by
    convert hK using 1
    funext b
    cases b <;> rfl
  have h_period := integral_compUpTo_eq_firstPathPeriod_of_peterssonFormula (ι := ι) (sign := sgn)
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
      (i := ϑ) (S := V z 0 j) (T := V z 0 (j + 1)) (𝔪 := L) (Ψ := Pi.single X 1)) hr
  exact h_period y φ

end ThetaLift
