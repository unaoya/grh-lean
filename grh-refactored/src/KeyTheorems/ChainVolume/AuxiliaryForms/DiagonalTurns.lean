module

public import KeyTheorems.ChainVolume.AuxiliaryForms.DiagonalTurnKernels
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridLevelFactors
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ChosenPlaceResidues

/-!
# Transfer of periods along successive path turns

Combine the two off-diagonal turns and the diagonal turn, then compose them along the grid.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open Exchange ThetaLift.Exchange

noncomputable section

namespace ThetaLift

/-- A turn is either a turn of one half of the grid or a simultaneous turn on the diagonal.
The two off-diagonal turns have root count multiplier one, which can be raised to the common
bound of a diagonal turn. -/
private theorem exists_transfersGridPeriods_of_turn
    {m : ℕ} {T X : Type*} {F : T → Type*} {Point : TwoGridPath m → Type*}
    {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
    {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ}
    {twist : X → T} {k : T → ℕ}
    (qNorm : T → ℕ) (ratio : ℕ → ℕ → T → ℝ)
    (off : Bool → ℕ → ℕ → ((θ : T) → F θ) → (θ : T) → F θ)
    (diag : ℕ → ((θ : T) → F θ) → (θ : T) → F θ)
    (h_mono : ∀ θ Γ ψ, Monotone fun N ↦ admissible θ Γ N ψ) (h_one_le : (1 : T → ℕ) ≤ k)
    (h_off : ∀ (z : Bool) (a b : ℕ), a < b → b < m →
      ∃ c : T → ℂˣ, ClassField.HasAbsUpToSomeNormPower qNorm (fun θ ↦ c θ)
        (if z then ratio b a else ratio a b) ∧
        ∀ (Γ : TwoGridPath m) (q : GridPath 0 m a (b + 1))
          (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex),
          Γ.half z = q.down.right.append r →
          TransfersGridPeriods admissible period twist Γ
            ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ 1 c (off z a b))
    (h_diag : ∀ j < m, ∃ c : T → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower qNorm (fun θ ↦ c θ) (ratio j j) ∧
      ∀ q : Bool → GridPath 0 m j (j + 1),
        TransfersGridPeriods admissible period twist (TwoGridPath.downPath q) (TwoGridPath.rightPath q)
          k c (diag j))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ∃ c : T → ℂˣ, ClassField.HasAbsUpToSomeNormPower qNorm (fun θ ↦ c θ) (ratio i j) ∧
      ∀ Γ' Γ : TwoGridPath m, Γ'.Turn (i, j) Γ →
        TransfersGridPeriods admissible period twist Γ' Γ k c (gridTurnTransform off diag (i, j)) := by
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨c, hc, h_transfer⟩ := h_off false i j hij hj
    refine ⟨c, by simpa using hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [gridTurnTransform, ite_eq_left hij]
    exact h_turn.corner_of_lt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono h_mono h_one_le
  · obtain ⟨c, hc, h_transfer⟩ := h_diag _ hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [gridTurnTransform, lt_irrefl, ite_false]
    exact h_turn.diagonal_cases _ fun q hΓ' hΓ ↦ hΓ'.symm ▸ hΓ.symm ▸ h_transfer q
  · obtain ⟨c, hc, h_transfer⟩ := h_off true j i hij hi
    refine ⟨c, by simpa using hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [gridTurnTransform, ite_eq_right (not_lt_of_ge hij.le), ite_eq_left hij]
    exact h_turn.corner_of_gt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono h_mono h_one_le

end ThetaLift

namespace UnitaryGroups.Space

variable {E n m : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {t : m → ℤˣ}

/-- `T.IsReindexOf S e` means that `e` identifies the signs and `T` is the
reindexing of `S` along `e`. -/
structure IsReindexOf (T : Space E m t) (S : Space E n s) (e : n ≃ m) : Prop where
  /-- The signs of the two spaces agree under the index equivalence. -/
  signs_comp_symm : s ∘ e.symm = t
  /-- The target space is the source space with its indices relabelled. -/
  eq_reindex : T = S.reindex e signs_comp_symm

/-- `T.IsReindexOf S e` is equivalent to the existence of a sign identification
with `T = S.reindex e he`. -/
lemma isReindexOf_iff {T : Space E m t} {S : Space E n s} {e : n ≃ m} :
    T.IsReindexOf S e ↔ ∃ he : s ∘ e.symm = t, T = S.reindex e he :=
  ⟨fun h ↦ ⟨h.signs_comp_symm, h.eq_reindex⟩, fun ⟨he, hT⟩ ↦ ⟨he, hT⟩⟩

/-- `S.reindex e he` is a reindexing of `S` along `e`. -/
lemma isReindexOf_reindex (S : Space E n s) (e : n ≃ m) (he : s ∘ e.symm = t) :
    (S.reindex e he).IsReindexOf S e :=
  ⟨he, rfl⟩

end UnitaryGroups.Space

namespace ThetaLift

open Fintype Finset Matrix Space

section GridPeriod

variable {E Θ : Type} [Field E] [CMType E] {m : ℕ} {ι : GridNode → Type}
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {sgn : ∀ z i j, ι (z, i, j) → ℤˣ}

/-- The period of a family of grid data computed from the two arriving forms and the pairing
at the diagonal node. -/
def periodOnGrid (M : Θ → Modulus E) (V : ∀ z i j, Space E (ι (z, i, j)) (sgn z i j))
    (κ : ∀ z i j, GInf E (sgn z i j) → ℂ)
    (down : ∀ ϑ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) (M ϑ).ResidueRing →
      (V z i (j + 1)).Form (κ z i (j + 1)) →ₗ[ℂ] (V z i j).Form (κ z i j))
    (right : ∀ ϑ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) (M ϑ).ResidueRing →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    (P : ∀ (_ : Θ) (j : ℕ), j ≤ m → GInf E (sgn true j j) →
      (V false j j).Form (κ false j j) →ₗ[ℂ] (V true j j).Form (κ true j j) →ₗ[ℂ] ℂ)
    (Γ : TwoGridPath m) (Ψ : ∀ ϑ, GridEdgeTuple (M ϑ).ResidueRing ι → ℂ)
    (g : GInf E (sgn true Γ.diagonalIndex Γ.diagonalIndex))
    (x : Θ × (V false 0 m).Form (κ false 0 m) × (V true 0 m).Form (κ true 0 m)) : ℂ :=
  let map (S : GridEdgeTuple (M x.1).ResidueRing ι) (z : Bool) :=
    gridPathFormMap (V z) (κ z)
      (fun i j ↦ down x.1 z i j (S (columnEdge z i j)))
      (fun i j ↦ right x.1 z i j (S (rowEdge z i j))) (Γ.half z)
  ∑ S ∈ gridTuplesOn (M x.1).ResidueRing ι Γ.edges, Ψ x.1 S *
    P x.1 Γ.diagonalIndex Γ.diagonalIndex_le g (map S false x.2.1) (map S true x.2.2)

end GridPeriod

/-- Precomposing an edge family with `f : C → B` gives
`IsEdgeFamily (fun x ↦ a (f x)) k l d P`. -/
private lemma IsEdgeFamily.comp
    {E I J B C : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : I → ℤˣ} {t : J → ℤˣ} {d : Bool}
    {k : Bool → GInf E s → ℂ} {l : Bool → GInf E t → ℂ}
    {a : B → ∀ (n : Type) [Fintype n], AutChar E}
    {P : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ}
    (h : IsEdgeFamily a k l d P) (f : C → B) :
    IsEdgeFamily (fun x ↦ a (f x)) k l d P := by
  rcases h with ⟨hk, hl, γ, γ', ψ, hγ, hγ', hP⟩
  exact ⟨hk, hl, γ, γ', fun x ↦ ψ (f x), fun x ↦ hγ (f x), fun x ↦ hγ' (f x), hP⟩

/-- The square law and the reversal of the line give the transfer across a
diagonal square, with the norm of the transfer scalar controlled by the turn ratio. -/
private theorem exists_transfersGridPeriods_at_numberedDiagonal
    {E I A : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {levelModulus m t r finalRank halfGap depth j : ℕ} [NeZero depth]
    (number : I ≃ Fin r)
    {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (κ : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {(j + 1 + (j + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap) (hj : j < m)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_neg : ∀ i j, negCount (sgn false i j) = (m - j) / 2)
    (h_baseRank : m ≤ r) (h_odd : Odd r)
    (h_card_le : ∀ i j, i ≤ m → j ≤ m → card (GridNodeIndex I t false i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap)
    (matching : ∀ i, GridNodeIndex I t false (i + 1) i ≃ GridNodeIndex I t true i (i + 1))
    (diagonal : ∀ i, GridNodeIndex I t false i i ⊕ Unit ≃ GridNodeIndex I t true i i)
    (h_matching : (V true j (j + 1)).IsReindexOf (V false (j + 1) j) (matching j))
    (h_diagonal : ∀ i ≤ m, (V true i i).IsReindexOf
      ((V false i i).sum (signedSpace E fun _ : Unit ↦ (-1) ^ i)) (diagonal i))
    (hκ : ∀ i ≤ m, IsConjKernelPair (κ false i i)) :
    let Θ := MFoldTwist E levelModulus m
    let levels (ϑ : Θ) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : Θ) := (levels ϑ).levelModulus depth
    let a (ϑ : Θ) (z : Bool) (i : ℕ) (n : Type) [Fintype n] :=
      gridLiftChar χ₀ χ (2 * halfGap) ϑ.toTameChar z i (card n)
    ∀ (level : ∀ ϑ z, Subgroup (GL (GridNodeIndex I t z 0 m) (M ϑ).ResidueRing))
      (pDown : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
      (pRight : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ),
      (∀ z i j, i ≤ m → j < m →
        IsEdgeFamily (fun ϑ ↦ a ϑ (!z) j) (κ z i j) (κ z i (j + 1)) false (pDown z i j)) →
      (∀ z i j, i < m → j ≤ m →
        IsEdgeFamily (fun ϑ ↦ a ϑ z i) (κ z i j) (κ z (i + 1) j) true (pRight z i j)) →
    let down (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z i (j + 1)) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (a ϑ (!z) j) (pDown z i j) (Pi.single X 1)
        (κ z i (j + 1) true) (κ z i j true)
    let right (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z (i + 1) j) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (a ϑ z i) (pRight z i j) (Pi.single X 1)
        (κ z i j true) (κ z (i + 1) j true)
    let χM (ϑ : Θ) := gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart)
    let corner := GridCorner.atDiagonal matching diagonal j
    let σ := gridSquareEquivAt number t false j j
    let ψ (ϑ : Θ) := Weil.lineFlipChar ((-1) ^ (j + 1)) (M ϑ)
    let admissible (ϑ : Θ) (Γ : TwoGridPath m) (N : ℕ)
        (Ψ : GridEdgeTuple (M ϑ).ResidueRing (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
      IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (fun i ↦ Exchange.blockInlGL (diagonal i)))
        (χM ϑ) N Γ.edges Ψ
    let period := periodOnGrid (m := m) M V (fun z i j ↦ κ z i j true) down right
      (fun ϑ i hi ↦ diagonalLinePeriod (hκ i hi) (fun _ ↦ (-1) ^ i) (diagonal i) (h_diagonal i hi).signs_comp_symm
        (h_diagonal i hi).eq_reindex ((M ϑ).flipScalar ^ i))
    let ratio := turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t j j
    ∃ c : Θ → ℂˣ, ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ) ratio ∧
      ∀ q : Bool → GridPath 0 m j (j + 1),
        TransfersGridPeriods admissible period Prod.fst (TwoGridPath.downPath q) (TwoGridPath.rightPath q)
          (fun ϑ ↦ vectorCountBound (M ϑ).ResidueRing (2 * finalRank)) c
          (fun Ψ ϑ ↦ diagonalTurnDatum corner σ (χM ϑ) (ψ ϑ) (Ψ ϑ)) := by
  intro Θ levels M a level pDown pRight h_down h_right down right χM corner σ ψ admissible period ratio
  let hm_sign := h_matching.signs_comp_symm
  let hm_space := h_matching.eq_reindex
  let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
  let (ϑ : Θ) : Nonempty (levels ϑ).ChosenIndex := inferInstanceAs (Nonempty A)
  have h_rank : card I = r := (card_congr number).trans (Fintype.card_fin r)
  have h_card (i j : ℕ) : card (GridNodeIndex I t false i j) = r + i * t + j * t := by
    simp only [card_gridNodeIndex, h_rank, Bool.toNat_false, Nat.add_zero, Nat.sub_zero]
  have h_few_neg : 2 * negCount (Sum.elim (sgn false j (j + 1)) (sgn false (j + 1) j)) + 2 ≤
      card (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) := by
    simp only [negCount_sumElim, h_neg, ι, card_sum, h_card]
    omega
  obtain ⟨κ₀, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower
    (z := false) (baseRank := r) (finalRank := finalRank) (a := j) (b := j) (halfGap := halfGap)
    (e := depth) (V false) (κ false) chosen apart B h₀ h_level ht h_half hj hj
    h_weight
    (fun i j ↦ by simpa only [Bool.toNat_false, Nat.add_zero, Nat.sub_zero] using h_card i j)
    (fun i j ↦ by simpa only [Bool.toNat_false, Nat.add_zero] using h_neg i j)
    h_few_neg h_card_le h_finalRank σ
    (h_down false (j + 1) j hj hj) (h_right false j (j + 1) hj hj)
    (h_right false j j hj hj.le) (h_down false j j hj.le hj)
  let ε : ℤˣ := (-1) ^ (j + 1)
  let L (ϑ : Θ) : Gf E Unit := (M ϑ).flipScalar ^ j
  let c_line (ϑ : Θ) := Weil.lineFlipFactorUnit (V false (j + 1) j) ε (M ϑ)
    (a ϑ false j (ι (false, j + 1, j))) (a ϑ true j (ι (false, j + 1, j))) (L ϑ)
  let flip := Weil.flipPoly (E := E) (fun _ : Unit ↦ ε) (sgn false (j + 1) j)
  refine ⟨c / c_line, ?_, fun q ↦ ?_⟩
  · refine ClassField.HasAbsUpToSomeNormPower.div_of_norm_sq_mul_residueCard_eq_one
      (line := c_line) (n := card (ι (false, j + 1, j))) M (fun ϑ ↦ by simp [prod_eq_zero_iff])
      (fun ϑ ↦ LevelPlaces.card_levelModulus_ofFamilyAndFinset chosen ϑ.Q (apart ϑ) depth) hc ?_
    intro ϑ
    have h_line := (lineFlipFactor_spec (V false (j + 1) j) ε (M ϑ)
      (a ϑ false j (ι (false, j + 1, j))) (a ϑ true j (ι (false, j + 1, j))) (L ϑ)).1
    simpa only [c_line, Weil.lineFlipFactorUnit, Units.val_mk0, Fintype.card_fun, Nat.cast_pow] using h_line
  let Triple := Θ × (V false 0 m).Form (κ false 0 m true) × (V true 0 m).Form (κ true 0 m true)
  let Family := ∀ ϑ, GridEdgeTuple (M ϑ).ResidueRing ι → ℂ
  let Test := GInf E (sgn false (j + 1) j) ×
    MvPolynomial (NumberField.InfinitePlace E × ι (false, j + 1, j) × Unit) ℂ
  let left (x : Triple) (S : GridEdgeTuple (M x.1).ResidueRing ι) :=
    (q false).formMap S false (V false) (κ false · · true) (down x.1 false) (right x.1 false) x.2.1
  let rightForm (x : Triple) (S : GridEdgeTuple (M x.1).ResidueRing ι) :=
    (q true).formMap S true (V true) (κ true · · true) (down x.1 true) (right x.1 true) x.2.2
  let hk := (h_right true j (j + 1) hj hj).isConjKernelPair_source
  let columnWeight (x : Triple) (p : Test) (v : Matrix (ι (false, j + 1, j)) Unit (M x.1).ResidueRing) :=
    Weil.modKernelWeightAtLeft (V false (j + 1) j) (V true j (j + 1))
      (signedSpace E fun _ : Unit ↦ (-1) ^ j) (matching j) hm_sign hm_space
      1 (a x.1 false j (ι (false, j + 1, j))) (M x.1) (1, L x.1) v p.2
  let rowWeight (x : Triple) (p : Test) (v : Matrix Unit (ι (false, j + 1, j)) (M x.1).ResidueRing) :=
    Weil.modKernelWeightAtRight (V false (j + 1) j) (V true j (j + 1))
      (signedSpace E fun _ : Unit ↦ ε) (matching j) hm_sign hm_space
      (a x.1 true j (ι (false, j + 1, j))) WeilData.upsilonU1
      (M x.1) (1, (M x.1).flipScalar ^ (j + 1)) v (flip p.2)
  let edges := (q false).edges false ∪ (q true).edges true
  let column (Ψ : Family) (p : Test) (x : Triple) :=
    corner.columnPeriodSum edges hk p.1 (columnWeight x p) (left x) (rightForm x)
      (fun Y f ↦ right x.1 false j j Y.toRows₂ (down x.1 false j j Y.toRows₁ f)) (Ψ x.1)
  let row (Ψ : Family) (p : Test) (x : Triple) :=
    corner.rowPeriodSum edges hk p.1 (rowWeight x p) (left x) (rightForm x)
      (fun X f ↦ down x.1 false (j + 1) j X.toCols₂ (right x.1 false j (j + 1) X.toCols₁ f)) (Ψ x.1)
  have h_columnEdges : corner.oldEdges edges = (TwoGridPath.downPath q).edges :=
    (TwoGridPath.edges_downPath q).symm
  have h_rowEdges : corner.newEdges edges = (TwoGridPath.rightPath q).edges :=
    (TwoGridPath.edges_rightPath q).symm
  have h_odd_at (i : ℕ) : Odd (card (ι (false, i, i))) := by
    rw [h_card i i, add_assoc]
    exact h_odd.add_even (Even.add_self (i * t))
  refine TransfersGridPeriods.of_column_row_comparison
    (admissible := admissible) (period := period) (twist := Prod.fst)
    (c := c) (line := c_line) κ₀ column row ?_ ?_ ?_
  · intro Ψ' Ξ h_column
    exact diagonalLinePeriod_proportional_of_columnPeriod
      (V false j j) (V true j j) (V false (j + 1) j) (V true j (j + 1))
      (fun _ ↦ (-1) ^ j) (diagonal j) (h_diagonal j hj.le).signs_comp_symm (h_diagonal j hj.le).eq_reindex (h_odd_at j)
      (matching j) hm_sign hm_space χ₀ χ (2 * halfGap) j (fun x : Triple ↦ x.1.toTameChar)
      (fun x ↦ M x.1) (fun x ↦ L x.1)
      (fun x ↦ gridTuplesOn (M x.1).ResidueRing ι (TwoGridPath.downPath q).edges)
      (fun x ↦ Ψ' x.1) Ξ (fun _ S ↦ S (columnEdge true j j))
      (fun x S ↦ down x.1 false j j (corner.oldMatrix S).toRows₁ (left x S)) rightForm
      (IsEdgeFamily.comp (h_right false j j hj hj.le) Prod.fst)
      (IsEdgeFamily.comp (h_down true j j hj.le hj) Prod.fst) (fun z p ↦ by
        simpa only [column, GridCorner.columnPeriodSum_def, h_columnEdges]
          using! h_column (z, p))
  · intro Ψ Ξ h_path p
    have h_span : row Ψ p ∈ ℂ ∙ Ξ := by
      simpa only [row, GridCorner.rowPeriodSum_def, h_rowEdges] using!
        rowPeriod_mem_span_of_diagonalLinePeriod
          (V false (j + 1) j) (V true j (j + 1)) (V false (j + 1) (j + 1)) (V true (j + 1) (j + 1))
          (fun _ ↦ ε) (matching j) hm_sign hm_space
          (diagonal (j + 1)) (h_diagonal (j + 1) hj).signs_comp_symm (h_diagonal (j + 1) hj).eq_reindex (h_odd_at (j + 1))
          χ₀ χ (2 * halfGap) j (fun x : Triple ↦ x.1.toTameChar)
          (fun x ↦ M x.1) (fun x ↦ (M x.1).flipScalar ^ (j + 1))
          (fun x ↦ gridTuplesOn (M x.1).ResidueRing ι (TwoGridPath.rightPath q).edges)
          (fun x ↦ Ψ x.1) Ξ (fun _ S ↦ S (rowEdge true j (j + 1)))
          rightForm (fun x S ↦ right x.1 false j (j + 1) (corner.newMatrix S).toCols₁ (left x S))
          p.1 (flip p.2) (IsEdgeFamily.comp (h_right true j (j + 1) hj hj) Prod.fst)
          (IsEdgeFamily.comp (h_down false (j + 1) j hj hj) Prod.fst) h_path
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 h_span
    exact ⟨β, fun x ↦ (congrFun hβ x).symm⟩
  · intro N Ψ' hΨ'
    have h_matched (ϑ : Θ) := GridCorner.isGridPathDatum_turned_atDiagonal (ι := ι) hj (M ϑ)
      (gridLiftTamePart ω ϑ.tamePart) (level ϑ) matching diagonal q σ (ψ ϑ)
      (h_card_le (j + 1) j hj hj.le) (hΨ' ϑ)
    refine ⟨fun ϑ ↦ (h_matched ϑ).1, fun p x ↦ ?_⟩
    have h_turn := GridCorner.isTurn_atDiagonal (ι := ι) hj (M x.1) (gridLiftTamePart ω x.1.tamePart)
      (level x.1) matching diagonal q
    have h_character (ϑ : Θ) := GridCorner.matchingCharacter_atDiagonal (ι := ι) matching diagonal j (M ϑ)
      (gridLiftTamePart ω ϑ.tamePart)
    have h_line_sign : (-1 : ℤˣ) ^ j = -ε := by simp [ε, pow_succ]
    exact GridCorner.IsTurn.periodPairing_sum_eq_of_diagonal_paths
      (ψ := Weil.lineFlipChar ε (M x.1)) (c := (c_line x.1 : ℂ))
      q h_turn V κ (down x.1) (right x.1) hk p.1 (columnWeight x p) (rowWeight x p) x.2.1 x.2.2
      (fun _ _ ↦ rfl)
      (fun v g ↦ by
        dsimp only [columnWeight, rowWeight]
        rw [h_line_sign, pow_succ ((M x.1).flipScalar Unit)]
        exact Weil.modKernelWeightAtLeft_eq_sum_lineFlip
          (V false (j + 1) j) (V true j (j + 1)) (matching j) hm_sign hm_space ε (M x.1)
          (a x.1 false j (ι (false, j + 1, j))) (a x.1 true j (ι (false, j + 1, j))) (L x.1) p.2 v g)
      (fun f l ↦ by
        rw [h_character x.1]
        exact h_law x.1 f l) (h_matched x.1).2

section NumberedTurn

variable {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [DecidableEq I]
  {levelModulus m t baseRank finalRank halfGap depth r : ℕ} [NeZero depth]

local notation "Θ" => MFoldTwist E levelModulus m

/-- In a numbered grid, the off-diagonal transfer is supplied by the square law of the four
adjacent edges. Combine it with the diagonal transfer and traverse all squares from the first path to the last. -/
private theorem exists_transfersGridPeriods_along_numberedTurns
    {A : Type} [Fintype A] [Nonempty A]
    (number : I ≃ Fin r) {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (κ : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : Θ, IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {n | ∃ a b : ℕ, a < b ∧ b < m ∧ n = (a + 1 + (b + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_card : ∀ z i j, card (GridNodeIndex I t z i j) =
      baseRank + z.toNat + i * (t + z.toNat) + j * (t - z.toNat))
    (h_neg : ∀ z i j, negCount (sgn z i j) = (m - j + z.toNat) / 2)
    (h_baseRank : m ≤ baseRank)
    (h_card_le : ∀ z i j, i ≤ m → j ≤ m → card (GridNodeIndex I t z i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap) :
    let levels (ϑ : Θ) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : Θ) := (levels ϑ).levelModulus depth
    let tame (ϑ : Θ) := gridLiftTamePart ω ϑ.tamePart
    let char (ϑ : Θ) (z : Bool) (i : ℕ) (n : Type) [Fintype n] :=
      liftChar χ₀ χ (2 * halfGap) (bif z then ϑ.pow (i + 1) else ClassField.TameChar.one) (i + 1) *
        WeilData.upsilonU1 ^ ((card n + (!z).toNat) / 2)
    ∀ (level : ∀ ϑ z, Subgroup (GL (GridNodeIndex I t z 0 m) (M ϑ).ResidueRing))
      (diagonal : ∀ ϑ j, GL (GridNodeIndex I t false j j) (M ϑ).ResidueRing →* GL (GridNodeIndex I t true j j) (M ϑ).ResidueRing)
      (pDown : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
      (pRight : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ),
    (∀ z i j, i ≤ m → j < m →
      IsEdgeFamily (fun ϑ ↦ char ϑ (!z) j) (κ z i j) (κ z i (j + 1)) false (pDown z i j)) →
    (∀ z i j, i < m → j ≤ m →
      IsEdgeFamily (fun ϑ ↦ char ϑ z i) (κ z i j) (κ z (i + 1) j) true (pRight z i j)) →
    let down (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z i (j + 1)) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (char ϑ (!z) j) (pDown z i j) (Pi.single X 1)
        (κ z i (j + 1) true) (κ z i j true)
    let right (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z (i + 1) j) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (char ϑ z i) (pRight z i j) (Pi.single X 1)
        (κ z i j true) (κ z (i + 1) j true)
    ∀ (P : ∀ (_ : Θ) (j : ℕ), j ≤ m → GInf E (sgn true j j) →
        (V false j j).Form (κ false j j true) →ₗ[ℂ] (V true j j).Form (κ true j j true) →ₗ[ℂ] ℂ)
      (corner : ∀ j, GridCorner (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) (GridNodeIndex I t false (j + 1) j) Unit)
      (ε : ∀ j, (corner j).OppositeVerticesEquiv)
      (ψ : ℕ → ∀ ϑ, AddChar (M ϑ).ResidueRing ℂ) (bound : Θ → ℕ),
    (1 : Θ → ℕ) ≤ bound →
    let admissible (ϑ : Θ) (Γ : TwoGridPath m) (N : ℕ) (Ψ : GridEdgeTuple (M ϑ).ResidueRing (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
      IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (diagonal ϑ))
        (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) N Γ.edges Ψ
    let period := periodOnGrid (m := m) M V (fun z i j ↦ κ z i j true) down right P
    let ratio (i j : ℕ) := turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t i j
    (∀ j < m, ∃ c : Θ → ℂˣ, ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ) (ratio j j) ∧
      ∀ q : Bool → GridPath 0 m j (j + 1),
        TransfersGridPeriods admissible period Prod.fst (TwoGridPath.downPath q) (TwoGridPath.rightPath q)
          bound c (fun Ψ ϑ ↦ diagonalTurnDatum (corner j) (ε j)
            (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) (ψ j ϑ) (Ψ ϑ))) →
    let turn := numberedGridTurnDatum (R := fun ϑ ↦ (M ϑ).ResidueRing) number t corner ε
      (fun ϑ ↦ gridEdgeResidueCharacter (M ϑ) (tame ϑ)) ψ
    ∃ c : Θ → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
        (∏ s ∈ range m ×ˢ range m, ratio s.1 s.2) ∧
      TransfersGridPeriods admissible period Prod.fst (.first m) (.last m) (bound ^ m ^ 2)
        c (applyGridPathTurns turn (m ^ 2) (.first m)) := by
  intro levels M tame char level diagonal pDown pRight h_down h_right down right P corner ε ψ bound h_bound
    admissible period ratio h_diag turn
  refine exists_transfersGridPeriods_first_last_of_modulusNormPowers
    (admissible := admissible) (period := period) (twist := Prod.fst) (k := bound)
    (q := fun ϑ : Θ ↦ ϑ.normQ) (f := fun s ↦ ratio s.1 s.2) (turn := turn)
    (fun ϑ ↦ by simp [prod_eq_zero_iff]) ?_
  rintro ⟨i, j⟩ hs
  have hi := mem_range.1 (mem_product.1 hs).1
  have hj := mem_range.1 (mem_product.1 hs).2
  apply exists_transfersGridPeriods_of_turn (admissible := admissible) (period := period) (twist := Prod.fst)
    (fun ϑ : Θ ↦ ϑ.normQ) ratio
    (fun z a b Ψ ϑ ↦ offDiagonalTurnDatum number t z a b (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) (Ψ ϑ))
    (fun j Ψ ϑ ↦ diagonalTurnDatum (corner j) (ε j) (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) (ψ j ϑ) (Ψ ϑ))
    (fun _ _ _ _ _ h hΨ ↦ hΨ.mono h) h_bound ?_ h_diag hi hj
  intro z a b hab hb
  have ha := hab.trans hb
  have h_few_neg :
      2 * negCount (Sum.elim (sgn z a (b + 1)) (sgn z (a + 1) b)) + 2 ≤
        card (GridNodeIndex I t z a (b + 1) ⊕ GridNodeIndex I t z (a + 1) b) := by
    rw [MatrixAlgebra.Exchange.negCount_sumElim, h_neg z a (b + 1), h_neg z (a + 1) b,
      Fintype.card_sum, h_card z a (b + 1), h_card z (a + 1) b]
    have hz : z.toNat ≤ 1 := by cases z <;> decide
    omega
  let σ := gridSquareEquivAt number t z a b
  obtain ⟨C, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower
    (e := depth) (V z) (κ z) chosen apart B h₀
    (h_level.mono_powers (Set.singleton_subset_iff.2 ⟨a, b, hab, hb, rfl⟩))
    ht h_half ha hb h_weight
    (h_card z) (h_neg z) h_few_neg (h_card_le z) h_finalRank
    σ
    (h_down z (a + 1) b (Nat.succ_le_of_lt ha) hb) (h_right z a (b + 1) ha (Nat.succ_le_of_lt hb))
    (h_right z a b ha hb.le) (h_down z a b ha.le hb)
  refine ⟨c, hc, fun Γ q r hΓ ↦ ?_⟩
  refine transfersPeriods_off_diagonal (ι := fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2)
    (m := m) (a := a) (b := b) (z := z) (s := sgn) M tame level diagonal V
    (fun z i j ↦ κ z i j true) down right P hab hb σ C c ?_ Γ q r hΓ
  intro ϑ f l
  have h_one : (1 : ClassField.Twist E levelModulus).toTameChar = ClassField.TameChar.one := rfl
  simpa only [M, tame, down, right, char, h_one, GridCorner.matchingCharacter, GridCorner.offDiagonal,
    columnEdge, rowEdge] using
    h_law ϑ f l

end NumberedTurn

/-- The spaces and edges of a numbered grid give the period transfer across
every square, with the diagonal transfers supplied by the two seesaws. -/
theorem exists_transfersGridPeriods_along_numberedTurns_of_diagonalSpaces
    {E I A : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {levelModulus m t finalRank halfGap depth r : ℕ} [NeZero depth]
    (number : I ≃ Fin r) {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (κ : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {n | ∃ a b : ℕ, a ≤ b ∧ b < m ∧ n = (a + 1 + (b + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_neg : ∀ z i j, negCount (sgn z i j) = (m - j + z.toNat) / 2)
    (h_baseRank : m ≤ r) (h_odd : Odd r)
    (h_card_le : ∀ z i j, i ≤ m → j ≤ m → card (GridNodeIndex I t z i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap)
    (matching : ∀ i, GridNodeIndex I t false (i + 1) i ≃ GridNodeIndex I t true i (i + 1))
    (diagonal : ∀ i, GridNodeIndex I t false i i ⊕ Unit ≃ GridNodeIndex I t true i i)
    (h_matching : ∀ i, (V true i (i + 1)).IsReindexOf (V false (i + 1) i) (matching i))
    (h_diagonal : ∀ i ≤ m, (V true i i).IsReindexOf
      ((V false i i).sum (signedSpace E fun _ : Unit ↦ (-1) ^ i)) (diagonal i))
    (hκ : ∀ i ≤ m, IsConjKernelPair (κ false i i)) :
    let Θ := MFoldTwist E levelModulus m
    let levels (ϑ : Θ) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : Θ) := (levels ϑ).levelModulus depth
    let tame (ϑ : Θ) := gridLiftTamePart ω ϑ.tamePart
    let char (ϑ : Θ) (z : Bool) (i : ℕ) (n : Type) [Fintype n] :=
      gridLiftChar χ₀ χ (2 * halfGap) ϑ.toTameChar z i (card n)
    ∀ (level : ∀ ϑ z, Subgroup (GL (GridNodeIndex I t z 0 m) (M ϑ).ResidueRing))
      (pDown : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
      (pRight : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ),
    (∀ z i j, i ≤ m → j < m →
      IsEdgeFamily (fun ϑ ↦ char ϑ (!z) j) (κ z i j) (κ z i (j + 1)) false (pDown z i j)) →
    (∀ z i j, i < m → j ≤ m →
      IsEdgeFamily (fun ϑ ↦ char ϑ z i) (κ z i j) (κ z (i + 1) j) true (pRight z i j)) →
    let down (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z i (j + 1)) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (char ϑ (!z) j) (pDown z i j) (Pi.single X 1)
        (κ z i (j + 1) true) (κ z i j true)
    let right (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z (i + 1) j) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (char ϑ z i) (pRight z i j) (Pi.single X 1)
        (κ z i j true) (κ z (i + 1) j true)
    let P (ϑ : Θ) (i : ℕ) (hi : i ≤ m) :=
      diagonalLinePeriod (hκ i hi) (fun _ ↦ (-1) ^ i) (diagonal i) (h_diagonal i hi).signs_comp_symm
        (h_diagonal i hi).eq_reindex ((M ϑ).flipScalar ^ i)
    let corner (j : ℕ) := GridCorner.atDiagonal matching diagonal j
    let ε (j : ℕ) := gridSquareEquivAt number t false j j
    let ψ (j : ℕ) (ϑ : Θ) := Weil.lineFlipChar ((-1) ^ (j + 1)) (M ϑ)
    let bound (ϑ : Θ) := vectorCountBound (M ϑ).ResidueRing (2 * finalRank)
    let admissible (ϑ : Θ) (Γ : TwoGridPath m) (N : ℕ) (Ψ : GridEdgeTuple (M ϑ).ResidueRing (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
      IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (fun j ↦ Exchange.blockInlGL (diagonal j)))
        (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) N Γ.edges Ψ
    let period := periodOnGrid (m := m) M V (fun z i j ↦ κ z i j true) down right P
    let ratio (i j : ℕ) := turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t i j
    let turn := numberedGridTurnDatum (R := fun ϑ ↦ (M ϑ).ResidueRing) number t corner ε
      (fun ϑ ↦ gridEdgeResidueCharacter (M ϑ) (tame ϑ)) ψ
    ∃ c : Θ → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
        (∏ s ∈ range m ×ˢ range m, ratio s.1 s.2) ∧
      TransfersGridPeriods admissible period Prod.fst (.first m) (.last m) (bound ^ m ^ 2)
        c (applyGridPathTurns turn (m ^ 2) (.first m)) := by
  intro Θ levels M tame char level pDown pRight h_down h_right down right P corner ε ψ bound
    admissible period ratio turn
  let (ϑ : Θ) : Nonempty (levels ϑ).ChosenIndex := inferInstanceAs (Nonempty A)
  have h_rank : card I = r := (card_congr number).trans (Fintype.card_fin r)
  exact exists_transfersGridPeriods_along_numberedTurns
    (baseRank := r) (finalRank := finalRank) (depth := depth)
    number V κ chosen apart B h₀
    (h_level.mono_powers (by
      rintro n ⟨a, b, hab, hb, rfl⟩
      exact ⟨a, b, hab.le, hb, rfl⟩))
    ht h_half h_weight (fun z i j ↦ by simpa only [h_rank] using card_gridNodeIndex (I := I) t z i j)
    h_neg h_baseRank h_card_le
    h_finalRank
    level (fun _ j ↦ Exchange.blockInlGL (diagonal j)) pDown pRight h_down h_right
    P corner ε ψ bound (fun _ ↦ pow_pos Fintype.card_pos _) fun j hj ↦
      exists_transfersGridPeriods_at_numberedDiagonal (finalRank := finalRank) (depth := depth)
        number V κ chosen apart B h₀
        (h_level.mono_powers (Set.singleton_subset_iff.2 ⟨j, j, le_rfl, hj, rfl⟩))
        ht h_half hj h_weight
        (fun i j ↦ by simpa only [Bool.toNat_false, Nat.add_zero] using h_neg false i j)
        h_baseRank h_odd (h_card_le false) h_finalRank matching diagonal (h_matching j) h_diagonal hκ level pDown pRight h_down h_right

end ThetaLift

end
