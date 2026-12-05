module

public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors

public import New.LowerBound.AuxiliaryForms.LastPathClassSums
public import Representations.FiniteGL.FiniteRingCounts
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

/-!
# The branching pairing and the periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`UnitaryGroups.stdSpace`, and theta lifts become algebraic. Branching from `GL (n + 1)` to `GL n` for
interlacing parameters is an integral pairing with explicit bounds, so a period over the smaller
definite group is a constant times an integral of this pairing over the finite points. This gives
the finite sum `Ξ` of last-path pairings to which all periods on the last path are proportional.
This is part of the construction of spanning forms on `U(Y_0)` with integral twisted lifts and
bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.LowerBound.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `AutomorphicForm.IsBranchingPairing`: an integer matrix whose pairing is equivariant for block
  matrices, is bounded, and computes the period of two algebraic forms over the smaller definite
  group as a constant times the integral of the pairing of their values at finite points.
* `AutomorphicForm.branchingPairingMatrix`: the branching matrix of `SchurModule.branchingMatrix` followed
  by the normalized duality of `AutomorphicForm.dualPairingMatrix`.
* `ThetaLift.compUpTo_eq_ofAlgForm_smul_chain`: the analytic and algebraic chains differ by the
  vacuum normalization and the ratio of level indices.
* `AutomorphicForm.IsBranchingPairing.sum_integral_eq_mul_branchingClassPeriod`: the weighted
  analytic periods of the terminal forms give the corresponding branching class period.

Notions from other files:
* `DiscreteSeries.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `AutomorphicForm.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `DiscreteSeries.highestVector` for the parameter.
* `NumberFields.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `AutomorphicForm.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ThetaLift

open NumberField MatrixAlgebra Fintype

/-- Compare the analytic chain with the algebraic chain after normalizing each finite
vacuum datum. The ratio of the terminal and initial level indices telescopes. -/
lemma compUpTo_eq_ofAlgForm_smul_chain
    {E R : Type} [Field E] [CMType E] [CommRing R]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {s : ∀ j, n j → ℤˣ} (forms : ℕ → Type)
    [∀ j, AddCommGroup (forms j)] [∀ j, Module ℂ (forms j)]
    (evaluate : ∀ j, forms j → G E (s j) → ℂ)
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {l : ∀ j, InfinitePlace E → n j → ℤ}
    (K : ∀ j, Subgroup (Gf E (n j))) [∀ j, IsLevel (K j)]
    (ref : ∀ j, Subgroup (GL (n j) R))
    (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    (vacuum : ℂ) (h_vacuum : vacuum ≠ 0) (coeff : ℕ → ℂ)
    (f : ∀ j, S j)
    (L : ∀ j, forms j →ₗ[ℂ] forms (j + 1))
    {m : ℕ}
    (h_index : ∀ j, j + 1 ≤ m → stdLevelIndex (K (j + 1)) = (ref (j + 1)).index)
    (h_edge : ∀ j < m, ∀ (y : forms j)
      (φ : AlgForm (n j) κ (e j)), evaluate j y = ofAlgForm (l j) (s j) φ →
      evaluate (j + 1) (L j y) = (coeff j / stdLevelIndex (K j)) •
        ofAlgForm (l (j + 1)) (s (j + 1)) ((k j).lift (f j) φ))
    (y : forms 0) (φ₀ : AlgForm (n 0) κ (e 0))
    (h_start : evaluate 0 y = ofAlgForm (l 0) (s 0) φ₀) {j : ℕ} (hj : j ≤ m) :
    evaluate j (compUpTo L j y) =
      ofAlgForm (l j) (s j)
        ((lastPathLiftCoeff n vacuum coeff ref j * stdLevelIndex (K j) / stdLevelIndex (K 0)) •
          chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i) j
            φ₀) := by
  let index (i : ℕ) : ℂ := stdLevelIndex (K i)
  have h_nonzero (i : ℕ) : index i ≠ 0 :=
    Nat.cast_ne_zero.2 (isCompact_stdLevel.relIndex_ne_zero (inferInstance : IsLevel (K i)).isOpen)
  induction j with
  | zero =>
    have h_index_zero : (stdLevelIndex (K 0) : ℂ) ≠ 0 := h_nonzero 0
    simpa [lastPathLiftCoeff, chain, compUpTo_zero_apply, h_index_zero] using h_start
  | succ j ih =>
    let c (i : ℕ) := lastPathLiftCoeff n vacuum coeff ref i * index i / index 0
    let scale := edgeVacuumScale vacuum (n j) (n (j + 1))
    let value := chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i) j
      φ₀
    have h_previous : evaluate j (compUpTo L j y) = ofAlgForm (l j) (s j) (c j • value) :=
      ih (Nat.le_of_succ_le hj)
    have h_scale : scale ≠ 0 := pow_ne_zero _ h_vacuum
    have h_same : index (j + 1) = ((ref (j + 1)).index : ℂ) :=
      congrArg Nat.cast (h_index j hj)
    have h_c : coeff j / index j * c j = c (j + 1) * scale := by
      simp only [c, lastPathLiftCoeff, ← h_same]
      field_simp [h_nonzero, h_scale, scale]
      rfl
    rw [compUpTo_succ_apply]
    refine (h_edge j hj (compUpTo L j y) (c j • value) h_previous).trans ?_
    have h_value : chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i)
        (j + 1) φ₀ = scale • (k j).lift (f j) value := by
      simp only [chain, compUpTo_succ_apply, value, scale, map_smul, LinearMap.smul_apply]
    rw [h_value, map_smul, map_smul, smul_smul, h_c, smul_smul, map_smul]

end ThetaLift

namespace ThetaLift.GridPath

open Matrix MatrixAlgebra

/-- Along a row, the form map composes only the rightward maps of that row. -/
lemma row_formMap_eq_compUpTo
    {E R : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (m j : ℕ) (S : GridEdgeTuple R ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j)) :
    (GridPath.row m j).formMap S z V κ down right =
      compUpTo (fun i ↦ right i m (S (rowEdge z i m))) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [GridPath.formMap] at ih ⊢
    simp only [GridPath.row, gridPathFormMap, compUpTo, ih]

open NumberField in
/-- Compare the row form map with the algebraic chain. The indices at positive
row stages depend only on the common target modulus. -/
lemma row_formMap_eq_ofAlgForm_smul_chain
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    {M M₀ T : Modulus E} (h : M.ideal ≤ T.ideal) (h₀ : M₀.ideal ≤ T.ideal)
    (m j : ℕ) (S : GridEdgeTuple M.ResidueRing ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (k : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V i (j + 1)).Form (k i (j + 1)) →ₗ[ℂ] (V i j).Form (k i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V i j).Form (k i j) →ₗ[ℂ] (V (i + 1) j).Form (k (i + 1) j))
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {l : ∀ i, InfinitePlace E → ι (z, i, m) → ℤ}
    {F : ℕ → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    (kernel : ∀ i, Kernel (ι (z, i, m)) (ι (z, i + 1, m)) κ (e i) (e (i + 1))
      (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)) (F i))
    (vacuum : ℂ) (h_vacuum : vacuum ≠ 0) (coeff : ℕ → ℂ) (f : ∀ i, F i)
    (h_edge : ∀ i < j, ∀ (y : (V i m).Form (k i m)) (ψ : AlgForm (ι (z, i, m)) κ (e i)),
      y.val = ofAlgForm (l i) (sign z i m) ψ →
      (right i m (S (rowEdge z i m)) y).val =
        (coeff i / stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m))) •
          ofAlgForm (l (i + 1)) (sign z (i + 1) m) ((kernel i).lift (f i) ψ))
    (y : (V 0 m).Form (k 0 m)) (ψ : AlgForm (ι (z, 0, m)) κ (e 0))
    (h_start : y.val = ofAlgForm (l 0) (sign z 0 m) ψ) :
    let ref (i : ℕ) := gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (z, i, m)
    ((GridPath.row m j).formMap S z V k down right y).val =
      ofAlgForm (l j) (sign z j m)
        ((lastPathLiftCoeff (fun i ↦ ι (z, i, m)) vacuum coeff ref j *
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, j, m) /
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, 0, m)) •
          chain kernel (fun i ↦ edgeVacuumScale vacuum (ι (z, i, m)) (ι (z, i + 1, m)) • f i) j ψ) := by
  intro ref
  have h_index (i : ℕ) :
      stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i + 1, m)) =
        (ref (i + 1)).index :=
    Modulus.stdLevelIndex_levelOfSubgroup.trans
      (index_gridNodeResidueLevel_eq_of_same_target (ι := ι) h h₀ (.inr i.succ_ne_zero))
  have h_value := compUpTo_eq_ofAlgForm_smul_chain
    (E := E) (n := fun i ↦ ι (z, i, m)) (κ := κ) (e := e) (l := l) (s := fun i ↦ sign z i m)
    (fun i ↦ (V i m).Form (k i m)) (fun _ y ↦ y.val)
    (fun i ↦ gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)) ref kernel
    vacuum h_vacuum coeff f (fun i ↦ right i m (S (rowEdge z i m)))
    (fun i _ ↦ h_index i) h_edge y ψ h_start le_rfl
  rw [row_formMap_eq_compUpTo]
  simpa only [gridNodeLevel, Modulus.stdLevelIndex_levelOfSubgroup] using h_value

end ThetaLift.GridPath

namespace AutomorphicForm.IsBranchingPairing

open Matrix Finset MeasureTheory

/-- Compare the weighted sum of analytic periods of normalized forms with the
weighted branching class period of the underlying algebraic forms. -/
lemma sum_integral_eq_mul_branchingClassPeriod
    {E X : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {s : ∀ z, n z → ℤˣ} {r : Unit → ℤˣ} {σ : n false ⊕ Unit ≃ n true}
    {hσ : (s false ⊕ᵥ r) ∘ σ.symm = s true}
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n false → ℤ}
    {l' : NumberField.InfinitePlace E → n true → ℤ}
    (hl : IsHCParam (κ false) (e false) (-l))
    {C : GInf E (s true) → ℂ}
    (hB : IsBranchingPairing hσ (e true) (e false) l l'
      (branchingPairingMatrix σ (κ true) (e true) hl) C)
    (V : Space E (n false) (s false)) [V.IsStd]
    (K : Subgroup (Gf E (n false))) [IsLevel K]
    (g : GInf E (s true)) (u : Gf E Unit)
    (support : Finset X) (Ψ : X → ℂ)
    (terminal : X → (z : Bool) → AlgForm (n z) (κ z) (e z))
    (f : (z : Bool) → X → G E (s z) → ℂ) (scale : Bool → ℂ)
    (h_left : ∀ S ∈ support, f false S = ofAlgForm (-l) (s false) (scale false • terminal S false))
    (h_right : ∀ S ∈ support, f true S = ofAlgForm l' (s true) (scale true • terminal S true)) :
    (∑ S ∈ support, Ψ S * ∫ x : G E (s false), f false S x *
      f true S (G.reindex σ hσ (G.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure) =
      (C g * scale false * scale true / stdLevelIndex K) *
        ThetaLift.branchingClassPeriod (n := n) (κ := κ) (e := e) support Ψ K σ hl (fun h ↦ U.block σ (h, u)) terminal := by
  unfold ThetaLift.branchingClassPeriod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [h_left S hS, h_right S hS, hB.integral_eq g V _ _ u K]
  simp [branchingPairingBilin, Matrix.mulVec_smul]
  ring

end AutomorphicForm.IsBranchingPairing

end
