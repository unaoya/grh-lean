module

public import New.LowerBound.AuxiliaryForms.LastPathData
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.Chains.PairedClassSums

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open FiniteGL

noncomputable section

namespace New.Data

/-!
## The last path: the sum over classes

The invariance of a path datum makes the integrand of the sum `Ξ = lastPathPeriod` invariant under
the levels, in each variable. These levels are sufficiently small, so `Ξ` is a plain sum over tuples
of classes.
-/

section LastPathPairingTerms

open Finset Subgroup Pointwise Exchange Rows Matrix TensorChain

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ}

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ` at the nodes. Let the integral
points `u`, `u'` reduce modulo `gridModulus ϑ` to the values of `g` at the ends `(z, j, m)`,
`(z, j + 1, m)` of the edge `rowEdge z j D.m` of the last path. For a tuple `S` of matrices on the
edges, `gridTupleAction g S` has the matrix `(g q)⁻¹ * S (p, q) * g p` on the edge from `p` to `q`. Then
the action `ω` of `(u, u')` for `lastPathKernel ϑ z j` takes the datum `gridEdgeVacuumDatum` of
`gridTupleAction g S` on this edge to that of `S`, times `gridEdgeCharProd χ g`, the value of the character of
the edge. -/
lemma lastPathKernel_omega_lastPathEdgeDatum {g : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex} {z : Bool} {j : ℕ}
    {u : stdLevel D.E (D.LastPathIndex z j)} {u' : stdLevel D.E (D.LastPathIndex z (j + 1))}
    (hu : g (z, j, D.m) = (gridModulus ϑ).reductionGL u)
    (hu' : g (z, j + 1, D.m) = (gridModulus ϑ).reductionGL u') (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
    (lastPathKernel ϑ z j).ω (u.val, u'.val) (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
      (P.vacuumScale D.towerExp)
      (ThetaLift.gridTupleAction (ι := D.NodeIndex) g S) (rowEdge z j D.m)) =
      ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g {rowEdge z j D.m} •
        gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ) (P.vacuumScale D.towerExp) S
          (rowEdge z j D.m) := by
  have h_char : ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
    (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g {rowEdge z j D.m} =
      pairChar (s := 1) (s' := 1) (gridChar ϑ z j (D.LastPathIndex z j))
        (gridChar ϑ z j (D.LastPathIndex z (j + 1))) ((1, u.1), 1, u'.1) := by
    simp [gridChar_det, ThetaLift.gridEdgeCharProd, gridEdgeResidueCharacter, hu, hu', div_eq_mul_inv]
  rw [h_char, gridEdgeVacuumDatum, gridEdgeVacuumDatum, map_smul, smul_comm]
  congr 1
  -- What remains is the action of `pairWeil` on the indicator of the matrix of the edge.
  refine Subtype.ext ?_
  simp_rw [vacuumDatum, ← modDatum_vacVector]
  exact pairWeil_modDatum_single _ _ (by simp [ThetaLift.gridTupleAction, hu, hu'])

/-- Let `Ψ` be a path datum: a function of the matrices on the edges, fixed by admissible families
up to the characters of the edges, with sums of roots of unity as values. Let `a` be a family of
elements of the levels along the last path with `a true m = diag (a false m, 1)`. Then moving the
data of all lifts by `a` does not change the sum against `Ψ` of the pairings of linear images `β`,
`β'` of the two tensors `pure` of data. -/
lemma IsPathDatum.sum_lastPathPairing_omega_invariant
    (hΨ : ThetaLift.IsGridPathDatum
      (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N (TwoGridPath.last D.m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m))
    (ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    (β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m) :
    let pair := branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
      (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
    ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges, Ψ S * pair
        (β (pure (fun j : ℕ ↦ (lastPathKernel ϑ false j).ω ((a false j).val, (a false (j + 1)).val)
          (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
            (P.vacuumScale D.towerExp) S (rowEdge false j D.m))) D.m))
        (β' (pure (fun j : ℕ ↦ (lastPathKernel ϑ true j).ω ((a true j).val, (a true (j + 1)).val)
          (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
            (P.vacuumScale D.towerExp) S (rowEdge true j D.m))) D.m)) =
      ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges, Ψ S * pair
        (β (pure (fun j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge false j D.m)) D.m))
        (β' (pure (fun j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge true j D.m)) D.m)) := by
  dsimp only
  -- The residues of `a` form an admissible family, and `Ψ` is fixed by such families up to the
  -- characters of the edges.
  have h_mem (z : Bool) (j : ℕ) : ∃ u : stdLevel D.E (D.LastPathIndex z j),
      (gridModulus ϑ).reductionGL u ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, j, D.m) ∧ u.1 = (a z j).1 := (a z j).2
  choose u hu h_val using h_mem
  simp_rw [← h_val] at *
  -- The family on the grids: `u` modulo `𝔪` at the nodes of the last path, `1` elsewhere.
  let g : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex := fun ⟨z, j, b⟩ ↦
    Pi.mulSingle (M := fun b : ℕ ↦ GL (D.GridIndex z j b) _) D.m
      ((gridModulus ϑ).reductionGL (u z j)) b
  have hg (z : Bool) (j : ℕ) : g (z, j, D.m) = (gridModulus ϑ).reductionGL (u z j) :=
    Pi.mulSingle_eq_same ..
  have h_adm : g ∈ gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
      (fun z ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
      (fun a ↦ blockInlGL (D.gridDiagEquiv a)) := by
    refine ⟨fun z ↦ by simpa [hg] using hu z 0, fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne D.m j
    · -- At `(m, m)` this is `ha`, reduced modulo `𝔪`.
      have h_int := block_mem_stdLevel (D.gridDiagEquiv D.m) (u false D.m) 1
      have h_red := map_stdLevel_block (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) (u false D.m) 1
      rw [hg, hg, (Subtype.ext ha : u true D.m = ⟨_, h_int⟩)]
      simpa using! h_red
    · simp [g, hj, Prod.mk_one_one]
  -- Acting by `u` on the data of `gridTupleAction g S` gives those of `S`, times the characters.
  have h_pure (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      pure (fun j : ℕ ↦ (lastPathKernel ϑ z j).ω (u z j, (u z (j + 1)).1)
          (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
            (P.vacuumScale D.towerExp)
            (ThetaLift.gridTupleAction (ι := D.NodeIndex) g S) (rowEdge z j D.m))) D.m =
        (∏ j ∈ range D.m, ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
          (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g {rowEdge z j D.m}) • pure (fun j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
            (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) D.m :=
    pure_smul (fun j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
      (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) _ D.m fun j _ ↦
      lastPathKernel_omega_lastPathEdgeDatum (hg z j) (hg z (j + 1)) S
  have h_char_ne_zero : ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
    (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g (TwoGridPath.last D.m).edges ≠ 0 :=
    (ThetaLift.isOfFinOrder_gridEdgeCharProd
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart))
      g (TwoGridPath.last D.m).edges).isUnit.ne_zero
  refine mul_left_cancel₀ h_char_ne_zero ?_
  rw [← hΨ.sum_gridTupleAction (g := g) h_adm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have h_edgeChars : gridEdgeCharProd
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart))
      g (TwoGridPath.last D.m).edges =
      ∏ z : Bool, ∏ j ∈ range D.m, ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g {rowEdge z j D.m} := by
    simp only [ThetaLift.gridEdgeCharProd, prod_singleton, TwoGridPath.prod_edges_last]
  simp only [h_pure, h_edgeChars, Fintype.prod_bool, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `S` be a tuple of matrices on the edges, which gives the data of the lifts, and let
`y false`, `y true` be forms at the outer ends of the last path. Lift both forms `m = D.m` times
along the last path (`lastPathChain`), to `Y^m_m` and `Ỹ^m_m`. Consider the function that sends a
finite point `h` of `Y^m_m` to `AutomorphicForm.branchingPairingBilin` applied to the value of the
first lift at `h` and the value of the second lift at the associated `branchingFlipPoint`. It lies in
`smoothInvariants stdRatPoints`: it is smooth and left invariant under the rational points. -/
lemma lastPathPairing_lastPathChain_mem_smoothInvariants (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
    (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    (fun h : Gf D.E (D.LastPathIndex false D.m) ↦
      branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
        (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
        ((lastPathChain S false D.m (y false)).val h)
        ((lastPathChain S true D.m (y true)).val
          (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m h))) ∈
      smoothInvariants stdRatPoints := by
  -- Each lift is an algebraic form: it has an open stabiliser and is automorphic.
  obtain ⟨h_open, h_aut⟩ := (lastPathChain S false D.m (y false)).2
  obtain ⟨h_open', h_aut'⟩ := (lastPathChain S true D.m (y true)).2
  constructor
  · -- Both lifts are automorphic, and the pairing is invariant under `diag(γ, 1)`.
    rintro _ ⟨γ, rfl⟩ g
    have h_equiv := D.isBranchingPairing_lastPathBranching.equivariant_spec.1
    have h_point : branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m
        ((stdSpace D.E (D.LastPathIndex false D.m)).embFin γ * g) =
        (stdSpace D.E (D.LastPathIndex true D.m)).embFin (U.block (D.gridDiagEquiv D.m) (γ, 1)) *
          branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g := by
      simp [branchingFlipPoint, ← map_mul, ← block_embFin]
    have h_false := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_true := (h_aut' (U.block (D.gridDiagEquiv D.m) (γ, 1))
      (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)).trans
      (stdSpace_weightRep_apply ..)
    dsimp only
    rw [h_point, h_false, h_true]
    exact (h_equiv D.E ℂ _ γ 1 _ _).trans (by simp)
  · -- The stabiliser contains the open intersection of that of the first lift with the
    -- preimage of that of the second under `h ↦ diag(h, 1)`.
    let incl : Gf D.E (D.LastPathIndex false D.m) →* Gf D.E (D.LastPathIndex true D.m) :=
      (U.block (D.gridDiagEquiv D.m)).comp (.inl _ _)
    have h_cont : Continuous incl := by
      change Continuous fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        (G.blockEmb (s := 1) Sum.elim_one_one.symm ⟨⟨1, h⟩, 1⟩).2
      fun_prop
    refine Subgroup.isOpen_mono (H₁ := rightStabilizer (lastPathChain S false D.m (y false)).1 ⊓
      comap incl (rightStabilizer (lastPathChain S true D.m (y true)).1)) ?_
      (.and h_open (h_open'.preimage h_cont))
    rintro a ⟨ha_false, ha_true⟩ g
    have h_true : (lastPathChain S true D.m (y true)).1
        (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m (g * a)) =
        (lastPathChain S true D.m (y true)).1
          (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g) := by
      simpa [incl, branchingFlipPoint, ← map_mul] using
        ha_true (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)
    simp [ha_false g, h_true]

/-- Let `Ψ` be a path datum (`ThetaLift.IsGridPathDatum G χ N`) for the edges of the last path `TwoGridPath.last D.m`.
It is a function of tuples `S` of matrices modulo `𝔪 = gridModulus ϑ` on those edges. Let the forms
`y false`, `y true` have the levels at the outer ends of the path. For each `S`, lift both forms
`m = D.m` times with the data given by `S` (`lastPathChain`). Apply
`AutomorphicForm.branchingPairingBilin` to the values of the lifts at a finite point `g` of
`Y^m_m` and at the corresponding `branchingFlipPoint` of `Ỹ^m_m`. The sum over `S` of
`Ψ S` times this pairing does not change if `g` is replaced by `g * u`.
Here `u` is an integral point whose reduction modulo `𝔪` lies in the residue level
at `Y^m_m`.
The proof uses `tensorChainEvaluation`. -/
lemma IsPathDatum.sum_lastPathPairing_mul_level (hΨ : ThetaLift.IsGridPathDatum
  (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
    (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
    (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
  (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    {u : stdLevel D.E (D.LastPathIndex false D.m)}
    (hu : (gridModulus ϑ).reductionGL u ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (false, D.m, D.m))
    (g : Gf D.E (D.LastPathIndex false D.m)) :
    let pair := branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
      (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
    ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges, Ψ S *
        pair ((lastPathChain S false D.m (y false)).val (g * u.val))
          ((lastPathChain S true D.m (y true)).val
            (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m (g * u.val))) =
      ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges, Ψ S *
        pair ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val
            (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)) := by
  dsimp only
  -- Act by `u` and `diag(u, 1)` at the node `(m, m)` of the two grids.
  have h_int := block_mem_stdLevel (D.gridDiagEquiv D.m) u 1
  have h_red := map_stdLevel_block (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) u 1
  have h_level : U.block (D.gridDiagEquiv D.m) (u.1, 1) ∈ gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (true, D.m, D.m) := by
    refine ⟨⟨_, h_int⟩, ?_, rfl⟩
    -- By `h_red` its residue is `diag(r, 1)`, where `r` is that of `u` and lies in the level.
    simp_all [Modulus.reductionGL, gridNodeResidueLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff,
      ← submatrix_map, fromBlocks_map]
  -- The family that is `u`, `diag(u, 1)` at `(m, m)` in the two grids and `1` elsewhere.
  let a : ∀ (z : Bool) (j : ℕ), gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)
    | false => Pi.mulSingle D.m ⟨u.1, u, hu, rfl⟩
    | true => Pi.mulSingle D.m ⟨U.block (D.gridDiagEquiv D.m) (u.1, 1), h_level⟩
  have ha : (a true D.m).1 = U.block (D.gridDiagEquiv D.m) ((a false D.m).1, 1) := by simp [a]
  -- The values of the two chains at `g` and its branching point are linear images of the tensors
  -- of their data.
  have hβ :=
    tensorChainEvaluation_spec (lastPathKernel ϑ false) D.m
      ((D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le) (y false)) g
  set β :=
    tensorChainEvaluation (lastPathKernel ϑ false) D.m
      ((D.gridSpace 0 false 0 D.m).toAlgForm (D.isHCParam_lastPathColumns false zero_le) (y false)) g
  have hβ' :=
    tensorChainEvaluation_spec (lastPathKernel ϑ true) D.m
      ((D.gridSpace 0 true 0 D.m).toAlgForm (D.isHCParam_lastPathColumns true zero_le) (y true))
      (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)
  set β' :=
    tensorChainEvaluation (lastPathKernel ϑ true) D.m
      ((D.gridSpace 0 true 0 D.m).toAlgForm (D.isHCParam_lastPathColumns true zero_le) (y true))
      (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)
  convert IsPathDatum.sum_lastPathPairing_omega_invariant hΨ a ha β β' <;>
    simp [a, lastPathChain_eq_chain, ← hβ, ← hβ', chain_equivariant,
      (fixedByOuterLevels_iff ϑ).1 hy _, branchingFlipPoint, ← map_mul]

/-- If the initial values satisfy `IsReached` and each lift preserves it, suppose the terminal
pairings `a` satisfy `‖σ (M * a)‖ ≤ R`. The last-path period is in the repeated sum of
`{a | ‖σ (M * a)‖ ≤ R}`, with number of summands `L` times the product of the `2 * D.m + 1`
level class counts. Here `L = lastPathPeriodTermCount` is the tuple count times the allowance `N` of roots per tuple, at most
`N * edgeMatrixCountBound ϑ ^ (2 * D.m)`. -/
lemma lastPathPeriodTermCount_spec {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ}
    (hΨ : ThetaLift.IsGridPathDatum
      (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge z j D.m))) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g (((D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le) (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g) v →
      ‖σ (M * (branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
        (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)) v' v)‖ ≤ R) :
    let L := lastPathPeriodTermCount (gridModulus ϑ).ResidueRing D.NodeIndex D.m N
    L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m) ∧ lastPathPeriod Ψ y ∈
      (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)))) • {a : ℂ | ‖σ (M * a)‖ ≤ R} := by
  -- The sum against `Ψ` is invariant under the levels, so the last integral and both chains of
  -- lifts are plain sums over classes. Each term is a sum over the tuples `S` of pairings of
  -- reached vectors, with coefficients `Ψ S`.
  let pair := branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
  let W : Finset (ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) := gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges
  let A : Set ℂ := {a : ℂ | ‖σ (M * a)‖ ≤ R}
  let classes (z : Bool) : ℕ := ∏ j ∈ range D.m, Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)))
  -- For the half `z` and the tuple `S`: the tensor of the data of the lifts, and the lifted form.
  let data (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : TensorChain (D.LastPathFiniteDatum z) D.m :=
    pure (fun j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
      (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) D.m
  let value (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      Gf D.E (D.LastPathIndex z D.m) → D.LastPathVector z D.m :=
    (lastPathChain S z D.m (y z)).val
  have h_free (z : Bool) (j : ℕ) (hj : j ≤ D.m) :
      ∀ g : Gf D.E (D.LastPathIndex z j), classAut stdRatPoints (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel ((gridNodeLevel_le_principalLevel (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true) (gridModulus_one_ideal (D := D))
        (z, j, D.m)).trans
      (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen)) (card_lastPathIndex_le z hj)
  -- As `Ψ S` is a sum of at most `N` roots of unity, each tuple gives `N` numbers in `A`.
  have h_tuples {g : Gf D.E (D.LastPathIndex false D.m)}
      {v' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → D.LastPathVector false D.m} {v : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → D.LastPathVector true D.m}
      (hv' : ∀ S ∈ W, IsReached false D.m g (v' S))
      (hv : ∀ S ∈ W, IsReached true D.m (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g) (v S)) :
      ∑ S ∈ W, Ψ S * pair (v' S) (v S) ∈ #W • N • A := by
    rw [← sum_const]
    refine Set.finsetSum_mem_finsetSum _ _ _ fun S hS ↦ ?_
    have h_pair : ‖σ (M * pair (v' S) (v S))‖ ≤ R := h_bound (hv' S hS) (hv S hS)
    have h_zero : 0 ∈ A := by simpa [A] using (norm_nonneg _).trans h_pair
    refine (hΨ.isSumOfRootsOfUnity S).mul_mem_nsmul h_zero fun c hc ↦ ?_
    have h_norm : ‖σ c‖ = 1 := (σ.isOfFinOrder hc).norm_eq_one
    rwa [Set.mem_ofPred_eq, mul_left_comm, map_mul, norm_mul, h_norm, one_mul]
  have h_sum_both_chains (g : Gf D.E (D.LastPathIndex false D.m)) :
      ∑ S ∈ W, Ψ S * pair (value false S g)
        (value true S (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)) ∈
        classes false • classes true • #W • N • A := by
    let point : (z : Bool) → Gf D.E (D.LastPathIndex z D.m) :=
      fun z ↦ z.rec g (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)
    refine ThetaLift.sum_pairing_chain_mem_nsmul
      (k := lastPathKernel ϑ) (Φ := fun z S j ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
        (P.vacuumScale D.towerExp) S (rowEdge z j D.m))
      (φ := fun z ↦ (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le) (y z)) (c := Ψ) (p := point)
      (pair := pair) ?_ ?_ (fun z j hj ↦ h_free z j hj.le) ((fixedByOuterLevels_iff ϑ).1 hy) IsReached
      (fun z S _ ↦ h_step S z) h_start ?_
    · intro β a ha β'
      have h_ends : (1 : gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (true, D.m, D.m)).val =
          U.block (D.gridDiagEquiv D.m) ((a D.m).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [pair, data, Prod.mk_one_one] using
        IsPathDatum.sum_lastPathPairing_omega_invariant hΨ (Bool.rec a 1) h_ends β' β
    · intro β a ha β'
      have h_ends : (a D.m).val =
          U.block (D.gridDiagEquiv D.m) ((1 : gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (false, D.m, D.m)).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [pair, data, Prod.mk_one_one] using
        IsPathDatum.sum_lastPathPairing_omega_invariant hΨ (Bool.rec 1 a) h_ends β β'
    · intro β hβ
      exact h_tuples (hβ false) (hβ true)
  -- The integrands are smooth and left invariant, so the integral commutes with the sum.
  have h_swap : lastPathPeriod Ψ y = classIntegral stdRatPoints (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (false, D.m, D.m)) fun g ↦
      ∑ S ∈ W, Ψ S * pair (value false S g)
        (value true S (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g)) :=
    (classIntegral_sum W (fun S ↦ .mulLeft (Ψ S)) 1
      (fun S ↦ lastPathPairing_lastPathChain_mem_smoothInvariants S y) (by simp [pair, value])).symm
  have h_count : ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
      Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m))) =
        classes true * classes false * Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (false, D.m, D.m))) := by
    simp [classes, prod_range_succ, mul_assoc]
  have h_tuple_count : W.card ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) :=
    card_gridTuplesOn_path_le (R := (gridModulus ϑ).ResidueRing) (ι := D.NodeIndex)
      (TwoGridPath.last D.m) fun p hp ↦ D.card_gridIndex_le hp.1 hp.2
  refine ⟨Nat.mul_le_mul_left N h_tuple_count, ?_⟩
  rw [h_swap, h_count, lastPathPeriodTermCount, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  refine classIntegral_mem_nsmul (h_free false D.m le_rfl) ?_ h_sum_both_chains
  -- The integrand is right invariant under the level of `Y^m_m`.
  rintro _ ⟨u, hu, rfl⟩ g
  exact IsPathDatum.sum_lastPathPairing_mul_level hΨ hy hu g

end LastPathPairingTerms

end New.Data

end
