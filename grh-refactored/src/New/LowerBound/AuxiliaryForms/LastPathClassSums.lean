module

public import New.LowerBound.AuxiliaryForms.LastPathData
public import New.AutomorphicForm.General.StandardLevelBlocks

@[expose] public section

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

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}

/-- The edges of the last path are those of the row `m` in both grids. -/
lemma edges_last : (TwoGridPath.last D.m).edges =
    (range D.m).image (fun j : ℕ ↦ rowEdge false j D.m) ∪
      (range D.m).image fun j : ℕ ↦ rowEdge true j D.m := by
  have h_row (z : Bool) (a : ℕ) :
      (GridPath.row D.m a).edges z = (range a).image fun j ↦ rowEdge z j D.m := by
    induction a with
    | zero => rfl
    | succ a ih => rw [GridPath.row, GridPath.edges, ih, range_add_one, image_insert]
  rw [← h_row, ← h_row]
  rfl

/-- For a family `g` of invertible matrices at the nodes, the product `edgeCharProd g` of the
characters of the edges of the last path splits into one factor for each of these edges. -/
lemma edgeCharProd_last (g : NodeFamily ϑ) : edgeCharProd g (TwoGridPath.last D.m).edges =
    ∏ z : Bool, ∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m} := by
  have h_inj (z : Bool) : Set.InjOn (fun j ↦ rowEdge z j D.m) (range D.m) := by simp [Set.InjOn]
  simp only [edgeCharProd, prod_singleton]
  rw [edges_last, prod_union (by simp [disjoint_left]), prod_image (h_inj false),
    prod_image (h_inj true), Fintype.prod_bool, mul_comm]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ` at the nodes. Let the integral
points `u`, `u'` reduce modulo `gridModulus ϑ` to the values of `g` at the ends `(z, j, m)`,
`(z, j + 1, m)` of the edge `rowEdge z j D.m` of the last path. For a tuple `S` of matrices on the
edges, `tupleAction g S` has the matrix `(g q)⁻¹ * S (p, q) * g p` on the edge from `p` to `q`. Then
the action `ω` of `(u, u')` for `lastPathKernel ϑ z j` takes the datum `lastPathEdgeDatum` of
`tupleAction g S` on this edge to that of `S`, times `edgeCharProd g`, the value of the character of
the edge. -/
lemma lastPathKernel_omega_lastPathEdgeDatum {g : NodeFamily ϑ} {z : Bool} {j : ℕ}
    {u : stdLevel D.E (D.LastPathIndex z j)} {u' : stdLevel D.E (D.LastPathIndex z (j + 1))}
    (hu : g (z, j, D.m) = (gridModulus ϑ).reductionGL u)
    (hu' : g (z, j + 1, D.m) = (gridModulus ϑ).reductionGL u') (S : EdgeTuple ϑ) :
    (lastPathKernel ϑ z j).ω (u.val, u'.val) (lastPathEdgeDatum (tupleAction g S) z j) =
      edgeCharProd g {rowEdge z j D.m} • lastPathEdgeDatum S z j := by
  have h_char : edgeCharProd g {rowEdge z j D.m} =
      pairChar (s := 1) (s' := 1) (gridChar ϑ z j (D.LastPathIndex z j))
        (gridChar ϑ z j (D.LastPathIndex z (j + 1))) ((1, u.1), 1, u'.1) := by
    simp [gridChar_det, edgeCharProd, edgeChar, hu, hu', div_eq_mul_inv]
  rw [h_char, lastPathEdgeDatum, lastPathEdgeDatum, map_smul, smul_comm]
  congr 1
  -- What remains is the action of `pairWeil` on the indicator of the matrix of the edge.
  refine Subtype.ext ?_
  simp_rw [vacuumDatum, ← modDatum_vacVector]
  exact pairWeil_modDatum_single _ _ (by simp [tupleAction, hu, hu'])

/-- Let `Ψ` be a path datum: a function of the matrices on the edges, fixed by admissible families
up to the characters of the edges, with sums of roots of unity as values. Let `a` be a family of
elements of the levels along the last path with `a true m = diag (a false m, 1)`. Then moving the
data of all lifts by `a` does not change the sum against `Ψ` of the pairings of linear images `β`,
`β'` of the two tensors `pure` of data. -/
lemma IsPathDatum.sum_lastPathPairing_omega_invariant
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j)
    (ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    (β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (fun j : ℕ ↦ (lastPathKernel ϑ false j).ω ((a false j).val, (a false (j + 1)).val)
          (lastPathEdgeDatum S false j)) D.m))
        (β' (pure (fun j : ℕ ↦ (lastPathKernel ϑ true j).ω ((a true j).val, (a true (j + 1)).val)
          (lastPathEdgeDatum S true j)) D.m)) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (lastPathEdgeDatum S false) D.m)) (β' (pure (lastPathEdgeDatum S true) D.m)) := by
  -- The residues of `a` form an admissible family, and `Ψ` is fixed by such families up to the
  -- characters of the edges.
  have h_mem (z : Bool) (j : ℕ) : ∃ u : stdLevel D.E (D.LastPathIndex z j),
      (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (z, j, D.m) ∧ u.1 = (a z j).1 := (a z j).2
  choose u hu h_val using h_mem
  simp_rw [← h_val] at *
  -- The family on the grids: `u` modulo `𝔪` at the nodes of the last path, `1` elsewhere.
  let g : NodeFamily ϑ := fun ⟨z, j, b⟩ ↦
    Pi.mulSingle (M := fun b : ℕ ↦ GL (D.GridIndex z j b) _) D.m
      ((gridModulus ϑ).reductionGL (u z j)) b
  have hg (z : Bool) (j : ℕ) : g (z, j, D.m) = (gridModulus ϑ).reductionGL (u z j) :=
    Pi.mulSingle_eq_same ..
  have h_adm : IsAdmissibleFamily g := by
    refine ⟨fun z ↦ by simpa [hg] using hu z 0, fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne D.m j
    · -- At `(m, m)` this is `ha`, reduced modulo `𝔪`.
      have h_int := block_mem_stdLevel (D.gridDiagEquiv D.m) (u false D.m) 1
      have h_red := map_stdLevel_block (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) (u false D.m) 1
      rw [hg, hg, (Subtype.ext ha : u true D.m = ⟨_, h_int⟩)]
      simpa using! h_red
    · simp [g, hj, Prod.mk_one_one]
  -- Acting by `u` on the data of `tupleAction g S` gives those of `S`, times the characters.
  have h_pure (z : Bool) (S : EdgeTuple ϑ) :
      pure (fun j : ℕ ↦ (lastPathKernel ϑ z j).ω (u z j, (u z (j + 1)).1)
          (lastPathEdgeDatum (tupleAction g S) z j)) D.m =
        (∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m}) • pure (lastPathEdgeDatum S z) D.m :=
    pure_smul (lastPathEdgeDatum S z) _ D.m fun j _ ↦
      lastPathKernel_omega_lastPathEdgeDatum (hg z j) (hg z (j + 1)) S
  refine mul_left_cancel₀
    (isOfFinOrder_edgeCharProd g (TwoGridPath.last D.m).edges).isUnit.ne_zero ?_
  rw [← hΨ.sum_tupleAction h_adm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [h_pure, edgeCharProd_last, Fintype.prod_bool, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Let `S` be a tuple of matrices on the edges, which gives the data of the lifts, and let
`y false`, `y true` be forms at the outer ends of the last path. Lift both forms `m = D.m` times
along the last path (`lastPathChain`), to `Y^m_m` and `Ỹ^m_m`. Consider the function that sends a
finite point `h` of `Y^m_m` to the branching pairing `lastPathPairing` of the value of the first
lift at `h` and the value of the second lift at `lastPathBlockPoint ϑ h`. It lies in
`smoothInvariants stdRatPoints`: it is smooth and left invariant under the rational points. -/
lemma lastPathPairing_lastPathChain_mem_smoothInvariants (S : EdgeTuple ϑ)
    (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    (fun h : Gf D.E (D.LastPathIndex false D.m) ↦
      D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
        ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))) ∈
      smoothInvariants stdRatPoints := by
  -- Each lift is an algebraic form: it has an open stabiliser and is automorphic.
  obtain ⟨h_open, h_aut⟩ := (lastPathChain S false D.m (y false)).2
  obtain ⟨h_open', h_aut'⟩ := (lastPathChain S true D.m (y true)).2
  constructor
  · -- Both lifts are automorphic, and the pairing is invariant under `diag(γ, 1)`.
    rintro _ ⟨γ, rfl⟩ g
    have h_equiv := D.lastPathBranchingExponent_spec.1
    have h_point : lastPathBlockPoint ϑ ((stdSpace D.E (D.LastPathIndex false D.m)).embFin γ * g) =
        (stdSpace D.E (D.LastPathIndex true D.m)).embFin (U.block (D.gridDiagEquiv D.m) (γ, 1)) *
          lastPathBlockPoint ϑ g := by
      simp [lastPathBlockPoint, ← map_mul, ← block_embFin]
    have h_false := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_true := (h_aut' (U.block (D.gridDiagEquiv D.m) (γ, 1)) (lastPathBlockPoint ϑ g)).trans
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
    have h_true : (lastPathChain S true D.m (y true)).1 (lastPathBlockPoint ϑ (g * a)) =
        (lastPathChain S true D.m (y true)).1 (lastPathBlockPoint ϑ g) := by
      simpa [incl, lastPathBlockPoint, ← map_mul] using ha_true (lastPathBlockPoint ϑ g)
    simp [ha_false g, h_true]

/-- Let `Ψ` be a path datum (`IsPathDatum N`) for the edges of the last path `TwoGridPath.last D.m`.
It is a function of tuples `S` of matrices modulo `𝔪 = gridModulus ϑ` on those edges. Let the forms
`y false`, `y true` have the levels at the outer ends of the path. For each `S`, lift both forms
`m = D.m` times with the data given by `S` (`lastPathChain`). Pair (`D.lastPathPairing`) the values
of the lifts at a finite point `g` of `Y^m_m` and at the block point `lastPathBlockPoint ϑ g` of
`Ỹ^m_m`. The sum over `S` of `Ψ S` times this pairing does not change if `g` is replaced by `g * u`.
Here `u` is an integral point whose reduction modulo `𝔪` lies in the level
`nodeLevel ϑ (false, D.m, D.m)` at `Y^m_m`.
The proof uses `tensorChainEvaluation`. -/
lemma IsPathDatum.sum_lastPathPairing_mul_level (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    {u : stdLevel D.E (D.LastPathIndex false D.m)}
    (hu : (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (false, D.m, D.m))
    (g : Gf D.E (D.LastPathIndex false D.m)) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val (g * u.val))
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ (g * u.val))) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) := by
  -- Act by `u` and `diag(u, 1)` at the node `(m, m)` of the two grids.
  have h_int := block_mem_stdLevel (D.gridDiagEquiv D.m) u 1
  have h_red := map_stdLevel_block (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) u 1
  have h_level : U.block (D.gridDiagEquiv D.m) (u.1, 1) ∈ lastPathLevel ϑ true D.m := by
    refine ⟨⟨_, h_int⟩, ?_, rfl⟩
    -- By `h_red` its residue is `diag(r, 1)`, where `r` is that of `u` and lies in the level.
    simp_all [Modulus.reductionGL, nodeLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff,
      ← submatrix_map, fromBlocks_map]
  -- The family that is `u`, `diag(u, 1)` at `(m, m)` in the two grids and `1` elsewhere.
  let a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j
    | false => Pi.mulSingle D.m ⟨u.1, u, hu, rfl⟩
    | true => Pi.mulSingle D.m ⟨U.block (D.gridDiagEquiv D.m) (u.1, 1), h_level⟩
  have ha : (a true D.m).1 = U.block (D.gridDiagEquiv D.m) ((a false D.m).1, 1) := by simp [a]
  -- The values of the two chains at `g` and at `lastPathBlockPoint ϑ g` are linear images of the
  -- tensors of their data.
  have hβ :=
    tensorChainEvaluation_spec (lastPathKernel ϑ false) D.m
      (D.lastPathToAlgForm false (y false)) g
  set β :=
    tensorChainEvaluation (lastPathKernel ϑ false) D.m
      (D.lastPathToAlgForm false (y false)) g
  have hβ' :=
    tensorChainEvaluation_spec (lastPathKernel ϑ true) D.m
      (D.lastPathToAlgForm true (y true))
      (lastPathBlockPoint ϑ g)
  set β' :=
    tensorChainEvaluation (lastPathKernel ϑ true) D.m
      (D.lastPathToAlgForm true (y true))
      (lastPathBlockPoint ϑ g)
  convert hΨ.sum_lastPathPairing_omega_invariant a ha β β' <;>
    simp [a, ← hβ, ← hβ', chain_equivariant, hy _, lastPathBlockPoint, ← map_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `Ψ` be a path datum whose values are sums of at most `N` roots of unity, and let the forms
`y` have the levels at the outer ends. Let `σ` be a homomorphism from `ℂ` to a normed field. Let
`IsReached z j g v` be a property of a vector `v` at a finite point `g` of the node `(z, j, m)`,
such as membership in a set that contains all vectors reached by the lifts: it holds at `j = 0` for
the values of the two forms and is preserved by the kernels. Suppose that `‖σ (M * a)‖ ≤ R`, for a
fixed number `M`, for each pairing `a` of vectors with this property at corresponding points `g` and
`lastPathBlockPoint g` of `Y^m_m` and `Ỹ^m_m`.

Then the sum `Ξ = lastPathPeriod Ψ y` over the last path is a sum of numbers with this bound. The
number of summands is `L` times the product of the numbers of classes (`StdClasses`) of the
`2 * m + 1` levels that occur, for some `L ≤ N * edgeMatrixCountBound ^ (2 * m)`. -/
noncomputable def lastPathPeriodTermCount (ϑ : D.MFoldTwist) (N : ℕ) : ℕ :=
  N * (tuplesOn ϑ (TwoGridPath.last D.m).edges).card

/-- The last-path period lies in the scaled module and has norm bounded using the tuple count. -/
lemma lastPathPeriodTermCount_spec {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (lastPathBlockPoint ϑ g) v →
      ‖σ (M * D.lastPathPairing v' v)‖ ≤ R) :
    let L := lastPathPeriodTermCount ϑ N
    L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m) ∧ lastPathPeriod Ψ y ∈
      (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (lastPathLevel ϑ z j))) • {a : ℂ | ‖σ (M * a)‖ ≤ R} := by
  -- The sum against `Ψ` is invariant under the levels, so the last integral and both chains of
  -- lifts are plain sums over classes. Each term is a sum over the tuples `S` of pairings of
  -- reached vectors, with coefficients `Ψ S`.
  let W : Finset (EdgeTuple ϑ) := tuplesOn ϑ (TwoGridPath.last D.m).edges
  let A : Set ℂ := {a : ℂ | ‖σ (M * a)‖ ≤ R}
  let classes (z : Bool) : ℕ := ∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ z j))
  -- For the half `z` and the tuple `S`: the tensor of the data of the lifts, and the lifted form.
  let data (z : Bool) (S : EdgeTuple ϑ) : TensorChain (D.LastPathFiniteDatum z) D.m :=
    pure (lastPathEdgeDatum S z) D.m
  let value (z : Bool) (S : EdgeTuple ϑ) :
      Gf D.E (D.LastPathIndex z D.m) → D.LastPathVector z D.m :=
    (lastPathChain S z D.m (y z)).val
  have h_free (z : Bool) (j : ℕ) (hj : j ≤ D.m) :
      ∀ g : Gf D.E (D.LastPathIndex z j), classAut stdRatPoints (lastPathLevel ϑ z j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel ((lastPathLevel_le_principalLevel ϑ z j).trans
      (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen)) (card_lastPathIndex_le z hj)
  -- As `Ψ S` is a sum of at most `N` roots of unity, each tuple gives `N` numbers in `A`.
  have h_tuples {g : Gf D.E (D.LastPathIndex false D.m)}
      {v' : EdgeTuple ϑ → D.LastPathVector false D.m} {v : EdgeTuple ϑ → D.LastPathVector true D.m}
      (hv' : ∀ S ∈ W, IsReached false D.m g (v' S))
      (hv : ∀ S ∈ W, IsReached true D.m (lastPathBlockPoint ϑ g) (v S)) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (v' S) (v S) ∈ #W • N • A := by
    rw [← sum_const]
    refine Set.finsetSum_mem_finsetSum _ _ _ fun S hS ↦ ?_
    have h_pair : ‖σ (M * D.lastPathPairing (v' S) (v S))‖ ≤ R := h_bound (hv' S hS) (hv S hS)
    have h_zero : 0 ∈ A := by simpa [A] using (norm_nonneg _).trans h_pair
    refine (hΨ.isSumOfRootsOfUnity S).mul_mem_nsmul h_zero fun c hc ↦ ?_
    have h_norm : ‖σ c‖ = 1 := (σ.isOfFinOrder hc).norm_eq_one
    rwa [Set.mem_ofPred_eq, mul_left_comm, map_mul, norm_mul, h_norm, one_mul]
  -- The chain in the grid of the `Ỹ` is a sum over classes.
  have h_sum_tilde_chain (g : Gf D.E (D.LastPathIndex false D.m))
      (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
      (hβ : ∀ S ∈ W, IsReached false D.m g (β (data false S))) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (β (data false S)) (value true S (lastPathBlockPoint ϑ g)) ∈
        classes true • #W • N • A := by
    have h_inv : IsJointlyInvariant (lastPathKernel ϑ true) D.m W
        (fun S ↦ Ψ S • D.lastPathPairing (β (data false S)))
        fun S ↦ lastPathEdgeDatum S true := by
      -- Use the family that is `a` in this grid and `1` in the other one.
      intro a ha β'
      have h_ends : (a D.m).val =
          U.block (D.gridDiagEquiv D.m) ((1 : lastPathLevel ϑ false D.m).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [data, Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec 1 a)
        h_ends β β'
    exact h_inv.sum_chain_mem_nsmul (lastPathKernel ϑ true) (fun j hj ↦ h_free true j hj.le)
      (hy true) (IsReached true) (fun S _ ↦ h_step S true) (h_start true)
      fun _ hβ' ↦ h_tuples hβ hβ'
  -- So is the chain in the grid of the `Y`.
  have h_sum_both_chains (g : Gf D.E (D.LastPathIndex false D.m)) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (value false S g) (value true S (lastPathBlockPoint ϑ g)) ∈
        classes false • classes true • #W • N • A := by
    have h_value :=
      tensorChainEvaluation_spec (lastPathKernel ϑ true) D.m
        (D.lastPathToAlgForm true (y true)) (lastPathBlockPoint ϑ g)
    set β' :=
      tensorChainEvaluation (lastPathKernel ϑ true) D.m
        (D.lastPathToAlgForm true (y true)) (lastPathBlockPoint ϑ g)
    have hβ' (S : EdgeTuple ϑ) : value true S (lastPathBlockPoint ϑ g) = β' (data true S) :=
      h_value (lastPathEdgeDatum S true)
    have h_inv : IsJointlyInvariant (lastPathKernel ϑ false) D.m W
        (fun S ↦ Ψ S • D.lastPathPairing.flip (value true S (lastPathBlockPoint ϑ g)))
        fun S ↦ lastPathEdgeDatum S false := by
      intro a ha β
      have h_ends : (1 : lastPathLevel ϑ true D.m).val =
          U.block (D.gridDiagEquiv D.m) ((a D.m).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [hβ', data, Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec a 1)
        h_ends β β'
    exact h_inv.sum_chain_mem_nsmul (lastPathKernel ϑ false) (fun j hj ↦ h_free false j hj.le)
      (hy false) (IsReached false) (fun S _ ↦ h_step S false) (h_start false) (h_sum_tilde_chain g)
  -- The integrands are smooth and left invariant, so the integral commutes with the sum.
  have h_swap : lastPathPeriod Ψ y = classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun g ↦
      ∑ S ∈ W, Ψ S * D.lastPathPairing (value false S g) (value true S (lastPathBlockPoint ϑ g)) :=
    (classIntegral_sum W (fun S ↦ .mulLeft (Ψ S)) 1
      (fun S ↦ lastPathPairing_lastPathChain_mem_smoothInvariants S y) (by simp [value])).symm
  have h_count : ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
      Nat.card (StdClasses (lastPathLevel ϑ z j)) =
        classes true * classes false * Nat.card (StdClasses (lastPathLevel ϑ false D.m)) := by
    simp [classes, prod_range_succ, mul_assoc]
  unfold lastPathPeriodTermCount
  refine ⟨Nat.mul_le_mul_left N (card_tuplesOn_edges_le _), ?_⟩
  rw [h_swap, h_count, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  refine classIntegral_mem_nsmul (h_free false D.m le_rfl) ?_ h_sum_both_chains
  -- The integrand is right invariant under the level of `Y^m_m`.
  rintro _ ⟨u, hu, rfl⟩ g
  exact hΨ.sum_lastPathPairing_mul_level hy hu g

end LastPathPairingTerms

end New.Data

end
