module

public import AutomorphicTheory.ThetaLift.Grid.GridPeriodTransfer
public import New.LowerBound.AuxiliaryForms.LastPathPeriods
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.ThetaLift.Kernels.DefiniteKernelSize -- shake: keep
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairingBounds

/-!
# Denominator and norm bounds for the last-path period

The last-path period is a finite sum of branching pairings. Away from the primes
of the twist modulus its denominators are cleared by one explicit product.
For the trivial twist, the number of terms, the class numbers, the norms of the
two chains of lifts and the branching pairing bound control its conjugates.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

noncomputable section

namespace New.Data

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function

variable {P : Parameters} (D : Data P)

/-! ### Denominators on the last path -/

/-- A product of powers of `M` and `P.d` that, at the primes not dividing `Nm Q`, clears the
denominators of each kernel on the last path. The first factor takes the datum of an edge to
standard data, and the second pays for the boxes of the diagram: `2 * D.n D.m` bounds the ranks on
that path and `D.natB * D.r ^ 4` the numbers of boxes. -/
def liftDenominator : ℕ :=
  (D.M ^ D.natB) ^ (2 * Core.numInfPlaces D.E * (2 * D.n D.m * (2 * D.n D.m))) *
    (D.M ^ D.natB * P.d) ^ (D.natB * D.r ^ 4)

section Denominators

variable {D}

/-- Let `p` be a prime that does not divide the product `ϑ.normQ` of the norms of the set `Q` of
places of the `m`-fold twist `ϑ`, and fix an embedding of `ℂ` into `ℂ_[p]` (`PadicPlace p`). The
half `z` of the last path is a sequence of `m + 1` spaces, and the theta kernel
`lastPathKernel ϑ z j` lifts forms from the `j`-th to the next. For a tuple `S` of matrices on the
edges, the finite datum of this lift on `rowEdge z j D.m`, multiplied by the number
`liftDenominator`, lies in `raises 1 1 1` of the kernel. The first two `1`s are translations of the
source point and of the target point, here trivial, and the third is a factor: for all finite points
`g` of the source and `h` of the target, the lift from `g` to `h` does not increase `p`-adic
gauges. -/
lemma liftDenominator_smul_lastPathEdgeDatum_mem_raises {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp : p.Coprime ϑ.normQ) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) {j : ℕ} (hj : j < D.m) :
    (D.liftDenominator : ℂ) • gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
      (P.vacuumScale D.towerExp) S (rowEdge z j D.m) ∈ (lastPathKernel ϑ z j).raises 1 1 1 := by
  have h_dvd : (D.M ^ D.natB) ^
        (2 * Core.numInfPlaces D.E * card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)) *
      (D.M ^ D.natB * P.d) ^ boxes (D.lastPathColumns z) (card (D.LastPathIndex z (j + 1))) ∣
      D.liftDenominator := by
    grw [card_prod, boxes_lastPathColumns_le_natB_mul z hj, card_lastPathIndex_le z hj,
      card_lastPathIndex_le z hj.le, liftDenominator]
  unfold lastPathKernel
  exact P.smul_mem_raises_of_dvd (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
    (P.vacuumScale D.towerExp) S (rowEdge z j D.m))
    (P.smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by simp [ite_mem, Pi.single_apply]) hp)
    embValRing.one_mem h_dvd

end Denominators

/-- The denominator `N` returned by `ThetaLift.gridPathPeriodDenominator` multiplies the branching pairing
denominator by `D.liftDenominator ^ D.m` twice. It is positive and at most
`exp (D.x ^ 99 * D.b ^ 2)`. For every prime `p` coprime to `ϑ.normQ`, if the two forms `y`
are fixed by the outer levels and their algebraic forms have gauge at most one at every point,
then `N * lastPathPeriod Ψ y ∈ embValRing` for every last-path datum `Ψ`. -/
lemma lastPathPeriodDenominator_spec :
    let N := ThetaLift.gridPathPeriodDenominator (TwoGridPath.last D.m)
      (branchingPairingDenominator (D.LastPathIndex true D.m)
        (D.lastPathColumns true) (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m)
        (D.M ^ D.natB) D.q₁ D.m) (fun _ ↦ D.liftDenominator);
    N ≠ 0 ∧
    N ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ : D.MFoldTwist} {n : ℕ} {Ψ : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ} {y : ∀ z : Bool, D.GridForm z 0 D.m}
      {p : ℕ} [Fact p.Prime] [PadicPlace p],
      ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) n (TwoGridPath.last D.m).edges Ψ → FixedByOuterLevels ϑ y →
      p.Coprime ϑ.normQ →
      (∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
        weylGauge (D.lastPathColumns z) (D.lastPathDetExp z 0) g
          (((D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le) (y z)).val g) ≤ 1) →
      N * lastPathPeriod Ψ y ∈ embValRing := by
  -- The branching pairings use vectors obtained from `y` by `m` lifts on each side.
  -- The denominator `d = liftDenominator` clears each lift, and `M` clears the pairing,
  -- giving the total denominator `M * d ^ (2 * m)`.
  let M := branchingPairingDenominator (D.LastPathIndex true D.m)
    (D.lastPathColumns true) (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m)
    (D.M ^ D.natB) D.q₁ D.m
  have hM_ne : M ≠ 0 := by simp [M, branchingPairingDenominator, NeZero.ne, prod_eq_zero_iff]
  let L := branchingLineExponent (n' := D.LastPathIndex true D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m)
  have hL_le (τ : D.Φ) : (L τ).natAbs ≤ D.natB * D.r ^ 4 + ⌈20 * D.b⌉₊ :=
    (D.isBranchingPairing_lastPathBranching.equivariant_spec.2 τ).trans
      (add_le_add (boxes_lastPathColumns_le_natB_mul true le_rfl) (natAbs_lastPathDetExp_le true le_rfl τ))
  let d : ℕ := D.liftDenominator
  have hd_ne : d ≠ 0 := by simp [d, liftDenominator, NeZero.ne]
  have h_log_d : log d ≤ 2 * Core.numInfPlaces D.E * (2 * D.n D.m * (2 * D.n D.m)) *
      (D.natB * log D.M) + D.natB * D.r ^ 4 * (D.natB * log D.M + log P.d) := by
    simp [d, liftDenominator, log_mul, NeZero.ne]
  have h_log : log (M * (d ^ D.m * d ^ D.m) : ℕ) ≤ D.x ^ 99 * D.b ^ 2 :=
    calc _ = log M + (D.m * log d + D.m * log d) := by simp [log_mul, hM_ne, hd_ne]
      _ = (∑ τ : D.Φ, D.m * (L τ).natAbs *
          (D.natB * log D.M + (log P.q₀ + log (towerDeg D.towerExp)))) +
          (D.m * log d + D.m * log d) := by
        simp [M, L, branchingPairingDenominator, log_prod, log_mul, NeZero.ne, -Nat.cast_natAbs]
      _ ≤ _ := by
        grw [hL_le, h_log_d]
        simpa using D.le_of_hasLogBound
  dsimp only
  rw [ThetaLift.gridPathPeriodDenominator_last_const]
  change M * (d ^ D.m * d ^ D.m) ≠ 0 ∧ _
  refine ⟨by simp [hM_ne, hd_ne], le_exp_of_log_le h_log,
    fun {ϑ n Ψ y p _ _} hΨ hy hp h_int ↦ ?_⟩
  -- After `j` lifts, `d ^ j • v` has gauge at most `1`.
  let IsCleared (z : Bool) (j : ℕ) (g : Gf D.E (D.LastPathIndex z j)) (v : D.LastPathVector z j) :
    Prop :=
    weylGauge (D.lastPathColumns z) (D.lastPathDetExp z j) g ((d : ℂ) ^ j • v) ≤ 1
  have h_lift (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) (j : ℕ) (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) (hv : IsCleared z j g v) :
      IsCleared z (j + 1) h
        ((lastPathKernel ϑ z j).jetMap ((lastPathKernel ϑ z j).ω (g, h) (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge z j D.m)))
          v) :=
    le_trans (by simpa [pow_succ, mul_smul] using
      liftDenominator_smul_lastPathEdgeDatum_mem_raises hp S z hj g h ((d : ℂ) ^ j • v)) hv
  let pair := branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
      (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
  have h_end {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m} (hv' : IsCleared false D.m g v')
      (hv : IsCleared true D.m (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m g) v) :
      ‖ιₚ ((M * (d ^ D.m * d ^ D.m) : ℕ) * pair v' v)‖ ≤ 1 := by
    have h_pair' : ‖ιₚ ((M : ℂ) * pair ((d : ℂ) ^ D.m • v')
        ((d : ℂ) ^ D.m • v))‖ ≤ 1 :=
      D.isBranchingPairing_lastPathBranching.norm_mul_flipScalar_pairing_le_one
        (gridModulus ϑ) hp normQ_mul_M_pow_mem_modulus P.q₁_mul_alpha_mem P.inv_alpha_mem D.m hv' hv
    simpa [mul_assoc] using h_pair'
  have spec := lastPathPeriodTermCount_spec hΨ hy IsCleared ιₚ h_lift
    (fun z g ↦ by simpa [IsCleared] using h_int z g) h_end
  obtain ⟨-, h_sum⟩ := spec
  -- The numbers that `N` makes integral form an additive group, so it contains this multiple sum.
  let A : AddSubgroup ℂ := embValRing.toAddSubgroup.comap
    (AddMonoidHom.mulLeft ((M * (d ^ D.m * d ^ D.m) : ℕ) : ℂ))
  exact A.nsmul_subset .rfl h_sum

/-! ### Sizes on the last path -/

/-- For the trivial twist, the class numbers of the levels along the last path are at most
`exp (x ^ 99 * b ^ 2)`. -/
lemma card_stdClasses_lastPathLevel_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist)) (reduceToTriangle (1 : D.MFoldTwist) true) (z, j, D.m))) ≤ exp (D.x ^ 99 * D.b ^ 2) := by
  have h_level : principalLevel _ (1 * D.M ^ D.natB : ℕ) ≤ gridNodeLevel (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist)) (reduceToTriangle (1 : D.MFoldTwist) true) (z, j, D.m) := by
    unfold gridNodeLevel
    rw [← show (1 : D.MFoldTwist).normQ = 1 by simp [toAutChar_one_and_toTwist_one_and_Q_one]]
    exact Modulus.principalLevel_le_levelOfSubgroup normQ_mul_M_pow_mem_modulus
  refine (D.card_stdClasses_le_exp_mul_log _ (card_lastPathIndex_le z hj) h_level).trans ?_
  simpa using D.le_of_hasLogBound

/-- For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to
the next space of the half `z` of the last path. Let `S` be a tuple of matrices on the edges. The
operator by which the datum on `rowEdge z j D.m` carries a value `v` at the point
`g` to a value at `h` multiplies the norm `√(weylNormSq ·)` of the `σ`-conjugate of `v` by at most
`exp (x ^ 99 * b ^ 2)`, for each `σ` in `Aut(ℂ)`. -/
lemma sqrt_weylNormSq_lastPathKernel_le (σ : ℂ ≃+* ℂ) (S : ThetaLift.GridEdgeTuple (gridModulus (1 : D.MFoldTwist)).ResidueRing D.NodeIndex) (z : Bool)
    {j : ℕ} (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
    (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) :
    √(weylNormSq
        (σ ∘ (lastPathKernel 1 z j).jetMap
          ((lastPathKernel 1 z j).ω (g, h) (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist))
            (P.vacuumScale D.towerExp) S (rowEdge z j D.m))) v)) ≤
      exp (D.x ^ 99 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) := by
  have h_liftWeight := D.isLiftWeight_lastPathColumns z j
  -- The datum is the indicator of one matrix, so the operator bound for jets applies with size `1`.
  apply (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (P.isVacuumCombination_of_isAdmissibleCombination
    (P.isAdmissibleCombination_vacuumDatum_indicator (S (rowEdge z j D.m)))) g h 1 h_liftWeight
      v).trans
  simp_rw [Parameters.jetSizeBound, Parameters.vacuumConjugateExponent, schurGrowthExponent,
    sum_range, ← sum_prod_type']
  -- Each row length is at most their sum, the number of boxes.
  have h_row (q : D.Φ × Fin (card (D.LastPathIndex z j))) :
      diagramWeight (rankAt fun _ : D.Φ ↦ D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
        (q.1, q.2.val) ≤
        D.natB * D.r ^ 4 :=
    (single_le_sum (by simp) (mem_univ q)).trans
      (h_liftWeight.1.sum_diagramWeight_eq_boxes.trans_le
        (boxes_lastPathColumns_le_natB_mul z hj))
  grw [le_abs_self (log (‖σ 1‖ ^ 2 / P.bigOmega D.towerExp)), one_mul, h_row]
  gcongr
  -- 'le_of_hasLogBound' uses these two bounds for the ranks as local instances.
  have := D.hasLogUpper_of_le (card_lastPathIndex_le z hj)
  have := D.hasLogUpper_of_le (card_lastPathIndex_le z hj.le)
  simpa using D.le_of_hasLogBound

/-- Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. Let `Ψ` be a path datum on the
last path and `y` a pair of forms fixed by the levels at the outer ends of the two halves, whose
values as algebraic forms have `σ`-conjugates of squared norm at most `B false` and `B true`. Then
`‖σ Ξ‖` is at most `exp (x ^ 200 * b ^ 2) * √(B false) * √(B true)`, with `x = D.x` the length of
the prime sum and `b = D.b` the weight at the `b`-places. -/
lemma norm_lastPathPeriod_le {Ψ : ThetaLift.GridEdgeTuple (gridModulus (1 : D.MFoldTwist)).ResidueRing D.NodeIndex → ℂ}
    {y : ∀ z : Bool, D.GridForm z 0 D.m}
    (hΨ : ThetaLift.IsGridPathDatum
      (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle (1 : D.MFoldTwist) true) (z, 0, D.m))
        (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus (1 : D.MFoldTwist))
        (ThetaLift.gridLiftTamePart D.chiMLocal (1 : D.MFoldTwist).tamePart))
      (ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
        (vectorCountBound (1 : D.MFoldTwist)) (edgeMatrixCountBound (1 : D.MFoldTwist) ^ (2 * D.m)))
      (TwoGridPath.last D.m).edges Ψ)
    (hy : D.FixedByOuterLevels 1 y) (σ : ℂ ≃+* ℂ) {B : Bool → ℝ}
    (hB : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      weylNormSq (σ ∘ ((D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le) (y z)).val g) ≤ B z) :
    ‖σ (lastPathPeriod Ψ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  -- Each branching pairing uses vectors obtained from `y` by `m` lifts on each side.
  -- Each lift costs a factor `G` in norm, and each class number is at most `G`.
  let G : ℝ := exp (D.x ^ 99 * D.b ^ 2)
  -- After `j` lifts the norm is at most `G ^ j` times its bound at the start.
  let IsSmall (z : Bool) (j : ℕ) (v : D.LastPathVector z j) : Prop :=
    √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z)
  have h_lift (S : ThetaLift.GridEdgeTuple (gridModulus (1 : D.MFoldTwist)).ResidueRing D.NodeIndex) (z : Bool) (j : ℕ) (hj : j < D.m)
      (g : Gf D.E (D.LastPathIndex z j)) (h : Gf D.E (D.LastPathIndex z (j + 1)))
        (v : D.LastPathVector z j)
      (hv : IsSmall z j v) :
      IsSmall z (j + 1)
        ((lastPathKernel 1 z j).jetMap ((lastPathKernel 1 z j).ω (g, h) (gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist))
          (P.vacuumScale D.towerExp) S (rowEdge z j D.m)))
          v) :=
    calc _ ≤ G * √(weylNormSq (σ ∘ v)) := D.sqrt_weylNormSq_lastPathKernel_le σ S z hj g h v
      _ ≤ G * (G ^ j * √(B z)) := by gcongr
      _ = G ^ (j + 1) * √(B z) := by ring
  let C : ℕ := ((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3
  let R : ℝ := C * (G ^ D.m * √(B false)) * (G ^ D.m * √(B true))
  let branch := branchingPairingMatrix (D.gridDiagEquiv D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)
  -- 'C' bounds the branching pairing, so 'R' bounds each term of the sum.
  have h_end {v' : D.LastPathVector false D.m} {v : D.LastPathVector true D.m}
      (hv' : IsSmall false D.m v') (hv : IsSmall true D.m v) :
      ‖σ (1 * (branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
        (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)) v' v)‖ ≤ R :=
    calc _ = ‖(σ ∘ v') ⬝ᵥ branch.map (↑) *ᵥ (σ ∘ v)‖ := by simp [branch, dotProduct, mulVec]
      _ ≤ _ := D.isBranchingPairing_lastPathBranching.norm_le _
        (boxes_lastPathColumns_le_natB_mul true le_rfl) _ _
      _ ≤ R := by grw [show √_ ≤ _ from hv', show √_ ≤ _ from hv]
  have spec := lastPathPeriodTermCount_spec hΨ hy (fun z j _ ↦ IsSmall z j)
    σ.toRingHom h_lift
    (fun z g ↦ by simp [IsSmall, sqrt_le_sqrt, hB]) h_end
  set L := lastPathPeriodTermCount (gridModulus (1 : D.MFoldTwist)).ResidueRing D.NodeIndex D.m
    (ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
      (vectorCountBound (1 : D.MFoldTwist)) (edgeMatrixCountBound (1 : D.MFoldTwist) ^ (2 * D.m)))
  obtain ⟨hL, h_sum⟩ := spec
  -- The number of terms is `L` times the `2 * m + 1` class numbers of the nodes `j < m` of the
  -- half `true` and `j ≤ m` of the half `false`; `(!z).toNat` counts the extra node.
  set n : ℕ := L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
    Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist)) (reduceToTriangle (1 : D.MFoldTwist) true) (z, j, D.m))) with hn
  have h_prod (z : Bool) (k : ℕ) (hk : k ≤ D.m + 1) :
      ∏ j ∈ range k, (Nat.card (StdClasses (gridNodeLevel (ι := D.NodeIndex) (gridModulus (1 : D.MFoldTwist)) (reduceToTriangle (1 : D.MFoldTwist) true) (z, j, D.m))) : ℝ) ≤ G ^
        k := by
    grw [D.card_stdClasses_lastPathLevel_le z (by grind), prod_const, card_range]
  have hn_le : n ≤ L * (G ^ D.m * G ^ (D.m + 1)) := by
    grw [← h_prod true D.m (by simp), ← h_prod false (D.m + 1) le_rfl]
    simp [hn, -Nat.card_eq_fintype_card]
  -- The class counts cost `G ^ (2 * m + 1)`, the two chains cost `G ^ (2 * m)`, and the
  -- branching pairing costs `C`. The exponent `200` absorbs their product with the tuple count `L`.
  have h_const : L * (G ^ D.m * G ^ (D.m + 1)) * (C * G ^ D.m * G ^ D.m) ≤
      exp (D.x ^ 200 * D.b ^ 2) := by
    grw [hL, ← le_exp_of_log_le]
    simpa [ThetaLift.gridPathDatumRootCountBound_last, C, log_mul, G, NeZero.ne,
      card_residueRing_twistModulus, prod_q_chosenPlace,
      toAutChar_one_and_toTwist_one_and_Q_one] using
      D.le_of_hasLogBound
  obtain ⟨a, ha, ha_sum⟩ := Set.mem_nsmul_iff_sum.1 h_sum
  calc _ = ‖∑ i, σ (a i)‖ := by rw [← ha_sum, map_sum]
    _ ≤ n * R := by
      simpa using norm_sum_le_of_le univ fun i _ ↦ (by simpa using ha i : ‖σ (a i)‖ ≤ R)
    _ = n * (C * G ^ D.m * G ^ D.m) * √(B false) * √(B true) := by ring
    _ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by grw [hn_le, h_const]

end New.Data

end
