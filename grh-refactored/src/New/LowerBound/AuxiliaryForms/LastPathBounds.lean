module

public import New.LowerBound.AuxiliaryForms.LastPathPeriods
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.ThetaLift.Kernels.DefiniteKernelSize -- shake: keep
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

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

variable {D} in
/-- The bound for the number of roots of unity in a value of the data on the last path: that for
the first path, times one factor for each of the `m ^ 2` turns. Here `vectorCountBound ϑ` bounds the
number of column vectors modulo `𝔪` at a node of the grids and `edgeMatrixCountBound ϑ` the number
of matrices modulo `𝔪` at an edge.
The former name `lastPathBound` referred to the number of roots allowed in each value
of the transported path datum. -/
def lastPathDatumRootCountBound (ϑ : D.MFoldTwist) : ℕ :=
  vectorCountBound ϑ ^ D.m ^ 2 * edgeMatrixCountBound ϑ ^ (2 * D.m)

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
edges, the finite datum `lastPathEdgeDatum S z j` of this lift, multiplied by the number
`liftDenominator`, lies in `raises 1 1 1` of the kernel. The first two `1`s are translations of the
source point and of the target point, here trivial, and the third is a factor: for all finite points
`g` of the source and `h` of the target, the lift from `g` to `h` does not increase `p`-adic
gauges. -/
lemma liftDenominator_smul_lastPathEdgeDatum_mem_raises {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp : p.Coprime ϑ.normQ) (S : EdgeTuple ϑ) (z : Bool) {j : ℕ} (hj : j < D.m) :
    (D.liftDenominator : ℂ) • lastPathEdgeDatum S z j ∈ (lastPathKernel ϑ z j).raises 1 1 1 := by
  have h_dvd : (D.M ^ D.natB) ^
        (2 * Core.numInfPlaces D.E * card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)) *
      (D.M ^ D.natB * P.d) ^ boxes (D.lastPathColumns z) (card (D.LastPathIndex z (j + 1))) ∣
      D.liftDenominator := by
    grw [card_prod, boxes_lastPathColumns_le_natB_mul z hj, card_lastPathIndex_le z hj,
      card_lastPathIndex_le z hj.le, liftDenominator]
  unfold lastPathKernel
  exact P.smul_mem_raises_of_dvd (lastPathEdgeDatum S z j)
    (P.smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by simp [ite_mem, Pi.single_apply]) hp)
    embValRing.one_mem h_dvd

/-- Let `t` be the idele that generates the modulus `𝔪 = gridModulus ϑ` of the `m`-fold twist `ϑ`
and `α = P.α D.towerExp` the fixed idele of the CM field `D.E`, for which `q₁ * α` and `α⁻¹` are
integral, with `q₁ = P.q₁ D.towerExp`. Write `star` for complex conjugation on the finite adeles of
`D.E`, `normQ` for the product of the norms of the places in the set `Q` of `ϑ`, `M = D.M` for the
level and `natB = D.natB` for the exponent of the chosen places in `𝔪`. The flip scalar
`u = star (t * α) / (t * α)` becomes an integral adele after multiplication by
`normQ * M ^ natB * q₁`. -/
lemma generator_inv_mul_normQ_mul_star_mem (ϑ : D.MFoldTwist) :
    (gridModulus ϑ).generator⁻¹.val *
        algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) ↑(ϑ.normQ * D.M ^ D.natB) *
      (star ((gridModulus ϑ).generator.val * (P.q₁ D.towerExp * (P.α D.towerExp).val)) *
        (P.α D.towerExp)⁻¹.val) ∈
      Ô D.E := by
  -- `t`, `q₁ * α` and `α⁻¹` are integral, and `t` divides `normQ * M ^ natB`.
  have h_red : (gridModulus ϑ).reduction (algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E)
      ↑(ϑ.normQ * D.M ^ D.natB)) = 0 :=
    (Modulus.reduction_eq_zero_iff _).2 (Ideal.mem_map_of_mem _ normQ_mul_M_pow_mem_modulus)
  rw [Modulus.reduction_eq_zero_iff_generator_inv_mul_mem] at h_red
  exact mul_mem h_red (mul_mem
    (star_mem_Ô (mul_mem (gridModulus ϑ).generator_mem P.q₁_mul_alpha_mem)) P.inv_alpha_mem)

/-- Let `ϑ` be an `m`-fold twist, `ϑ.normQ` the product of the norms of its places, and `p` a prime
that does not divide it. Let `u` be the flip scalar `star (t * α) / (t * α)` of the modulus
`gridModulus ϑ` (`t` generates the modulus, `α` is a fixed idele), as a `1 × 1` matrix (index type
`Unit`) over the finite adeles. For an infinite place `τ : D.Φ` of the CM field `D.E`, map the
matrix `(u ^ m)⁻¹` to `ℂ_[p]`. The map is the component at the prime above `p` of the embedding
`weightEmbedding ιₚ τ`. Let `δ` be the determinant of the image. For every integer `l`, the product
of `(M ^ natB * q₁) ^ (m * |l|)` and `(δ ^ l)⁻¹` has absolute value at most `1`. -/
lemma norm_mul_det_flipScalar_zpow_le_one {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : p.Coprime ϑ.normQ) (τ : D.Φ) (l : ℤ) :
    ‖((D.M ^ D.natB * D.q₁) ^ (D.m * l.natAbs) : ℕ) *
      (((((gridModulus ϑ).flipScalar Unit).val ^ D.m)⁻¹.map
        (adeleExtension (weightEmbedding ιₚ τ))).det ^ l)⁻¹.val‖ ≤ 1 := by
  -- According to the sign of `l`, the number has the norm of a power of the integral adele `a` or
  -- of its conjugate, because `ϑ.normQ` is a `p`-adic unit.
  let a : 𝔸f D.E := (gridModulus ϑ).generator⁻¹.1 *
      algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) ↑(ϑ.normQ * D.M ^ D.natB) *
    (star ((gridModulus ϑ).generator.1 * (P.q₁ D.towerExp * (P.α D.towerExp).1)) *
      (P.α D.towerExp)⁻¹.1)
  obtain ⟨k, c, hc, hlc⟩ : ∃ k : ℕ, ∃ c ∈ Ô D.E, (l = k ∧ c = a) ∨ (l = -k ∧ c = star a) := by
    obtain ⟨k, h | h⟩ := l.eq_nat_or_neg
    exacts [⟨k, a, generator_inv_mul_normQ_mul_star_mem ϑ, .inl ⟨h, rfl⟩⟩,
      ⟨k, star a, star_mem_Ô (generator_inv_mul_normQ_mul_star_mem ϑ), .inr ⟨h, rfl⟩⟩]
  calc _ = ‖adeleExtension (weightEmbedding ιₚ τ) (c ^ (D.m * k))‖ := by
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hlc <;>
        · simp [a, Modulus.flipScalar, weightEmbedding, scalarFin, coe_divStar, WeilData.α,
            ← inv_pow, adeleExtension_star, hp.norm_natCast_eq_one, -Nat.cast_prod]
          ring
    _ ≤ 1 := norm_adeleExtension_le_one _ (pow_mem hc _)

end Denominators

/-- Product of the denominators of the branching character over the infinite places. -/
def lastPathPairingDenominator : ℕ :=
  ∏ τ : D.Φ, (D.M ^ D.natB * D.q₁) ^ (D.m * (D.lastPathBranchingExponent τ).natAbs)

-- Keeps definitional checks from unfolding the finite sums.
/-- The pairing `lastPathPairing v' v = v' ⬝ᵥ lastPathBranching *ᵥ v` of the two halves at the
middle of the last path, given by an integer branching matrix, is cleared by one natural number
`N ≠ 0`. For every twist `ϑ` and every prime `p` prime to the norm
`ϑ.normQ` of its places, if `v'` has gauge at most `1` at `g` and `v` at the block point
`lastPathBlockPoint ϑ g = diag (g, u ^ m)`, with `u` the flip scalar of the modulus `gridModulus ϑ`,
then `N` times the pairing of `v'` and `v`, read `p`-adically by `ιₚ`, is integral. -/
lemma lastPathPairingDenominator_spec :
    let N := D.lastPathPairingDenominator;
    N ≠ 0 ∧
    ∀ {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.normQ →
      ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
        {v : D.LastPathVector true D.m},
        weylGauge (D.lastPathColumns false) (D.lastPathDetExp false D.m) g v' ≤ 1 →
        weylGauge (D.lastPathColumns true) (D.lastPathDetExp true D.m) (lastPathBlockPoint ϑ g) v ≤
          1 →
        ‖ιₚ (N * D.lastPathPairing v' v)‖ ≤ 1 := by
  -- By equivariance the pairing is the inverse of the character `∏ τ, det u' ^ L τ` at
  -- `u' = (flipScalar ^ m)⁻¹` times the pairing of the translated vectors, which have integral
  -- entries; the product of the numbers `N τ` clears the character.
  let L := D.lastPathBranchingExponent
  have h_equiv := D.lastPathBranchingExponent_spec.1
  let N (τ : D.Φ) : ℕ := (D.M ^ D.natB * D.q₁) ^ (D.m * (L τ).natAbs)
  change (∏ τ, N τ) ≠ 0 ∧ _
  refine ⟨by simp [N, NeZero.ne, prod_eq_zero_iff], fun {ϑ p _ _} hp g v' v hv' hv ↦ ?_⟩
  change ‖ιₚ ((∏ τ, N τ : ℕ) * D.lastPathPairing v' v)‖ ≤ 1
  let f (τ : D.Φ) : 𝔸f D.E →+* ℂ_[p] := adeleExtension (weightEmbedding ιₚ τ)
  let u' : Gf D.E Unit := ((gridModulus ϑ).flipScalar ^ D.m)⁻¹
  let χ (τ : D.Φ) : ℂ_[p]ˣ := (u'.1.map (f τ)).det ^ L τ
  let w' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → ℂ_[p] :=
    weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m) (fun τ ↦ g⁻¹.1.map (f τ)) *ᵥ ιₚ ∘
      v'
  let w : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → ℂ_[p] :=
    weylRep (D.lastPathColumns true) (D.lastPathDetExp true D.m)
      (fun τ ↦ (U.block (D.gridDiagEquiv D.m) (g⁻¹, u')).1.map (f τ)) *ᵥ ιₚ ∘ v
  have hw' : ∀ i, ‖w' i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg one_pos.le).1 hv'
  have hw : ∀ i, ‖w i‖ ≤ 1 := by
    simpa [w, u', weylGauge, lastPathBlockPoint, ← map_inv, pi_norm_le_iff_of_nonneg] using hv
  -- Elements of norm at most `1` form a subring, which contains the entries of `w'` and `w`.
  have h_int : ‖w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w‖ ≤ 1 :=
    NormedField.valuation.integer.sum_mem fun i _ ↦
      mul_mem (hw' i) (sum_mem fun k _ ↦ mul_mem (by simp) (hw k))
  have h_char : w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w = (∏ τ, χ τ : ℂ_[p]ˣ) * ιₚ
    (D.lastPathPairing v' v) :=
    (h_equiv _ _ f g⁻¹ u' _ _).trans (by simp [χ, L, dotProduct, mulVec])

  calc _ = (∏ τ, ‖N τ * (χ τ)⁻¹.1‖) * ‖w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w‖ := by
        rw [h_char, ← norm_prod, ← norm_mul, ← mul_assoc, Units.coe_prod, ← prod_mul_distrib]
        simp
    _ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _)
        (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦
      norm_mul_det_flipScalar_zpow_le_one hp τ (L τ))).trans h_int

/-- Clear the branching pairing and the two chains of lifts along the last path. -/
def lastPathPeriodDenominator : ℕ :=
  D.lastPathPairingDenominator * (D.liftDenominator ^ D.m * D.liftDenominator ^ D.m)

/-- The denominator `N = D.lastPathPeriodDenominator` multiplies the branching pairing
denominator by `D.liftDenominator ^ D.m` twice. It is positive and at most
`exp (D.x ^ 99 * D.b ^ 2)`. For every prime `p` coprime to `ϑ.normQ`, if the two forms `y`
are fixed by the outer levels and their algebraic forms have gauge at most one at every point,
then `N * lastPathPeriod Ψ y ∈ embValRing` for every last-path datum `Ψ`. -/
lemma lastPathPeriodDenominator_spec :
    let N := D.lastPathPeriodDenominator;
    N ≠ 0 ∧
    N ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ : D.MFoldTwist} {n : ℕ} {Ψ : EdgeTuple ϑ → ℂ} {y : ∀ z : Bool, D.GridForm z 0 D.m}
      {p : ℕ} [Fact p.Prime] [PadicPlace p],
      IsPathDatum n (TwoGridPath.last D.m).edges Ψ → FixedByOuterLevels ϑ y →
      p.Coprime ϑ.normQ →
      (∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
        weylGauge (D.lastPathColumns z) (D.lastPathDetExp z 0) g
          ((D.lastPathToAlgForm z (y z)).val g) ≤ 1) →
      N * lastPathPeriod Ψ y ∈ embValRing := by
  -- By `lastPathPeriodTermCount` the sum `lastPathPeriod Ψ y` consists of branching
  -- pairings of vectors got from `y` by `m` lifts each. Here `d = liftDenominator` clears each lift
  -- and `M` clears the pairing, so `N = M * d ^ (2 * m)`.
  let M := D.lastPathPairingDenominator
  obtain ⟨hM_ne, h_pair⟩ := D.lastPathPairingDenominator_spec
  change M ≠ 0 at hM_ne
  let L := D.lastPathBranchingExponent
  have hL_le (τ : D.Φ) : (L τ).natAbs ≤ D.natB * D.r ^ 4 + ⌈20 * D.b⌉₊ :=
    (D.lastPathBranchingExponent_spec.2 τ).trans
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
        simp [M, L, lastPathPairingDenominator, log_prod, log_mul, NeZero.ne, -Nat.cast_natAbs]
      _ ≤ _ := by
        grw [hL_le, h_log_d]
        simpa using D.le_of_hasLogBound
  change M * (d ^ D.m * d ^ D.m) ≠ 0 ∧ _
  refine ⟨by simp [hM_ne, hd_ne], le_exp_of_log_le h_log,
    fun {ϑ n Ψ y p _ _} hΨ hy hp h_int ↦ ?_⟩
  -- After `j` lifts, `d ^ j • v` has gauge at most `1`.
  let IsCleared (z : Bool) (j : ℕ) (g : Gf D.E (D.LastPathIndex z j)) (v : D.LastPathVector z j) :
    Prop :=
    weylGauge (D.lastPathColumns z) (D.lastPathDetExp z j) g ((d : ℂ) ^ j • v) ≤ 1
  have h_lift (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) (hv : IsCleared z j g v) :
      IsCleared z (j + 1) h
        ((lastPathKernel ϑ z j).jetMap ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j))
          v) :=
    le_trans (by simpa [pow_succ, mul_smul] using
      liftDenominator_smul_lastPathEdgeDatum_mem_raises hp S z hj g h ((d : ℂ) ^ j • v)) hv
  have h_end {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m} (hv' : IsCleared false D.m g v')
      (hv : IsCleared true D.m (lastPathBlockPoint ϑ g) v) :
      ‖ιₚ ((M * (d ^ D.m * d ^ D.m) : ℕ) * D.lastPathPairing v' v)‖ ≤ 1 := by
    have h_pair' : ‖ιₚ ((M : ℂ) * D.lastPathPairing ((d : ℂ) ^ D.m • v')
        ((d : ℂ) ^ D.m • v))‖ ≤ 1 := h_pair hp hv' hv
    simpa [mul_assoc] using h_pair'
  have spec := lastPathPeriodTermCount_spec hΨ hy IsCleared ιₚ h_lift
    (fun z g ↦ by simpa [IsCleared] using h_int z g) h_end
  set L := lastPathPeriodTermCount ϑ n
  obtain ⟨-, h_sum⟩ := spec
  -- The numbers that `N` makes integral form an additive group, so it contains this multiple sum.
  let A : AddSubgroup ℂ := embValRing.toAddSubgroup.comap
    (AddMonoidHom.mulLeft ((M * (d ^ D.m * d ^ D.m) : ℕ) : ℂ))
  exact A.nsmul_subset .rfl h_sum

/-! ### Sizes on the last path -/

/-- For the trivial twist, the class numbers of the levels along the last path are at most
`exp (x ^ 99 * b ^ 2)`. -/
lemma card_stdClasses_lastPathLevel_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) ≤ exp (D.x ^ 99 * D.b ^ 2) := by
  have h_level : principalLevel _ (1 * D.M ^ D.natB : ℕ) ≤ lastPathLevel (1 : D.MFoldTwist) z
    j := by
    unfold lastPathLevel
    rw [← show (1 : D.MFoldTwist).normQ = 1 by simp [toAutChar_one_and_toTwist_one_and_Q_one]]
    exact Modulus.principalLevel_le_levelOfSubgroup normQ_mul_M_pow_mem_modulus
  refine (D.card_stdClasses_le_exp_mul_log _ (card_lastPathIndex_le z hj) h_level).trans ?_
  simpa using D.le_of_hasLogBound

/-- For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to
the next space of the half `z` of the last path. Let `S` be a tuple of matrices on the edges. The
operator by which the datum `lastPathEdgeDatum S z j` of this edge carries a value `v` at the point
`g` to a value at `h` multiplies the norm `√(weylNormSq ·)` of the `σ`-conjugate of `v` by at most
`exp (x ^ 99 * b ^ 2)`, for each `σ` in `Aut(ℂ)`. -/
lemma sqrt_weylNormSq_lastPathKernel_le (σ : ℂ ≃+* ℂ) (S : EdgeTuple (1 : D.MFoldTwist)) (z : Bool)
    {j : ℕ} (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
    (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) :
    √(weylNormSq
        (σ ∘ (lastPathKernel 1 z j).jetMap
          ((lastPathKernel 1 z j).ω (g, h) (lastPathEdgeDatum S z j)) v)) ≤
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
the prime sum and `b = D.b` the weight at the `b`-places.
The proof uses `lastPathPeriodTermCount`. -/
lemma norm_lastPathPeriod_le {Ψ : EdgeTuple (1 : D.MFoldTwist) → ℂ}
    {y : ∀ z : Bool, D.GridForm z 0 D.m}
    (hΨ : IsPathDatum (lastPathDatumRootCountBound (1 : D.MFoldTwist)) (TwoGridPath.last D.m).edges Ψ)
    (hy : D.FixedByOuterLevels 1 y) (σ : ℂ ≃+* ℂ) {B : Bool → ℝ}
    (hB : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      weylNormSq (σ ∘ (D.lastPathToAlgForm z (y z)).val g) ≤ B z) :
    ‖σ (lastPathPeriod Ψ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  -- By `lastPathPeriodTermCount` the sum `lastPathPeriod Ψ y` consists of branching
  -- pairings of vectors got from `y` by `m` lifts each. Each lift costs a factor `G` in norm and
  -- each class number is at most `G`.
  let G : ℝ := exp (D.x ^ 99 * D.b ^ 2)
  -- After `j` lifts the norm is at most `G ^ j` times its bound at the start.
  let IsSmall (z : Bool) (j : ℕ) (v : D.LastPathVector z j) : Prop :=
    √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z)
  have h_lift (S : EdgeTuple (1 : D.MFoldTwist)) (z : Bool) (j : ℕ) (hj : j < D.m)
      (g : Gf D.E (D.LastPathIndex z j)) (h : Gf D.E (D.LastPathIndex z (j + 1)))
        (v : D.LastPathVector z j)
      (hv : IsSmall z j v) :
      IsSmall z (j + 1)
        ((lastPathKernel 1 z j).jetMap ((lastPathKernel 1 z j).ω (g, h) (lastPathEdgeDatum S z j))
          v) :=
    calc _ ≤ G * √(weylNormSq (σ ∘ v)) := D.sqrt_weylNormSq_lastPathKernel_le σ S z hj g h v
      _ ≤ G * (G ^ j * √(B z)) := by gcongr
      _ = G ^ (j + 1) * √(B z) := by ring
  let C : ℕ := ((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3
  let R : ℝ := C * (G ^ D.m * √(B false)) * (G ^ D.m * √(B true))
  -- 'C' bounds the branching pairing, so 'R' bounds each term of the sum.
  have h_end {v' : D.LastPathVector false D.m} {v : D.LastPathVector true D.m}
      (hv' : IsSmall false D.m v') (hv : IsSmall true D.m v) :
      ‖σ (1 * D.lastPathPairing v' v)‖ ≤ R :=
    calc _ = ‖(σ ∘ v') ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ (σ ∘ v)‖ := by simp [dotProduct, mulVec]
      _ ≤ _ := D.norm_dotProduct_lastPathBranching_mulVec_le
        (boxes_lastPathColumns_le_natB_mul true le_rfl) _ _
      _ ≤ R := by grw [show √_ ≤ _ from hv', show √_ ≤ _ from hv]
  have spec := lastPathPeriodTermCount_spec hΨ hy (fun z j _ ↦ IsSmall z j)
    σ.toRingHom h_lift
    (fun z g ↦ by simp [IsSmall, sqrt_le_sqrt, hB]) h_end
  set L := lastPathPeriodTermCount (1 : D.MFoldTwist) (lastPathDatumRootCountBound (1 : D.MFoldTwist))
  obtain ⟨hL, h_sum⟩ := spec
  -- The number of terms is `L` times the `2 * m + 1` class numbers of the nodes `j < m` of the
  -- half `true` and `j ≤ m` of the half `false`; `(!z).toNat` counts the extra node.
  set n : ℕ := L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
    Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) with hn
  have h_prod (z : Bool) (k : ℕ) (hk : k ≤ D.m + 1) :
      ∏ j ∈ range k, (Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) : ℝ) ≤ G ^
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
    simpa [lastPathDatumRootCountBound, C, log_mul, G, NeZero.ne,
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
