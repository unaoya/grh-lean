module

public import New.LowerBound.AuxiliaryForms.DeepLevelRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint

/-!
# Vanishing at the first grid node

The stationary points at the infinite places satisfy the estimates needed for the deep-level
restriction criterion.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

/-! ## Forms of level `J_M` on Y₀ -/

section RowsReached

open Matrix.Norms.L2Operator

/-- At every infinite place the generator `D.gridLevelGen = D.piM ^ D.natB` of the deep level
has modulus `√D.M ^ D.natB`. -/
lemma New.Data.norm_gridLevelGen {P : Parameters} (D : Data P)
    (w : NumberField.InfinitePlace D.E) : ‖Φ w D.gridLevelGen.val‖ = √D.M ^ D.natB := by
  have h_sq : ‖Φ w D.piM‖ ^ 2 = D.M := by
    simpa [sq] using congrArg (fun a : NumberField.RingOfIntegers D.E ↦ ‖Φ w a‖) D.piM_mul_star
  simp [gridLevelGen_eq, ← h_sq]

private lemma New.Data.isSteep_gridRestriction {P : Parameters} (D : Data P)
    (w : D.Φ) :
    let l' : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) := D.gridParam true 0 0 0 w
    DiscreteSeries.IsSteep l' (D.liftWeight 0 w) (D.steepNumbering true) ∧ l'.HasGap D.gap :=
  D.gridSigns_true_zero ▸ ⟨D.steepNumbering_spec true w, D.hasGap_gridParam w true 0 0 0⟩

/-- The stationarity construction for the parameters at the first grid node, transported to the
signs of that node via `D.gridSigns_true_zero.symm`. -/
noncomputable def New.Data.gridRestrictionPoint {P : Parameters} (D : Data P) :
    GInf (n := D.Y 0 ⊕ Unit) D.E (D.gridSigns true 0 0 0) := by
  let l' (w : D.Φ) : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) := D.gridParam true 0 0 0 w
  have h_steep (w : D.Φ) : DiscreteSeries.IsSteep (-(-(l' w))) (D.liftWeight 0 w) (D.steepNumbering true) := by
    have hs : DiscreteSeries.IsSteep (l' w) (D.liftWeight 0 w) (D.steepNumbering true) :=
      D.gridSigns_true_zero ▸ D.steepNumbering_spec true w
    simpa only [neg_neg] using hs
  have rank_ub : D.HasLogUpper (Fintype.card (D.Y 0)) (5 * D.logX + 3) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.r) (by simp [D.card_rowIndex]) (Nat.cast_nonneg _)
  have h_even : Even (2 * D.ϱ + 2) := by grind
  exact D.gridSigns_true_zero.symm ▸ stationaryRestrictionPoint (l' := fun w ↦ -(l' w)) (h := D.r ^ 7)
    h_even (D.steepNumbering_spec false) h_steep (fun _ ↦ D.le_of_hasLogBound)
    (fun w ↦ (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound)

/-- A form `y` on `Y₀ = D.spaceY 0` of type `D.paramW` and level `J_M = D.chosenLevel`
vanishes if it is Petersson orthogonal to `x ↦ φ ((x ⊕ 1) g)` for
all `φ` in `D.GridLevelForm 0`, the forms on `Ỹ^0_0` of type `-D.gridParam true 0 0 0` and of
the principal level of `D.gridLevelGen`. Here `g = D.gridRestrictionPoint` is the archimedean
point assembled from the local stationary points of the first grid node. -/
lemma New.Data.gridRestrictionPoint_spec {P : Parameters} (D : Data P) :
    let g := D.gridRestrictionPoint
    ∀ y ∈ D.PrincipalForm (D.spaceY 0),
      (∀ φ ∈ D.GridLevelForm 0, (D.spaceY 0).petersson y.val
        (fun x : UnitaryGroups.G D.E (D.signsY 0) ↦
          φ (G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm (.sum (x, 1)) * (g, 1))) =
            0) →
      y.val = 0 := by
  -- The local stationary points give the lower bounds for the restriction test.
  have h_mono : Monotone fun k : ℕ ↦ √D.M ^ k := pow_right_mono₀ D.le_of_hasLogBound
  have abs_param_le (z : Bool) (w : D.Φ) (x : D.GridIndex z 0 0) :
      |D.gridParam z 0 0 0 w x| ≤ ⌈20 * D.b⌉₊ :=
    D.abs_gridParam_le (z := z) w bot_le bot_le x
  -- These bounds for `β` and for the two ranks are found as instances by `D.le_of_hasLogBound` and
  -- its versions for natural numbers, which compare quantities by their logarithmic bounds.
  have β_lb : D.HasLogLower (√D.M ^ ⌈D.x⌉₊) (3 * (20 * D.logB / 2)) :=
    D.hasLogLower_of_le (G := √D.M ^ 3) (h_mono D.nat_le_of_hasLogBound)
  have rank_ub : D.HasLogUpper (Fintype.card (D.Y 0)) (5 * D.logX + 3) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.r) (by simp [D.card_rowIndex]) (Nat.cast_nonneg _)
  have rank_ub' : D.HasLogUpper (Fintype.card (D.Y 0 ⊕ Unit)) (max (5 * D.logX + 3) 0 + 1) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.r + 1) (by simp [D.card_rowIndex]) (Nat.cast_nonneg _)
  let β : ℝ := √D.M ^ ⌈D.x⌉₊
  let A : ℕ := D.r ^ 4
  let N : ℕ := 20 * (Fintype.card (D.Y 0 ⊕ Unit) + Fintype.card (D.Y 0)) ^ 2
  have h_sizes : UnitaryGroups.Space.HasDeepLevelSizes D.E (D.Y 0) D.M D.cyclotomicConductor
      D.gridLevelGen A ⌈20 * D.b⌉₊ N β (β ^ (20 * A * (D.f + 1))) :=
    { rank_sq_lt := D.nat_lt_of_hasLogBound
      exponent_lt := D.nat_lt_of_hasLogBound
      dim_le := D.nat_le_of_hasLogBound
      cuspConst_sq_le := by rw [cuspConst]; exact D.le_of_hasLogBound
      rank_pow_le := D.le_of_hasLogBound
      places_le := D.le_of_hasLogBound
      pow_le := le_rfl
      pow_le_norm_generator := fun w ↦ by
        rw [D.norm_gridLevelGen w, ← pow_mul, ← pow_mul]
        exact h_mono D.nat_le_of_hasLogBound }
  -- The grid signs identify the local parameter with one on the sum with a positive line.
  let l' (w : D.Φ) : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) := D.gridParam true 0 0 0 w
  have h_steep (w : D.Φ) : DiscreteSeries.IsSteep (-(-(l' w))) (D.liftWeight 0 w) (D.steepNumbering true) := by
    simpa only [neg_neg] using (D.isSteep_gridRestriction w).1
  have hB (w : D.Φ) : 1 ≤ (D.liftWeight 0 w : ℝ) := D.le_of_hasLogBound
  have h_even : Even (2 * D.ϱ + 2) := by grind
  have hl (w : D.Φ) : (toHCParam (n := D.Y 0) (D.signsY 0) (D.paramW w)).HasLargeGap (D.r ^ 7) :=
    (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound
  have hl' (w : D.Φ) : (-(l' w)).HasLargeGap (D.r ^ 7) :=
    (D.isSteep_gridRestriction w).2.neg.mono D.nat_le_of_hasLogBound
  have h_card_bound (w : D.Φ) : (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ^ 4 *
      (6 * D.liftWeight 0 w) ^ (2 * (2 * D.ϱ + 2) + 2) ≤ β := by
    grw [show (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ≤ √D.M from D.le_of_hasLogBound,
      show (6 * D.liftWeight 0 w : ℝ) ≤ √D.M from D.le_of_hasLogBound, ← pow_add]
    exact h_mono D.nat_le_of_hasLogBound
  have h_log : 10 ^ 30 * (((Fintype.card (D.Y 0 ⊕ Unit) : ℝ) + Fintype.card (D.Y 0)) ^ 2 *
      Real.log β) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
    rw [Real.log_pow]
    exact D.le_of_hasLogBound
  have hn : (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) + Fintype.card (D.Y 0) + ⌈20 * D.b⌉₊ ≤ β :=
    D.le_of_hasLogBound
  let ω := stationaryRestrictionPoint (l' := fun w ↦ -(l' w)) h_even (D.steepNumbering_spec false) h_steep hB hl
  refine UnitaryGroups.Space.eq_zero_of_deepLevel_petersson_restrictions (V := D.spaceY 0)
    (h_signs := D.gridSigns_true_zero.symm)
    (h_gap := fun w ↦ (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound)
    (h_gap' := fun w ↦ (D.hasGap_gridParam w true 0 0 0).neg.mono D.nat_le_of_hasLogBound)
    (h_entry := abs_param_le false)
    (h_shallow := D.principalLevel_le_chosenLevel (Dvd.intro _ D.piM_mul_star))
    (h_deep := D.principalLevel_le_chosenLevel D.piM_dvd_gridLevelGen)
    (h_different := P.conductor_mem_differentIdeal) h_sizes ω ?_
  exact stationaryRestrictionPoint_spec (l' := fun w ↦ -(l' w)) h_even (D.steepNumbering_spec false)
    h_steep hB hl hl' (abs_param_le false) (fun w x ↦ (abs_neg _).trans_le (abs_param_le true w x))
    D.le_of_hasLogBound hn h_card_bound h_log

end RowsReached
