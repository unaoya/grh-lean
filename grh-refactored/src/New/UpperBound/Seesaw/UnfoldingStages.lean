module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import AutomorphicTheory.ThetaLift.Weil.Periods.Unfolding
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitBounds
public import AutomorphicTheory.ThetaLift.EdgePairs.ZeroTermLatticeMaps
public import New.UpperBound.Seesaw.Sandwich
public import New.ThetaLift.LowerRow.RowChain
public import New.ThetaLift.UpperRow.RamifiedLiftVanishing
public import AutomorphicTheory.ThetaLift.EdgePairs.CompositeThetaIntegral
public import AutomorphicTheory.ThetaLift.EdgePairs.BesselConstantTerms
public import New.UpperBound.Seesaw.EdgePairEvaluation

public import New.UpperBound.Seesaw.UnfoldingStageEvaluation

/-!
# Local support bounds for the unfolding of the chain of lifts

At a nonzero unfolded value the finite adelic point satisfies the bounds from the
graded lattices. This uses the behaviour at the level prime and the coefficient
formula after each pair of unfolding steps.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open scoped Pointwise

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Seesaw Space Grading stdLattice Rows Prod Modulus ProbabilityTheory TensorChain
variable {P : Parameters} {D : Data P}

/-- The unfolded value `𝒲_{2j+2}(γ (a, x))` is zero if the conjugated scaling
`x⁻¹ z_w x` belongs to `levelY ϑ (2j+2)`, for each Bessel element `γ` and archimedean point `a`.
Here `w` divides `π_N = D.piN` and `z_w = D.scalingGenerator w` acts on the definite part
`X_{2j+2}` by scalar multiplication and on the string by the identity. The level condition
requires integrality and reduction to `1` at the chosen places and at the places of `ϑ.Q`.
The function `𝒲_{2j+2}` comes from the ramified source form `φ`, the linear form `t`, and the
points `(ξ k, y k)` of `U(Y_k)`. -/
lemma unfoldStage_eq_zero_of_scalingGenerator (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.RamifiedSourceForm) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : x⁻¹ * ((D.gradingY (2 * j + 1 + 1) hj).inclXFin
      (scalarFin (D.X (2 * j + 1 + 1)) (D.scalingGenerator w)) * x) ∈ levelY ϑ (2 * j + 1 + 1)) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  -- Take `(a, x)` as the outer variable: the function is a coefficient of a chain of lifts of `φ`.
  let y' : ∀ k : ℕ, Gf D.E (D.Y k) := update y (2 * j + 1 + 1) x
  let ξ' : ∀ k : ℕ, GInf D.E (D.signsY k) := update ξ (2 * j + 1 + 1) a
  have h_succ (r : (D.gradingY (2 * j + 1 + 1) hj).besselGroup) :
      unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj r =
        unfoldStage ϑ t φ ξ' y' (2 * j + 1) (Nat.le_of_succ_le hj) (D.gradingY _ hj)
          (r.val * (ξ' (2 * j + 1 + 1), y' (2 * j + 1 + 1))) := by
    unfold unfoldStageOn unfoldStage
    exact unfoldBesselChainFromForm_succ (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
      (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar ϑ (k + 1))
      (datumY ϑ) t φ.1 (fun k ↦ (ξ' k, y' k)) (2 * j + 1) hj r
  have h_at := h_succ γ
  simp only [ξ', y', update_self] at h_at
  have h_update :
      unfoldStage ϑ t φ ξ' y' (2 * j + 1) (by omega) (D.gradingY _ hj) =
        unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY _ hj) :=
    unfoldBesselStageFromForm_eq_of_eqOn (fun k hk ↦ D.gradingY k hk)
      (fun k ↦ D.chainChar ϑ (k + 1)) (datumY ϑ) t φ.1
      (g := fun k ↦ (ξ' k, y' k)) (g' := fun k ↦ (ξ k, y k))
      (2 * j + 1) (by omega) (D.gradingY _ hj)
      (fun _ hk ↦ by simp only [ξ', y', update_of_ne (Nat.lt_succ_of_le hk).ne])
  rw [← h_update, ← h_at]
  have h_fix := map_evaluatedDatum_of_conj_mem ϑ y' j hj (by simpa only [y', update_self] using hx)
  have h_zero := D.doubleLiftChain_eq_zero_of_ramified ϑ w j.lt_succ_self h_fix hφ
  have h_mid : j < D.ϱ := by omega
  obtain ⟨l, hl⟩ := exists_unfoldStage_eq_algFormCoeff t ξ' j (by omega)
    (D.middlePairData j h_mid) (D.middlePairPoint j h_mid)
    (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) (D.doubleLiftEvalY_of_lt j h_mid)
    (ξ' (2 * j + 2))
  have h_levi (g : UnitaryGroups.G D.E (1 : D.X (2 * j + 2) → ℤˣ)) :
      unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj
        ⟨(D.gradingY _ hj).inclX g, (D.gradingY _ hj).inclX_mem_besselGroup g⟩ = 0 := by
    rw [h_succ, hl ϑ φ y' g, h_zero]
    simp [algFormCoeff_apply]
  have h_equiv :
      (D.gradingY _ hj).IsEquivariant (unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj) := by
    unfold unfoldStageOn
    exact isEquivariant_unfoldBesselChainFromForm (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
      (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar ϑ (k + 1))
      (datumY ϑ) t φ.1 (fun k ↦ (ξ' k, y' k)) (by simp) (fun _ _ ↦ rfl) (2 * j + 1 + 1) hj
  have h_fn := h_equiv.eq_zero_of_inclX ⟨D.ϱ - (j + 1), by omega⟩ h_levi
  rw [h_fn]
  rfl

/-- The unfolded value `𝒲_{2j+2}(γ (a, x))` is zero if the lattice of `x` splits along
`X_{2j+2}` at a place `w` dividing `π_N = D.piN`. This holds for each Bessel element `γ`
and archimedean point `a`. Splitting means that the projection to the span of the string at
`w` belongs to the lattice. The function `𝒲_{2j+2}` comes from the tame character `ϑ`, the
ramified source form `φ`, the linear form `t`, and the points `(ξ k, y k)` of `U(Y_k)`. -/
lemma unfoldStage_eq_zero_of_latticeSplitsAt (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.RamifiedSourceForm) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : (D.gradingY (2 * j + 1 + 1) hj).LatticeSplitsAt w x) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  obtain ⟨hz_int, hz_off⟩ := D.isScalingAt_scalingGenerator w
  have hw_ne : star w.1 ≠ w.1 := fun h ↦
    D.isSplitSquarefree_piNIdele.star_notMem w w.2 (by simp [h])
  -- The level is maximal above `w`.
  have w_notMem : w.1 ∉ (Set.range (D.levelPlaces ϑ).placeAt).conjClosure := by
    suffices (¬D.IsChosen w.1 ∧ w.1 ∉ ϑ.Q) ∧ ¬D.IsChosen (star w.1) ∧ star w.1 ∉ ϑ.Q by
      simpa [levelPlaces, range_chosenPlace]
    obtain ⟨h_chosen, h_chosen_star⟩ :=
      D.not_isChosen_of_N_mem ((isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).natCast_level_mem w.1 w.2)
    exact ⟨⟨h_chosen, notMem_Q_of_mem_piNPlaces ϑ (.inl w.2)⟩, h_chosen_star,
      notMem_Q_of_mem_piNPlaces ϑ (.inr (by simp))⟩
  exact unfoldStage_eq_zero_of_scalingGenerator ϑ t φ ξ y hφ j hj w γ a
    (maxCompactAt_le_levelOf w_notMem (hx.conj_scalarFin_mem hw_ne hz_int hz_off))

/-- If the unfolded value `𝒲_j(a, x) ≠ 0` and the lattice `Λ'` of `r' x` is graded,
then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. The point `r'` belongs to the finite Bessel
subgroup. Here `Λ` is the lattice of `1` in `Y_j`, and `Λ⁻` and `Λ'⁻` are the intersections
with the span of the string of `2 ϱ + 1 - j` basis vectors. The idele `q = twistIdele ϑ`
generates the product of the places of the modulus `ϑ.Q` and `q̄` is its complex conjugate.
The function `𝒲_j` is obtained after `j = k + 1 ≤ 2 ϱ + 1` unfolding steps from `ϑ`, the
ramified source form `φ`, a linear form `t` on its values, and adelic points `(ξ i, y i)`
with `y 0 ∈ D.chosenLevel`. -/
lemma hasLatticeBounds_of_unfoldStage_ne_zero (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.RamifiedSourceForm)
    (hy₀ : y 0 ∈ D.chosenLevel) (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    (a : GInf D.E (D.signsY (k + 1))) (x : Gf D.E (D.Y (k + 1)))
    (h_ne : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) hk) (a, x) ≠ 0)
    {r' : Gf D.E (D.Y (k + 1))} (hr' : r' ∈ (D.gradingY (k + 1) hk).besselFin)
    (h_graded' : (D.gradingY (k + 1) hk).IsGraded ((D.spaceY (k + 1)).lattice (r' * x))) :
    (D.gradingY (k + 1) hk).HasLatticeBounds (twistIdele ϑ).val (k + 1) (r' * x) := by
  refine ThetaLift.Seesaw.hasLatticeBounds_of_unfoldBesselStageFromForm_ne_zero
    (m := 2 * D.ϱ + 1) (fun j hj ↦ D.gradingY j hj)
    (fun j ↦ D.chainChar ϑ (j + 1)) (datumY ϑ) t φ.1
    (fun j ↦ (ξ j, y j)) (twistIdele ϑ) ?_ ?_ k hk (a, x) h_ne r' hr' h_graded'
  · intro γ
    exact (D.spansLattice_gradingY 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2)
      (by simpa using levelOf_le_stdLevel hy₀)
  · intro k hk
    dsimp only
    intro γ g h_orbit term_ne h_ne r' hr' h_graded'
    obtain ⟨a, x⟩ := g
    obtain ⟨r, hr, h_graded, h_bounds⟩ := h_orbit
    -- Frequency: a non-zero term forces the shifted projection `Λ⁺`, scaled by
    -- `star (twistIdele ϑ) / D.ideleA`, of the lattice at stage `k` into `latticeMinus` at stage
    -- `k + 1`.
    have h_freq : (star (twistIdele ϑ) / D.ideleA).val •
        ((D.gradingY k).latticePlus (r * (γ.1 * (ξ k, y k)).2)).map
          (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) ≤
        (D.gradingY (k + 1) hk).latticeMinus (r' * x) := by
      rw [ideleA, twistIdele, star_div, div_div_div_cancel_right]
      exact smul_map_stringMapFin_latticePlus_le term_ne (D.twistModulus ϑ 1).generator
        (fun _ ↦ finHeisenbergOp_generator_smul_pointDatumY ϑ k) hr h_graded hr' h_graded'
    -- Sandwich: with the upper bound at stage `k` this gives the lower bound at stage `k + 1`.
    have h_lower : star (twistIdele ϑ).val ^ (k + 1) • (D.gradingY (k + 1) hk).latticeMinus 1 ≤
        (D.gradingY (k + 1) hk).latticeMinus (r' * x) :=
      smul_latticeMinus_le_of_map_latticePlus (map_stringMapFin_latticePlus_gradingY k hk)
        h_bounds.upper
        h_freq
    have hq_unit (w : FinPlace D.E) (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) :
        Valued.v ((twistIdele ϑ).val w) = 1 := by
      rw [valued_twistIdele, ite_eq_right (notMem_Q_of_mem_piNPlaces ϑ hw)]
    obtain h_bounds' | ⟨h_odd, w, hw, h_split⟩ :=
      (D.spansLattice_gradingY (k + 1) hk).hasLatticeBounds_or_latticeSplitsAt
        D.isSplitSquarefree_piNIdele
        hq_unit h_lower
    · exact h_bounds'
    -- Otherwise the lattice splits at a place above `π_N`, where ramification makes `𝒲_j` vanish.
    obtain ⟨j, rfl⟩ : Odd k := ⟨k / 2, h_odd.elim (by omega)⟩
    let r₀ : (D.gradingY (2 * j + 1 + 1) hk).besselGroup := ⟨(1, r'), hr'⟩
    have h_zero : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hk)
        (a, x) = 0 := by
      simpa [r₀] using unfoldStage_eq_zero_of_latticeSplitsAt ϑ t φ ξ y hφ j hk ⟨w, hw⟩ r₀⁻¹ a h_split
    exact (h_ne h_zero).elim

end New.Data
