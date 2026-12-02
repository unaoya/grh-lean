module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import Lib.Weil.Periods.Unfolding
public import New.ThetaLift.EdgePairs.ZeroTermLatticeMaps
public import New.UpperBound.Seesaw.Sandwich
public import New.ThetaLift.LowerRow.RowChain
public import New.ThetaLift.UpperRow.RamifiedLiftVanishing
public import New.ThetaLift.EdgePairs.CompositeThetaIntegral
public import New.ThetaLift.EdgePairs.BesselConstantTerms
public import New.UpperBound.Seesaw.EdgePairEvaluation

public import New.UpperBound.Seesaw.UnfoldingStageEvaluation

/-!
# Local support bounds for the unfolding of the chain of lifts

At a nonzero unfolded value the finite adelic point satisfies the bounds from the
graded lattices. This uses the behaviour at the level prime and the coefficient
formula after each pair of unfolding steps.
-/

@[expose] public section

namespace New.Data

open scoped Pointwise

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Seesaw Space Grading stdLattice Rows Prod Modulus ProbabilityTheory TensorChain
variable {P : Parameters} {D : Data P}

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from a ramified source form
`φ`, the linear form `t` and the points `(ξ k, y k)` of U(Y_k). Let `w` be a place dividing
`π_N = D.piN`. View the chosen scaling `z_w = D.scalingGenerator w`, a finite adele of norm one, as
the point `inclXFin (scalarFin z_w)` of `U(Y_{2j+2})` that is the scalar `z_w` on the definite part
`X_{2j+2}` and the identity on the string. Suppose `x⁻¹ z_w x` lies in `levelY`: it is integral and
reduces to `1` at the chosen places and at those of `ϑ.Q`. Then `𝒲_{2j+2}` vanishes at `γ (a, x)`
for every `γ` in the Bessel group `R_{2j+2}` and every archimedean point `a`. -/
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
  have h_succ : unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj γ =
      unfoldStage ϑ t φ ξ' y' (2 * j + 1) (by omega) (D.gradingY _ hj) (γ.1 * (a, x)) := by
    simp only [unfoldStageOn_succ, ξ', y', update_self]
  rw [← unfoldStage_update ϑ t φ ξ y a x _ _ (Nat.lt_add_one _), ← h_succ]
  have h_fix := map_evaluatedDatum_of_conj_mem ϑ y' j hj (by simpa only [y', update_self] using hx)
  have h_zero := D.doubleLiftChain_eq_zero_of_ramified ϑ w j.lt_succ_self h_fix hφ
  have h_mid : j < D.ϱ := by omega
  obtain ⟨l, hl⟩ := exists_unfoldStage_eq_algFormCoeff t ξ' j (by omega)
    (D.middlePairData j h_mid) (D.middlePairPoint j h_mid)
    (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) (D.doubleLiftEvalY_of_lt j h_mid)
    (ξ' (2 * j + 2))
  have h_levi (g : New.G D.E (1 : D.X (2 * j + 2) → ℤˣ)) :
      unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj
        ⟨(D.gradingY _ hj).inclX g, (D.gradingY _ hj).inclX_mem_besselGroup g⟩ = 0 := by
    rw [unfoldStageOn_succ, hl ϑ φ y' g, h_zero]
    simp [algFormCoeff_apply]
  have h_equiv := isEquivariant_unfoldStageOn ϑ t φ ξ' y' _ hj
  have h_fn := h_equiv.eq_sourceFn (t := 0)
    (φ := (0 : AlgForm (E := D.E) (D.X (2 * j + 1 + 1)) D.columnCount (D.lastEntry (2 * j + 1 + 1))))
    ⟨D.ϱ - (j + 1), by omega⟩
    (fun g ↦ (h_levi g).trans (by simp [algFormCoeff_apply]))
  rw [h_fn]
  simp [sourceFn, algFormCoeff_apply]

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from the character `ϑ`, a
ramified source form `φ`, the linear form `t` and the archimedean and finite points `(ξ k, y k)` of
U(Y_k). Let `w` be a place dividing `π_N = D.piN`, and let `x` be a finite point whose lattice `Λ'`
splits along `X_{2j+2}` at `w`: there the projection of `Λ'` to the span of the string lies in `Λ'`.
Then `𝒲_{2j+2}` vanishes at `γ (a, x)` for every `γ` in the Bessel group `R_{2j+2}` and every
archimedean point `a`. -/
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
      D.not_isChosen_of_N_mem (D.isSplitLevel_piNPlaces.natCast_level_mem w.1 w.2)
    exact ⟨⟨h_chosen, notMem_Q_of_mem_piNPlaces ϑ (.inl w.2)⟩, h_chosen_star,
      notMem_Q_of_mem_piNPlaces ϑ (.inr (by simp))⟩
  exact unfoldStage_eq_zero_of_scalingGenerator ϑ t φ ξ y hφ j hj w γ a
    (maxCompactAt_le_levelOf w_notMem (hx.conj_scalarFin_mem hw_ne hz_int hz_off))

/-- **Support**. Let `j = k + 1 ≤ 2 ϱ + 1`, so that `D.gradingY j` presents the hermitian space
`Y_j` as a definite part `X_j` of grade zero plus a string of `2 ϱ + 1 - j` graded basis vectors.
Let `𝒲_j` be the function `unfoldStage` on U(Y_j) that `j` unfolding steps leave. It is built from a
tame character `ϑ` of modulus `ϑ.Q`, a source form `φ` on U(X_0) with a linear form `t` on its
values, and adelic points `(ξ i, y i)` of U(Y_i). Assume that `φ` is ramified and that `y 0` is
integral and reduces to `1` at the chosen places (`D.chosenLevel`). Suppose `𝒲_j (a, x) ≠ 0` for an
archimedean point `a` and a finite point `x`, and let `r'` be a finite point of the Bessel subgroup
of the grading such that the lattice `Λ'` of `r' x` is graded: it contains the part in each grade of
each of its vectors. Then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. Here the idele `q = twistIdele ϑ`
generates the product of the places of `ϑ.Q`, `q̄` is its complex conjugate, `Λ` is the lattice of
`1` in `Y_j`, and `Λ⁻`, `Λ'⁻` (`latticeMinus`) are the intersections with the span of the string. -/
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
  induction k using Nat.strongRec with | ind k ih =>
  -- At some point `γ g_k` the function of the previous stage and the partial theta sum are both
  -- non-zero. The orbit of this point has a graded lattice with the bounds for `k`.
  obtain ⟨γ, hγ⟩ : ∃ γ : (D.gradingY k).besselGroup,
      unfoldStageOn ϑ t φ ξ y k (by omega) γ *
        (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
          (rankTwist (D.chainChar ϑ (k + 1))) (movedDatum ϑ ξ y k) γ.1 (a, x) ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero h_ne
  obtain ⟨r, hr, h_graded, h_bounds⟩ :
      (D.gradingY k).HasBoundedOrbit (twistIdele ϑ).val k (γ.1 * (ξ k, y k)).2 := by
    cases k with
    | zero =>
      exact (D.spansLattice_gradingY 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2)
        (by simpa using levelOf_le_stdLevel hy₀)
    | succ k =>
      -- `unfoldStageOn` at stage `k + 1` is a value of `𝒲_{k+1}`, so the induction hypothesis
      -- applies to every graded lattice in the orbit.
      let g : New.G D.E (D.signsY (k + 1)) := γ.1 * (ξ (k + 1), y (k + 1))
      have h_prev : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) (by omega)) g ≠ 0 :=
        left_ne_zero_of_mul hγ
      exact .of_forall fun r ↦ ih k .refl _ g.1 g.2 h_prev
  have term_ne : (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
      (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k) (γ.1 * (ξ k, y k)) (a, x) ≠ 0 := by
    simpa only [constTermAtStringMap, twistedPairWeil_movedDatum] using right_ne_zero_of_mul hγ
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
  exact absurd h_zero h_ne

end New.Data
