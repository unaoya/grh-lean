module

public import MainProof.MainInequality.SeesawIdentity.Coefficients
import AutomorphicTheory.ThetaLift.Seesaw.SplitLatticeVanishing
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.ThetaLifts
public import MainProof.MainInequality.LiftTowerGrading

/-! # Standard seesaw support at the split places -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

public section

open Selmer


noncomputable section

/-! ## Admissibility at the standard levels -/

namespace AdmissibleData

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain Valued
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)


/-- A place dividing `π_M` has conjugate place outside its support. -/
lemma piM_not_mem_star_of_mem (w : FinPlace D.E) (hw : D.piM ∈ w.asIdeal) :
    D.piM ∉ (star w).asIdeal :=
  Parameters.not_mem_star_of_mem D.levelPrime_modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective) hw

/-- The chosen-place generator divided by its conjugate. -/
private noncomputable abbrev piMGeneratorDivStar : unitary (𝔸f D.E) :=
  divStar (NumberFields.generatorIdele D.piM D.piM_ne_zero D.piM_not_mem_star_of_mem)

/-- The standard chosen-place generator supplies the first scale of a lift pair. -/
private lemma isScalingAtM_piM_one (X X'' : Type) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.piMGeneratorDivStar.val
      (1 : PairIndex X X'' → 𝔸f D.E) :=
  (IsScalingAtM.one_and_lastScaling_of_generatorIdele (N := D.N)
    D.piM D.piM_ne_zero D.piM_not_mem_star_of_mem (fun _ hw ↦ D.not_isChosen_of_N_mem hw) X X'').1

/-- The standard chosen-place generator supplies the last scale of a lift pair. -/
private lemma isScalingAtM_piM_lastScaling (X X'' : Type) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.piMGeneratorDivStar.val
      (ThetaLift.Seesaw.lastScaling X X'' D.piMGeneratorDivStar.val) :=
  (IsScalingAtM.one_and_lastScaling_of_generatorIdele (N := D.N)
    D.piM D.piM_ne_zero D.piM_not_mem_star_of_mem (fun _ hw ↦ D.not_isChosen_of_N_mem hw) X X'').2

/-- The ideal of `π_N` defines a split level at the standard prime `N`. -/
lemma isSplitLevel_piNPlaces : IsSplitLevel D.piNPlaces D.N :=
  isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp)
    D.N_modEq_one_conductor D.piN_mul_star

/-- The principal idele of `π_N` is squarefree at its split level. -/
lemma isSplitSquarefree_piN_principalIdele :
    IsSplitSquarefree D.piNPlaces (D.N : D.E) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) :=
  Seesaw.isSplitSquarefree_principalIdeleOfNormEq
    D.N_modEq_one_conductor D.piN_mul_star

/-- Evaluate the scale of the splitting at the adapted point, with scaling `1` for
`i < ϱ` and `lastScaling` for `i = ϱ`. The value is zero for `i > ϱ`. -/
noncomputable def evaluatedDatumScale (i : ℕ) : ℂ :=
  pairComponent i D.ϱ
    (fun hi ↦ (D.middlePairData i hi).evaluationScale (D.middlePairPoint i hi)
      D.isSplitSquarefree_piN_principalIdele (D.isScalingAtM_piM_one _ _))
    (fun hl ↦ (D.lastPairData i hl).evaluationScale (D.lastPairPoint i hl)
      D.isSplitSquarefree_piN_principalIdele (D.isScalingAtM_piM_lastScaling _ _))

/-- The change of the standard lattice scale over one pair of adjacent lifts. -/
private lemma flipScale_mul_latticeScale_pair {i : ℕ} (hi : i ≤ D.ϱ) :
    (flipScale D.E : 𝔸f D.E) * D.latticeScale (2 * i) =
      star (normNegOne (E := D.E) : 𝔸f D.E) * D.piMGeneratorDivStar.val * D.latticeScale (2 * i + 2) := by
  rw [D.latticeScale_two_mul hi, Submonoid.coe_mul, ← mul_assoc,
    piMGeneratorDivStar, NumberFields.divideByStarGeneratorIdele, flipScale_mul_divStar_div_star]

/-- The terminal standard lattice has scale one. -/
private lemma latticeScale_final_eq_one : D.latticeScale (2 * D.ϱ + 2) = 1 := by
  simp [latticeScale, D.m_eq_two_mul_varrho_add_two]

end AdmissibleData

namespace AdmissibleData

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain

variable {P : Parameters} (D : AdmissibleData P)

/-- The standard square residue matrix count is `absNorm (π_M) ^ (n_m ^ 2)`. -/
lemma residueMatrixCardBound_eq_pow_absNorm :
    residueMatrixCardBound D.M D.f (D.n D.m) = absNorm (span {D.piM}) ^ (D.n D.m) ^ 2 := by
  rw [residueMatrixCardBound, absNorm_span_singleton_eq_primeProd_pow D.piM_ne_zero
    D.levelPrime_modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective) D.levelPrime_injective, ← pow_mul, AdmissibleData.LevelPrimes.M]

/-- The three residue-matrix counts of a pair divide the fourth power of the
square count at the final column rank. -/
private lemma matrixCounts_pair_dvd_standard {i : ℕ} (hi : i ≤ D.ϱ) :
    absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
      absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)) *
      Nat.card (PairIndex (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2)) × D.X (2 * i + 1) →
        Ô D.E ⧸ span {algebraMap (𝓞 D.E) (Ô D.E) D.piM}) ∣
      (absNorm (span {D.piM}) ^ (D.n D.m) ^ 2) ^ 4 := by
  have h_last : 2 * i + 2 ≤ D.m := by
    rw [D.m_eq_two_mul_varrho_add_two]
    omega
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ D.n D.m := by
    simpa only [AdmissibleData.Y, D.n_apply, Nat.zero_mul, Nat.add_zero] using
      (DiscreteSeries.card_rowStageIndex_le (t := D.t) D.k_pos D.two_le_m D.m_even
        (hj.trans h_last))
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ D.n D.m :=
    (D.card_X _).trans_le (D.n_mono (hj.trans h_last))
  exact matrixCounts_pair_dvd_fourth_power
    (I₀ := D.Y (2 * i)) (I₁ := D.Y (2 * i + 1)) (I₂ := D.Y (2 * i + 2))
    (X₀ := D.InitIndex (2 * i)) (X₁ := D.X (2 * i + 1)) (X₂ := D.InitIndex (2 * i + 2))
    D.piM D.piM_ne_zero (D.n D.m)
    (hY _ (by omega)) (hY _ (by omega)) (hY _ le_rfl)
    (hX _ (by omega)) (hX _ (by omega)) (hX _ le_rfl)

noncomputable section

open Function MulAction

variable {D}

/-! ### The tensor `φ_ξ` -/

/-- At a twist with `Q = ∅`, the principal level of `π_M` lies in the chosen-place level. -/
lemma principalLevel_piM_le_twistLevel_of_empty_support (D : AdmissibleData P)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (i : ℕ) (hQ : ϑ.Q = ∅) :
    principalLevel (D.Y i) D.piM ≤ seesawLevelY ϑ i := by
  intro g hg
  have h_twistPlaces : Set.range (D.levelPlaces ϑ).twistPlace = (ϑ.Q : Set _) :=
    Subtype.range_coe
  refine (D.levelPlaces ϑ).levelOf_chosen_inf_trivialOn_twist_le
    ⟨principalLevel_le_levelOf_of_dvd (w := (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime))
      (fun ⟨_, _, hw, _⟩ ↦ hw) dvd_rfl hg, ?_⟩
  simp [h_twistPlaces, hQ]

/-- The product of the fourth-power residue denominators is `B ^ (2 * m)`. -/
lemma residueMatrixCardBound_fourth_pow_eq (D : AdmissibleData P) :
    ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ 4) ^ (D.ϱ + 1) =
      (residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.m) := by
  rw [← pow_mul, D.m_eq_two_mul_varrho_add_two]
  ring

end

end AdmissibleData

section SeesawTheorem

open MeasureTheory Function Finset MulAction
open scoped ProbabilityTheory

namespace AdmissibleData
open Seesaw Space TensorChain

section Unfolding

variable {P : Parameters} {D : AdmissibleData P}

section StandardStageSupport

open scoped Pointwise

open UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Grading stdLattice Rows Prod Modulus

/-- If the lattice of `x` splits at `w ∣ π_N`, conjugating the scaling by `x`
gives a point of the standard twist level. -/
private lemma conj_inclXFin_scalingGenerator_mem_levelOf_of_latticeSplitsAt
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1)
    (w : D.piNPlaces) {x : Gf D.E (D.Y k)}
    (h_split : (D.gradingY k hk).LatticeSplitsAt w.val x) :
    x⁻¹ * ((D.gradingY k hk).inclXFin
      (scalarFin (D.X k) (D.scalingGenerator w)) * x) ∈
      seesawLevelY ϑ k := by
  obtain ⟨hz_int, hz_off⟩ := D.isScalingAt_scalingGenerator w
  have hw_ne : star w.val ≠ w.val := fun h ↦
    D.isSplitLevel_piNPlaces.star_notMem w.val w.property (h.symm ▸ w.property)
  have hw_off : w.val ∉ (Set.range (D.levelPlaces ϑ).placeAt).conjClosure :=
    D.isSplitLevel_piNPlaces.notMem_conjClosure_chosen_twist w.property
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ (by
        rintro _ ⟨⟨i, u, _, hu⟩, rfl⟩
        rw [Parameters.q_eq_of_modEq_one (D.levelPrime_modEq_one i) hu]
        exact D.nat_lt_of_hasLogBound) (dvd_mul_left ..)
  exact maxCompactAt_le_levelOf hw_off (h_split.conj_scalarFin_mem hw_ne hz_int hz_off)

/-- At the standard split level, the diagonal scalar at a prime above the level
acts trivially on both adjacent arrows of the theta kernel. -/
private lemma liftKernel_diagonal_scalingGenerator_eq_one
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (w : D.piNPlaces) (l : ℕ) :
    (D.liftKernel ϑ l).ω (scalarFin (D.X l) (D.scalingGenerator w),
      scalarFin (D.X (l + 1)) (D.scalingGenerator w)) = 1 := by
  have h_level := D.isSplitLevel_piNPlaces
  have h_split : w.val.IsSplit :=
    (ne_of_mem_of_not_mem w.property (h_level.star_notMem _ w.property)).symm
  have hwN := h_level.natCast_level_mem w.val w.property
  obtain ⟨hw_off, hstar_off⟩ := D.not_isChosen_of_N_mem hwN
  have h_unram (l : ℕ) (n : Type) [Fintype n] :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (l + 1)) n).baseChange.finPart w.val :=
    ThetaLift.charUnramifiedAt_rankTwist_of_natCast_mem (ϑ.pow (l + 1))
      (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow (l + 1)) (l + 1))
      n (dvd_mul_left ..) hwN
      (D.chiMLocal_eq_one_of_not_isChosen hw_off) (D.chiMLocal_eq_one_of_not_isChosen hstar_off)
  rw [liftKernel_ω]
  let localUnit := localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1
  exact ThetaLift.Seesaw.pairWeilFinite_diagonal_scalarFin_eq_one h_split
    (h_unram l (D.X l)) (h_unram l (D.X (l + 1)))
    (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X l) w.val localUnit)
    (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X (l + 1)) w.val localUnit)

/-- The sum of the cyclic scalar action at a level prime vanishes on a ramified source form. -/
private lemma sum_centralRep_scalingGenerator_apply_eq_zero_of_ramified
    (φ : D.SourceForm) (hφ : φ ∈ D.RamifiedSourceForm) (w : D.piNPlaces) :
    (∑ i ∈ Finset.range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
  (Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ) w

end StandardStageSupport

/-! ### From local support to iterated unfolding -/

section TwistIdele

open Rows Gf Seesaw IsTopologicalGroup Finset UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum Modulus

variable (ϑ : ClassField.TameChar D.E (D.M * D.N))

/-- An idele that generates the ideal `Q`: the generator of `π_M Q` divided by that of `π_M`. -/
noncomputable abbrev twistIdele : (𝔸f D.E)ˣ :=
  LevelPlaces.generatorDivChosen (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ.Q
    (D.levelPlaces ϑ).apart D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h)

open scoped Classical in
/-- The quotient has order one on the conductor and zero outside it. -/
lemma valued_twistIdele (w : FinPlace D.E) :
    Valued.v ((twistIdele ϑ).val w) = if w ∈ ϑ.Q then WithZero.exp (-1) else 1 :=
  LevelPlaces.valued_generatorDivChosen (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ.Q
    (D.levelPlaces ϑ).apart D.piM_ne_zero D.range_chosenPlace D.intValuation_piM
    (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) w

end TwistIdele

open scoped Pointwise in
open UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum Grading stdLattice Rows Prod Modulus in
/-- A nonzero constant term puts the rescaled projection of the source lattice inside
the next string lattice: `(q̄ / shift) • sh Λ⁺ ⊆ Λ'⁻`. -/
lemma smul_map_stringMapFin_latticePlus_le_of_standardConstTerm_ne_zero
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    {g : UnitaryGroups.G D.E (D.signsY k)} {z : UnitaryGroups.G D.E (D.signsY (k + 1))}
    {r : Gf D.E (D.Y k)} {r' : Gf D.E (D.Y (k + 1))}
    (h_ne : (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
      (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k) g z ≠ 0)
    (hr : r ∈ (D.gradingY k).besselFin)
    (h_graded : (D.gradingY k).IsGraded ((D.spaceY k).lattice (r * g.2)))
    (hr' : r' ∈ (D.gradingY (k + 1) hk).besselFin)
    (h_graded' : (D.gradingY (k + 1) hk).IsGraded ((D.spaceY (k + 1)).lattice (r' * z.2))) :
    (star (twistIdele ϑ) /
      (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero D.piM_not_mem_star_of_mem WeilData.α)).val •
      ((D.gradingY k).latticePlus (r * g.2)).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) ≤
      (D.gradingY (k + 1) hk).latticeMinus (r' * z.2) := by
  dsimp only [twistIdele, LevelPlaces.generatorDivChosen]
  rw [NumberFields.divideByStarGeneratorIdele, star_div, div_div_div_cancel_right]
  exact smul_map_stringMapFin_latticePlus_le h_ne (D.twistModulus ϑ 1).generator
    (fun _ ↦ finHeisenbergOp_generator_smul_pointDatumY ϑ k) hr h_graded hr' h_graded'

/-- The twist idele has valuation `1` at the level places and their conjugates. -/
lemma valued_twistIdele_eq_one_at_piNPlaces
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (w : FinPlace D.E)
    (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) : Valued.v ((twistIdele ϑ).val w) = 1 := by
  have h_notQ := ϑ.notMem_Q_of_natCast_mem (dvd_mul_left D.N D.M)
    ((D.isSplitLevel_piNPlaces.natCast_mem_iff w).2 hw)
  rw [valued_twistIdele, ite_eq_right h_notQ]


open scoped Pointwise in
open UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum Grading stdLattice Rows Prod Modulus in
/-- A split lattice at a specified place of `π_N` kills the unfolded stage of a ramified form. -/
theorem unfoldStage_eq_zero_of_standard_split_lattice (t : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (φ : D.SourceForm) (ξ : ∀ j, GInf D.E (D.signsY j)) (y : ∀ j, Gf D.E (D.Y j))
    (hφ : φ ∈ D.RamifiedSourceForm) (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    (h_odd : Odd (2 * D.ϱ + 1 - k - 1))
    {z : UnitaryGroups.G D.E (D.signsY (k + 1))}
    {r' : Gf D.E (D.Y (k + 1))} (hr' : r' ∈ (D.gradingY (k + 1) hk).besselFin)
    (w : D.piNPlaces) (h_split : (D.gradingY (k + 1) hk).LatticeSplitsAt w.val (r' * z.2)) :
    unfoldStage ϑ t φ ξ y k (Nat.le_of_succ_le hk) (D.gradingY (k + 1) hk) z = 0 := by
  obtain ⟨a, x⟩ := z
  obtain ⟨j, rfl⟩ : Odd k := by
    have h_parity := Nat.odd_iff.1 h_odd
    rw [Nat.odd_iff]
    omega
  let y' := update y (2 * j + 1 + 1) (r' * x)
  let ξ' := update ξ (2 * j + 1 + 1) a
  obtain ⟨l', hl'⟩ := exists_evenStageSourceCoefficient t ξ' (j + 1) hk
  exact unfoldBesselStageFromForm_eq_zero_of_latticeSplitsAt
    (fun i hi ↦ D.gradingY i hi) (fun i ↦ D.chainChar ϑ (i + 1)) (datumY ϑ)
    t φ ξ y (D.liftKernel ϑ) (evaluatedDatum ϑ) hk a x r' hr' w.val (D.scalingGenerator w)
    (seesawLevelY ϑ (2 * j + 1 + 1))
    (liftKernel_diagonal_scalingGenerator_eq_one ϑ w)
    (conj_inclXFin_scalingGenerator_mem_levelOf_of_latticeSplitsAt ϑ _ hk w)
    (fun h ↦ map_evaluatedDatum_of_conj_mem ϑ y' j hk (by simpa only [y', update_self] using h))
    D.cast_N_sub_one_ne_zero (D.centralRep_scalingGenerator_pow_eq_one w)
    (sum_centralRep_scalingGenerator_apply_eq_zero_of_ramified φ hφ w)
    ⟨l', hl' ϑ φ y'⟩ h_split

end Unfolding

end AdmissibleData

/-! ## Standard data -/

namespace AdmissibleData

open Seesaw Space TensorChain

/-- The two evaluated lifts at pair `i` give an admissible combination of translations.
The allowed denominator is `ϑ.normQ` and the bound is the fourth power of the
residue matrix count. -/
theorem isAdmissibleCombination_evaluatedDatum {P : Parameters} {D : AdmissibleData P} (i : ℕ) (hi : i ≤ D.ϱ) :
    ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
  let β : Ô D.E := algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) D.piM
  have h_eval : IsAdmissibleEval D.N D.piNPlaces β (D.doubleLiftEvalY i)
      (selfOrConj β) (D.evaluatedDatumScale i) := by
    rw [doubleLiftEvalY, evaluatedDatumScale]
    apply isAdmissibleEval_pairComponent
      (V₀ := D.spaceY (2 * i)) (V₁ := D.spaceY (2 * i + 1)) (V₂ := D.spaceY (2 * i + 2))
      (n := D.N) (X₀ := D.InitIndex (2 * i)) (X₁ := D.X (2 * i + 1)) (X₂ := D.InitIndex (2 * i + 2))
      D.piNPlaces β (selfOrConj β) hi
    all_goals
      intro h
      apply isAdmissibleEval_finEval (u := D.latticeScale (2 * i))
        (hP := D.isSplitLevel_piNPlaces) (hπ := D.isSplitSquarefree_piN_principalIdele)
        (hL := D.spansLattice_gradingY (2 * i + 1) _)
    · exact D.middlePairPoint_isAdapted i h
    · apply liftsNeighbours_middleDoubleLift (h_scale := D.flipScale_mul_latticeScale_pair hi) <;>
        apply D.spansLattice_gradingY
    · apply matchesDenominators_middleDoubleLift
    · exact D.lastPairPoint_isAdapted i h
    · subst i
      have h_std : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
        rw [← D.m_eq_two_mul_varrho_add_two]
        exact D.isStd_spaceY_last
      have h_scale := D.flipScale_mul_latticeScale_pair (i := D.ϱ) le_rfl
      simp only [D.latticeScale_final_eq_one, OneMemClass.coe_one, mul_one] at h_scale
      apply liftsNeighbours_lastDoubleLift (hπ := rfl) (h_scale := h_scale)
      exact D.spansLattice_gradingY (2 * D.ϱ) _
    · apply matchesDenominators_lastDoubleLift
        (hδ := NumberFields.valuation_star_mul_divStar_generatorIdele D.piM D.piM_ne_zero
          D.piM_not_mem_star_of_mem)
  intro ϑ y hy
  have h_coprime : D.N.Coprime ϑ.normQ := ϑ.coprime.coprime_mul_left
  have h_norm := D.residueMatrixCardBound_eq_pow_absNorm.symm
  have hq := D.prod_twistPlace_q_eq_normQ ϑ
  have h_admissible (k : ℕ) :=
    ThetaLift.isAdmissibleCombination_liftWeilFin_inclusionPointDatum
      (D.spaceY k) (D.spaceY (k + 1)) (D.levelPlaces ϑ) Function.Embedding.inl
      (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
        (ϑ.pow (k + 1)) (k + 1))
      D.piM_mem_prod_chosenPlace_asIdeal (p := ϑ.Q = ∅)
      (x := y k) (y := y (k + 1)) (fun hQ ↦ by simp [hq, hQ])
      (by simpa only [hq] using hy k) (by simpa only [hq] using hy (k + 1))
  have h_pair := isAdmissibleCombination_eval_arrowProduct
    (V₀ := D.spaceY (2 * i)) (V₁ := D.spaceY (2 * i + 1)) (V₂ := D.spaceY (2 * i + 2))
    (X₀ := D.InitIndex (2 * i)) (X₁ := D.X (2 * i + 1)) (X₂ := D.InitIndex (2 * i + 2))
    (β := algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) D.piM)
    (D.doubleLiftEvalY i) h_eval h_coprime
    (by simpa only [hq, coe_algebraMap_Ô, pointDatumY, AdmissibleData.chainChar, ThetaLift.chainChar]
      using h_admissible (2 * i))
    (by simpa only [hq, coe_algebraMap_Ô, pointDatumY, AdmissibleData.chainChar, ThetaLift.chainChar]
      using h_admissible (2 * i + 1))
    (D.matrixCounts_pair_dvd_standard hi)
  simpa only [evaluatedDatum, evaluatedPairDatum, h_norm] using! h_pair

end AdmissibleData

end SeesawTheorem

end
