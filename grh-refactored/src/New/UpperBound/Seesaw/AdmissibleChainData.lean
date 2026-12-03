module

public import AutomorphicTheory.ThetaLift.EdgePairs.PairDenominators
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluatedTensors
public import AutomorphicTheory.ThetaLift.Weil.LevelCutAdmissibility

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import New.ThetaLift.UpperRow.FlipScaleOfData
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumLattice
public import AutomorphicTheory.ThetaFunction.SpaceTheta.StandardDataStability
public import AutomorphicTheory.ThetaLift.EdgePairs.AdmissibleEvaluation
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourVacuum
public import New.ThetaLift.LowerRow.RowChain
public import New.UpperBound.ChainCoefficientBounds
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import New.UpperBound.Seesaw.WeightedLevelClasses

/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`ThetaLift.Seesaw.isAdmissibleCombination_gluedScaledVacuumTensor`). Taking the weighted sum over the
outer variables gives the jointly invariant tensor `New.Data.seesawDatum`, with controlled
denominators and size (`New.Data.gluedVacuumScale_seesawDatum_spec`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for the unfolding and the references. Here the
pairwise reconstruction gives a separate integrality estimate away from the conductor.
The only finite denominator in the coefficient estimate is a power of the residue matrix bound.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : Data P)


variable {X X'' : Type}

/-- The scaling of a pair of edges other than the last: the factors `1` on all rows
`PairIndex X X''` form a scaling for `β = D.piM` and `δ = divStar D.chosenIdele`
(see `IsScalingAtM.of_one_on_source`). -/
lemma isScalingAtM_one :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (divStar D.chosenIdele).val
      (1 : PairIndex X X'' → 𝔸f D.E) :=
  IsScalingAtM.of_one_on_source
    (N := D.N) (β := algebraMap (𝓞 D.E) (Ô D.E) D.piM) (δ := divStar D.chosenIdele)
    (fun _ ↦ D.chosenRatio_apply_of_N_mem) (fun _ ↦ D.v_piM_eq_one_of_N_mem)
    (mem_Ô.2 fun w ↦ (D.v_star_piM_mul_chosenRatio w).trans_le
      (mem_Ô.1 (SetLike.coe_mem (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) w)) (fun _ ↦ .inl rfl) fun _ ↦ rfl

/-- The scaling of the last pair of edges: the factors `lastScaling`, equal to `δ` at the last row
and to `1` elsewhere, form a scaling for `β = D.piM` and `δ = divStar D.chosenIdele`. -/
lemma isScalingAtM_lastScaling :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (divStar D.chosenIdele).val
      (lastScaling X X'' (divStar D.chosenIdele).val) := by
  refine IsScalingAtM.of_one_on_source
    (N := D.N) (β := algebraMap (𝓞 D.E) (Ô D.E) D.piM) (δ := divStar D.chosenIdele)
    (fun _ ↦ D.chosenRatio_apply_of_N_mem) (fun _ ↦ D.v_piM_eq_one_of_N_mem)
    (mem_Ô.2 fun w ↦ (D.v_star_piM_mul_chosenRatio w).trans_le
      (mem_Ô.1 (SetLike.coe_mem (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) w)) ?_ fun a ↦ by simp [lastScaling]
  rintro (a | b | c) <;> simp [lastScaling]

/-- Evaluate the scale of the splitting at the adapted point, with scaling `1` for
`i < ϱ` and `lastScaling` for `i = ϱ`. The value is zero for `i > ϱ`. -/
noncomputable def evaluatedDatumScale (i : ℕ) : ℂ :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).evaluationScale (D.middlePairPoint i hi)
      D.isSplitSquarefree_piNIdele D.isScalingAtM_one
  else if hl : D.ϱ = i then
    (D.lastPairData i hl).evaluationScale (D.lastPairPoint i hl)
      D.isSplitSquarefree_piNIdele D.isScalingAtM_lastScaling
  else 0

/-- The chain of hermitian spaces `Y j = D.spaceY j` ends at `j = D.m = 2 ϱ + 2`, where `ϱ = D.ϱ`.
For `i ≤ ϱ`, `D.doubleLiftEvalY i` is the map, attached to the arrows
`Y (2 i) → Y (2 i + 1) → Y (2 i + 2)`, from data on `Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))` to
tensors of finite data on `Hom(X (2 i), X (2 i + 1))` and `Hom(X (2 i + 1), X (2 i + 2))`, for the
standard definite spaces with basis `X j = D.X j`. Let `β = D.piM` and `C = D.evaluatedDatumScale i`. For every `n` prime to the prime `D.N`, this map sends the translate of the vacuum by a matrix
that is integral away from `n` after multiplication by `β` on the rows of `Y (2 i)` and by `β̄` on
those of `Y (2 i + 2)` to a finite combination of the vectors
`C • gluedTranslate D.N D.piNPlaces (t₁, t₂)` with `β̄ t₁`, `β̄ t₂` integral away from `n`. The
coefficients are integral away from `n` after multiplication by the number of integral matrices
modulo `β` of shape `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)`, and the absolute sum of their images
under any automorphism of `ℂ` is at most `1`. Here `gluedTranslate` is the sum, over vectors with
simple poles at the places `D.piNPlaces` dividing `π = D.piN` (where `π π̄ = D.N`), of translates of
the tensor of the two vacua moved by `t₁` and `t₂`. -/
lemma isAdmissibleEval_doubleLiftEvalY (i : ℕ) (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piNPlaces (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (D.doubleLiftEvalY i)
      (selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) (D.evaluatedDatumScale i) := by
  -- Apply `isAdmissibleEval_finEval` to the middle pair (`i < ϱ`) or the last pair (`i = ϱ`).
  have h_scale : (flipScale D.E : 𝔸f D.E) * D.latticeScale (2 * i) =
      star (normNegOne (E := D.E) : 𝔸f D.E) * (divStar D.chosenIdele).val * D.latticeScale (2 * i + 2) := by
    rw [D.latticeScale_two_mul hi, Submonoid.coe_mul, ← mul_assoc, D.flipScale_mul_divStar_ideleA]
  rcases lt_or_eq_of_le hi with h_middle | rfl
  · rw [D.doubleLiftEvalY_of_lt i h_middle, evaluatedDatumScale, dite_eq_left h_middle]
    apply isAdmissibleEval_finEval (hP := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star)) (hκ := D.isScalingAtM_one)
      (hπ := D.isSplitSquarefree_piNIdele) (hL := D.spansLattice_gradingY (2 * i + 1) _)
    · exact DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _
    · apply liftsNeighbours_middleDoubleLift (h_scale := h_scale) <;> apply D.spansLattice_gradingY
    · apply matchesDenominators_middleDoubleLift
  · -- The last space is standard (an instance argument of `liftsNeighbours_lastDoubleLift`), and
    -- its factor `latticeScale` is `1`.
    rw [D.doubleLiftEvalY_of_eq D.ϱ rfl, evaluatedDatumScale,
      dite_eq_right (lt_irrefl D.ϱ), dite_eq_left rfl]
    have h_std : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← D.m_eq_two_mul_varrho_add_two]
      exact D.isStd_spaceY_last
    have h_one : D.latticeScale (2 * D.ϱ + 2) = 1 := by
      simp [latticeScale, D.m_eq_two_mul_varrho_add_two]
    rw [h_one, OneMemClass.coe_one, mul_one] at h_scale
    apply isAdmissibleEval_finEval (hP := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star))
      (hκ := D.isScalingAtM_lastScaling) (hπ := D.isSplitSquarefree_piNIdele)
      (hL := D.spansLattice_gradingY (2 * D.ϱ + 1) _)
    · exact DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _
    · -- `D.piNIdele` is by definition the principal idele of `π`.
      apply liftsNeighbours_lastDoubleLift (hπ := rfl) (h_scale := h_scale)
      exact D.spansLattice_gradingY (2 * D.ϱ) _
    · apply matchesDenominators_lastDoubleLift (hδ := D.v_star_piM_mul_chosenRatio)

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain

variable {P : Parameters} (D : Data P)

/-- For `i ≤ ϱ`, the datum `evaluatedDatum ϑ y i` is a finite combination of
`D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces (t₁, t₂)` when the points
`y k` are integral away from `q = ϑ.normQ`, the product of the norms of places in `ϑ.Q`.
The map `D.doubleLiftEvalY i` takes the product of the moved data for
`Y (2 i) → Y (2 i + 1) → Y (2 i + 2)` to this datum.

The matrices `t₁` and `t₂` are indexed by the bases of the definite spaces and have
denominator `star D.piM` away from `q`. The sum `gluedTranslate` uses the tensor of the two
translated vacua and the simple poles at the places `D.piNPlaces` above `D.N`.
Multiplying each coefficient by `D.residueMatrixCardBound ^ 4` makes it integral away
from `q`. If `ϑ.Q = ∅`, the sum of absolute values of the coefficients after any
automorphism of `ℂ` is at most `1`. -/
lemma evaluatedDatumScale_spec {i : ℕ} (hi : i ≤ D.ϱ) :
    ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ (D.residueMatrixCardBound ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
  -- The product of the two data is a combination of translates `V.finHeisenbergOp z V.vacElem` of
  -- the vacuum of `V = Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))`, and the evaluation takes each
  -- of these to a combination of the vectors `C • gluedTranslate …`. Substitute the latter.
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  let V := (D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))
  have h_eval : IsAdmissibleEval D.N D.piNPlaces β (D.doubleLiftEvalY i) (selfOrConj β) (D.evaluatedDatumScale i) :=
    D.isAdmissibleEval_doubleLiftEvalY i hi
  intro ϑ y hy
  have h_coprime : D.N.Coprime ϑ.normQ := ϑ.coprime.coprime_mul_left
  have h_join := isAdmissibleCombination_arrowProduct (β := β)
    (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (2 * i))
    (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (2 * i + 1))
  rw [abs_one, mul_one] at h_join
  have h_product :
      IsAdmissibleCombination (fun z ↦ D.doubleLiftEvalY i (V.finHeisenbergOp z V.vacElem))
        (weightedTranslations ϑ.normQ
          fun r : (D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1) ↦ selfOrConj β r.1) ϑ.normQ
        (absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
          absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)))
        (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
    exact h_join.map (D.doubleLiftEvalY i)
  have h_last : 2 * i + 2 ≤ D.m := by
    rw [D.m_eq_two_mul_varrho_add_two]
    omega
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ D.n D.m :=
    D.card_Y_le (hj.trans h_last)
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ D.n D.m :=
    (D.card_X _).trans_le (D.n_mono (hj.trans h_last))
  have h_div := matrixCounts_pair_dvd_fourth_power
    (I₀ := D.Y (2 * i)) (I₁ := D.Y (2 * i + 1)) (I₂ := D.Y (2 * i + 2))
    (X₀ := D.InitIndex (2 * i)) (X₁ := D.X (2 * i + 1)) (X₂ := D.InitIndex (2 * i + 2))
    D.piM D.piM_ne_zero (D.n D.m)
    (hY _ (by omega)) (hY _ (by omega)) (hY _ le_rfl)
    (hX _ (by omega)) (hX _ (by omega)) (hX _ le_rfl)
  have h_norm : absNorm (span {D.piM}) ^ (D.n D.m) ^ 2 = D.residueMatrixCardBound := by
    rw [residueMatrixCardBound, absNorm_piM, ← pow_mul]
  rw [h_norm] at h_div
  exact h_product.bind _ 1 (h_eval ϑ.normQ (ϑ.Q = ∅) h_coprime) h_div fun _ ↦ by simp

/-- The product of the evaluation scales divided by the two integral-vacuum normalizations
at each pair. -/
noncomputable def gluedVacuumScale : ℂ :=
  gluedScaledVacuumScale (fun j ↦ stdSpace D.E (D.X j))
    (P.vacuumScale D.towerExp) D.evaluatedDatumScale (D.ϱ + 1)


noncomputable section

open Function MulAction

variable {D}

/-! ### The tensor `φ_ξ` -/

/-- The weighted sum of the evaluated tensors for the upper chain is a combination of translated
vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q`
be its modulus, a finite set of finite places, and `q = ϑ.normQ` the product of their norms. Let
`m = 2 ϱ + 2` be the number of lifts and `B = D.residueMatrixCardBound = D.M ^ (D.f * D.n D.m ^ 2)`,
with `D.M` the principal level and `D.n D.m` the rank of `X_m`. An element `x` of `Translations` is
a tuple of finite adelic matrices, one for each lift, and `D.gluedVacuum x` is the tensor of the
integral vacuum data translated by `x`. Then `φ_ξ` is a finite sum `∑ r x • C • D.gluedVacuum x`,
with coefficients `r x`, over `x` in `admissibleTranslations q`. Each `B ^ (2 m) * r x` is integral
at the primes not dividing `q`. If `ϑ.Q = ∅`, then `∑ ‖σ (r x)‖ ≤ B ^ (2 ϱ + 2)` for every
automorphism `σ` of `ℂ`. -/
lemma gluedVacuumScale_seesawDatum_spec (D : Data P) (ϑ : D.TameChar)
    (points : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸ levelY ϑ i))
    (μ : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℕ)
    (hIntegral : ∀ i hi (x : Gf D.E (D.Y i)), ↑x ∈ points i hi →
      x ∈ localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal})
    (hDivides : ∀ i hi (x : Gf D.E (D.Y i)), ↑x ∈ points i hi →
      μ i hi x ∣ ϑ.normQ ^ Seesaw.divisorPowerExponent (μ i hi x)) :
    let C := D.gluedVacuumScale
    IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • D.gluedVacuum x)
        (admissibleTranslations ϑ.normQ)
        ϑ.normQ (D.residueMatrixCardBound ^ (2 * D.m)) (ϑ.Q = ∅) (D.residueMatrixCardBound ^ (2 * D.ϱ + 2))
      (ThetaLift.Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (levelY ϑ)
        (evaluatedDatum ϑ) (D.ϱ + 1) points μ) := by
  let C := D.gluedVacuumScale
  let evaluate := ThetaLift.Seesaw.evaluatedTensorAtLevelClasses (fun j ↦ stdSpace D.E (D.X j))
    (levelY ϑ) (evaluatedDatum ϑ) (D.ϱ + 1)
  have h_eval := ThetaLift.Seesaw.evaluatedTensorAtLevelClasses_mk
    (fun j ↦ stdSpace D.E (D.X j)) (levelY ϑ) (evaluatedDatum ϑ)
    (evaluatedDatum_eq_of_mk_eq ϑ) (D.ϱ + 1)
  let glue (i : ℕ) : Module.End ℂ
      ((D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart) :=
    doubleLiftGluing (D.InitIndex (2 * i)) (D.X (2 * i + 1)) D.piNPlaces D.N
      (D.InitIndex (2 * i + 2))
  have h_den : (D.residueMatrixCardBound ^ 4) ^ (D.ϱ + 1) = D.residueMatrixCardBound ^ (2 * D.m) := by
    rw [← pow_mul, D.m_eq_two_mul_varrho_add_two]
    ring
  have h_vacuum (t : D.Translations) :
      gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j)) glue
        (P.vacuumScale D.towerExp) (D.ϱ + 1) t = D.gluedVacuum t := rfl
  have h_scale :
      gluedScaledVacuumScale (fun j ↦ stdSpace D.E (D.X j))
        (P.vacuumScale D.towerExp) D.evaluatedDatumScale (D.ϱ + 1) = D.gluedVacuumScale := rfl
  -- The evaluated tensors at integral points are such combinations with size `1`, and
  -- the weighted tensor sum is an admissible combination of these values.
  have h_value (y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
      IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • D.gluedVacuum x)
        (admissibleTranslations ϑ.normQ) ϑ.normQ (D.residueMatrixCardBound ^ (2 * D.m)) (ϑ.Q = ∅) 1
        (evaluate fun i : ℕ ↦ ⟦(y i).val⟧) := by
    let representatives := fun j ↦ (y j).val
    have h := isAdmissibleCombination_gluedScaledVacuumTensor
      (fun j ↦ stdSpace D.E (D.X j)) glue
      (P.vacuumScale D.towerExp) (P.vacuumScale_ne_zero D.towerExp) D.evaluatedDatumScale
      (D.ϱ + 1) (D.residueMatrixCardBound ^ 4) ϑ.normQ (ϑ.Q = ∅)
      (fun j ↦ translations (D.X (j + 1) × D.X j) ϑ.normQ (star (D.piM : 𝔸f D.E)))
      (evaluatedDatum ϑ representatives)
      (fun i hi ↦ by
        simpa only [gluedVacuumPair, glue, gluedTranslate] using
          D.evaluatedDatumScale_spec (Nat.le_of_lt_succ hi) ϑ representatives (fun j ↦ (y j).2))
    simpa only [evaluate, h_eval, h_den, h_vacuum, h_scale, admissibleTranslations] using h
  have hLevel (i : ℕ) (_ : i < 2 * D.ϱ + 2) (hQ : ϑ.Q = ∅) :
      principalLevel (D.Y i) D.piM ≤ levelY ϑ i := fun g hg ↦
    D.chosenLevel_inf_trivialOn_le ϑ ⟨D.principalLevel_le_chosenLevel dvd_rfl hg, by simp [hQ]⟩
  have h_cuts := isAdmissibleCombination_weightedLevelCuts (levelY ϑ) ϑ.Q D.piM D.piM_ne_zero
    (D.n D.m) (fun i hi ↦ D.card_Y_le (lt_m_of_le (Nat.le_of_lt_succ hi)).le)
    hLevel points μ hIntegral hDivides _ le_rfl evaluate
  have h_norm : absNorm (span {D.piM}) ^ (D.n D.m) ^ 2 = D.residueMatrixCardBound := by
    rw [residueMatrixCardBound, absNorm_piM, ← pow_mul]
  rw [h_norm] at h_cuts
  exact h_cuts.bind _ 1 (fun y _ ↦ h_value y) (one_mul _).dvd (by simp)

end

end New.Data
