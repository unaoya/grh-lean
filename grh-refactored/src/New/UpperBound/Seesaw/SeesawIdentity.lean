module

public import AutomorphicTheory.ThetaLift.Weil.Periods.FirstLiftPeriod
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitCuts
public import AutomorphicTheory.ThetaLift.Weil.Periods.GradedTestForms
public import AutomorphicTheory.ThetaLift.Weil.Periods.PairedBesselCoefficients
public import AutomorphicTheory.ThetaLift.Weil.Periods.TransposedLift
public import AutomorphicTheory.ThetaLift.Weil.Periods.UnfoldedCutPeriod
public import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization
public import AutomorphicTheory.ThetaLift.Weil.IteratedCutIntegrals
public import New.ThetaLift.LowerRow.RowChain
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import New.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.Weil.Periods.GradedLiftLevels
public import New.UpperBound.Seesaw.AdmissibleChainData
public import New.AutomorphicForm.PoincareMap
public import New.ThetaLift.UpperRow.FinalRestriction
public import New.UpperBound.Seesaw.UnfoldingStages

/-!
# The seesaw identity

We pair `Θ_ξ 𝒫 φ` with a form on `Y_m` and move the Bessel period up the lower chain, one lift at a
time. Each outer integral is a real integral times a weighted sum over the classes `Ω_j`. What
remains is the upper chain for the tensor `φ_ξ`, a multiple of which is the glued tensor of a chain
datum.

Notions from other files:
* `D.spaceY j`, `D.FormY j`: the space `Y_j` of the lower chain and the forms on its unitary group.
* `liftY ϑ j`, `compUpTo (liftY ϑ) j`: the theta lift from `Y_j` to `Y_(j+1)` with twist `ϑ`,
  normalised by the index of its level, and the composite of the first `j` lifts.
* `D.poincareAt g t`: the Poincaré map `𝒫` from forms on `X_0` to forms on `Y_0`.
* `Grading`, `unfoldStage`: a grading of a space, with its Bessel group `R`, and the function `𝒲`
  that is left after some steps of unfolding.
* `weightedCutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
  them.

In the notation of the comments the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist
`ϑ`. The map `Θ_ξ(j)` applies `compUpTo (liftY ϑ) j` to the underlying form, and
`J_ξ(Y_j) = levelY ϑ j`. A `ξ` by itself is the tuple of real parts of the outer variables.
The lattice stabiliser `stdLevel` is written `J°`, and the index
`stdLevelIndex J` is `[J° : J]`. A tame character `ϑ` is an automorphic character of `U(1)` of
weight `0` with a finite set `ϑ.Q` of places (its modulus) outside which its tame part is trivial;
it is a twist if the tame part is nontrivial at every place of `ϑ.Q`. The chosen places, those
dividing `D.piM`, are fixed by the data `D` and do not depend on `ϑ`.

## Relation to the literature

For ramified source forms φ and every tame character, the restricted definite chain of lifts of φ, with data
of controlled support and denominators, is a non-zero constant, free of φ and the twist, times the
indefinite chain of lifts of the Poincaré series of φ. The transfer of a Bessel or Fourier–Jacobi
period under one theta lift is known, locally and globally. Related work: B. Wang, Global theta
lifting and periods associated to nilpotent orbits, 2025; Gomez–Zhu, Local theta lifting of
generalized Whittaker models, 2014; Gan–Ichino, The Gross–Prasad conjecture and local theta
correspondence, 2016.

Each period in the seesaw unfolding is a constant times a finite sum over cosets of a small level,
weighted by reciprocals of stabiliser indices that divide powers of the norm of the twist's
conductor. So the coefficients of the definite chain get no new denominators away from the
conductor. Related work: Gross, Algebraic modular forms, 1999; Hsieh–Namikawa, Bessel periods and
non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang, Non-vanishing mod p of theta lifts
for (O(2n+1), Mp(4n)), 2022.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

/-! ## Finite evaluation at the standard adapted points -/

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- For `i < ϱ`, apply `middleDoubleLift` to the gradings of
`Y (2 i)`, `Y (2 i + 1)` and `Y (2 i + 2)`. -/
private def middlePairData (i : ℕ) (hi : i < D.ϱ) :=
  middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) (by grind)

/-- Apply `lastDoubleLift` to the final three gradings, with `π_N * conj π_N = N`. -/
private def lastPairData (i : ℕ) (hi : D.ϱ = i) :=
  lastDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1))
    (D.lastGrading (M := 2 * i + 2) (by rw [D.m_eq_two_mul_varrho_add_two, hi]))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) congr($D.piN_mul_star)
    (by grind)

/-- The adapted point of `middlePairData`, formed with the ambient order and the three definite basis orders. -/
private def middlePairPoint (i : ℕ) (hi : i < D.ϱ) :=
  (D.middlePairData i hi).evaluationPoint
    (pairAmbientCoordinateNumber
      ((DiscreteSeries.rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t i)
    (columnBasisCoordinateNumber (D.n (2 * i))) (columnBasisCoordinateNumber (D.n (2 * i + 1)))
    (columnBasisCoordinateNumber (D.n (2 * i + 2)))
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The adapted point of `lastPairData`, using the same orders and an empty extra plane index. -/
private def lastPairPoint (i : ℕ) (hi : D.ϱ = i) :=
  (D.lastPairData i hi).evaluationPoint
    (pairAmbientCoordinateNumber
      ((DiscreteSeries.rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t i)
    (columnBasisCoordinateNumber (D.n (2 * i))) (columnBasisCoordinateNumber (D.n (2 * i + 1)))
    (columnBasisCoordinateNumber (D.n (2 * i + 2)))
    ⟨Empty.elim, fun x ↦ x.elim⟩

/-- The finite evaluation from `Y_{2i}` through `Y_{2i+1}` to `Y_{2i+2}`.
It uses the adapted point of the middle pair for `i < D.ϱ`, that of the last pair for
`i = D.ϱ`, and the zero map for `D.ϱ < i`. -/
private def doubleLiftEvalY (i : ℕ) :
    𝒮 ((D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))) →ₗ[ℂ]
      TensorProduct ℂ ((stdSpace D.E (D.X (2 * i))).hom (stdSpace D.E (D.X (2 * i + 1)))).finitePart
        ((stdSpace D.E (D.X (2 * i + 1))).hom (stdSpace D.E (D.X (2 * i + 2)))).finitePart :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).finEval (D.middlePairPoint i hi)
  else if hi : D.ϱ = i then
    (D.lastPairData i hi).finEval (D.lastPairPoint i hi)
  else 0

/-- Before the last pair, evaluate at the adapted point of `middlePairData`. -/
private lemma doubleLiftEvalY_of_lt (i : ℕ) (hi : i < D.ϱ) :
    D.doubleLiftEvalY i = (D.middlePairData i hi).finEval (D.middlePairPoint i hi) :=
  dite_eq_left hi

/-- At the last pair, evaluate at the adapted point of `lastPairData`. -/
private lemma doubleLiftEvalY_of_eq (i : ℕ) (hi : D.ϱ = i) :
    D.doubleLiftEvalY i = (D.lastPairData i hi).finEval (D.lastPairPoint i hi) :=
  (dite_eq_right (not_lt_of_ge hi.le)).trans (dite_eq_left hi)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
private def evaluatedDatum (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ j, Gf D.E (D.Y j)) (i : ℕ) :=
  evaluatedPairDatum (D.doubleLiftEvalY i)
    (D.chainChar ϑ (2 * i + 1)) (D.chainChar ϑ (2 * i + 1 + 1))
    (y (2 * i), y (2 * i + 1), y (2 * i + 2))
    (pointDatumY ϑ (2 * i)) (pointDatumY ϑ (2 * i + 1))

end New.Data

namespace New.Data

open TensorProduct Seesaw Space Grading Prod

variable {P : Parameters} {D : Data P} (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ k : ℕ, Gf D.E (D.Y k))

set_option synthInstance.maxSize 512 in
/-- The action of `(1, u)` on the second tensor factor fixes `evaluatedDatum ϑ y i` if
`y (2 * i + 2)⁻¹ * z * y (2 * i + 2) ∈ levelY ϑ (2 * i + 2)`, where `z` is the image of
`u` in `U(Y_{2i+2})`. The conjugated point is integral and reduces to `1` at the chosen
places and those of `ϑ.Q`. The second factor uses the Weil action of
`D.liftKernel ϑ (2 * i + 1)` for the lift `X_{2i+1} → X_{2i+2}`. -/
private lemma map_evaluatedDatum_of_conj_mem (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ k : ℕ, Gf D.E (D.Y k)) (i : ℕ)
    (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) {u : Gf D.E (D.X (2 * i + 1 + 1))}
    (hu : (y (2 * i + 1 + 1))⁻¹ * ((D.gradingY (2 * i + 1 + 1) hi).inclXFin u * y (2 * i + 1 + 1)) ∈
      (levelOf (n := D.Y (2 * i + 1 + 1)) (D.levelPlaces ϑ).placeAt ⊥)) :
    TensorProduct.map .id ((D.liftKernel ϑ (2 * i + 1)).ω (1, u)) (evaluatedDatum ϑ y i) =
      evaluatedDatum ϑ y i := by
  let z := (D.gradingY (2 * i + 1 + 1) hi).inclXFin u
  unfold evaluatedDatum
  refine evaluatedPairDatum_map_right_of_conj_fixed (D.doubleLiftEvalY i)
    (D.chainChar ϑ (2 * i + 1)) (D.chainChar ϑ (2 * i + 1 + 1))
    (y (2 * i), y (2 * i + 1), y (2 * i + 1 + 1)) z u
    (pointDatumY ϑ (2 * i)) (pointDatumY ϑ (2 * i + 1))
    (liftWeilFin_pointDatumY ϑ (2 * i + 1) (one_mem _) hu)
    ?_
  intro Φ Φ'
  have h_middle : i < D.ϱ := by omega
  let R := D.middlePairData i h_middle
  let point := D.middlePairPoint i h_middle
  have h_adapted := R.evaluationPoint_isAdapted
    (pairAmbientCoordinateNumber
      ((DiscreteSeries.rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t i)
    (columnBasisCoordinateNumber (D.n (2 * i))) (columnBasisCoordinateNumber (D.n (2 * i + 1)))
    (columnBasisCoordinateNumber (D.n (2 * i + 2))) ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h_eval : D.doubleLiftEvalY i = R.finEval point := D.doubleLiftEvalY_of_lt i h_middle
  have h_embed : R.embX (1, u) = (1, u) := rfl
  simpa only [z, h_eval, MonoidHom.map_one, Prod.mk_one_one, Module.End.one_apply] using!
    R.finEval_arrowProduct_equivariant point h_adapted 1 (D.chainChar ϑ (2 * i + 1 + 1))
      (g := 1) (g' := 1) h_embed Φ Φ'

/-- If `y k` and `y' k` have the same class modulo `levelY ϑ k` for every `k`,
then `evaluatedDatum ϑ y' = evaluatedDatum ϑ y`. -/
private lemma evaluatedDatum_eq_of_mk_eq (y' : ∀ k : ℕ, Gf D.E (D.Y k))
    (hy : ∀ k, (y k : Gf D.E (D.Y k) ⧸ (levelOf (n := D.Y k) (D.levelPlaces ϑ).placeAt ⊥)) = y' k) :
    evaluatedDatum ϑ y' = evaluatedDatum ϑ y := by
  funext i
  unfold evaluatedDatum
  exact evaluatedPairDatum_eq_of_levelClasses (D.doubleLiftEvalY i)
    (D.chainChar ϑ (2 * i + 1)) (D.chainChar ϑ (2 * i + 1 + 1))
    (y (2 * i), y (2 * i + 1), y (2 * i + 2))
    (y' (2 * i), y' (2 * i + 1), y' (2 * i + 2))
    (pointDatumY ϑ (2 * i)) (pointDatumY ϑ (2 * i + 1))
    (hy (2 * i)) (hy (2 * i + 1)) (hy (2 * i + 2))
    (fun u v ↦ liftWeilFin_pointDatumY ϑ (2 * i) u.2 v.2)
    (fun v w ↦ liftWeilFin_pointDatumY ϑ (2 * i + 1) v.2 w.2)

end New.Data

/-! ## Evaluation of the standard unfolding -/

namespace New.Data

open scoped Pointwise

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Seesaw Space Grading stdLattice Rows Prod Modulus ProbabilityTheory TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

/-- The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and
`γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. -/
private noncomputable def unfoldStageOn :
    ∀ (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1), (D.gradingY k hk).besselGroup → ℂ :=
  unfoldBesselChainFromForm (m := 2 * D.ϱ + 1) (fun j hj ↦ D.gradingY j hj)
    (fun j ↦ D.chainChar ϑ (j + 1)) (datumY ϑ) t φ.1 (fun j ↦ (ξ j, y j))

/-- The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. -/
private noncomputable def unfoldStage (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} {s : ℕ} [Fintype X]
    [DecidableEq X] (Y' : Grading (D.spaceY (k + 1)) D.N X s) : UnitaryGroups.G D.E (D.signsY (k + 1)) → ℂ :=
  unfoldBesselStageFromForm (m := 2 * D.ϱ + 1) (fun j hj ↦ D.gradingY j hj)
    (fun j ↦ D.chainChar ϑ (j + 1)) (datumY ϑ) t φ.1 (fun j ↦ (ξ j, y j)) k hk Y'

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
set_option synthInstance.maxSize 512 in
/-- A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the
last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear
map that turns finite data for the spaces `Y_k` into finite data for their definite parts `X_k`, is
the map `R.finEval gₐ` of `R`. Fix archimedean points `ξ k` of U(Y_k) and `x` of U(Y_{2i+2}), and a
linear form `l` on the values of algebraic forms on U(X_{2i}). There is a linear form `l''`,
independent of `ϑ`, `t`, `φ`, `y` and `ψ`, with the following property. Suppose the function
`unfoldStageOn` on the Bessel group of the grading of `Y_{2i}` is `sourceFn l ψ`. This is the
function that is equivariant for the unipotent character and equals the coefficient
`algFormCoeff 1 l ψ` of the form `ψ` on U(X_{2i}). Then for `g` in U(X), the value of `𝒲_{2i+2}` at
`Y.inclX g * (x, y (2 i + 2))` is the coefficient at `l''` of `Θ ψ`, taken at the image `R.embX g`
of `g` in U(X_{2i+2}). Here `Θ` is the composite (`liftInPairs`) of the theta lifts
`X_{2i} → X_{2i+1} → X_{2i+2}`, with kernels `D.liftKernel ϑ` and datum `evaluatedDatum ϑ y i`. -/
private lemma exists_unfoldStage_eq_algFormCoeff_of_sourceFn (ξ : ∀ k : ℕ, GInf D.E (D.signsY k))
    (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1)
    {X q : Type} {s : ℕ} [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (gₐ : UnitaryGroups.G D.E (homSigns (D.signsY (2 * i + 1))
      (Sum.elim (-D.signsY (2 * i)) (D.signsY (2 * i + 2)))))
    (hgₐ : R.splitting.IsAdapted gₐ 1)
    (hR : D.doubleLiftEvalY i = R.finEval gₐ) (x : GInf D.E (D.signsY (2 * i + 2)))
    (l : (WeylIndex (D.X (2 * i)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ l'' : (WeylIndex (D.X (2 * i + 2)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
        (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (ψ : AlgForm (E := D.E) (D.X (2 * i)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (fun τ ↦ SchurModule.lastWeightEntryAt (2 * i) (D.n (2 * i - 1)) (D.liftWeight (2 * i) τ))),
      unfoldStageOn ϑ t φ ξ y (2 * i) hi.le = (D.gradingY (2 * i) hi.le).sourceFn l ψ →
      ∀ g : UnitaryGroups.G D.E (1 : X → ℤˣ),
        unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l'' (liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
          (evaluatedDatum ϑ y i) ψ) (R.embX g) := by
  -- Combine the real parts at the adapted point. The generic coefficient formula
  -- uses this vector for every choice of the finite data.
  let weight (j n : ℕ) (τ : NumberField.InfinitePlace D.E) :=
    DiscreteSeries.gridWeightAt true n (D.liftWeight (j + 1) τ)
  let harmonic (j : ℕ) := jointHarmonic
    (weight j (Fintype.card (D.Y j))) (weight j (Fintype.card (D.Y (j + 1))))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))
  let v₀ := realPairWeil (weight (2 * i) (Fintype.card (D.Y (2 * i))))
    (weight (2 * i) (Fintype.card (D.Y (2 * i + 1))))
    (ξ (2 * i), ξ (2 * i + 1)) (Fock.polyVector _ (harmonic (2 * i)))
  let v₁ := realPairWeil (weight (2 * i + 1) (Fintype.card (D.Y (2 * i + 1))))
    (weight (2 * i + 1) (Fintype.card (D.Y (2 * i + 2))))
    (ξ (2 * i + 1), x) (Fock.polyVector _ (harmonic (2 * i + 1)))
  have lift (j : ℕ) : IsThetaLift (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (fun τ ↦ SchurModule.lastWeightEntryAt j (D.n (j - 1)) (D.liftWeight j τ))
      (fun τ ↦ SchurModule.lastWeightEntryAt (j + 1) (D.n j) (D.liftWeight (j + 1) τ))
      (fun ϑ : (ClassField.TameChar D.E (D.M * D.N)) ↦ rankTwist (D.chainChar ϑ (j + 1)))
      fun ϑ : (ClassField.TameChar D.E (D.M * D.N)) ↦ (D.liftKernel ϑ j).lift :=
    isThetaLift_thetaKernel (by simp)
  obtain ⟨l'', hl''⟩ := R.exists_unfoldStep_unfoldStep_eq_algFormCoeff_of_integrated
    (lift (2 * i)) (lift (2 * i + 1)) gₐ hgₐ v₀ v₁ l
  refine ⟨l'', fun ϑ t φ y ψ hψ g ↦ ?_⟩
  have h₀ :
      twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1)))
        ((ξ (2 * i), y (2 * i)), ξ (2 * i + 1), y (2 * i + 1)) (datumY ϑ (2 * i)) =
      ((D.spaceY (2 * i)).hom (D.spaceY (2 * i + 1))).integrated v₀
        (translatedPointDatumY ϑ y (2 * i)).val := by
    simp +instances only [v₀, translatedPointDatumY, pairWeil_integrated_all]
    rfl
  have h₁ :
      twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1 + 1)))
        ((ξ (2 * i + 1), y (2 * i + 1)), x, y (2 * i + 2)) (datumY ϑ (2 * i + 1)) =
      ((D.spaceY (2 * i + 1)).hom (D.spaceY (2 * i + 2))).integrated v₁
        (translatedPointDatumY ϑ y (2 * i + 1)).val := by
    simp +instances only [v₁, translatedPointDatumY, pairWeil_integrated_all]
    rfl
  have h_result := hl'' ϑ (datumY ϑ (2 * i)) (datumY ϑ (2 * i + 1))
    (ξ (2 * i), y (2 * i)) (ξ (2 * i + 1), y (2 * i + 1)) (x, y (2 * i + 2))
    (translatedPointDatumY ϑ y (2 * i)) (translatedPointDatumY ϑ y (2 * i + 1))
    ψ h₀ h₁ g
  rw [← hR, ← hψ] at h_result
  exact h_result

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
set_option synthInstance.maxSize 512 in
/-- At an even stage `2 i` there is a linear form `l`, independent of the tame character `ϑ`, the
source form `φ` and the finite points `y`, such that the function `unfoldStageOn` that `2 i`
unfolding steps leave on the Bessel group `R_{2i}` is `sourceFn l (Θ φ)`: it is equivariant for the
unipotent character and equals the coefficient of `Θ φ` at `l` on U(X_{2i}). Here `Θ` is the
composite `doubleLiftChain` of the first `i` pairs of theta lifts between the definite spaces `X_k`,
with kernels `D.liftKernel ϑ` and finite data `evaluatedDatum ϑ y`. -/
private lemma exists_unfoldStageOn_even_eq_sourceFn (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i ≤ 2 * D.ϱ + 1) :
    ∃ l : (WeylIndex (D.X (2 * i)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
        unfoldStageOn ϑ t φ ξ y (2 * i) hi =
          (D.gradingY (2 * i) hi).sourceFn l
            (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) := by
  let A := (ClassField.TameChar D.E (D.M * D.N)) × D.SourceForm × (∀ k : ℕ, Gf D.E (D.Y k))
  let Y (j : ℕ) (hj : j ≤ D.ϱ) := D.gradingY (2 * j) (show 2 * j ≤ 2 * D.ϱ + 1 by omega)
  let W (j : ℕ) (hj : j ≤ D.ϱ) (a : A) :=
    unfoldStageOn a.1 t a.2.1 ξ a.2.2 (2 * j) (show 2 * j ≤ 2 * D.ϱ + 1 by omega)
  let form (j : ℕ) (a : A) :=
    doubleLiftChain (D.liftKernel a.1) (evaluatedDatum a.1 a.2.2) j a.2.1
  obtain ⟨l, hl⟩ := exists_sourceFn_chain_of_blockCoefficients
    (m := D.ϱ) Y W form (fun j hj ↦ ⟨D.ϱ - j, by omega⟩)
    (fun j hj a ↦ by
      unfold W unfoldStageOn
      exact isEquivariant_unfoldBesselChainFromForm (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
        (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar a.1 (k + 1))
        (datumY a.1) t a.2.1.1 (fun k ↦ (ξ k, a.2.2 k)) (by simp) (fun _ _ ↦ rfl) (2 * j) (by omega))
    t (fun _ ↦ rfl) (by
      intro j hj l
      have hj' : j < D.ϱ := by omega
      obtain ⟨l', hl'⟩ := exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ j
        (show 2 * j < 2 * D.ϱ + 1 by omega) (D.middlePairData j hj') (D.middlePairPoint j hj')
        (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) (D.doubleLiftEvalY_of_lt j hj')
        (ξ (2 * j + 2)) l
      exact ⟨l', fun a h g ↦ hl' a.1 t a.2.1 a.2.2 _ h g⟩) i (by omega)
  exact ⟨l, fun ϑ φ y ↦ hl (ϑ, φ, y)⟩

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
set_option synthInstance.maxSize 512 in
/-- Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading
`Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data
for the spaces `Y_k` into finite data for their definite parts `X_k`, is the map `R.finEval gₐ` of `R`.
Fix a linear form `t` on the values of source forms and archimedean points `ξ k` of U(Y_k) and `x`
of U(Y_{2i+2}). There is a linear form `l`, independent of `ϑ`, `φ` and `y`, such that for `g` in
U(X) the value of `𝒲_{2i+2}` (`unfoldStage`) at `Y.inclX g * (x, y (2 i + 2))` is the coefficient
`algFormCoeff 1 l (Θ φ)` of `Θ φ` at `l`, taken at `R.embX g`. Here `Y.inclX` and `R.embX` map U(X)
to U(Y_{2i+2}) and to U(X_{2i+2}), and `Θ` is the composite `doubleLiftChain` of the first `i + 1`
pairs of theta lifts between the spaces `X_k`, with kernels `D.liftKernel ϑ` and finite data
`evaluatedDatum ϑ y`. -/
private lemma exists_unfoldStage_eq_algFormCoeff (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1) {X q : Type} {s : ℕ}
    [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (gₐ : UnitaryGroups.G D.E (homSigns (D.signsY (2 * i + 1))
      (Sum.elim (-D.signsY (2 * i)) (D.signsY (2 * i + 2)))))
    (hgₐ : R.splitting.IsAdapted gₐ 1)
    (hR : D.doubleLiftEvalY i = R.finEval gₐ) (x : GInf D.E (D.signsY (2 * i + 2))) :
    ∃ l : (WeylIndex (D.X (2 * i + 2)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (g : UnitaryGroups.G D.E (1 : X → ℤˣ)),
      unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ)
          (R.embX g) := by
  choose l hl using exists_unfoldStageOn_even_eq_sourceFn t ξ i hi.le
  choose l'' hl'' using exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ i hi R gₐ hgₐ hR x l
  exact ⟨l'', fun ϑ φ y ↦ hl'' ϑ t φ y _ (hl ϑ φ y)⟩

end Stages

end New.Data

/-! ## Admissibility at the standard levels -/

open Ideal in
/-- The principal ideal of a generator with norm a product of two distinct split primes
has absolute norm equal to their product raised to the number of infinite places. -/
private lemma absNorm_span_singleton_eq_primeProd_pow
    {P : Parameters} {s : ℕ} {a : NumberField.RingOfIntegers (P.E s)} {p : Fin 2 → ℕ}
    [∀ i, Fact (p i).Prime] (ha : a ≠ 0)
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : ∀ i, a * star a = p i * p i.rev ∧ (p i).Coprime (p i.rev))
    (h_injective : Function.Injective p) :
    absNorm (span {a}) = (p 0 * p 1) ^ Core.numInfPlaces (P.E s) := by
  have h_rev : (0 : Fin 2).rev = 1 := by decide
  have h_prod : a * star a = (p 0 * p 1 : ℕ) := by
    simpa only [Nat.cast_mul, h_rev] using (h_norm (0 : Fin 2)).1
  rw [NumberFields.absNorm_span_singleton_eq_prod_q (FinPlace.ofAbovePrimeDividing a p) ha
    (FinPlace.range_ofAbovePrimeDividing h_prod)
    (Parameters.isConjApart_ofAbovePrimeDividing h_split h_norm h_injective).injective
    (Parameters.intValuation_eq_exp_neg_one_of_mem h_split h_norm),
    Parameters.prod_q_ofAbovePrimeDividing h_split h_norm]

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain Valued
open scoped NumberField

variable {P : Parameters} (D : Data P)


/-- Evaluate the scale of the splitting at the adapted point, with scaling `1` for
`i < ϱ` and `lastScaling` for `i = ϱ`. The value is zero for `i > ϱ`. -/
private noncomputable def evaluatedDatumScale (i : ℕ) : ℂ := by
  let apart (w : FinPlace D.E) (hw : D.piM ∈ w.asIdeal) :=
    Parameters.not_mem_star_of_mem D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
        D.levelPrime_prime D.levelPrime_injective) hw
  have h_scaling := IsScalingAtM.one_and_lastScaling_of_generatorIdele
    (N := D.N) D.piM D.piM_ne_zero apart (fun _ hw ↦
      Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
        D.levelPrime (Parameters.modEq_one_of_q₂_sq D.N_modEq_one_q₂_sq) D.levelPrime_modEq_one
        (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
          obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
          exact ⟨i, hi⟩) hw)
  have hπ := Seesaw.isSplitSquarefree_principalIdeleOfNormEq
    (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  exact if hi : i < D.ϱ then
    (D.middlePairData i hi).evaluationScale (D.middlePairPoint i hi) hπ
      (h_scaling _ _).1
  else if hl : D.ϱ = i then
    (D.lastPairData i hl).evaluationScale (D.lastPairPoint i hl) hπ
      (h_scaling _ _).2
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
private lemma isAdmissibleEval_doubleLiftEvalY (i : ℕ) (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piNPlaces (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (D.doubleLiftEvalY i)
      (selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) (D.evaluatedDatumScale i) := by
  let apart (w : FinPlace D.E) (hw : D.piM ∈ w.asIdeal) :=
    Parameters.not_mem_star_of_mem D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
        D.levelPrime_prime D.levelPrime_injective) hw
  let δ := divStar (NumberFields.generatorIdele D.piM D.piM_ne_zero apart)
  have h_scaling := IsScalingAtM.one_and_lastScaling_of_generatorIdele
    (N := D.N) D.piM D.piM_ne_zero apart (fun _ hw ↦
      Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
        D.levelPrime (Parameters.modEq_one_of_q₂_sq D.N_modEq_one_q₂_sq) D.levelPrime_modEq_one
        (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
          obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
          exact ⟨i, hi⟩) hw)
  -- Apply `isAdmissibleEval_finEval` to the middle pair (`i < ϱ`) or the last pair (`i = ϱ`).
  have h_scale : (flipScale D.E : 𝔸f D.E) * D.latticeScale (2 * i) =
      star (normNegOne (E := D.E) : 𝔸f D.E) * δ.val * D.latticeScale (2 * i + 2) := by
    rw [D.latticeScale_two_mul hi, Submonoid.coe_mul, ← mul_assoc, NumberFields.divideByStarGeneratorIdele,
      flipScale_mul_divStar_div_star]
  rcases lt_or_eq_of_le hi with h_middle | rfl
  · rw [D.doubleLiftEvalY_of_lt i h_middle, evaluatedDatumScale, dite_eq_left h_middle]
    apply isAdmissibleEval_finEval (hP := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star)) (hκ := (h_scaling _ _).1)
      (hπ := (Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star)) (hL := D.spansLattice_gradingY (2 * i + 1) _)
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
    apply isAdmissibleEval_finEval (hP := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star))
      (hκ := (h_scaling _ _).2) (hπ := (Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star))
      (hL := D.spansLattice_gradingY (2 * D.ϱ + 1) _)
    · exact DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _
    · -- `(Seesaw.principalIdeleOfNormEq D.piN_mul_star)` is by definition the principal idele of `π`.
      apply liftsNeighbours_lastDoubleLift (hπ := rfl) (h_scale := h_scale)
      exact D.spansLattice_gradingY (2 * D.ϱ) _
    · apply matchesDenominators_lastDoubleLift (hδ := (NumberFields.valuation_star_mul_divStar_generatorIdele D.piM D.piM_ne_zero apart))

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

open Finset Ideal NumberField Seesaw Space TensorChain in
open scoped Pointwise in
/-- Glue the admissible data of each pair and sum their tensors over finite
level cuts. The pair denominators multiply, and the cut contributes the
power of the residue matrix count to the bound for the empty twist. -/
private theorem isAdmissibleCombination_seesawDatum_of_pairCombinations
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X I : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {ε : ∀ i, X i → ℤˣ} (V : ∀ i, Space E (X i) (ε i))
    (J : ∀ i, Subgroup (Gf E (I i))) (glue : ∀ i, Module.End ℂ (PairFinitePart V i))
    (z : ℂ) (hz : z ≠ 0) (edgeScale : ℕ → ℂ) (r rank : ℕ)
    (Q : Finset (FinPlace E)) (β : 𝓞 E) (hβ : β ≠ 0)
    (points : ∀ i, i < 2 * r → Finset (Gf E (I i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (I i) ⧸ J i → ℕ)
    (datum : (∀ i, Gf E (I i)) → ∀ j, PairFinitePart V j)
    (hDatum : ∀ y y' : ∀ i, Gf E (I i),
      (∀ i, (y i : Gf E (I i) ⧸ J i) = (y' i : Gf E (I i) ⧸ J i)) → datum y' = datum y)
    (hRank : ∀ i < 2 * r, Fintype.card (I i) ≤ rank)
    (hLevel : ∀ i < 2 * r, Q = ∅ → principalLevel (I i) β ≤ J i) :
    let q := ∏ w ∈ Q, w.q
    let B := absNorm (span {β}) ^ rank ^ 2
    let places := {w : FinPlace E | ↑q ∉ w.asIdeal}
    let admissible (j : ℕ) := translations (X (j + 1) × X j) q (star (β : 𝔸f E))
    ∀ (_hIntegral : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi → x ∈ localLevel (I i) places)
      (_hDivides : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
        μ i hi x ∣ q ^ divisorPowerExponent (μ i hi x))
      (_hPair : ∀ (y : ∀ i, localLevel (I i) places) j, j < r →
        IsAdmissibleCombination (fun t ↦ edgeScale j • gluedVacuumPair V glue j t)
          (admissible (2 * j) ×ˢ admissible (2 * j + 1)) q (B ^ 4) (Q = ∅) 1
          (datum (fun i ↦ (y i).val) j)),
      IsAdmissibleCombination
        (fun x ↦ gluedScaledVacuumScale V z edgeScale r • gluedScaledVacuumTensor V glue z r x)
        (weightedChainTranslations X q (star (β : 𝔸f E))) q ((B ^ 4) ^ r) (Q = ∅)
        (B ^ (2 * r)) (seesawDatum V J datum r points μ) := by
  intro q B places admissible hIntegral hDivides hPair
  let evaluate := evaluatedTensorAtLevelClasses V J datum r
  have h_value (y : ∀ i, localLevel (I i) places) :
      IsAdmissibleCombination
        (fun x ↦ gluedScaledVacuumScale V z edgeScale r • gluedScaledVacuumTensor V glue z r x)
        (weightedChainTranslations X q (star (β : 𝔸f E))) q ((B ^ 4) ^ r) (Q = ∅) 1
        (evaluate fun i ↦ ↑(y i).val) := by
    have h := isAdmissibleCombination_gluedScaledVacuumTensor V glue z hz edgeScale
      r (B ^ 4) q (Q = ∅) admissible (datum (fun i ↦ (y i).val)) (hPair y)
    simpa only [evaluate, evaluatedTensorAtLevelClasses_mk V J datum hDatum,
      weightedChainTranslations, admissible] using h
  have h_cuts := isAdmissibleCombination_weightedLevelCuts J Q β hβ rank
    hRank hLevel points μ hIntegral hDivides _ le_rfl evaluate
  exact h_cuts.bind _ 1 (fun y _ ↦ h_value y) (one_mul _).dvd (by
    intro _
    simpa only [abs_one, mul_one] using (le_rfl : (B : ℝ) ^ (2 * r) ≤ (B : ℝ) ^ (2 * r)))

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
Multiplying each coefficient by `(residueMatrixCardBound D.M D.f (D.n D.m)) ^ 4` makes it integral away
from `q`. If `ϑ.Q = ∅`, the sum of absolute values of the coefficients after any
automorphism of `ℂ` is at most `1`. -/
private lemma evaluatedDatumScale_spec {i : ℕ} (hi : i ≤ D.ϱ) :
    ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
  -- The product of the two data is a combination of translates `V.finHeisenbergOp z V.vacElem` of
  -- the vacuum of `V = Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))`, and the evaluation takes each
  -- of these to a combination of the vectors `C • gluedTranslate …`. Substitute the latter.
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have h_eval : IsAdmissibleEval D.N D.piNPlaces β (D.doubleLiftEvalY i) (selfOrConj β) (D.evaluatedDatumScale i) :=
    D.isAdmissibleEval_doubleLiftEvalY i hi
  intro ϑ y hy
  have h_coprime : D.N.Coprime ϑ.normQ := ϑ.coprime.coprime_mul_left
  have h_last : 2 * i + 2 ≤ D.m := by
    rw [D.m_eq_two_mul_varrho_add_two]
    omega
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ D.n D.m :=
    D.card_Y_le (hj.trans h_last)
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ D.n D.m :=
    (D.card_X _).trans_le (D.n_mono (hj.trans h_last))
  have h_norm : absNorm (span {D.piM}) ^ (D.n D.m) ^ 2 =
      residueMatrixCardBound D.M D.f (D.n D.m) := by
    rw [residueMatrixCardBound, absNorm_span_singleton_eq_primeProd_pow D.piM_ne_zero
      D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
        D.levelPrime_prime D.levelPrime_injective) D.levelPrime_injective, ← pow_mul, Data.M]
  have h_pair := isAdmissibleCombination_eval_arrowProduct_of_rankBound
    (V₀ := D.spaceY (2 * i)) (V₁ := D.spaceY (2 * i + 1)) (V₂ := D.spaceY (2 * i + 2))
    (X₀ := D.InitIndex (2 * i)) (X₁ := D.X (2 * i + 1)) (X₂ := D.InitIndex (2 * i + 2))
    D.piM D.piM_ne_zero (D.n D.m)
    (hY _ (by omega)) (hY _ (by omega)) (hY _ le_rfl)
    (hX _ (by omega)) (hX _ (by omega)) (hX _ le_rfl)
    (D.doubleLiftEvalY i) h_eval h_coprime
    (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (2 * i))
    (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (2 * i + 1))
  simpa only [evaluatedDatum, evaluatedPairDatum, translatedPointDatumY, h_norm] using! h_pair

noncomputable section

open Function MulAction

variable {D}

/-! ### The tensor `φ_ξ` -/

/-- The weighted sum of the evaluated tensors for the upper chain is a combination of translated
vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q`
be its modulus, a finite set of finite places, and `q = ϑ.normQ` the product of their norms. Let
`m = 2 ϱ + 2` be the number of lifts and `B = D.M ^ (D.f * D.n D.m ^ 2)`,
with `D.M` the principal level and `D.n D.m` the rank of `X_m`. An element `x` of `Translations` is
a tuple of finite adelic matrices, one for each lift. The tensor `vac x` glues the integral
vacuum data translated by `x`. Then `φ_ξ` is a finite sum `∑ r x • C • vac x`,
with coefficients `r x`, over the admissible chain translations for `q`. Each
`B ^ (2 m) * r x` is integral
at the primes not dividing `q`. If `ϑ.Q = ∅`, then `∑ ‖σ (r x)‖ ≤ B ^ (2 ϱ + 2)` for every
automorphism `σ` of `ℂ`. -/
private lemma gluedVacuumScale_seesawDatum_spec (D : Data P) (ϑ : (ClassField.TameChar D.E (D.M * D.N)))
    (points : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸
      (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥)))
    (μ : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸
      (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥)) → ℕ)
    (hIntegral : ∀ i hi (x : Gf D.E (D.Y i)), ↑x ∈ points i hi →
      x ∈ localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal})
    (hDivides : ∀ i hi (x : Gf D.E (D.Y i)), ↑x ∈ points i hi →
      μ i hi x ∣ ϑ.normQ ^ Seesaw.divisorPowerExponent (μ i hi x)) :
    let C := gluedScaledVacuumScale (fun j ↦ stdSpace D.E (D.X j))
      (P.vacuumScale D.towerExp) D.evaluatedDatumScale (D.ϱ + 1)
    let vac := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1)
    IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • vac x)
        (Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)))
        ϑ.normQ ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.m)) (ϑ.Q = ∅) ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.ϱ + 2))
      (ThetaLift.Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (fun j ↦ levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥)
        (evaluatedDatum ϑ) (D.ϱ + 1) points μ) := by
  let K (j : ℕ) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥
  have hLevel (i : ℕ) (_ : i < 2 * D.ϱ + 2) (hQ : ϑ.Q = ∅) :
      principalLevel (D.Y i) D.piM ≤ K i := by
    intro g hg
    have h_twistPlaces : Set.range (D.levelPlaces ϑ).twistPlace = (ϑ.Q : Set _) :=
      Subtype.range_coe
    refine (D.levelPlaces ϑ).levelOf_chosen_inf_trivialOn_twist_le
      ⟨principalLevel_le_levelOf_of_dvd (w := (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime))
        (fun ⟨_, _, hw, _⟩ ↦ hw) dvd_rfl hg, ?_⟩
    simp [h_twistPlaces, hQ]
  have h_norm : absNorm (span {D.piM}) ^ (D.n D.m) ^ 2 =
      residueMatrixCardBound D.M D.f (D.n D.m) := by
    rw [residueMatrixCardBound, absNorm_span_singleton_eq_primeProd_pow D.piM_ne_zero
      D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
        D.levelPrime_prime D.levelPrime_injective) D.levelPrime_injective, ← pow_mul, Data.M]
  have h_den : ((residueMatrixCardBound D.M D.f (D.n D.m)) ^ 4) ^ (D.ϱ + 1) =
      (residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.m) := by
    rw [← pow_mul, D.m_eq_two_mul_varrho_add_two]
    ring
  have h_adm := isAdmissibleCombination_seesawDatum_of_pairCombinations
    (fun j ↦ stdSpace D.E (D.X j)) K (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
    (P.vacuumScale D.towerExp) (P.vacuumScale_ne_zero D.towerExp) D.evaluatedDatumScale
    (D.ϱ + 1) (D.n D.m) ϑ.Q D.piM D.piM_ne_zero points μ (evaluatedDatum ϑ)
    (evaluatedDatum_eq_of_mk_eq ϑ)
    (fun i hi ↦ D.card_Y_le (ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two
      (by omega : i ≤ 2 * D.ϱ + 1)).le)
    (fun i hi ↦ hLevel i (by omega)) hIntegral hDivides (fun y j hj ↦ by
      simpa only [gluedVacuumPair, ThetaLift.Seesaw.doubleLiftGluingAt, gluedTranslate, h_norm] using
        D.evaluatedDatumScale_spec (Nat.le_of_lt_succ hj) ϑ (fun i ↦ (y i).val) (fun i ↦ (y i).2))
  simpa only [h_norm, h_den, ClassField.TameChar.normQ, Nat.mul_add, Nat.mul_one, K] using! h_adm

end

end New.Data

section SeesawTheorem

open MeasureTheory Function Finset MulAction
open scoped ProbabilityTheory
namespace New.Data
open Seesaw Space TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

section StandardStageSupport

open scoped Pointwise

open UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Grading stdLattice Rows Prod Modulus

/-- The unfolded value `𝒲_{2j+2}(γ (a, x))` is zero if the conjugated scaling
`x⁻¹ z_w x` belongs to `levelY ϑ (2j+2)`, for each Bessel element `γ` and archimedean point `a`.
Here `w` divides `π_N = D.piN` and `z_w = D.scalingGenerator w` acts on the definite part
`X_{2j+2}` by scalar multiplication and on the string by the identity. The level condition
requires integrality and reduction to `1` at the chosen places and at the places of `ϑ.Q`.
The function `𝒲_{2j+2}` comes from the ramified source form `φ`, the linear form `t`, and the
points `(ξ k, y k)` of `U(Y_k)`. -/
private lemma unfoldStage_vanishes_at_scalingGenerator (ϑ : (ClassField.TameChar D.E (D.M * D.N)))
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.RamifiedSourceForm) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : x⁻¹ * ((D.gradingY (2 * j + 1 + 1) hj).inclXFin
      (scalarFin (D.X (2 * j + 1 + 1)) (D.scalingGenerator w)) * x) ∈ (levelOf (n := D.Y (2 * j + 1 + 1)) (D.levelPlaces ϑ).placeAt ⊥)) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  -- Take `(a, x)` as the outer variable: the function is a coefficient of a chain of lifts of `φ`.
  let y' : ∀ k : ℕ, Gf D.E (D.Y k) := update y (2 * j + 1 + 1) x
  let ξ' : ∀ k : ℕ, GInf D.E (D.signsY k) := update ξ (2 * j + 1 + 1) a
  have h_fix := map_evaluatedDatum_of_conj_mem ϑ y' j hj (by simpa only [y', update_self] using hx)
  let z (l : ℕ) := scalarFin (D.X l) (D.scalingGenerator w)
  have h_level : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp)
      (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  have h_split : w.val.IsSplit :=
    (ne_of_mem_of_not_mem w.property (h_level.star_notMem _ w.property)).symm
  have hwN := h_level.natCast_level_mem w.val w.property
  obtain ⟨hw_off, hstar_off⟩ :=
    Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
      D.levelPrime (Parameters.modEq_one_of_q₂_sq D.N_modEq_one_q₂_sq) D.levelPrime_modEq_one
      (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
        obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
        exact ⟨i, hi⟩) hwN
  have h_unram (l : ℕ) (n : Type) [Fintype n] :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (l + 1)) n).baseChange.finPart w.val :=
    ThetaLift.charUnramifiedAt_rankTwist_of_natCast_mem (ϑ.pow (l + 1))
      (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow (l + 1)) (l + 1))
      n (dvd_mul_left ..) hwN
      (D.chiMLocal_eq_one_of_not_isChosen hw_off) (D.chiMLocal_eq_one_of_not_isChosen hstar_off)
  have h_diag (l : ℕ) : (D.liftKernel ϑ l).ω (z l, z (l + 1)) = 1 := by
    rw [liftKernel_ω]
    let localUnit := localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1
    exact ThetaLift.Seesaw.pairWeilFinite_diagonal_scalarFin_eq_one h_split
      (h_unram l (D.X l)) (h_unram l (D.X (l + 1)))
      (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X l) w.val localUnit)
      (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X (l + 1)) w.val localUnit)
  have h_sum : (∑ i ∈ Finset.range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ) w
  have h_zero := ThetaLift.Seesaw.doubleLiftChain_eq_zero_of_centralRep_sum_eq_zero
    (D.liftKernel ϑ) (D.scalingGenerator w) h_diag j.lt_succ_self h_fix φ
    D.cast_N_sub_one_ne_zero (D.centralRep_scalingGenerator_pow_eq_one w) h_sum
  have h_mid : j < D.ϱ := by omega
  obtain ⟨l, hl⟩ := exists_unfoldStage_eq_algFormCoeff t ξ' j (by omega)
    (D.middlePairData j h_mid) (D.middlePairPoint j h_mid)
    (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) (D.doubleLiftEvalY_of_lt j h_mid)
    (ξ' (2 * j + 2))
  have h_levi (g : UnitaryGroups.G D.E (1 : D.X (2 * j + 2) → ℤˣ)) :
      unfoldStage ϑ t φ ξ' y' (2 * j + 1) (Nat.le_of_succ_le hj) (D.gradingY _ hj)
        ((D.gradingY _ hj).inclX g * (ξ' (2 * j + 1 + 1), y' (2 * j + 1 + 1))) = 0 := by
    rw [hl ϑ φ y' g, h_zero]
    simp [algFormCoeff_apply]
  have h_vanish := unfoldBesselStageFromForm_eq_zero_of_inclX
    (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
    (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar ϑ (k + 1)) (datumY ϑ) t φ.1
    (fun k ↦ (ξ k, y k)) (fun k ↦ (ξ' k, y' k)) (2 * j + 1) hj
    (fun _ hk ↦ by simp only [ξ', y', update_of_ne (Nat.lt_succ_of_le hk).ne])
    (by simp) ⟨D.ϱ - (j + 1), by omega⟩ (fun _ _ ↦ rfl) h_levi γ
  simp only [ξ', y', update_self] at h_vanish
  exact h_vanish

/-- If the unfolded value `𝒲_j(a, x) ≠ 0` and the lattice `Λ'` of `r' x` is graded,
then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. The point `r'` belongs to the finite Bessel
subgroup. Here `Λ` is the lattice of `1` in `Y_j`, and `Λ⁻` and `Λ'⁻` are the intersections
with the span of the string of `2 ϱ + 1 - j` basis vectors. The idele `q = twistIdele ϑ`
generates the product of the places of the modulus `ϑ.Q` and `q̄` is its complex conjugate.
The function `𝒲_j` is obtained after `j = k + 1 ≤ 2 ϱ + 1` unfolding steps from `ϑ`, the
ramified source form `φ`, a linear form `t` on its values, and adelic points `(ξ i, y i)`
with `y 0 ∈ D.chosenLevel`. -/
private lemma latticeBounds_of_nonzero_standardUnfoldStage (ϑ : (ClassField.TameChar D.E (D.M * D.N)))
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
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
    -- `star (twistIdele ϑ) / NumberFields.divideByStarGeneratorIdele`, of the lattice at stage `k` into `latticeMinus` at stage
    -- `k + 1`.
    let apart (w : FinPlace D.E) (hw : D.piM ∈ w.asIdeal) :=
      Parameters.not_mem_star_of_mem D.levelPrime_modEq_one
        (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
          D.levelPrime_prime D.levelPrime_injective) hw
    have h_freq : (star (twistIdele ϑ) /
        (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero apart WeilData.α)).val •
        ((D.gradingY k).latticePlus (r * (γ.1 * (ξ k, y k)).2)).map
          (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) ≤
        (D.gradingY (k + 1) hk).latticeMinus (r' * x) := by
      rw [NumberFields.divideByStarGeneratorIdele, twistIdele, star_div, div_div_div_cancel_right]
      exact smul_map_stringMapFin_latticePlus_le term_ne (D.twistModulus ϑ 1).generator
        (fun _ ↦ finHeisenbergOp_generator_smul_pointDatumY ϑ k) hr h_graded hr' h_graded'
    have h_split_level : IsSplitLevel D.piNPlaces D.N :=
      isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp)
        (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
    have hq_unit (w : FinPlace D.E) (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) :
        Valued.v ((twistIdele ϑ).val w) = 1 := by
      have h_notQ := ϑ.notMem_Q_of_natCast_mem (dvd_mul_left D.N D.M)
        ((h_split_level.natCast_mem_iff w).2 hw)
      rw [valued_twistIdele, ite_eq_right h_notQ]
    refine hasLatticeBounds_of_shift_and_not_splits
      (D.spansLattice_gradingY (k + 1) hk)
      (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
        (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star)
      hq_unit (map_stringMapFin_latticePlus_gradingY k hk) h_bounds.upper h_freq
      (fun h_odd w hw h_split ↦ ?_)
    -- Otherwise the lattice splits at a place above `π_N`, where ramification makes `𝒲_j` vanish.
    have hk_length : k ≤ 2 * D.ϱ := Nat.le_of_succ_le_succ hk
    have h_string : Odd (2 * D.ϱ - k) := by
      rw [← Nat.add_sub_add_right (2 * D.ϱ) 1 k]
      exact h_odd
    have h_parity : (2 * D.ϱ - k) % 2 = 1 := Nat.odd_iff.1 h_string
    obtain ⟨j, rfl⟩ : Odd k := ⟨k / 2, by omega⟩
    let r₀ : (D.gradingY (2 * j + 1 + 1) hk).besselGroup := ⟨(1, r'), hr'⟩
    have h_zero : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hk)
        (a, x) = 0 := by
      obtain ⟨hz_int, hz_off⟩ := D.isScalingAt_scalingGenerator ⟨w, hw⟩
      have hw_ne : star w ≠ w := fun h ↦ h_split_level.star_notMem w hw (h.symm ▸ hw)
      have h_w : w ∉ (Set.range (D.levelPlaces ϑ).placeAt).conjClosure :=
        h_split_level.notMem_conjClosure_chosen_twist hw
          (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ (by
            rintro _ ⟨⟨i, u, _, hu⟩, rfl⟩
            rw [Parameters.q_eq_of_modEq_one (D.levelPrime_modEq_one i) hu]
            exact D.nat_lt_of_hasLogBound) (dvd_mul_left ..)
      simpa [r₀] using unfoldStage_vanishes_at_scalingGenerator ϑ t φ ξ y hφ j hk ⟨w, hw⟩ r₀⁻¹ a
        (x := r' * x) (maxCompactAt_le_levelOf h_w (h_split.conj_scalarFin_mem hw_ne hz_int hz_off))
    exact (h_ne h_zero).elim

end StandardStageSupport

/-! ### Iterated unfolding -/

/-- The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of
forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}`
with a string of `s = 2 ϱ + 1 - (k + 1)` vectors, and `a` a function of tuples `ξ` of archimedean
points of the groups `U(Y_i)`. There is a number `c` as follows, for every tame character `ϑ`,
ramified source form `φ` on `X_0`, conjugate form `z` on `Y_{k+1}` and function `S` of the classes
modulo `levelY ϑ i` of tuples `y` of finite points. Suppose that the unfolded period at step `k`, the
integral of `z` times the function on `U(Y_{k+1})` left by `k + 1` steps of unfolding of `φ` at
`(ξ, y)`, is `a ξ` times `S` at the classes of `y` whenever `y 0 ∈ D.chosenLevel` and `y m = 1`,
where `m = 2 ϱ + 2`. Then the pairing of `z` with the image of the Poincaré series
`D.poincareAt g t φ` under the first `k + 1` lifts is `c` times `weightedCutSum`: the sum of `S` over
`Ω_0 × ⋯ × Ω_k`, where the sets `Ω_j` are given by `points`, and divide each term by
the multiplicities `μ` of its classes. -/
private lemma lowerChainCutScale_spec
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] {s : ℕ} (Y : Grading (D.spaceY (k + 1)) D.N X s)
    (hs : s = 2 * D.ϱ + 1 - (k + 1)) (a : (∀ i : ℕ, GInf D.E (D.signsY i)) → ℂ) :
    ∀ (β : ∀ i : ℕ, i ≤ 2 * D.ϱ + 1 → UnitaryGroups.G D.E (D.signsY i) → ENNReal)
      (_hβ : ∀ i (hi : i ≤ k), IsCutoff (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup)
        (β i (hi.trans hk)))
      (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (points : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸
        (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥)))
      (μ : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸
        (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥)) → ℕ)
      (_hZero : points 0 (Nat.zero_lt_succ _) =
        QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := levelOf (n := D.Y 0) (D.levelPlaces ϑ).placeAt ⊥))
          (IsLevel.isCompact (K := D.chosenLevel)))
      (_hZeroWeight : μ 0 (Nat.zero_lt_succ _) = fun _ ↦ 1)
      (_hCover : ∀ j (hj : j + 1 < 2 * D.ϱ + 2),
        (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).IsIntegralBoundedOrbitCover
          (levelOf (n := D.Y (j + 1)) (D.levelPlaces ϑ).placeAt ⊥) ϑ.Q (twistIdele ϑ) (j + 1) (points (j + 1) hj))
      (_hCoverWeight : ∀ j (hj : j + 1 < 2 * D.ϱ + 2),
        μ (j + 1) hj = coverMultiplicity (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).besselFin
          (stdLevel D.E (D.Y (j + 1))) (points (j + 1) hj))
      (φ : D.RamifiedSourceForm) (z : D.ConjFormY (k + 1))
      (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥)) → ℂ)
      (_h_period : ∀ (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i)),
        y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
          Y.ratBessel.quotMeasure[unfoldStage ϑ t φ ξ y k hk Y * z.val] = a ξ * S fun i : ℕ ↦ y i),
      ∫ h : UnitaryGroups.G D.E (D.signsY (k + 1)),
        z h * compUpTo (liftY ϑ) (k + 1) (D.poincareAt g t φ).val h
          ∂(D.spaceY (k + 1)).quotMeasure =
        iteratedCutIntegral (m := 2 * D.ϱ + 2) (update 1 0 g)
          (stdLevelIndex (D.chosenLevel (n := D.Y 0)))
          (fun i hi ↦ (D.gradingY i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel D.E (D.Y i)) (β i (Nat.le_of_lt_succ hi)))
          k (Nat.lt_succ_of_le hk) a *
          weightedCutSum (m := 2 * D.ϱ + 2) (fun i ↦ ↑(1 : Gf D.E (D.Y i)))
            points
            μ (k + 1)
            (Nat.succ_le_succ hk) S := by
  subst hs
  intro β hβ ϑ points μ hZero hZeroWeight hCover hCoverWeight φ z S h_period
  let K (j : ℕ) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥
  have h_level : K 0 ≤ D.chosenLevel :=
    (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one (H := ⊥) fun _ hg i ↦
      congrFun (Subgroup.mem_bot.1 hg) (.inl i)
  have h_equiv (ξ : ∀ j, GInf D.E (D.signsY j)) (y : ∀ j, Gf D.E (D.Y j))
      (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) : (D.gradingY j hj).IsEquivariant (unfoldStageOn ϑ t φ ξ y j hj) := by
    unfold unfoldStageOn
    exact isEquivariant_unfoldBesselChainFromForm (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
      (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar ϑ (k + 1))
      (datumY ϑ) t φ.1.1 (fun k ↦ (ξ k, y k)) (by simp) (fun _ _ ↦ rfl) j hj
  let testForm (i : ℕ) := GradedConjugateForm (D.spaceY (i + 1)) D.N
    (2 * D.ϱ + 1 - (i + 1)) (typeKernel (D.paramY (i + 1)) (D.signsY (i + 1)))
  let pairing (i : ℕ) (_ : i < 2 * D.ϱ + 2) (z : testForm i) : ℂ :=
    ∫ h : UnitaryGroups.G D.E (D.signsY (i + 1)),
      z.form h * compUpTo (liftY ϑ) (i + 1) (D.poincareAt g t φ).val h
        ∂(D.spaceY (i + 1)).quotMeasure
  let factors (i : ℕ) (hi : i < 2 * D.ϱ + 2) (z : testForm i)
      (a : (∀ j, GInf D.E (D.signsY j)) → ℂ)
      (S : (∀ j, Gf D.E (D.Y j) ⧸ K j) → ℂ) : Prop :=
    letI := z.indexFintype
    letI := z.indexDecidableEq
    ∀ ξ y, y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
      z.grading.ratBessel.quotMeasure[unfoldStage ϑ t φ ξ y i (Nat.le_of_lt_succ hi) z.grading * z.form.val] = a ξ * S (fun j ↦ y j)
  let transpose (i : ℕ) (hi : i + 1 < 2 * D.ϱ + 2) (z : testForm (i + 1)) :
      testForm i :=
    { index := D.X (i + 1)
      grading := D.gradingY (i + 1) (Nat.le_of_lt_succ hi)
      form := transposedLiftY ϑ (i + 1) z.form }
  have mk_update (y : ∀ i, Gf D.E (D.Y i)) (j : ℕ) (x : Gf D.E (D.Y j)) :
      (fun i ↦ (update y j x i : Gf D.E (D.Y i) ⧸ K i)) = update (fun i ↦ ↑(y i)) j ↑x :=
    funext (apply_update (fun i ↦ QuotientGroup.mk (s := K i)) y j x)
  exact pairing_eq_iteratedCutIntegral_mul_weightedCutSum
    (m := 2 * D.ϱ + 2) (Z := fun i _ ↦ testForm i) (ξ₀ := update 1 0 g) (q₀ := fun i ↦ ↑(1 : Gf D.E (D.Y i)))
    (c₀ := stdLevelIndex (D.chosenLevel (n := D.Y 0)))
    (integrate := fun i hi ↦ (D.gradingY i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel D.E (D.Y i)) (β i (Nat.le_of_lt_succ hi)))
    (points := points)
    (μ := μ)
    (pairing := pairing) (Factors := factors) (transpose := transpose)
    k (Nat.lt_succ_of_le hk) (by
      intro z₀ a S h_period
      let := z₀.indexFintype
      let := z₀.indexDecidableEq
      have h_zero : 0 ≤ 2 * D.ϱ + 1 := Nat.zero_le _
      -- On `Ω_0` the multiplicities are `1`, and `h_period` evaluates each period `Ξ_1`.
      have h_term (c : Gf D.E (D.Y 0) ⧸ K 0)
          (hc : c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0))
            (IsLevel.isCompact (K := D.chosenLevel))) :
          z₀.grading.ratBessel.quotMeasure[
            unfoldStage ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 h_zero z₀.grading * z₀.form.val] =
            a (update 1 0 g) * (μ 0 (Nat.zero_lt_succ _) c : ℂ)⁻¹ •
              S (update (fun i : ℕ ↦ ↑(1 : Gf D.E (D.Y i))) 0 c) := by
        have hChosen : c.out ∈ D.chosenLevel := (QuotientGroup.mk_mem_compactSubgroupCosets (IsLevel.isOpen (K := K 0))
        (IsLevel.isCompact (K := D.chosenLevel)) h_level).1
          (by rwa [QuotientGroup.out_eq'])
        rw [h_period _ _ (by simpa only [update_self] using hChosen)
          rfl, mk_update, QuotientGroup.out_eq']
        simp [hZeroWeight, K]
      have hm : 0 < D.m := ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two h_zero
      have : FiniteDimensional ℂ ((D.spaceY 0).levelFormSubmodule
          (FormKernel.ofHC D.paramW (D.signsY 0)) D.chosenLevel 1) :=
        inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0)))
      have h_first := (D.gradingY 0 h_zero).integral_mul_firstLift_besselRieszMap
        z₀.grading (odd_two_mul_add_one D.ϱ) (K 0) D.chosenLevel
        h_level levelOf_le_stdLevel
        (e₀ := FormKernel.ofHC D.paramW (D.signsY 0))
        (e₁ := typeKernel (D.paramY 1) (D.signsY 1))
        D.SourceForm g t φ (rankTwist (D.chainChar ϑ 1)) (datumY ϑ 0)
        (isArrow_thetaKernelY_datumY ϑ hm) (isArrow_swap_thetaKernelY_datumY ϑ hm)
        z₀.form (hasLevel_transposedLiftY ϑ hm z₀.form)
      refine h_first.trans ?_
      rw [mul_assoc, weightedCutSumAt, hZero, mul_sum _ _ (a _)]
      exact congrArg _ (sum_congr rfl h_term))
    (fun i hi z ↦ integral_mul_liftY ϑ (ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two (hi.trans hk)) z.form _)
    (by
      intro i hi z a S h_period ξ y hy_zero hy_top
      have hPos : i + 1 < 2 * D.ϱ + 2 := hi.trans_lt (Nat.lt_succ_of_le hk)
      have hk : i + 1 ≤ 2 * D.ϱ + 1 := Nat.le_of_lt_succ hPos
      let Y₀ := D.gradingY (i + 1) hk
      let z' : D.ConjFormY (i + 1) := transposedLiftY ϑ (i + 1) z.form
      let f : UnitaryGroups.G D.E (D.signsY (i + 1)) → ℂ := unfoldStage ϑ t φ ξ y i (by omega) Y₀ * z'.1
      have h_cut : Y₀.IsIntegralBoundedOrbitCover
          (K (i + 1)) ϑ.Q (twistIdele ϑ) (i + 1) (points (i + 1) hPos) := hCover i _
      have h_bounded (x : UnitaryGroups.G D.E (D.signsY (i + 1))) (hx : f x ≠ 0) :
          Y₀.HasBoundedOrbit (twistIdele ϑ).val (i + 1) x.2 :=
        .of_forall fun r ↦
          latticeBounds_of_nonzero_standardUnfoldStage ϑ t φ ξ y φ.property hy_zero i hk x.1 x.2
            (left_ne_zero_of_mul hx)
      -- The recursion, with `x` as the outer variable of index `i + 1`.
      have h_step (x : UnitaryGroups.G D.E (D.signsY (i + 1))) :
          ∫ r : Y₀.besselGroup, f (r * x) ∂Y₀.besselMeasure =
            stdLevelIndex (K (i + 1)) *
              (a (update ξ (i + 1) x.1) * S (update (fun i : ℕ ↦ ↑(y i)) (i + 1) ↑x.2)) := by
        have h_next := h_period (update ξ (i + 1) x.1) (update y (i + 1) x.2)
          (by rwa [update_of_ne (by omega)]) (by rwa [update_of_ne (by omega)])
        let ξ' := update ξ (i + 1) x.1
        let y' := update y (i + 1) x.2
        let := z.indexFintype
        let := z.indexDecidableEq
        rw [← mk_update, ← h_next]
        exact integral_unfoldBesselStageFromForm_mul_transposedFormLift
          (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
          (fun j hj ↦ D.gradingY j hj) (fun j ↦ D.chainChar ϑ (j + 1))
          (datumY ϑ) t φ.1.1 ξ y i hk x (K (i + 1)) z.grading z.form
          (h_equiv ξ' y' (i + 1) hk)
          (isArrow_swap_thetaKernelY_datumY ϑ
            (ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two hk))
      have hk' := Nat.le_of_succ_le hk
      rw [hCoverWeight]
      exact Grading.integral_unfoldStep_mul_form_eq_cutIntegral (Y := D.gradingY i hk') Y₀
        (rankTwist (D.chainChar ϑ (i + 1)))
        (twistedPairWeil (rankTwist (D.chainChar ϑ (i + 1))) ((ξ i, y i), 1) (datumY ϑ i))
        (h_equiv ξ y i hk') z'
        (isRapid_conjFormY (ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two hk') z') (β (i + 1) hk) (hβ _ hi) h_cut
        (fun x ↦ a (update ξ (i + 1) x))
        (fun q ↦ S (update (fun i : ℕ ↦ ↑(y i)) (i + 1) q))
        h_bounded (fun x _ ↦ h_step x))
    { index := X, grading := Y, form := z } a S h_period


end Unfolding

end New.Data

namespace ThetaLift.Seesaw

open Space TensorChain
open scoped NumberField

/-- Restricting every edge translation to the places dividing `M q` preserves the glued
tensor when the product of the denominator and its conjugate is `M`. -/
private lemma gluedScaledVacuumTensor_restrictChainTranslation (P : Parameters) (s : ℕ)
    (I : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (π : 𝓞 P.K) {M q : ℕ}
    (hM : star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) * algebraMap (𝓞 P.K) (𝓞 (P.E s)) π = M)
    (glue : ∀ i, Module.End ℂ (PairFinitePart (fun j ↦ stdSpace (P.E s) (I j)) i))
    (m : ℕ) {x : ∀ j, I (j + 1) × I j → 𝔸f (P.E s)}
    (hx : x ∈ weightedChainTranslations I q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s)))) :
    let S : Set (FinPlace (P.E s)) := {w | ↑(M * q) ∈ w.asIdeal}
    let y := restrictChainTranslation (I := I) S x
    let vac := gluedScaledVacuumTensor (fun j ↦ stdSpace (P.E s) (I j)) glue (P.vacuumScale s) m
    y ∈ weightedChainTranslations I q
        (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))) ∩
      translationsSupportedOn I S ∧
      vac x = vac y := by
  intro S y vac
  obtain ⟨hy, h_eq⟩ := restrictChainTranslation_spec (P := P) (s := s) (I := I) π hM hx
  have h_edge (j : ℕ) :
      translatedScaledVacuum (fun j ↦ stdSpace (P.E s) (I j)) (P.vacuumScale s) j (x j) =
        translatedScaledVacuum (fun j ↦ stdSpace (P.E s) (I j)) (P.vacuumScale s) j (y j) :=
    congrFun h_eq j
  refine ⟨hy, ?_⟩
  simp only [vac, gluedScaledVacuumTensor, h_edge]

end ThetaLift.Seesaw

open Finset MulAction Seesaw in
/-- Combine the cosets of the initial compact subgroup and the positive-stage
Bessel cuts. The resulting representatives are integral off the twist norm,
their multiplicities satisfy the divisibility bound, and the included
source actions preserve the cuts and their weights. -/
private theorem initialCosets_and_besselCuts_spec
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m : ℕ}
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {r : ℕ → ℕ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (r i))
    (K : ∀ i, Subgroup (Gf E (I i))) [IsLevel (K 0)]
    (H : Subgroup (Gf E (I 0))) [IsLevel H]
    (hK : K 0 ≤ H) (hH : H ≤ stdLevel E (I 0))
    (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ)
    (A : ℕ → Type) (act : ∀ i, i ≤ m → A i → Gf E (I i))
    (hZero : ∀ (hi : 0 ≤ m) b, act 0 hi b ∈ H)
    (hBessel : ∀ j hj b, act (j + 1) hj b ∈ (Y (j + 1) hj).besselFin)
    (hStd : ∀ j hj b, act (j + 1) hj b ∈ stdLevel E (I (j + 1)))
    (points : ∀ i, i < m + 1 → Finset (Gf E (I i) ⧸ K i))
    (μ : ∀ i, i < m + 1 → (Gf E (I i) ⧸ K i) → ℕ)
    (hInitial : ∀ hi, points 0 hi =
      QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0)) (IsLevel.isCompact (K := H)))
    (hCuts : ∀ j hi, (Y (j + 1) (Nat.le_of_lt_succ hi)).IsIntegralBoundedOrbitCover
      (K (j + 1)) Q a (j + 1) (points (j + 1) hi))
    (hWeightInitial : ∀ hi c, μ 0 hi c = 1)
    (hWeightPositive : ∀ j hi, μ (j + 1) hi =
      coverMultiplicity (Y (j + 1) (Nat.le_of_lt_succ hi)).besselFin
        (stdLevel E (I (j + 1))) (points (j + 1) hi)) :
    let q := ∏ w ∈ Q, w.q
    (∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      x ∈ localLevel (I i) {w : FinPlace E | ↑q ∉ w.asIdeal} ∧
        μ i hi x ∣ q ^ divisorPowerExponent (μ i hi x)) ∧
    (∀ i hi (b : A i) (c : Gf E (I i) ⧸ K i),
      (c ∈ points i hi ↔ act i (Nat.le_of_lt_succ hi) b • c ∈ points i hi) ∧
        μ i hi (act i (Nat.le_of_lt_succ hi) b • c) = μ i hi c) := by
  intro q
  constructor
  · intro i hi x hx
    cases i with
    | zero =>
      rw [hInitial] at hx
      have hxH := (QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact hK).1 hx
      rw [hWeightInitial]
      exact ⟨mem_localLevel.2 fun w _ ↦ mem_stdLevel_iff.1 (hH hxH) w, one_dvd _⟩
    | succ j =>
      rw [hWeightPositive]
      exact ⟨(hCuts j hi).integral x hx,
        (hCuts j hi).multiplicity_dvd_explicit_pow x hx⟩
  · intro i hi b c
    cases i with
    | zero =>
      refine ⟨?_, by simp only [hWeightInitial]⟩
      induction c using QuotientGroup.induction_on with | H x =>
      simp only [Quotient.smul_mk, hInitial,
        QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact hK]
      exact (mul_mem_cancel_left (hZero _ b)).symm
    | succ j =>
      let u : (Y (j + 1) (Nat.le_of_lt_succ hi)).besselFin := ⟨_, hBessel j _ b⟩
      rw [hWeightPositive]
      exact ⟨(hCuts j hi).mem_iff_smul_mem u (hStd j _ b) c,
        coverMultiplicity_smul _ u c⟩

open Finset MulAction Seesaw Space TensorChain in
open scoped TensorProduct in
/-- Equivariance on representatives gives invariance of the tensor obtained
by summing over the finite cuts with their multiplicities. -/
private theorem isPairedTensorInvariant_seesawDatum
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X Y : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {ε : ∀ i, X i → ℤˣ}
    (V : ∀ i, Space E (X i) (ε i)) (J : ∀ i, Subgroup (Gf E (Y i)))
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (X i))} [∀ i, IsLevel (K i)]
    (kernels : ∀ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K i)
      ((V i).hom (V (i + 1))).finitePart)
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (hDatum : ∀ y y' : ∀ i, Gf E (Y i),
      (∀ i, (y i : Gf E (Y i) ⧸ J i) = (y' i : Gf E (Y i) ⧸ J i)) → datum y' = datum y)
    (r : ℕ) (points : ∀ i, i < 2 * r → Finset (Gf E (Y i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (Y i) ⧸ J i → ℕ)
    (act : (∀ i, K i) → ∀ i, Gf E (Y i))
    (hMem : ∀ b i (hi : i < 2 * r) c, c ∈ points i hi ↔ act b i • c ∈ points i hi)
    (hWeight : ∀ b i (hi : i < 2 * r) c, μ i hi (act b i • c) = μ i hi c)
    (hHigh : ∀ b i, 2 * r ≤ i → act b i = 1)
    (hEdge : ∀ (b : ∀ i, K i), b (2 * r) = 1 → ∀ (y : ∀ i, Gf E (Y i)) j, j < r →
      datum (fun i ↦ act b i * y i) j =
        twoKernelAction kernels (fun i ↦ ↑(b i)) j (datum y j)) :
    IsPairedTensorInvariant kernels r (seesawDatum V J datum r points μ) := by
  intro b hb
  let evaluate := evaluatedTensorAtLevelClasses V J datum r
  have h_eval (y : ∀ i, Gf E (Y i)) : evaluate (fun i ↦ ↑(y i)) = pure (datum y) r :=
    evaluatedTensorAtLevelClasses_mk V J datum hDatum r y
  refine map_weightedCutSum_eq_of_equivariant (fun i ↦ ↑(1 : Gf E (Y i)))
    points μ (2 * r) le_rfl evaluate
    (TensorChain.map (twoKernelAction kernels fun i ↦ ↑(b i)) r) (act b)
    (fun i hi c ↦ (hMem b i hi c).symm) (fun i hi c _ ↦ hWeight b i hi c) (hHigh b) ?_
  intro c
  let y (i : ℕ) := (c i).out
  have hy : (fun i ↦ (y i : Gf E (Y i) ⧸ J i)) = c :=
    funext fun i ↦ QuotientGroup.out_eq' (c i)
  have h_eval_out := h_eval y
  rw [hy] at h_eval_out
  simp only [h_eval_out, ← Quotient.mk_smul_out, h_eval, TensorChain.map_pure]
  exact (pure_congr fun j hj ↦ hEdge b hb y j hj).symm

/-! ## Standard data -/

namespace New.Data

open Seesaw Space TensorChain

/-- A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g`
when it gives the identity with a chain datum for every tame character. -/
def IsSeesawScale {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (scale : ℂˣ) : Prop :=
  ∀ ϑ : (ClassField.TameChar D.E (D.M * D.N)), ∃ Ψ : D.Translations →₀ ℂ,
    IsChainDatum ϑ Ψ (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ) ∧
    ∀ φ : D.RamifiedSourceForm,
      lowerChain ϑ (D.poincareAt g t φ) = (scale : ℂ) • compositeLift ϑ Ψ φ

/-- **Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts
`m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on
the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number
`c ≠ 0` such that every tame character `ϑ` has a chain datum `Ψ` with
`lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where
`𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum
`Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one
for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data
translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor
as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is
admissible and supported at the level, its values are integral away from the modulus of `ϑ` and
bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`. -/
theorem seesaw_identity {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0)) :
    ∃ scale : ℂˣ, IsSeesawScale t g scale := by
  let K (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :=
    levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥
  have h_level (ϑ : (ClassField.TameChar D.E (D.M * D.N))) : K ϑ 0 ≤ D.chosenLevel :=
    (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one (H := ⊥) fun _ hg i ↦
      congrFun (Subgroup.mem_bot.1 hg) (.inl i)
  have cutAt (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) (hj : j + 1 ≤ 2 * D.ϱ + 1) :
      ∃ T, (D.gradingY (j + 1) hj).IsIntegralBoundedOrbitCover
        (K ϑ (j + 1)) ϑ.Q (twistIdele ϑ) (j + 1) T := by
    have h_norm (w : FinPlace D.E) (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :=
      (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ D.piM D.piM_mul_star hw).1
    refine (D.gradingY (j + 1) hj).exists_integralBoundedOrbitCover
      (K ϑ (j + 1)) levelOf_le_stdLevel ϑ.Q (twistIdele ϑ) (j + 1)
      (fun w hw ↦ (valued_twistIdele ϑ w).trans (ite_eq_right hw))
      h_norm ?_
    intro x hx
    obtain ⟨e, h_conj⟩ := (eventually_conj_localCongruence_le ϑ.Q x).exists
    refine ⟨e, fun u hu ↦ conjPow_mem_stdLevel_of_localCongruence hx (levelOf_le_stdLevel hu)
      (fun w hw ↦ h_norm w (.inl hw)) ?_ h_conj⟩
    intro w hw
    exact mem_localCongruence_zero.2
      ⟨mem_stdLevel_iff.1 (levelOf_le_stdLevel hu) w, congrFun (mem_levelOf.1 hu).2 (.inr ⟨w, hw⟩)⟩
  let cuts (ϑ : (ClassField.TameChar D.E (D.M * D.N))) : PositiveStageCuts (K ϑ) (2 * D.ϱ + 1) :=
    fun j hj ↦ (cutAt ϑ j hj).choose
  have h_cuts (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) (hj : j + 1 ≤ 2 * D.ϱ + 1) :=
    (cutAt ϑ j hj).choose_spec
  let points (ϑ : (ClassField.TameChar D.E (D.M * D.N))) : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸ K ϑ i) := fun
    | 0, _ => QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K ϑ 0))
        (IsLevel.isCompact (K := D.chosenLevel))
    | j + 1, hj => cuts ϑ j (Nat.le_of_lt_succ hj)
  let μ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸ K ϑ i) → ℕ := fun
    | 0, _ => fun _ ↦ 1
    | j + 1, hj => coverMultiplicity (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).besselFin
        (stdLevel D.E (D.Y (j + 1))) (points ϑ (j + 1) hj)
  have h_split_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split := isSplitLevel_placesDividingLevelGenerator h_split_mod D.piN_mul_star
  have hπ := Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_split_mod D.piN_mul_star
  have hInitial (b : D.levelX 0) :
      (D.gradingY 0 (Nat.zero_le _)).inclXFin b ∈ (D.chosenLevel (n := D.Y 0)) :=
    (D.gradingY 0 (Nat.zero_le _)).inclXFin_mem_levelOf_of_lastRowCongruenceLevel
      (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (π₀ := D.piN)
      (D.spansLattice_gradingY 0 _) h_split hπ rfl (fun i hi ↦
        (Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
          D.levelPrime h_split_mod D.levelPrime_modEq_one (fun _ ↦ D.nat_lt_of_hasLogBound)
          (fun _ hu ↦ by
            obtain ⟨j, -, hj⟩ := D.isChosen_iff.1 hu
            exact ⟨j, hj⟩) hi).1 i.2.2.1) b.2
  have hPositive (j : ℕ) (hj : j + 1 ≤ 2 * D.ϱ + 1) (b : D.levelX (j + 1)) :
      (D.gradingY (j + 1) hj).inclXFin b ∈ stdLevel D.E (D.Y (j + 1)) :=
    (D.gradingY (j + 1) hj).inclXFin_mem_stdLevel (D.spansLattice_gradingY (j + 1) _)
      hπ (Subgroup.mem_inf.1 b.2).2
  have hCutSpec (ϑ : ClassField.TameChar D.E (D.M * D.N)) :=
    initialCosets_and_besselCuts_spec (m := 2 * D.ϱ + 1) (I := D.Y) (X := D.X) (V := D.spaceY)
      (fun i hi ↦ D.gradingY i hi) (K ϑ) D.chosenLevel (h_level ϑ) levelOf_le_stdLevel
      ϑ.Q (twistIdele ϑ) (fun i ↦ D.levelX i) (fun i hi b ↦ (D.gradingY i hi).inclXFin b)
      (fun _ ↦ hInitial) (fun _ hj b ↦ inclXFin_gradingY_mem_besselFin hj b) hPositive
      (points ϑ) (μ ϑ) (fun _ ↦ rfl) (fun j hi ↦ h_cuts ϑ j (Nat.le_of_lt_succ hi))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hIntegral (ϑ) := fun i hi x hx ↦ ((hCutSpec ϑ).1 i hi x hx).1
  have hDivides (ϑ) := fun i hi x hx ↦ ((hCutSpec ϑ).1 i hi x hx).2
  have hStable (ϑ) := fun i hi b c ↦ ((hCutSpec ϑ).2 i hi b c).1
  have hWeight (ϑ) := fun i hi b c ↦ ((hCutSpec ϑ).2 i hi b c).2
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  let c := topRestrictionCoefficient hm
  have integral_top := integral_eq_mul_inner_restrictToFormY hm
  -- The top function is the coefficient at `l ξ` of the chain of `ϱ + 1` double lifts, on the block
  -- embedding of `integral_eq_mul_inner_restrictToFormY`.
  have h_top_coeff (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) :
      ∃ l : (WeylIndex (D.X (2 * D.ϱ + 2)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ,
        ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (φ : D.SourceForm) (y : ∀ i : ℕ, Gf D.E (D.Y i)), y (2 * D.ϱ + 2) = 1 →
          ∀ k : UnitaryGroups.G D.E (1 : D.InitIndex (2 * D.ϱ + 2) → ℤˣ),
            unfoldStage ϑ t φ ξ y _ le_rfl (D.lastGrading hm) ((D.lastGrading hm).inclX k) =
              algFormCoeff 1 l (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (D.ϱ + 1) φ)
                (.blockEmb (e := .refl (D.InitIndex (2 * D.ϱ + 2) ⊕ Unit)) Sum.elim_one_one.symm
                  (k, 1)) := by
    -- The evaluation `doubleLiftEvalY` of the double lift `i = ϱ` is by definition that of the last
    -- pair.
    obtain ⟨l, hl⟩ := exists_unfoldStage_eq_algFormCoeff t ξ D.ϱ (by omega)
      (D.lastPairData D.ϱ rfl) (D.lastPairPoint D.ϱ rfl)
      (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _)
      (hR := D.doubleLiftEvalY_of_eq D.ϱ rfl) (x := 1)
    refine ⟨l, fun ϑ φ y hy k ↦ ?_⟩
    simpa only [hy, Prod.mk_one_one, mul_one] using! hl ϑ φ y k
  choose l h_stage using h_top_coeff
  let β (i : ℕ) (hi : i ≤ 2 * D.ϱ + 1) : UnitaryGroups.G D.E (D.signsY i) → ENNReal :=
    chosenCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup)
  have hβ (i : ℕ) (hi : i ≤ 2 * D.ϱ + 1) :
      IsCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup) (β i hi) := by
    have : HasCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup)
        (UnitaryGroups.G D.E (D.signsY i)) := hasCutoff_of_proper
    exact isCutoff_chosenCutoff _
  let c₀ := iteratedCutIntegral (m := 2 * D.ϱ + 2) (update 1 0 g)
    (stdLevelIndex (D.chosenLevel (n := D.Y 0)))
    (fun i hi ↦ (D.gradingY i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel D.E (D.Y i)) (β i (Nat.le_of_lt_succ hi)))
    (2 * D.ϱ + 1) (Nat.lt_succ_self _) (c ∘ l)
  have h_sum := lowerChainCutScale_spec t g _ le_rfl (D.lastGrading hm) (by omega) (c ∘ l) β hβ
  let evaluate (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :=
    ThetaLift.Seesaw.evaluatedTensorAtLevelClasses (fun j ↦ stdSpace D.E (D.X j))
      (K ϑ) (evaluatedDatum ϑ) (D.ϱ + 1)
  have h_eval (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ i : ℕ, Gf D.E (D.Y i)) :
      evaluate ϑ (fun i ↦ ↑(y i)) = pure (evaluatedDatum ϑ y) (D.ϱ + 1) :=
    ThetaLift.Seesaw.evaluatedTensorAtLevelClasses_mk
      (fun j ↦ stdSpace D.E (D.X j)) (K ϑ) (evaluatedDatum ϑ)
      (evaluatedDatum_eq_of_mk_eq ϑ) (D.ϱ + 1) y
  let tensor (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :=
    ThetaLift.Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (K ϑ)
      (evaluatedDatum ϑ) (D.ϱ + 1) (points ϑ) (μ ϑ)
  have hInvariant (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :
      IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1) (tensor ϑ) := by
    let bY (b : ∀ i, D.levelX i) (i : ℕ) : Gf D.E (D.Y i) :=
      if hi : i < 2 * D.ϱ + 2 then (D.gradingY i).inclXFin (b i) else 1
    refine isPairedTensorInvariant_seesawDatum (fun j ↦ stdSpace D.E (D.X j))
      (K ϑ) (D.liftKernel ϑ) (evaluatedDatum ϑ) (evaluatedDatum_eq_of_mk_eq ϑ)
      (D.ϱ + 1) (points ϑ) (μ ϑ) bY ?_ ?_ ?_ ?_
    · intro b i hi c
      have hBelow : i < 2 * D.ϱ + 2 := by omega
      simpa only [bY, dite_eq_left hBelow] using hStable ϑ i hBelow (b i) c
    · intro b i hi c
      have hBelow : i < 2 * D.ϱ + 2 := by omega
      simpa only [bY, dite_eq_left hBelow] using hWeight ϑ i hBelow (b i) c
    · intro b i hi
      exact dite_eq_right hi.not_gt
    · intro b hb y i hi
      have hb_top : b (2 * D.ϱ + 2) = 1 := hb
      have h_lower (j : ℕ) (hj : j < 2 * D.ϱ + 2) : bY b j = (D.gradingY j).inclXFin (b j) :=
        dite_eq_left hj
      have h_top : bY b (2 * D.ϱ + 2) = (D.lastGrading D.m_eq_two_mul_varrho_add_two).inclXFin 1 := by
        simp [bY]
      simp only [twoKernelAction, evaluatedDatum, evaluatedPairDatum, ← Prod.mk_mul_mk,
        map_mul, Module.End.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · -- An earlier double lift is evaluated by a middle pair, which commutes with its three groups.
        simp (disch := lia) only [D.doubleLiftEvalY_of_lt i hi', h_lower]
        exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
          (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ rfl _ _
      · -- The last double lift is evaluated by the last pair; there both `bY` and `b` end in `1`.
        simp (disch := lia) only [D.doubleLiftEvalY_of_eq D.ϱ rfl, h_lower, h_top, hb_top]
        exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
          (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ (map_one _) _ _
  have h_chain (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (φ : D.RamifiedSourceForm) :
      compUpTo (liftY ϑ) (2 * D.ϱ + 2) (D.poincareAt g t φ).val =
        c₀ • restrictToFormY hm (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (tensor ϑ)) := by
    refine eq_smul_map_weightedCutSum_of_inner (m := 2 * D.ϱ + 2) le_rfl
      (fun i ↦ ↑(1 : Gf D.E (D.Y i)))
      (points ϑ)
      (μ ϑ)
      (evaluate ϑ) (restrictToFormY hm ∘ₗ pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ) ?_
    intro x
    let L := innerₛₗ ℂ x ∘ₗ restrictToFormY hm ∘ₗ
      pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
    have h_top (ξ : ∀ i, GInf D.E (D.signsY i)) (y : ∀ i, Gf D.E (D.Y i)) (hy : y (2 * D.ϱ + 2) = 1) :
        (D.lastGrading hm).ratBessel.quotMeasure[
          unfoldStage ϑ t φ ξ y _ le_rfl (D.lastGrading hm) * star x.val] =
          c (l ξ) * L (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
      (integral_top _ x (h_stage ξ ϑ φ y hy)).trans (by simp [c, L, doubleLiftChain])
    exact h_sum ϑ (points ϑ) (μ ϑ) rfl rfl (fun j hj ↦ h_cuts ϑ j (Nat.le_of_lt_succ hj))
      (fun _ _ ↦ rfl) φ ⟨_, x.2.conj⟩ _ fun ξ y _ hy ↦ by
      rw [h_eval, h_top ξ y hy, comp_apply]
      rfl
  let d := (residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.m)
  let B : ℝ := (residueMatrixCardBound D.M D.f (D.n D.m)) ^ (2 * D.ϱ + 2)
  let vac := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
    (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
    (P.vacuumScale D.towerExp) (D.ϱ + 1)
  let admissible (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :=
    Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E))
  let restrict (j : ℕ) (hj : D.m = j) :=
    D.restrictToY ∘ₗ (LinearEquiv.cast (R := ℂ) (M := fun j ↦ D.FormX j) hj.symm).toLinearMap
  let vacuumScale := gluedScaledVacuumScale (fun j ↦ stdSpace D.E (D.X j))
    (P.vacuumScale D.towerExp) D.evaluatedDatumScale (D.ϱ + 1)
  refine ⟨(normUnit (c₀ * vacuumScale / d))⁻¹, ?_⟩
  refine Seesaw.seesawScale_of_admissibleTensors
    (poincare := (D.poincareAt g t).comp D.RamifiedSourceForm.subtype)
    (lower := lowerChain) (upper := fun ϑ φ ↦ pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ)
    (restrict := restrict _ hm) (vac := vac)
    (tensor := tensor)
    (A := admissible)
    (A' := fun ϑ ↦ admissible ϑ ∩
      ThetaLift.Seesaw.translationsSupportedOn D.X
      {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
    (n := fun ϑ ↦ ϑ.normQ) (bounded := fun ϑ ↦ ϑ.Q = ∅) (B := fun _ ↦ B)
    (invariant := fun ϑ z ↦ IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1) z)
    (datumOK := fun ϑ Ψ ↦ IsChainDatum ϑ Ψ (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ))
    (d := d) (by simp [d, residueMatrixCardBound, NeZero.ne D.M])
    (fun _ _ hAdm hInv ↦ ⟨hAdm, hInv⟩)
    (fun ϑ ↦ D.gluedVacuumScale_seesawDatum_spec ϑ (points ϑ) (μ ϑ) (hIntegral ϑ) (hDivides ϑ))
    (fun _ _ hx ↦ by
      obtain ⟨hy, h_vac⟩ := gluedScaledVacuumTensor_restrictChainTranslation
        P D.towerExp D.X D.piMBar (M := D.M)
        (by simpa only [piM, star_star] using D.piM_mul_star)
        (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N) (D.ϱ + 1)
        (by simpa only [piM] using hx)
      exact ⟨1, .one, _, hy, by simpa only [one_smul] using h_vac⟩) ?_ ?_
  · intro ϑ b hb
    simp only [_root_.map_smul, hInvariant ϑ b hb]
  · intro ϑ φ
    have h_alg {j : ℕ} (hj : D.m = j) {ψ : D.FormX j}
        (h : compUpTo (liftY ϑ) j (D.poincareAt g t φ).val = restrictToFormY hj ψ) :
        lowerChain ϑ (D.poincareAt g t φ) = restrict j hj ψ := by
      subst j
      exact (toAlgForm _ D.isHCParam_paramY).eq_symm_apply.1 h
    rw [← _root_.map_smul]
    exact h_alg hm ((h_chain ϑ φ).trans (_root_.map_smul ..).symm)

end New.Data

end SeesawTheorem

end
