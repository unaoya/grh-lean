module

public import AutomorphicTheory.ThetaLift.Weil.Periods.Unfolding
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselUnfoldingChain
public import AutomorphicTheory.ThetaLift.Weil.Periods.PairedBesselCoefficients
public import AutomorphicTheory.ThetaLift.EdgePairs.ZeroTermLatticeMaps
public import New.UpperBound.Seesaw.Sandwich
public import New.ThetaLift.LowerRow.RowChain
public import New.ThetaLift.UpperRow.RamifiedLiftVanishing
public import AutomorphicTheory.ThetaLift.EdgePairs.DoubleUnfoldingCoefficients
public import New.UpperBound.Seesaw.EdgePairEvaluation

/-!
# Unfolding the chain of lifts: double lifts and the functions of the unfolding

A double theta integral over two definite unitary groups is a coefficient of the composite of two
lifts. Two unfolding steps give the double lift of the finite evaluation. Starting from `𝒲_φ`, each
unfolding step then gives an equivariant function on the next group `R_j`.

## Main definitions and results

* `New.Data.unfoldStage`: the function `𝒲_{k+1}` that the first `k + 1` unfolding steps leave;
  `New.Data.exists_unfoldStage_eq_algFormCoeff` evaluates it after each double lift.

Notions from other files:
* `ThetaLift.Seesaw.DoubleLiftData.doubleBesselMeanFactor_spec`: take the product of two
  constant terms. Integrate it over the Bessel subgroup `UnitaryGroups.Grading.besselGroup` of `Y'`, and over
  that of `Y` against an equivariant function `W`. The result is an integral over the unitary group
  of `X`. Its integrand is `W` times a constant times a theta integral over the unitary group of
  `X'`. The theta integral is of the datum translated by `ThetaLift.Seesaw.stackedStringMap` and cut down
  along `ThetaLift.Seesaw.DoubleLiftData.splitting`.
* `UnitaryGroups.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors; `Y.inclX` embeds the unitary group of `X`.
* `ThetaLift.Seesaw.DoubleLiftData`: For gradings `Y, Y', Y''` of `V, V', V''`, it identifies the
  grade-zero part of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus hyperbolic planes.
* `UnitaryGroups.Space.Splitting.zeroTerm`: For a splitting with frames `i`, `k`, the map that sends a datum f
  to y ↦ the mean of f(i y + k b) over adelic vectors b modulo rational ones.
* `Weil.Seesaw.flipSum`: For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its
  form negated and V''.
* `ThetaLift.Seesaw.stackedStringMap`: The adelic map (T*, T') from V' to V⁻ ⊕ V'', where
  `T = Y.stringMap Y'` and `T' = Y'.stringMap Y''`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

/-!
## Two unfolding steps and the double lift of the finite evaluation

Notation as in `New.UpperBound.Seesaw.EdgePairEvaluation`. `D : ThetaLift.Seesaw.DoubleLiftData X'' q Y Y'
Y''` describes three graded spaces `V, V', V''` with definite parts. `Weil.Seesaw.arrowProduct` joins
data on `Hom (V, V')` and `Hom (V', V'')`, and `Weil.Seesaw.tripleWeil` is the joint Weil action.
`UnitaryGroups.stdSpace E X` is the standard definite space on `X`, and `(stdSpace E X).quotMeasure`
integrates over its unitary group modulo rational points. `UnitaryGroups.Grading.constTermAtStringMap` is the
constant term at the map `Y.stringMap Y'` along maps of positive degree. `AutomorphicForm.algFormCoeff 1 t φ` is
the coefficient of an algebraic form `φ` at a linear form `t`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

/-! ## The functions produced by the unfolding -/

namespace New.Data

open scoped Pointwise

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Seesaw Space Grading stdLattice Rows Prod Modulus ProbabilityTheory TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

/-- The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and
`γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. -/
noncomputable def unfoldStageOn :
    ∀ (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1), (D.gradingY k hk).besselGroup → ℂ :=
  unfoldBesselChainFromForm (m := 2 * D.ϱ + 1) (fun j hj ↦ D.gradingY j hj)
    (fun j ↦ D.chainChar ϑ (j + 1)) (datumY ϑ) t φ.1 (fun j ↦ (ξ j, y j))

/-- The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. -/
noncomputable def unfoldStage (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} {s : ℕ} [Fintype X]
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
lemma exists_unfoldStage_eq_algFormCoeff_of_sourceFn (ξ : ∀ k : ℕ, GInf D.E (D.signsY k))
    (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1)
    {X q : Type} {s : ℕ} [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (gₐ : UnitaryGroups.G D.E (homSigns (D.signsY (2 * i + 1))
      (Sum.elim (-D.signsY (2 * i)) (D.signsY (2 * i + 2)))))
    (hgₐ : R.splitting.IsAdapted gₐ 1)
    (hR : D.doubleLiftEvalY i = R.finEval gₐ) (x : GInf D.E (D.signsY (2 * i + 2)))
    (l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ l'' : (WeylIndex (D.X (2 * i + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
        (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (ψ : AlgForm (E := D.E) (D.X (2 * i)) D.columnCount (D.lastEntry (2 * i))),
      unfoldStageOn ϑ t φ ξ y (2 * i) hi.le = (D.gradingY (2 * i) hi.le).sourceFn l ψ →
      ∀ g : UnitaryGroups.G D.E (1 : X → ℤˣ),
        unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l'' (liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
          (evaluatedDatum ϑ y i) ψ) (R.embX g) := by
  -- Combine the real parts at the adapted point. The generic coefficient formula
  -- uses this vector for every choice of the finite data.
  let v₀ := realPairWeil (D.gridWeight true (2 * i) (D.Y (2 * i)))
    (D.gridWeight true (2 * i) (D.Y (2 * i + 1))) (ξ (2 * i), ξ (2 * i + 1))
    (Fock.polyVector _ (D.harmonicY (2 * i)))
  let v₁ := realPairWeil (D.gridWeight true (2 * i + 1) (D.Y (2 * i + 1)))
    (D.gridWeight true (2 * i + 1) (D.Y (2 * i + 2))) (ξ (2 * i + 1), x)
    (Fock.polyVector _ (D.harmonicY (2 * i + 1)))
  let v := R.realZeroTerm gₐ v₀ v₁
  have lift (j : ℕ) : IsThetaLift D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (fun ϑ : D.TameChar ↦ rankTwist (D.chainChar ϑ (j + 1)))
      fun ϑ : D.TameChar ↦ (D.liftKernel ϑ j).lift :=
    isThetaLift_thetaKernel (by simp)
  obtain ⟨l'', hl''⟩ := R.exists_unfoldStep_unfoldStep_eq_algFormCoeff
    (lift (2 * i)) (lift (2 * i + 1)) v l
  refine ⟨l'', fun ϑ t φ y ψ hψ g ↦ ?_⟩
  have h_zeroTerm :
      R.splitting.zeroTerm (homHeisenbergOp
        (stackedStringMap (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi) Y)
        (arrowProduct
          (twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1)))
            ((ξ (2 * i), y (2 * i)), ξ (2 * i + 1), y (2 * i + 1)) (datumY ϑ (2 * i)))
          (twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1 + 1)))
            ((ξ (2 * i + 1), y (2 * i + 1)), x, y (2 * i + 2)) (datumY ϑ (2 * i + 1))))) =
        integrated ((stdSpace D.E (D.X (2 * i + 1))).hom
            (flipSum (stdSpace D.E (D.X (2 * i))) (stdSpace D.E (D.X (2 * i + 2)))))
          v (arrowTensor (evaluatedDatum ϑ y i)) := by
    simpa +instances only [v, v₀, v₁, evaluatedDatum, evaluatedPairDatum, translatedPointDatumY,
      hR, pairWeil_integrated_all] using! R.zeroTerm_arrowProduct_integrated gₐ hgₐ v₀ v₁
      (translatedPointDatumY ϑ y (2 * i)) (translatedPointDatumY ϑ y (2 * i + 1))
  have h_result := hl'' ϑ (datumY ϑ (2 * i)) (datumY ϑ (2 * i + 1))
    (ξ (2 * i), y (2 * i)) (ξ (2 * i + 1), y (2 * i + 1)) (x, y (2 * i + 2))
    (evaluatedDatum ϑ y i) ψ h_zeroTerm g
  rw [← hψ] at h_result
  exact h_result

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
set_option synthInstance.maxSize 512 in
/-- At an even stage `2 i` there is a linear form `l`, independent of the tame character `ϑ`, the
source form `φ` and the finite points `y`, such that the function `unfoldStageOn` that `2 i`
unfolding steps leave on the Bessel group `R_{2i}` is `sourceFn l (Θ φ)`: it is equivariant for the
unipotent character and equals the coefficient of `Θ φ` at `l` on U(X_{2i}). Here `Θ` is the
composite `doubleLiftChain` of the first `i` pairs of theta lifts between the definite spaces `X_k`,
with kernels `D.liftKernel ϑ` and finite data `evaluatedDatum ϑ y`. -/
lemma exists_unfoldStageOn_even_eq_sourceFn (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i ≤ 2 * D.ϱ + 1) :
    ∃ l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
        unfoldStageOn ϑ t φ ξ y (2 * i) hi =
          (D.gradingY (2 * i) hi).sourceFn l
            (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) := by
  let A := D.TameChar × D.SourceForm × (∀ k : ℕ, Gf D.E (D.Y k))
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
lemma exists_unfoldStage_eq_algFormCoeff (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1) {X q : Type} {s : ℕ}
    [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (gₐ : UnitaryGroups.G D.E (homSigns (D.signsY (2 * i + 1))
      (Sum.elim (-D.signsY (2 * i)) (D.signsY (2 * i + 2)))))
    (hgₐ : R.splitting.IsAdapted gₐ 1)
    (hR : D.doubleLiftEvalY i = R.finEval gₐ) (x : GInf D.E (D.signsY (2 * i + 2))) :
    ∃ l : (WeylIndex (D.X (2 * i + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (g : UnitaryGroups.G D.E (1 : X → ℤˣ)),
      unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ)
          (R.embX g) := by
  choose l hl using exists_unfoldStageOn_even_eq_sourceFn t ξ i hi.le
  choose l'' hl'' using exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ i hi R gₐ hgₐ hR x l
  exact ⟨l'', fun ϑ φ y ↦ hl'' ϑ t φ y _ (hl ϑ φ y)⟩

end Stages

end New.Data
