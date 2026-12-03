module

public import AutomorphicTheory.ThetaLift.Weil.Periods.FirstLiftPeriod
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitCuts
public import AutomorphicTheory.ThetaLift.Weil.Periods.GradedTestForms
public import AutomorphicTheory.ThetaLift.Weil.Periods.TransposedLift
public import AutomorphicTheory.ThetaLift.Weil.Periods.UnfoldedCutPeriod
public import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization
public import AutomorphicTheory.ThetaLift.Weil.IteratedCutIntegrals
public import New.ThetaLift.LowerRow.RowChain
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import New.ThetaLift.UpperRow.TranslationSupport
public import New.UpperBound.ChainCoefficientBounds
public import New.UpperBound.Seesaw.WeightedLevelClasses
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
* `liftY ϑ j`, `lowerChainUpTo ϑ j`: the theta lift from `Y_j` to `Y_(j+1)` with twist `ϑ`,
  normalised by the index of its level, and the composite of the first `j` lifts.
* `D.poincareAt g t`: the Poincaré map `𝒫` from forms on `X_0` to forms on `Y_0`.
* `Grading`, `unfoldStage`: a grading of a space, with its Bessel group `R`, and the function `𝒲`
  that is left after some steps of unfolding.
* `weightedCutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
  them.

In the notation of the comments the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist
`ϑ`: `Θ_ξ = lowerChainUpTo ϑ`, `J_ξ(Y_j) = levelY ϑ j`. A `ξ` by itself is the tuple of real parts
of the outer variables. The lattice stabiliser `stdLevel` is written `J°`, and the index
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

section SeesawTheorem

open MeasureTheory Function Finset MulAction
open scoped ProbabilityTheory
namespace New.Data
open Seesaw Space TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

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
lemma lowerChainCutScale_spec
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] {s : ℕ} (Y : Grading (D.spaceY (k + 1)) D.N X s)
    (hs : s = 2 * D.ϱ + 1 - (k + 1)) (a : (∀ i : ℕ, GInf D.E (D.signsY i)) → ℂ) :
    ∀ (β : ∀ i : ℕ, i ≤ 2 * D.ϱ + 1 → UnitaryGroups.G D.E (D.signsY i) → ENNReal)
      (_hβ : ∀ i (hi : i ≤ k), IsCutoff (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup)
        (β i (hi.trans hk)))
      (ϑ : D.TameChar) (points : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸ levelY ϑ i))
      (μ : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℕ)
      (_hZero : points 0 (Nat.zero_lt_succ _) =
        QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := levelY ϑ 0))
          (IsLevel.isCompact (K := D.chosenLevel)))
      (_hZeroWeight : μ 0 (Nat.zero_lt_succ _) = fun _ ↦ 1)
      (_hCover : ∀ j (hj : j + 1 < 2 * D.ϱ + 2),
        (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).IsIntegralBoundedOrbitCover
          (levelY ϑ (j + 1)) ϑ.Q (twistIdele ϑ) (j + 1) (points (j + 1) hj))
      (_hCoverWeight : ∀ j (hj : j + 1 < 2 * D.ϱ + 2),
        μ (j + 1) hj = coverMultiplicity (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).besselFin
          (stdLevel D.E (D.Y (j + 1))) (points (j + 1) hj))
      (φ : D.RamifiedSourceForm) (z : D.ConjFormY (k + 1))
      (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℂ)
      (_h_period : ∀ (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i)),
        y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
          Y.ratBessel.quotMeasure[unfoldStage ϑ t φ ξ y k hk Y * z.val] = a ξ * S fun i : ℕ ↦ y i),
      ∫ h : UnitaryGroups.G D.E (D.signsY (k + 1)),
        z h * lowerChainUpTo ϑ (k + 1) (D.poincareAt g t φ) h ∂(D.spaceY (k + 1)).quotMeasure =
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
      z.form h * lowerChainUpTo ϑ (i + 1) (D.poincareAt g t φ) h ∂(D.spaceY (i + 1)).quotMeasure
  let factors (i : ℕ) (hi : i < 2 * D.ϱ + 2) (z : testForm i)
      (a : (∀ j, GInf D.E (D.signsY j)) → ℂ)
      (S : (∀ j, Gf D.E (D.Y j) ⧸ levelY ϑ j) → ℂ) : Prop :=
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
      (fun i ↦ (update y j x i : Gf D.E (D.Y i) ⧸ levelY ϑ i)) = update (fun i ↦ ↑(y i)) j ↑x :=
    funext (apply_update (fun i ↦ QuotientGroup.mk (s := levelY ϑ i)) y j x)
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
      have h_term (c : Gf D.E (D.Y 0) ⧸ levelY ϑ 0)
          (hc : c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := levelY ϑ 0))
            (IsLevel.isCompact (K := D.chosenLevel))) :
          z₀.grading.ratBessel.quotMeasure[
            unfoldStage ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 h_zero z₀.grading * z₀.form.val] =
            a (update 1 0 g) * (μ 0 (Nat.zero_lt_succ _) c : ℂ)⁻¹ •
              S (update (fun i : ℕ ↦ ↑(1 : Gf D.E (D.Y i))) 0 c) := by
        have hChosen : c.out ∈ D.chosenLevel := (QuotientGroup.mk_mem_compactSubgroupCosets (IsLevel.isOpen (K := levelY ϑ 0))
        (IsLevel.isCompact (K := D.chosenLevel)) (levelY_le_chosenLevel ϑ 0)).1
          (by rwa [QuotientGroup.out_eq'])
        rw [h_period _ _ (by simpa only [update_self] using hChosen)
          rfl, mk_update, QuotientGroup.out_eq']
        simp [hZeroWeight]
      have hm : 0 < D.m := lt_m_of_le h_zero
      have : FiniteDimensional ℂ ((D.spaceY 0).levelFormSubmodule
          (FormKernel.ofHC D.paramW (D.signsY 0)) D.chosenLevel 1) :=
        inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0)))
      have h_first := (D.gradingY 0 h_zero).integral_mul_firstLift_besselRieszMap
        z₀.grading (odd_two_mul_add_one D.ϱ) (levelY ϑ 0) D.chosenLevel
        (levelY_le_chosenLevel ϑ 0) levelOf_le_stdLevel
        (e₀ := FormKernel.ofHC D.paramW (D.signsY 0))
        (e₁ := typeKernel (D.paramY 1) (D.signsY 1))
        D.SourceForm g t φ (rankTwist (D.chainChar ϑ 1)) (datumY ϑ 0)
        (isArrow_thetaKernelY_datumY ϑ hm) (isArrow_swap_thetaKernelY_datumY ϑ hm)
        z₀.form (hasLevel_transposedLiftY ϑ hm z₀.form)
      refine h_first.trans ?_
      rw [mul_assoc, weightedCutSumAt, hZero, mul_sum _ _ (a _)]
      exact congrArg _ (sum_congr rfl h_term))
    (fun i hi z ↦ integral_mul_liftY ϑ (lt_m_of_le (hi.trans hk)) z.form _)
    (by
      intro i hi z a S h_period ξ y hy_zero hy_top
      have hPos : i + 1 < 2 * D.ϱ + 2 := hi.trans_lt (Nat.lt_succ_of_le hk)
      have hk : i + 1 ≤ 2 * D.ϱ + 1 := Nat.le_of_lt_succ hPos
      let Y₀ := D.gradingY (i + 1) hk
      let z' : D.ConjFormY (i + 1) := transposedLiftY ϑ (i + 1) z.form
      let f : UnitaryGroups.G D.E (D.signsY (i + 1)) → ℂ := unfoldStage ϑ t φ ξ y i (by omega) Y₀ * z'.1
      have h_cut : Y₀.IsIntegralBoundedOrbitCover
          (levelY ϑ (i + 1)) ϑ.Q (twistIdele ϑ) (i + 1) (points (i + 1) hPos) := hCover i _
      have h_bounded (x : UnitaryGroups.G D.E (D.signsY (i + 1))) (hx : f x ≠ 0) :
          Y₀.HasBoundedOrbit (twistIdele ϑ).val (i + 1) x.2 :=
        .of_forall fun r ↦
          hasLatticeBounds_of_unfoldStage_ne_zero ϑ t φ ξ y φ.property hy_zero i hk x.1 x.2
            (left_ne_zero_of_mul hx)
      -- The recursion, with `x` as the outer variable of index `i + 1`.
      have h_step (x : UnitaryGroups.G D.E (D.signsY (i + 1))) :
          ∫ r : Y₀.besselGroup, f (r * x) ∂Y₀.besselMeasure =
            stdLevelIndex (levelY ϑ (i + 1)) *
              (a (update ξ (i + 1) x.1) * S (update (fun i : ℕ ↦ ↑(y i)) (i + 1) ↑x.2)) := by
        have h_next := h_period (update ξ (i + 1) x.1) (update y (i + 1) x.2)
          (by rwa [update_of_ne (by omega)]) (by rwa [update_of_ne (by omega)])
        let ξ' := update ξ (i + 1) x.1
        let y' := update y (i + 1) x.2
        have h_update :
            unfoldStage ϑ t φ ξ' y' i (Nat.le_of_succ_le hk) Y₀ =
              unfoldStage ϑ t φ ξ y i (Nat.le_of_succ_le hk) Y₀ := by
          unfold unfoldStage
          exact unfoldBesselStageFromForm_update
            (I := D.Y) (X := D.X) (m := 2 * D.ϱ + 1) (V := D.spaceY)
            (fun k hk ↦ D.gradingY k hk)
            (fun k ↦ D.chainChar ϑ (k + 1)) (datumY ϑ) t φ.1.1
            ξ y x.1 x.2 i (Nat.le_of_succ_le hk) i.lt_succ_self Y₀
        have h_succ (r : Y₀.besselGroup) :
            unfoldStageOn ϑ t φ ξ' y' (i + 1) hk r =
              unfoldStage ϑ t φ ξ' y' i (Nat.le_of_succ_le hk) Y₀
                (r.val * (ξ' (i + 1), y' (i + 1))) := by
          unfold unfoldStageOn unfoldStage
          exact unfoldBesselChainFromForm_succ (I := D.Y) (X := D.X) (V := D.spaceY) (m := 2 * D.ϱ + 1)
            (fun k hk ↦ D.gradingY k hk) (fun k ↦ D.chainChar ϑ (k + 1))
            (datumY ϑ) t φ.1.1 (fun k ↦ (ξ' k, y' k)) i hk r
        let := z.indexFintype
        let := z.indexDecidableEq
        rw [← mk_update, ← h_next]
        have h_transfer :
            ∫ r : Y₀.besselGroup, unfoldStageOn ϑ t φ ξ' y' (i + 1) hk r *
              z' (r.val * (ξ' (i + 1), y' (i + 1))) ∂Y₀.besselMeasure =
              stdLevelIndex (levelY ϑ (i + 1)) * z.grading.ratBessel.quotMeasure[
                unfoldStage ϑ t φ ξ' y' (i + 1) hk z.grading * z.form.val] :=
          Grading.integral_mul_transposedFormLift (Y := Y₀) z.grading
            (rankTwist (D.chainChar ϑ (i + 1 + 1))) (datumY ϑ (i + 1))
            (levelY ϑ (i + 1)) (ξ' (i + 1), y' (i + 1))
            (h_equiv ξ' y' (i + 1) hk)
            z.form (isArrow_swap_thetaKernelY_datumY ϑ (lt_m_of_le hk))
        refine Eq.trans ?_ h_transfer
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        change unfoldStage ϑ t φ ξ y i (by omega) Y₀ (r.val * x) * z' (r.val * x) =
          unfoldStageOn ϑ t φ ξ' y' (i + 1) hk r * z' (r.val * (ξ' (i + 1), y' (i + 1)))
        rw [h_succ, h_update]
        simp only [ξ', y', update_self]
      have hk' := Nat.le_of_succ_le hk
      rw [hCoverWeight]
      exact Grading.integral_unfoldStep_mul_form_eq_cutIntegral (Y := D.gradingY i hk') Y₀
        (rankTwist (D.chainChar ϑ (i + 1)))
        (twistedPairWeil (rankTwist (D.chainChar ϑ (i + 1))) ((ξ i, y i), 1) (datumY ϑ i))
        (h_equiv ξ y i hk') z'
        (isRapid_conjFormY (lt_m_of_le hk') z') (β (i + 1) hk) (hβ _ hi) h_cut
        (fun x ↦ a (update ξ (i + 1) x))
        (fun q ↦ S (update (fun i : ℕ ↦ ↑(y i)) (i + 1) q))
        h_bounded (fun x _ ↦ h_step x))
    { index := X, grading := Y, form := z } a S h_period


end Unfolding

/-- A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g`
when it gives the identity with a chain datum for every tame character. -/
def IsSeesawScale {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (scale : ℂˣ) : Prop :=
  ∀ ϑ : D.TameChar, ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ D.seesawChainCoeffBound ∧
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
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0)) :
    ∃ scale : ℂˣ, IsSeesawScale t g scale := by
  have cutAt (ϑ : D.TameChar) (j : ℕ) (hj : j + 1 ≤ 2 * D.ϱ + 1) :
      ∃ T, (D.gradingY (j + 1) hj).IsIntegralBoundedOrbitCover
        (levelY ϑ (j + 1)) ϑ.Q (twistIdele ϑ) (j + 1) T :=
    (D.gradingY (j + 1) hj).exists_integralBoundedOrbitCover
      (levelY ϑ (j + 1)) levelOf_le_stdLevel ϑ.Q (twistIdele ϑ) (j + 1)
      (fun w hw ↦ (valued_twistIdele ϑ w).trans (ite_eq_right hw))
      (fun _ hw ↦ (D.normQ_mem_and_notMem_of_mem_Q ϑ hw).1)
      (conjCongruenceExponent ϑ) (fun _ hx ↦ conjPow_mem_stdLevel ϑ hx)
  let cuts (ϑ : D.TameChar) : PositiveStageCuts (levelY ϑ) (2 * D.ϱ + 1) :=
    fun j hj ↦ (cutAt ϑ j hj).choose
  have h_cuts (ϑ : D.TameChar) (j : ℕ) (hj : j + 1 ≤ 2 * D.ϱ + 1) :=
    (cutAt ϑ j hj).choose_spec
  let points (ϑ : D.TameChar) : ∀ i : ℕ, i < 2 * D.ϱ + 2 → Finset (Gf D.E (D.Y i) ⧸ levelY ϑ i) := fun
    | 0, _ => QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := levelY ϑ 0))
        (IsLevel.isCompact (K := D.chosenLevel))
    | j + 1, hj => cuts ϑ j (Nat.le_of_lt_succ hj)
  let μ (ϑ : D.TameChar) : ∀ i : ℕ, i < 2 * D.ϱ + 2 → (Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℕ := fun
    | 0, _ => fun _ ↦ 1
    | j + 1, hj => coverMultiplicity (D.gradingY (j + 1) (Nat.le_of_lt_succ hj)).besselFin
        (stdLevel D.E (D.Y (j + 1))) (points ϑ (j + 1) hj)
  have hIntegral (ϑ : D.TameChar) (i : ℕ) (hi : i < 2 * D.ϱ + 2) (x : Gf D.E (D.Y i))
      (hx : ↑x ∈ points ϑ i hi) : x ∈ localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} := by
    cases i with
    | zero =>
      have hChosen : x ∈ D.chosenLevel :=
        (QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact
          (levelY_le_chosenLevel ϑ 0)).1 hx
      exact stdLevel_le_localLevel (levelOf_le_stdLevel hChosen)
    | succ j => exact (h_cuts ϑ j (Nat.le_of_lt_succ hi)).integral x hx
  have hDivides (ϑ : D.TameChar) (i : ℕ) (hi : i < 2 * D.ϱ + 2) (x : Gf D.E (D.Y i))
      (hx : ↑x ∈ points ϑ i hi) :
      μ ϑ i hi x ∣ ϑ.normQ ^ Seesaw.divisorPowerExponent (μ ϑ i hi x) := by
    cases i with
    | zero => exact one_dvd _
    | succ j => exact (h_cuts ϑ j (Nat.le_of_lt_succ hi)).multiplicity_dvd_explicit_pow x hx
  have hStable (ϑ : D.TameChar) (i : ℕ) (hi : i < 2 * D.ϱ + 2)
      (b : D.levelX i) (c : Gf D.E (D.Y i) ⧸ levelY ϑ i) :
      c ∈ points ϑ i hi ↔ (D.gradingY i (Nat.le_of_lt_succ hi)).inclXFin b • c ∈ points ϑ i hi := by
    cases i with
    | zero =>
      induction c using QuotientGroup.induction_on with | H x =>
      simp only [Quotient.smul_mk, points,
        QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact (levelY_le_chosenLevel ϑ 0)]
      exact (mul_mem_cancel_left (inclXFin_mem_chosenLevel b.2)).symm
    | succ j =>
      let Y := D.gradingY (j + 1) (Nat.le_of_lt_succ hi)
      have hLevel : Y.inclXFin b ∈ stdLevel D.E (D.Y (j + 1)) :=
        Y.inclXFin_mem_stdLevel (D.spansLattice_gradingY (j + 1) _)
          D.isSplitSquarefree_piNIdele (Subgroup.mem_inf.1 b.2).2
      exact (h_cuts ϑ j _).mem_iff_smul_mem
        ⟨_, inclXFin_gradingY_mem_besselFin (Nat.le_of_lt_succ hi) b⟩ hLevel c
  have hWeight (ϑ : D.TameChar) (i : ℕ) (hi : i < 2 * D.ϱ + 2)
      (b : D.levelX i) (c : Gf D.E (D.Y i) ⧸ levelY ϑ i) :
      μ ϑ i hi ((D.gradingY i (Nat.le_of_lt_succ hi)).inclXFin b • c) = μ ϑ i hi c := by
    cases i with
    | zero => rfl
    | succ j => exact coverMultiplicity_smul _ ⟨_, inclXFin_gradingY_mem_besselFin (Nat.le_of_lt_succ hi) b⟩ c
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  let c := topRestrictionCoefficient hm
  have integral_top := integral_eq_mul_inner_restrictToFormY hm
  -- The top function is the coefficient at `l ξ` of the chain of `ϱ + 1` double lifts, on the block
  -- embedding of `integral_eq_mul_inner_restrictToFormY`.
  have h_top_coeff (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) :
      ∃ l : (WeylIndex (D.X (2 * D.ϱ + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
        ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ i : ℕ, Gf D.E (D.Y i)), y (2 * D.ϱ + 2) = 1 →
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
  let evaluate (ϑ : D.TameChar) :
      (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → D.ChainTensor :=
    ThetaLift.Seesaw.evaluatedTensorAtLevelClasses (fun j ↦ stdSpace D.E (D.X j))
      (levelY ϑ) (evaluatedDatum ϑ) (D.ϱ + 1)
  have h_eval (ϑ : D.TameChar) (y : ∀ i : ℕ, Gf D.E (D.Y i)) :
      evaluate ϑ (fun i ↦ ↑(y i)) = pure (evaluatedDatum ϑ y) (D.ϱ + 1) :=
    ThetaLift.Seesaw.evaluatedTensorAtLevelClasses_mk
      (fun j ↦ stdSpace D.E (D.X j)) (levelY ϑ) (evaluatedDatum ϑ)
      (evaluatedDatum_eq_of_mk_eq ϑ) (D.ϱ + 1) y
  let tensor (ϑ : D.TameChar) : D.ChainTensor :=
    ThetaLift.Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (levelY ϑ)
      (evaluatedDatum ϑ) (D.ϱ + 1) (points ϑ) (μ ϑ)
  have hInvariant (ϑ : D.TameChar) : (tensor ϑ).IsInvariant ϑ := by
    intro b hb_top
    let bY (i : ℕ) : Gf D.E (D.Y i) :=
      if hi : i < 2 * D.ϱ + 2 then (D.gradingY i).inclXFin (b i) else 1
    refine map_weightedCutSum_eq_of_equivariant (fun i ↦ ↑(1 : Gf D.E (D.Y i)))
      (points ϑ) (μ ϑ) (2 * D.ϱ + 2) le_rfl (evaluate ϑ)
      (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ ↑(b j)) (D.ϱ + 1)) bY ?_ ?_ ?_ ?_
    · intro i hi c
      simpa only [bY, dite_eq_left hi] using (hStable ϑ i hi (b i) c).symm
    · intro i hi c _
      simpa only [bY, dite_eq_left hi] using hWeight ϑ i hi (b i) c
    · intro i hi
      exact dite_eq_right hi.not_gt
    · intro c
      let y (i : ℕ) := (c i).out
      have hy : (fun i ↦ (y i : Gf D.E (D.Y i) ⧸ levelY ϑ i)) = c :=
        funext fun i ↦ QuotientGroup.out_eq' (c i)
      have h_eval_out := h_eval ϑ y
      rw [hy] at h_eval_out
      simp only [h_eval_out, ← Quotient.mk_smul_out, h_eval, twoKernelAction, TensorChain.map_pure]
      refine (pure_congr fun i hi ↦ ?_).symm
      dsimp only [y]
      have h_lower (k : ℕ) (hk : k < 2 * D.ϱ + 2) : bY k = (D.gradingY k).inclXFin (b k) :=
        dite_eq_left hk
      have h_top : bY (2 * D.ϱ + 2) = (D.lastGrading D.m_eq_two_mul_varrho_add_two).inclXFin 1 := by
        simp [bY]
      simp only [evaluatedDatum, evaluatedPairDatum, smul_eq_mul, ← Prod.mk_mul_mk, map_mul,
        Module.End.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · -- An earlier double lift is evaluated by a middle pair, which commutes with its three groups.
        simp (disch := lia) only [D.doubleLiftEvalY_of_lt i hi', h_lower]
        exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
          (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ rfl _ _
      · -- The last double lift is evaluated by the last pair; there both `bY` and `b` end in `1`.
        simp (disch := lia) only [D.doubleLiftEvalY_of_eq D.ϱ rfl, h_lower, h_top, hb_top]
        exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
          (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ (map_one _) _ _
  have h_chain (ϑ : D.TameChar) (φ : D.RamifiedSourceForm) :
      lowerChainUpTo ϑ (2 * D.ϱ + 2) (D.poincareAt g t φ) =
        c₀ • restrictToFormY hm (chainOfTensor ϑ φ (tensor ϑ)) := by
    refine eq_smul_map_weightedCutSum_of_inner (m := 2 * D.ϱ + 2) le_rfl
      (fun i ↦ ↑(1 : Gf D.E (D.Y i)))
      (points ϑ)
      (μ ϑ)
      (evaluate ϑ) (restrictToFormY hm ∘ₗ chainOfTensor ϑ φ) ?_
    intro x
    let L : D.ChainTensor →ₗ[ℂ] ℂ := innerₛₗ ℂ x ∘ₗ restrictToFormY hm ∘ₗ chainOfTensor ϑ φ
    have h_top (ξ : ∀ i, GInf D.E (D.signsY i)) (y : ∀ i, Gf D.E (D.Y i)) (hy : y (2 * D.ϱ + 2) = 1) :
        (D.lastGrading hm).ratBessel.quotMeasure[
          unfoldStage ϑ t φ ξ y _ le_rfl (D.lastGrading hm) * star x.val] =
          c (l ξ) * L (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
      (integral_top _ x (h_stage ξ ϑ φ y hy)).trans (by simp [c, L, doubleLiftChain])
    exact h_sum ϑ (points ϑ) (μ ϑ) rfl rfl (fun j hj ↦ h_cuts ϑ j (Nat.le_of_lt_succ hj))
      (fun _ _ ↦ rfl) φ ⟨_, x.2.conj⟩ _ fun ξ y _ hy ↦ by
      rw [h_eval, h_top ξ y hy, comp_apply]
      rfl
  let d := D.residueMatrixCardBound ^ (2 * D.m)
  let B : ℝ := D.residueMatrixCardBound ^ (2 * D.ϱ + 2)
  refine ⟨(normUnit (c₀ * D.gluedVacuumScale / d))⁻¹, ?_⟩
  refine Seesaw.seesawScale_of_admissibleTensors
    (poincare := (D.poincareAt g t).comp D.RamifiedSourceForm.subtype)
    (lower := lowerChain) (upper := fun ϑ φ ↦ chainOfTensor ϑ φ)
    (restrict := restrictToYOfEq hm) (vac := D.gluedVacuum)
    (tensor := tensor)
    (A := fun ϑ ↦ admissibleTranslations ϑ.normQ)
    (A' := fun ϑ ↦ admissibleTranslations ϑ.normQ ∩ supportedTranslations (D.M * ϑ.normQ))
    (n := fun ϑ ↦ ϑ.normQ) (bounded := fun ϑ ↦ ϑ.Q = ∅) (B := fun _ ↦ B)
    (invariant := fun ϑ z ↦ z.IsInvariant ϑ)
    (datumOK := fun ϑ Ψ ↦ IsChainDatum ϑ Ψ D.seesawChainCoeffBound)
    (d := d) (by simp [d, residueMatrixCardBound, NeZero.ne D.M])
    (fun _ _ hAdm hInv ↦ ⟨hAdm, hInv⟩)
    (fun ϑ ↦ D.gluedVacuumScale_seesawDatum_spec ϑ (points ϑ) (μ ϑ) (hIntegral ϑ) (hDivides ϑ)) ?_ ?_ ?_
  · intro ϑ x hx
    obtain ⟨hx', hEq⟩ := D.restrictTranslation_spec hx
    exact ⟨1, .one, D.restrictTranslation ϑ.normQ x, hx',
      by simp only [one_smul, gluedVacuum, hEq]⟩
  · intro ϑ b hb
    simp only [_root_.map_smul, hInvariant ϑ b hb]
  · intro ϑ φ
    have h_alg {j : ℕ} (hj : D.m = j) {ψ : D.FormX j}
        (h : lowerChainUpTo ϑ j (D.poincareAt g t φ) = restrictToFormY hj ψ) :
        lowerChain ϑ (D.poincareAt g t φ) = restrictToYOfEq hj ψ := by
      subst j
      exact (toAlgForm _ D.isHCParam_paramY).eq_symm_apply.1 h
    rw [← _root_.map_smul]
    exact h_alg hm ((h_chain ϑ φ).trans (_root_.map_smul ..).symm)

end New.Data

end SeesawTheorem

end
