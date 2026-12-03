module

public import New.ThetaLift.LowerRow.RowChain
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import New.ThetaLift.UpperRow.TranslationSupport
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
* `cutPoints ϑ j`, `cutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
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
namespace New.Data
open Seesaw Space TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

/-! ### Iterated unfolding -/

/-- The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where
`𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1`
steps of unfolding for the source form `φ`, the linear form `t` and the outer variables
`g_i = (ξ i, y i)`, and `R_{k+1}(F) = Y.ratBessel` consists of the rational points of the Bessel
group of `Y`. -/
def unfoldedPeriod (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i))
    (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} {s : ℕ} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY (k + 1)) D.N X s) (z : D.ConjFormY (k + 1)) : ℂ :=
  ∫ h : UnitaryGroups.G D.E (D.signsY (k + 1)),
    (unfoldStage ϑ t φ ξ y k hk Y * z.val) h ∂Y.ratBessel.quotMeasure

/-- The recursion of the iterated unfolding, for the tame character `ϑ`, the source form `φ` on
`X_0`, the linear form `t` on its values and the outer variables `g_i = (ξ i, y i)`, points of
`U(Y_i)` split into archimedean and finite part. Let `k ≤ 2 ϱ + 1`, where `m = 2 ϱ + 2` is the
number of lifts, let `Y` be a grading of `Y_{k+1}`, and let `z` be a conjugate form on `Y_{k+1}`.
The function `unfoldStageOn` on the Bessel group `R_k` of the standard grading `D.gradingY k` is the
Bessel function of `φ` for `k = 0`, and for `k > 0` the function left by `k` steps of unfolding,
translated by `g_k`. Integrate it at `r ∈ [R_k]` times the descent of `z` at `r g_k`. The result is
the index of `levelY ϑ k` in the lattice stabiliser times `Ξ_{k+1}` (`unfoldedPeriod`): the integral
of `z` times the function left by `k + 1` steps over the quotient of `U(Y_{k+1})` by the rational
Bessel group of `Y`. -/
lemma integral_unfoldStageOn_mul_transposedLiftY (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i))
    {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1))) (z : D.ConjFormY (k + 1)) :
    ∫ r : (gradingY k hk).besselGroup,
      unfoldStageOn ϑ t φ ξ y k hk r * transposedLiftY ϑ k z (r.val * (ξ k, y k))
        ∂(D.gradingY k hk).besselMeasure =
      stdLevelIndex (levelY ϑ k) * unfoldedPeriod ϑ t φ ξ y k hk Y z := by
  obtain ⟨-, h_step⟩ := integral_unfoldStageOn ϑ t φ ξ y k hk Y z.2.toIsAutomorphic
    (isRapid_conjFormY (lt_m_of_le hk) z)
  -- `h_step` evaluates `Ξ_{k+1}` as the period of `𝒲_k` against the theta integral of `z`.
  rw [unfoldedPeriod, ← h_step, ← integral_const_mul]
  congr with r
  rw [transposedLiftY_apply ϑ (lt_m_of_le hk), mul_left_comm]

/-- Let `ϑ` be a tame character, `t` a linear form on the values of forms on `X_0`, `g` an
archimedean point of `U(Y_0)` and `𝒫 φ = D.poincareAt g t φ` the Poincaré series of `φ` on `Y_0`.
Let `Y` be a grading of `Y_1` with a string of `2 ϱ` vectors. The integral of a conjugate form `z`
on `Y_1` times the first lift `liftY ϑ 0 (𝒫 φ)` is `[J° : J_M]` times the sum of the periods `Ξ_1`
over the classes `c` in `Ω_0 = initialCutPoints ϑ`. Here `J°` is the lattice stabiliser `stdLevel`,
`J_M = D.chosenLevel` is its subgroup of elements that reduce to `1` at the chosen places, and `Ω_0`
consists of the classes modulo `levelY ϑ 0` of the elements of `J_M`. The period `Ξ_1`
(`unfoldedPeriod`) is the integral, over the quotient of `U(Y_1)` by the rational Bessel group of
`Y`, of `z` times the function left by one step of unfolding of `φ` at the outer variable
`(g, c.out)` of index `0`; the others are `1`. -/
lemma integral_mul_liftY_poincareAt (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (φ : D.SourceForm) (g : GInf D.E (D.signsY 0)) {X : Type} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY 1) D.N X (2 * D.ϱ)) (z : D.ConjFormY 1) :
    ∫ h : UnitaryGroups.G D.E (D.signsY 1),
      z h * liftY ϑ 0 (D.poincareAt g t φ).val h ∂(D.spaceY 1).quotMeasure =
      stdLevelIndex (D.chosenLevel (n := D.Y 0)) * ∑ c ∈ initialCutPoints ϑ,
        unfoldedPeriod ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 (2 * D.ϱ + 1).zero_le Y z := by
  have h_zero : 0 ≤ 2 * D.ϱ + 1 := (2 * D.ϱ + 1).zero_le
  have hm : 0 < D.m := lt_m_of_le h_zero
  let J : Subgroup (Gf D.E (D.Y 0)) := levelY ϑ 0
  have h_index : J.relIndex D.chosenLevel * stdLevelIndex (D.chosenLevel (n := D.Y 0)) =
      stdLevelIndex J :=
    Subgroup.relIndex_mul_relIndex J _ _ (levelY_le_chosenLevel ϑ 0) levelOf_le_stdLevel
  have h_ne : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero IsLevel.isOpen
  have h_rel_ne : J.relIndex D.chosenLevel ≠ 0 := left_ne_zero_of_mul (h_index.trans_ne h_ne)
  have : Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel) :=
    Subgroup.fintypeOfIndexNeZero h_rel_ne
  -- The period over `[R_0]` at `(g, x)` depends only on the class of `x` modulo `J`.
  let period (x : Gf D.E (D.Y 0)) : ℂ :=
    ∫ r : (D.gradingY 0).besselGroup,
      (D.gradingY 0).sourceFn t φ.1 r * transposedLiftY ϑ 0 z (r.1 * (g, x))
        ∂(D.gradingY 0).besselMeasure
  have period_mul (x u : Gf D.E (D.Y 0)) (hu : u ∈ J) : period (x * u) = period x := by
    have h_mul : ((g, x * u) : UnitaryGroups.G D.E (D.signsY 0)) = (g, x) * (1, u) := by simp
    simp only [period, h_mul, ← mul_assoc, hasLevel_transposedLiftY ϑ hm z u hu]
  have period_eq (x : Gf D.E (D.Y 0)) : period x =
      stdLevelIndex J * unfoldedPeriod ϑ t φ (update 1 0 g) (update 1 0 x) 0 h_zero Y z :=
    integral_unfoldStageOn_mul_transposedLiftY ϑ t φ (update 1 0 g) (update 1 0 x) h_zero Y z
  -- Multiply by `[J_M : J]`, move the lift to `z` and apply the unfolding of the Poincaré map.
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 h_rel_ne)
  calc
    _ = J.relIndex D.chosenLevel * ∫ x : UnitaryGroups.G D.E (D.signsY 0),
        transposedLiftY ϑ 0 z x * (D.poincareAt g t φ).val x ∂(D.spaceY 0).quotMeasure :=
      congrArg _ (integral_mul_liftY ϑ hm z _)
    _ = ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel, period q.out :=
      D.integral_mul_poincareAt g t φ (transposedLiftY ϑ 0 z) (hasLevel_transposedLiftY ϑ hm z)
    _ = ∑ c ∈ initialCutPoints ϑ, period c.out :=
      sum_quotient_chosenLevel_eq_sum_cutPoints ϑ period_mul
    _ = _ := by
      rw [← mul_assoc, ← Nat.cast_mul, h_index, mul_sum]
      exact sum_congr rfl fun c _ ↦ period_eq c.out

/-- A family of cutoffs can be supplied for any finite initial segment of the chain.
The cutoff itself is furnished by `HasCutoff.out` at each stage. -/
lemma stageCutoffs_exist (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    ∃ β : ∀ i, UnitaryGroups.G D.E (D.signsY i) → ENNReal,
      ∀ i (hi : i ≤ k), IsCutoff (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup) (β i) := by
  classical
  have h_each (i : ℕ) :
      ∃ β : UnitaryGroups.G D.E (D.signsY i) → ENNReal,
        ∀ hi : i ≤ k, IsCutoff
          (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup) β := by
    by_cases hi : i ≤ k
    · obtain ⟨b, hb⟩ := (hasCutoff_of_proper : HasCutoff
        (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup) (UnitaryGroups.G D.E (D.signsY i))).out
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun hi' ↦ (hi hi').elim⟩
  exact Classical.axiomOfChoice h_each

/-- Iterate the archimedean cut integrals for stages `1` through `k`, using the supplied
cutoff at each stage. At stage `0`, evaluate with outer point `g` and all other points equal to
the identity, and multiply by the index of the chosen level. -/
noncomputable def lowerChainCutScale (β : ∀ i, UnitaryGroups.G D.E (D.signsY i) → ENNReal)
    (g : GInf D.E (D.signsY 0)) :
    (k : ℕ) → k ≤ 2 * D.ϱ + 1 → ((∀ i, GInf D.E (D.signsY i)) → ℂ) → ℂ
  | 0, _, a => stdLevelIndex (D.chosenLevel (n := D.Y 0)) * a (update 1 0 g)
  | k + 1, hk, a => lowerChainCutScale β g k (by omega) fun ξ ↦
      (D.gradingY (k + 1) hk).cutIntegral (stdLevel D.E (D.Y (k + 1))) (β (k + 1))
        fun x ↦ a (update ξ (k + 1) x)

/-- The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of
forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}`
with a string of `s = 2 ϱ + 1 - (k + 1)` vectors, and `a` a function of tuples `ξ` of archimedean
points of the groups `U(Y_i)`. There is a number `c` as follows, for every tame character `ϑ`,
ramified source form `φ` on `X_0`, conjugate form `z` on `Y_{k+1}` and function `S` of the classes
modulo `levelY ϑ i` of tuples `y` of finite points. Suppose that `unfoldedPeriod` at step `k`, the
integral of `z` times the function on `U(Y_{k+1})` left by `k + 1` steps of unfolding of `φ` at
`(ξ, y)`, is `a ξ` times `S` at the classes of `y` whenever `y 0 ∈ D.chosenLevel` and `y m = 1`,
where `m = 2 ϱ + 2`. Then the pairing of `z` with the image of the Poincaré series
`D.poincareAt g t φ` under the first `k + 1` lifts is `c` times `cutSum`: the sum of `S` over
`Ω_0 × ⋯ × Ω_k`, where `Ω_j = cutPoints ϑ cuts j`, each term divided by the multiplicities
`cutMultiplicity` of its classes. -/
lemma lowerChainCutScale_spec
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] {s : ℕ} (Y : Grading (D.spaceY (k + 1)) D.N X s)
    (hs : s = 2 * D.ϱ + 1 - (k + 1)) (a : (∀ i : ℕ, GInf D.E (D.signsY i)) → ℂ) :
    ∀ (β : ∀ i, UnitaryGroups.G D.E (D.signsY i) → ENNReal)
      (_hβ : ∀ i (hi : i ≤ k), IsCutoff (Measure.haar : Measure (D.gradingY i (hi.trans hk)).besselGroup) (β i))
      (ϑ : D.TameChar) (cuts : PositiveStageCuts ϑ)
      (_h_cuts : ∀ j hj, IsIntegralBoundedOrbitCover ϑ (j + 1) hj (cuts j hj))
      (φ : D.RamifiedSourceForm) (z : D.ConjFormY (k + 1))
      (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℂ)
      (_h_period : ∀ (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i)),
        y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
          unfoldedPeriod ϑ t φ ξ y k hk Y z = a ξ * S fun i : ℕ ↦ y i),
      ∫ h : UnitaryGroups.G D.E (D.signsY (k + 1)),
        z h * lowerChainUpTo ϑ (k + 1) (D.poincareAt g t φ) h ∂(D.spaceY (k + 1)).quotMeasure =
        lowerChainCutScale β g k hk a * cutSum ϑ cuts (k + 1) (Nat.succ_le_succ hk) S := by
  -- Induction on `k`, for all `a` and `S`: the step passes from `S` to its sum over `Ω_{k+1}`.
  subst hs
  have mk_update {ϑ : D.TameChar} (y : ∀ i, Gf D.E (D.Y i)) (j : ℕ) (x : Gf D.E (D.Y j)) :
      (fun i ↦ (update y j x i : Gf D.E (D.Y i) ⧸ levelY ϑ i)) = update (fun i ↦ ↑(y i)) j ↑x :=
    funext (apply_update (fun i ↦ QuotientGroup.mk (s := levelY ϑ i)) y j x)
  induction k generalizing X a with
  | zero =>
    intro β hβ ϑ cuts h_cuts φ z S h_period
    rw [lowerChainCutScale]
    -- On `Ω_0` the multiplicities are `1`, and `h_period` evaluates each period `Ξ_1`.
    have h_term (c : Gf D.E (D.Y 0) ⧸ levelY ϑ 0) (hc : c ∈ initialCutPoints ϑ) :
        unfoldedPeriod ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 hk Y z =
          a (update 1 0 g) * (cutMultiplicity ϑ cuts 0 hk c : ℂ)⁻¹ •
            S (update (fun i : ℕ ↦ ↑(1 : Gf D.E (D.Y i))) 0 c) := by
      rw [h_period _ _ ((mk_mem_cutPoints_zero ϑ).1 (by rwa [update_self, QuotientGroup.out_eq']))
        rfl, mk_update, QuotientGroup.out_eq']
      simp [cutMultiplicity]
    refine (integral_mul_liftY_poincareAt ϑ t φ g Y z).trans ?_
    rw [mul_assoc, cutSum, cutSum, cutSumAt, mul_sum _ _ (a _)]
    exact congrArg _ (sum_congr rfl h_term)
  | succ k ih =>
    let Y₀ : Grading (D.spaceY (k + 1)) D.N (D.X (k + 1)) (2 * D.ϱ + 1 - (k + 1)) :=
      D.gradingY (k + 1) hk
    -- `a' ξ` is what the real part of the outer variable of index `k + 1` contributes.
    intro β hβ ϑ cuts h_cuts φ z S h_period
    let a' (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) :=
      Y₀.cutIntegral (stdLevel D.E (D.Y (k + 1))) (β (k + 1)) fun x ↦ a (update ξ (k + 1) x)
    have hc := ih (by omega) a' Y₀ β (fun i hi ↦ hβ i (by omega))
    let z' : D.ConjFormY (k + 1) := transposedLiftY ϑ (k + 1) z
    have hz' : (D.spaceY (k + 1)).IsAutomorphic z' := z'.2.toIsAutomorphic
    -- Descend `z`. It remains to show that the period of `z'` at step `k` is `a' ξ` times the
    -- weighted sum of `S` over `cutPoints ϑ cuts (k + 1) _`.
    refine (integral_mul_liftY ϑ (lt_m_of_le hk) z _).trans
      (hc ϑ cuts h_cuts φ z' _ fun ξ y hy_zero hy_top ↦ ?_)
    let f : UnitaryGroups.G D.E (D.signsY (k + 1)) → ℂ := unfoldStage ϑ t φ ξ y k (by omega) Y₀ * z'.1
    have h_cut : IsIntegralBoundedOrbitCover ϑ (k + 1) hk (cutPoints ϑ cuts (k + 1) hk) := h_cuts k hk
    have h_fix : Y₀.ratBessel.FixesLeft f := fun γ hγ x ↦ by
      simp only [f, Pi.mul_apply, fixesLeft_ratBessel_unfoldStage ϑ t φ ξ y k _ Y₀ γ hγ,
        hz'.rat_mul γ hγ.1]
    have h_cover_ne_zero (x : UnitaryGroups.G D.E (D.signsY (k + 1))) (hx : f x ≠ 0) :
        coverMultiplicity Y₀.besselFin (stdLevel D.E (D.Y (k + 1))) (cutPoints ϑ cuts (k + 1) hk) x.2 ≠
          0 :=
      h_cut.ne_zero_of_hasBoundedOrbit x.2 <| .of_forall fun r ↦
        hasLatticeBounds_of_unfoldStage_ne_zero ϑ t φ ξ y φ.property hy_zero k hk x.1 x.2
          (left_ne_zero_of_mul hx)
    -- The recursion, with `x` as the outer variable of index `k + 1`.
    have h_step (x : UnitaryGroups.G D.E (D.signsY (k + 1))) :
        ∫ r : Y₀.besselGroup, f (r * x) ∂Y₀.besselMeasure =
          stdLevelIndex (levelY ϑ (k + 1)) *
            (a (update ξ (k + 1) x.1) * S (update (fun i : ℕ ↦ ↑(y i)) (k + 1) ↑x.2)) := by
      have h_next := h_period (update ξ (k + 1) x.1) (update y (k + 1) x.2)
        (by rwa [update_of_ne (by omega)]) (by rwa [update_of_ne (by omega)])
      rw [← mk_update, ← h_next, ← integral_unfoldStageOn_mul_transposedLiftY]
      congr with r
      rw [unfoldStageOn_succ, unfoldStage_update (hkl := k.lt_succ_self), update_self, update_self]
      rfl
    have hk' := Nat.le_of_succ_le hk
    exact Y₀.cutIntegral_spec (stdLevel D.E (D.Y (k + 1))) (β (k + 1)) (hβ _ le_rfl)
      (fun x ↦ a (update ξ (k + 1) x)) (J := levelY ϑ (k + 1)) (T := cutPoints ϑ cuts (k + 1) hk)
      (f := f) (fun q ↦ S (update (fun i : ℕ ↦ ↑(y i)) (k + 1) q))
      ((continuous_unfoldStage ..).mul hz'.continuous) h_fix
      ((integral_unfoldStageOn ϑ t φ ξ y k hk' Y₀ hz' (isRapid_conjFormY (lt_m_of_le hk') z')).1)
      h_cut.mem_iff_smul_mem h_cover_ne_zero
      fun x _ ↦ h_step x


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
  obtain ⟨cuts, h_cuts⟩ := Classical.axiomOfChoice fun ϑ : D.TameChar ↦
    exists_positiveStageCuts ϑ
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
  obtain ⟨β, hβ⟩ := stageCutoffs_exist (D := D) _ le_rfl
  let c₀ := lowerChainCutScale β g _ le_rfl (c ∘ l)
  have h_sum := lowerChainCutScale_spec t g _ le_rfl (D.lastGrading hm) (by omega) (c ∘ l) β hβ
  have h_chain (ϑ : D.TameChar) (φ : D.RamifiedSourceForm) :
      lowerChainUpTo ϑ (2 * D.ϱ + 2) (D.poincareAt g t φ) =
        c₀ • restrictToFormY hm (chainOfTensor ϑ φ (seesawDatum ϑ (cuts ϑ))) := by
    apply ext_inner_left ℂ
    intro x
    let L : D.ChainTensor →ₗ[ℂ] ℂ := innerₛₗ ℂ x ∘ₗ restrictToFormY hm ∘ₗ chainOfTensor ϑ φ
    have h_top (ξ : ∀ i, GInf D.E (D.signsY i)) (y : ∀ i, Gf D.E (D.Y i)) (hy : y (2 * D.ϱ + 2) = 1) :
        unfoldedPeriod ϑ t φ ξ y _ le_rfl (D.lastGrading hm) ⟨_, x.2.conj⟩ =
          c (l ξ) * L (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
      (integral_top _ x (h_stage ξ ϑ φ y hy)).trans (by simp [c, L, doubleLiftChain])
    calc
      _ = c₀ * cutSum ϑ (cuts ϑ) _ le_rfl fun q ↦ L (evaluatedTensor ϑ q) :=
        h_sum ϑ (cuts ϑ) (h_cuts ϑ) φ ⟨_, x.2.conj⟩ _ fun ξ y _ hy ↦ by
          rw [evaluatedTensor_mk, h_top ξ y hy, comp_apply]
      _ = c₀ * L (seesawDatum ϑ (cuts ϑ)) := by rw [seesawDatum, map_cutSum]
      _ = _ := by simp [L, inner_smul_right]
  -- `u` is the inverse of `c₀ C / d`, with `d` the denominator of the combination. If this number
  -- is `0`, then `u = 1` and the rescaled tensor is zero. In both cases the rescaled tensor comes
  -- from a chain datum.
  let u := normUnit (c₀ * D.gluedVacuumScale / (D.residueMatrixCardBound ^ (2 * D.m) : ℕ))
  refine ⟨u⁻¹, fun ϑ ↦ ?_⟩
  have h_rescaled : IsAdmissibleCombination D.gluedVacuum (admissibleTranslations ϑ.normQ)
      ϑ.normQ 1 (ϑ.Q = ∅) D.seesawChainCoeffBound
      ((u : ℂ) • c₀ • seesawDatum ϑ (cuts ϑ)) :=
    (D.gluedVacuumScale_seesawDatum_spec ϑ (cuts ϑ) (h_cuts ϑ)).normUnit_smul c₀
      (by simp [residueMatrixCardBound, NeZero.ne D.M])
  -- Each translation may be replaced by a supported one with the same glued vacuum.
  obtain ⟨Ψ, h_adm, h_glued : (u : ℂ) • c₀ • seesawDatum ϑ (cuts ϑ) = gluedTensor Ψ⟩ :=
    h_rescaled.of_eq_isOfFinOrder_smul
      (A' := admissibleTranslations ϑ.normQ ∩ supportedTranslations (D.M * ϑ.normQ))
      (v' := D.gluedVacuum) fun x hx ↦ by
        obtain ⟨hx', h_eq⟩ := D.restrictTranslation_spec hx
        exact ⟨1, .one, D.restrictTranslation ϑ.normQ x, hx', by simp only [one_smul, gluedVacuum, h_eq]⟩
  refine ⟨Ψ, ⟨h_adm, fun b hb ↦ ?_⟩, fun φ ↦ ?_⟩
  · simp only [← h_glued, _root_.map_smul, isInvariant_seesawDatum ϑ (cuts ϑ) (h_cuts ϑ) b hb]
  have h_scaled : lowerChain ϑ ((u : ℂ) • D.poincareAt g t φ) = compositeLift ϑ Ψ φ := by
    let F := (u : ℂ) • D.poincareAt g t φ
    have h_alg {j : ℕ} (hj : D.m = j) {ψ : D.FormX j}
        (h : lowerChainUpTo ϑ j F = restrictToFormY hj ψ) :
        lowerChain ϑ F = restrictToYOfEq hj ψ := by
      subst j
      exact (toAlgForm _ D.isHCParam_paramY).eq_symm_apply.1 h
    exact h_alg D.m_eq_two_mul_varrho_add_two (by simp only [F, _root_.map_smul, h_chain, ← h_glued])
  rw [← h_scaled, _root_.map_smul, smul_smul, Units.inv_mul, one_smul]

end New.Data

end SeesawTheorem

end
