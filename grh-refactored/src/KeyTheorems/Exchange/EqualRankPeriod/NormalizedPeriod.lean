module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaData
public import KeyTheorems.Exchange.TopOfTower.ParabolicPeriodWeights
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaPeriods
public import KeyTheorems.Exchange.PlaneDescent.StandardExchange
public import KeyTheorems.Exchange.EqualRankPeriod.VanishingDescends
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil

open ThetaLift

open Exchange

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

/-!
## The value of the equal rank theta integral

For `W₀ = H ⊕ W` of even rank and a Schwartz vector `v`, the theta integral of `(W₀, W₀)` on `v` and
the datum `χ⁻¹(det)` is a constant `I₀(v)`. Let `rk W = 2 k + 2 q`, where `q` is the number of
negative signs of `W`, and `k ≤ μ`. We find `v` with `|I₀(v)| ^ 2 = C L_*(rk W₀ / 2)`, where `C ≠ 0`
does not depend on the character (`exists_normalizedEqualRankPeriod_eq_const`). The value for the standard
positive definite `W` (`exists_positive_normalizedEqualRankPeriod_const`) is carried up one hyperbolic
plane at a time; the ratio depends only on the signs of `W₀` (`normalizedEqualRankPeriod_eq_of_signs_eq`).

Let `J` be positive definite of rank `2 k`, `k ≤ μ`, and `Y = H ⊕ J`. For a space `X` write
`r_X(v) = |I(v)(1)| ^ 2 / L_*(rk X / 2)` (`normalizedEqualRankPeriod`), where `I(v)` is the theta integral
of `(X, X)`. Put `L_*(-k) = L_*(k)⁻¹`.

1. Non-vanishing (`exists_normalizedEqualRankPeriod_ne_zero`). Fix the character, and suppose `r_Y(v) = 0`
   for all `v`. The periods that compute the Fourier coefficients for `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` are
   then zero, so this theta integral vanishes on standard data at every Schwartz vector
   (`ramifiedThetaVanishes_of_normalizedEqualRankPeriod_eq_zero`). Vanishing descends along the `2 k + 1`
   planes to `(J, 0)` (`ThetaIntegralVanishesOnIntegralRowData.of_add_planes`, which uses the functional equation of
   `L`). But there the integral of the vacuum is a volume, not zero.
2. The identity used twice (`normalizedEqualRankPeriod_sq_eq`). Fix `v` for `(Y, Y)`. The identity
   for `(J, J, 0)` gives `y` such that `I(y)` is a constant `c₁` times a volume, with
   `B |c₁| ^ 2 = L_*(k) r_Y(v)`. The identity for `(J, 0, J)`, with `y` on the right, gives a number
   `ξ` and `c₂` with `C |c₂| ^ 2 = L_*(-k) r_Y(v)`. Integrating the theta kernel of `y` over both
   groups, in both orders, gives `ξ = c₁ c₂`. So `r_Y(v) ^ 2 = B C |ξ| ^ 2`, where `B`, `C`, `ξ` do
   not depend on the character.
3. The positive definite base case (`exists_positive_normalizedEqualRankPeriod_const`). For the
   `v` from one character's non-vanishing in step 1, the nonnegative square root of `B C |ξ| ^ 2`
   is the same positive ratio for every character.
4. Adding a plane (`exists_normalizedEqualRankPeriod_add_plane`). Let `W' = W ⊕ H` and `rk W = 2 d`. Given
   `v` for `(W, W)`, choose `v'` for `(W', W')` whose cone integral has the theta integrals of `v`.
   The constant function `I(v')` equals its constant term `κ I(v)(1)`, and `|κ| ^ 2` is a constant
   times `L_*(d + 1) / L_*(d)`. The new ratio is the old ratio times the positive factor from
   `planeExchangeSize`, with the same Haar test for all characters.

## Relation to the literature

Source: new. The value of the normalized equal rank theta period, computed for the proof of the
exchange identity.
-/

section EqualRankValue

open MeasureTheory NumberField Fintype Space Equiv Fock MixedModel Heisenberg OrthogonalSum

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

section RightContraction

variable {r q : Type} [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
  {t : r → ℤˣ} {t' : q → ℤˣ}

/-- Separate the real coordinates of a pair of target spaces into their two blocks. -/
noncomputable def fockTargetSplitCoordinates (t : r → ℤˣ) (t' : q → ℤˣ) :
    (InfinitePlace E × (r ⊕ q) × n → ℂ) ≃ₜ+
      (InfinitePlace E × r × n → ℂ) × (InfinitePlace E × q × n → ℂ) :=
  (realCoordSum (realSigns_comp_split (E := E)
    (homSigns_sum_target (s' := s) (signs_comp_refl : Sum.elim t t' ∘ _ = _)))).equiv.symm

/-- Evaluate the left coherent state under `T` and use its value as the scalar on the right
coherent state. -/
noncomputable def coherentRightFactor (T : PairFock E s t →L[ℂ] ℂ)
    (u : InfinitePlace E × (r ⊕ q) × n → ℂ) : PairFock E s t' :=
  let v := fockTargetSplitCoordinates (E := E) (s := s) t t' u
  T (realHeisenbergOp v.1 Fock.vacVector) • realHeisenbergOp v.2 Fock.vacVector

/-- Contract the first factor against `T` by integrating the right coherent states weighted by
the coefficients of `w`. -/
noncomputable def contractFockRight (T : PairFock E s t →L[ℂ] ℂ)
    (w : PairFock E s (Sum.elim t t')) : PairFock E s t' :=
  ∫ u, w u • coherentRightFactor T u ∂normalizedVolume _

omit [WeilData E] in
/-- The contraction has finite moments if the input datum has finite moments. -/
private lemma contractFockRight_spec (T : PairFock E s t →L[ℂ] ℂ) {w : PairFock E s (Sum.elim t t')}
    (hw : IsSchwartzVector w) :
    Integrable (fun u ↦ w u • coherentRightFactor (t' := t') T u) (normalizedVolume _) ∧
      IsSchwartzVector (contractFockRight T w) := by
  let φ := fockTargetSplitCoordinates (E := E) (s := s) t t'
  let F (u : InfinitePlace E × (r ⊕ q) × n → ℂ) :=
    coherentRightFactor (t' := t') T u
  let C : ℝ := ‖T‖ * ‖(Fock.vacVector : PairFock E s t)‖
  have h_moment (N : ℕ) (u : InfinitePlace E × (r ⊕ q) × n → ℂ) : fockMoment N (F u) ≤
      fockMoment N (Fock.vacVector : PairFock E s t') * ENNReal.ofReal C * (1 + ‖u‖ₑ) ^ N := by
    have h_norm : ‖(φ u).2‖ₑ ≤ ‖u‖ₑ := enorm_le_iff_norm_le.2 (pi_norm_comp_le u _)
    have h_coeff : ‖T (realHeisenbergOp (φ u).1 Fock.vacVector)‖ₑ ≤ ENNReal.ofReal C := by
      grw [← ofReal_norm, T.le_opNorm, Heisenberg.Rep.norm_map]
    calc fockMoment N (F u)
        ≤ ENNReal.ofReal C * ((1 + ‖(φ u).2‖ₑ) ^ N *
            fockMoment N (Fock.vacVector : PairFock E s t')) := by
          simp only [F, coherentRightFactor]
          grw [fockMoment_smul, fockMoment_realHeisenbergOp_le, h_coeff]
      _ ≤ _ := by grw [h_norm, mul_comm, mul_rotate]
  have h_finite (N : ℕ) : ∫⁻ u, fockMoment N (w u • F u) ∂normalizedVolume _ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, isSchwartzVector_vacVector _, hw _])
      (lintegral_fockMoment_smul_le (h_moment N))
  have h_meas : AEStronglyMeasurable (fun u ↦ w u • F u) (normalizedVolume _) := by
    dsimp only [F, coherentRightFactor]
    fun_prop
  exact isSchwartzVector_integral h_meas h_finite

end RightContraction

/-- Let `𝔠` be a tame character, `χ = 𝔠.semilocalChar` and `rankCharacter = rankTwist 𝔠.character⁻¹
n = 𝔠.character⁻¹ υ ^ ⌊rk W / 2⌋`. Suppose that `ramifiedThetaIntegral`, the theta integral of `(W, W)` over
the second `[U(W)]` with characters `rankCharacter`, `rankCharacter`, vanishes at the finite datum `χ⁻¹(det)`
(`stdColDatum χ 1`) for all real Schwartz vectors, and let `w` be such a vector for `(W, V.sum W)`.
Form `thetaOnRealData`, the theta series as a functional of the real vector, with characters `rankCharacter` and
`rankCharacter β` for any character `β`, and finite datum `f ⊗ χ⁻¹(det)` (`boxProd` of `f` for `(W, V)` and
`namedVector`, the vacuum with this function put in at the ramified places, which `𝔠.readsAt`
reads), after the Heisenberg translation by the adelic matrix with rows `x` for `V` and `0` for `W`.
Then for `g` in `U(W)` and `y` in `U(V)` its value at `w` and `(g, (y, l))` has integral zero over
`l` in `[U(W)]`. -/
lemma integral_thetaOnRealData_eq_zero (W : Space E n s) {μ : InfinitePlace E → ℤ}
    {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E s s, IsSchwartzVector v → ∀ g : G E s,
      ramifiedThetaIntegral W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0)
    {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ} (V : Space E r t)
    {w : PairFock E s (Sum.elim t s)} (hw : IsSchwartzVector w) (β : AutChar E) (f : 𝒮 (W.hom V))
    (x : Matrix r n (𝔸 E)) (g : G E s) (y : G E t) :
    ∫ l : G E s, thetaOnRealData W (V.sum W) (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n * β)
      (boxProd (homSigns_sum_target signs_comp_refl) f
        (namedVector W W (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
      (Matrix.fromRows x 0) (g, G.sum (y, l)) w ∂W.quotMeasure = 0 := by
  -- Expand `w` into coherent states `realHeisenbergOp u vacVector`. The isomorphism `φ` splits `u`
  -- into its coordinates for `V` and for `W`, and the state is the product of the two coherent
  -- states. Evaluating the first factor leaves the datum `∫ w u • F u` for `(W, W)`.
  let α : AutChar E := rankTwist 𝔠.character⁻¹ n
  let f₀ : 𝒮 (W.hom W) := namedVector W W (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  let T : PairFock E s t →L[ℂ] ℂ := thetaOnRealData W V α β f x (g, y)
  let φ := fockTargetSplitCoordinates (E := E) (s := s) t s
  obtain ⟨h_integrable, h_schwartz⟩ := contractFockRight_spec T hw
  have h_coherent (u : InfinitePlace E × (r ⊕ n) × n → ℂ) :
      (realHeisenbergOp u Fock.vacVector : PairFock E s (Sum.elim t s)) =
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl))
          (realHeisenbergOp (φ u).1 Fock.vacVector) (realHeisenbergOp (φ u).2 Fock.vacVector) := by
    dsimp only [φ, fockTargetSplitCoordinates]
    rw [realBoxProd, ← heisenbergOp_tmul, tmul_vacElem]
  -- The integral is `ramifiedThetaIntegral` of that datum: compare the integrands at `l`.
  rw [← h_zero _ h_schwartz g]
  refine integral_congr_ae (.of_forall fun l ↦ ?_)
  let S : PairFock E s (Sum.elim t s) →L[ℂ] ℂ := thetaOnRealData W (V.sum W) α (α * β)
    (boxProd (homSigns_sum_target signs_comp_refl) f f₀) (Matrix.fromRows x 0) (g, G.sum (y, l))
  let L : PairFock E s s →L[ℂ] ℂ :=
    θ (W.hom W) ∘L pairWeil W W α α (g, l) ∘L (integrated (W.hom W)).flip f₀
  have h_product (u : InfinitePlace E × (r ⊕ n) × n → ℂ) :
      S (realHeisenbergOp u Fock.vacVector) = L (coherentRightFactor (t' := s) T u) := by
    rw [h_coherent, coherentRightFactor, map_smul]
    exact thetaOnRealData_boxProd_eq_mul V α β f f₀ x g y _ _ l
  calc S w = ∫ u, w u • S (realHeisenbergOp u Fock.vacVector) ∂normalizedVolume _ :=
        IsVacuum.map_eq_integral w S
    _ = ∫ u, L (w u • coherentRightFactor T u) ∂normalizedVolume _ := by
          simp only [h_product, map_smul]
    _ = L (contractFockRight T w) := L.integral_comp_comm h_integrable

omit [WeilData E] in
/-- The real Weil representation `realPairWeil` of a pair of unitary groups with signs `s`, `t` and
weights `rankCharacter`, `rankCharacter'` preserves the Fock vectors all of whose moments are finite. -/
lemma isSchwartzVector_realPairWeil {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ}
    (rankCharacter rankCharacter' : InfinitePlace E → ℤ) (p : GInf E s × GInf E t) {v : PairFock E s t}
    (hv : IsSchwartzVector v) : IsSchwartzVector (realPairWeil rankCharacter rankCharacter' p v) := by
  intro N
  have h_weil : fockMoment N (realWeil (pairHomInf p) v) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, isSchwartzVector_vacVector N, hv N])
      (fockMoment_realWeil_le N (pairHomInf p))
  simp [realPairWeil_apply_apply, fockMoment_smul, ENNReal.mul_eq_top, h_weil]

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Let `J = stdSpace E m` be positive definite of even rank `2 k`,
`Y = H ⊕ J = hyperbolicSum Unit J` with `H` a hyperbolic plane, and `𝔠` a tame character: a
character `ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places. Suppose that the equal rank ratio of `Y`, the normalised
square of the theta integral of `(Y, Y)` at `1`, is zero at every Schwartz vector. Then the theta
integral of the pair `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` vanishes at every Schwartz vector and every standard
datum: `𝔠.semilocalChar⁻¹` of the determinant of an integral `m`-row matrix completed by a variable
one, the rows being ordered by `sumAssoc`. -/
lemma ramifiedThetaVanishes_of_normalizedEqualRankPeriod_eq_zero {μ : InfinitePlace E → ℤ}
    (hm : 2 ∣ card m) {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v → normalizedEqualRankPeriod (hyperbolicSum Unit (stdSpace E m)) 𝔠 v = 0) :
    ThetaIntegralVanishesOnIntegralRowData 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm := by
  -- The periods over `[U(Y)]` of a Schwartz `v` are values of the equal rank integral, so they are
  -- zero. This is the identity of periods with period `0`, whose factor `C` is then zero.
  let Y : Space E ((Unit ⊕ Unit) ⊕ m) (Sum.elim (hyperbolicSigns Unit) 1) :=
    hyperbolicSum Unit (stdSpace E m)
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ m) := by simpa using hm.add (dvd_refl 2)
  have h_theta (v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
    (Sum.elim (hyperbolicSigns Unit) 1))
      (hv : IsSchwartzVector v) (g : G E (Sum.elim (hyperbolicSigns Unit) 1)) :
      ramifiedThetaIntegral Y Y 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0 := by
    rw [equalRankRamifiedThetaIntegral_isConstant (removePlanes Unit (stdSpace E m)) _ h_even hv]
    simpa [normalizedEqualRankPeriod, (lValueProdInt_pos 𝔠 _).ne'] using h_zero v hv
  intro v hv z hz g
  have h_period : IsPeriodIdentity (hyperbolicSum m Y) (removePlanes m Y) (stdSpace E m).neg 𝔠
      v vacVector 1 0 := by
    refine fun h ↦ ⟨1, fun B β f x g y ↦ ?_⟩
    rw [mul_zero, zero_div, zero_mul]
    let : DecidableEq (m ⊕ (Unit ⊕ Unit) ⊕ m) := inferInstance
    let : DecidableEq ((m ⊕ m) ⊕ (Unit ⊕ Unit) ⊕ m) := inferInstance
    exact integral_thetaOnRealData_eq_zero Y h_theta (stdSpace E m).neg
      (isSchwartzVector_realPairWeil _ _ _ (isSchwartzVector_slice _ _ hv)) β f x g y
  have h_eq :=
    standardExchangeAt_of_periodIdentity _ (removePlanes _ Y)
      (removePlanes Unit (stdSpace E m))
      (stdSpace E m).neg 𝔠 (σ' := (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm) h_even (ρ := 1)
      hv isSchwartzVector_vacVector
      (.inr (by simp +arith [negCount_sumElim, negCount_one_and_neg_one])) h_period
  rw [h_eq z hz, periodExchangeCoefficient_eq, mul_zero, mul_zero, zero_smul, Pi.zero_apply]

omit [WeilData E] in
/-- For the rank-zero unitary group the real volume `V.quotMeasure.real Set.univ` is one. -/
lemma quotMeasure_real_univ_eq_one_of_isEmpty {b : Type} [Fintype b] [DecidableEq b] [IsEmpty b]
    {t : b → ℤˣ} (V : Space E b t) : V.quotMeasure.real Set.univ = 1 := by
  have h := V.integral_one_quotMeasure_of_isEmpty
  simpa [integral_const, Complex.real_smul] using congrArg Complex.re h

/-- Non-vanishing: let `J = stdSpace E m` be the positive definite space of rank `2 k` and let
`k ≤ μ w` at every infinite place `w`. Let `𝔠` be a tame character: a character of `[U(1)]` of
weight `μ`, tamely ramified exactly at a finite set of split places. There is a Schwartz vector `v`
at which the equal rank ratio of `Y = H ⊕ J = hyperbolicSum Unit J`, the normalised square of the
theta integral of `(Y, Y)` at `1`, is not zero. -/
lemma exists_normalizedEqualRankPeriod_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1) (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ normalizedEqualRankPeriod (hyperbolicSum Unit (stdSpace E m)) 𝔠 v ≠ 0 := by
  -- Otherwise the theta integral of `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)`, `Y = H ⊕ J`, vanishes at every
  -- Schwartz vector and standard datum. Vanishing descends to `(J, 0)`, but there the integral of
  -- the vacuum is a volume, not zero.
  by_contra! h_zero
  have h_top : ThetaIntegralVanishesOnIntegralRowData 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm :=
    ramifiedThetaVanishes_of_normalizedEqualRankPeriod_eq_zero ⟨k, hm⟩ h_zero
  have h_bottom : ThetaIntegralVanishesOnIntegralRowData 𝔠 (stdSpace E m) (stdSpace E Empty) (sumEmpty m Empty) := by
    refine h_top.of_add_planes hμ (j := 2 * k + 1) (by simp) _ _ _ ⟨k, hm⟩ ?_ ?_ ?_ ?_
    all_goals simp +arith [hm, negCount_sumElim, negCount_one_and_neg_one]
  have h_vanish : ramifiedThetaIntegral (stdSpace E m) (stdSpace E Empty) 𝔠 vacVector
      (stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1) 1 = 0 :=
    h_bottom vacVector isSchwartzVector_vacVector 1 .one 1
  have h_value : stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1 0 = 1 := stdColDatum_one_one 𝔠
  change thetaLarge (stdSpace E m) (stdSpace E Empty) 𝔠 vacVector
    (stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1) 1 = 0 at h_vanish
  rw [thetaLarge_stdSpace_empty_vacVector_one, h_value, mul_one,
    quotMeasure_real_univ_eq_one_of_isEmpty] at h_vanish
  exact one_ne_zero h_vanish

/-- Let `J` be positive definite. Let the integral of the theta kernel of `(J, J)` over the target
group be the constant `a`, and let `c` times its integral over the source group be the constant `b`.
Then `b = c a`, by Fubini's theorem. -/
lemma eq_mul_of_integral_pairTheta (J : Space E n 1) (rankCharacter : AutChar E) (f : 𝒮 (J.hom J)) {a b c : ℂ}
    (h_target : ∀ g : G E (1 : n → ℤˣ),
      ∫ h : G E (1 : n → ℤˣ), pairTheta J J rankCharacter rankCharacter f (g, h) ∂J.quotMeasure = a)
    (h_source : ∀ g : G E (1 : n → ℤˣ),
      b = c * ∫ h : G E (1 : n → ℤˣ), pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure) :
    b = c * a := by
  have h_swap : ∫ g, ∫ h, pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure ∂J.quotMeasure =
      ∫ h, ∫ g, pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure ∂J.quotMeasure := by
    have h_one : (fun _ ↦ 1) ∈ J.RapidAutomorphicForm :=
      (J.isAutomorphic_const 1).mem_rapidAutomorphicForm fun _ _ ↦ rfl
    simpa [lift, pairTheta] using
      (pairThetaKer J J rankCharacter rankCharacter).integral_mul_lift_eq_integral_mul_lift_swap (φ := f) h_one h_one
  have h_mean : ∫ _, b ∂J.quotMeasure = c * ∫ _, a ∂J.quotMeasure := calc
    _ = ∫ g, c * ∫ h, pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure ∂J.quotMeasure :=
        congrArg _ (funext h_source)
    _ = c * ∫ h, ∫ g, pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure ∂J.quotMeasure := by
        rw [integral_const_mul, h_swap]
    _ = _ := by simp only [h_target]
  simp only [integral_const, Complex.real_smul] at h_mean
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero)
    (by linear_combination h_mean)

/-- The exchange identity for `(J, J, 0)`. Let `J` be positive definite of rank `2 k` and `v` a
Schwartz vector for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane. There are `B` and a Schwartz `y`
for `(J, J)` such that, for each tame character `𝔠` of weight `μ`, the theta integral of `y` and the
finite datum `stdColDatum χ 1`, the function `χ⁻¹(det)` for `χ = 𝔠.semilocalChar`, is a constant `c`
using the volume-one normalization of `[U(0)]`, where `B |c| ^ 2` is `L_*(k)` times the equal rank ratio
`|I(v)(1)| ^ 2 / L_*(k + 1)`. Here `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma ramifiedThetaIntegral_eq_constant_from_zeroPartner (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ (B : ℝ) (y : PairFock E (1 : m → ℤˣ) 1), IsSchwartzVector y ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
        B * ‖c‖ ^ 2 = lValueProdInt 𝔠 k * normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), ramifiedThetaIntegral J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g = c := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨B, -, y, hy, h_all⟩ := exchange_of_matches J J Z μ (emptySum Empty m) hv
    isSchwartzVector_vacVector (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  refine ⟨B, y, hy, fun 𝔠 ↦ ?_⟩
  obtain ⟨standardCoefficient, hc, h_exchange⟩ := h_all 𝔠
  let c := standardCoefficient * adjointIntegralPhase J Z 𝔠
  have h_rank : targetRankSubHalfCommonRank (card m) (card m) = k := by
    unfold targetRankSubHalfCommonRank
    omega
  refine ⟨c, by rw [hc, h_rank], fun g ↦ ?_⟩
  let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ m
  let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  have h_identity : thetaIntegral J J rankCharacter 1 f g = c * ∫ h, pairTheta Z J rankCharacter rankCharacter
      (localDatum Z J vacVector (stdColDatum 𝔠.semilocalChar 0) 𝔠.readsAt) (h, g) ∂Z.quotMeasure :=
    h_exchange (stdColDatum 𝔠.semilocalChar 1) (stdColDatum 𝔠.semilocalChar 0) (.of_discrete _)
      (areMatched_stdRowDatum_stdColDatum (emptySum Empty m) (s := 0) nofun) g
  -- The second character enters both sides as its inverse at `det g`.
  refine mul_left_cancel₀ (rankCharacter.val g.det).coe_ne_zero ?_
  calc rankCharacter.val g.det * thetaIntegral J J rankCharacter rankCharacter f g = thetaIntegral J J rankCharacter 1 f g := by
        rw [thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil_apply, pairChar_apply, field]
    _ = rankCharacter.val g.det * c := by
        rw [h_identity]
        simp [pairTheta_source_zero, stdColDatum, IsIntMatrix, invOnUnits, IsIntegralUnit, Z, rankCharacter,
          quotMeasure_real_univ_eq_one_of_isEmpty, field]

/-- The exchange identity for `(J, 0, J)`. Let `J` be positive definite of rank `2 k`, and let `v`
for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane, and `y` for `(J, J)` be Schwartz vectors. There
are `C` and a number `ξ` such that each tame character `𝔠` of weight `μ` has a number `c` as
follows. With `[U(0)]` of volume one, `ξ` is `c` times the integral over the first `[U(J)]` of the
theta kernel of `(J, J)` with both characters `rankCharacter = ν⁻¹ υ ^ k` and datum `y` at the infinite places,
`χ⁻¹(det)` (`stdColDatum χ 1`) at `S` and the vacuum elsewhere (`localDatum`), and `C |c| ^ 2` is
`L_*(-k) = L_*(k)⁻¹` times the equal rank ratio `|I(v)(1)| ^ 2 / L_*(k + 1)`. Here
`ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar`, `υ` is the splitting character of
the Weil data on norm-one ideles, `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`. -/
lemma exists_sourceThetaPeriod_from_zeroPartner (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    {y : PairFock E (1 : m → ℤˣ) 1} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y) :
    ∃ (C : ℝ) (ξ : ℂ), ∀ 𝔠 : SplitTameChar E μ,
      let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ m
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), ξ =
          c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J rankCharacter rankCharacter
            (localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) (h, g) ∂J.quotMeasure := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨C, -, x, -, h_all⟩ := exchange_of_matches J Z J μ
    (sumEmpty m Empty) hv hy (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  -- The vector `x` lies in the Fock space `ℂ` of `(J, 0)`, and `ξ` is its value.
  refine ⟨C, θ (J.hom Z) (integrated (J.hom Z) x (J.hom Z).vacElem), fun 𝔠 ↦ ?_⟩
  obtain ⟨standardCoefficient, hc, h_exchange⟩ := h_all 𝔠
  let c := standardCoefficient * adjointIntegralPhase J J 𝔠
  have h_size :
      C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠 v := by
    simpa [c, targetRankSubHalfCommonRank, hm] using hc
  refine ⟨c, h_size, fun g ↦ ?_⟩
  let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ m
  let Φ : Matrix Empty m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1
  let Ψ : Matrix m m (LocProd 𝔠.ramifiedPlaces) → ℂ := stdColDatum 𝔠.semilocalChar 1
  have h_locally_const : IsLocallyConstant Ψ :=
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar .one).1
  have h_matched : AreMatched SemilocalField.O (sumEmpty m Empty) 𝔠.semilocalChar Φ Ψ :=
    areMatched_stdRowDatum_stdColDatum (sumEmpty m Empty) .one
  have h_identity : thetaIntegral J Z rankCharacter 1 (localDatum J Z x Φ 𝔠.readsAt) g =
      c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J rankCharacter rankCharacter (localDatum J J y Ψ 𝔠.readsAt) (h, g)
        ∂J.quotMeasure :=
    h_exchange Φ Ψ h_locally_const h_matched g
  -- On the zero space the theta kernel only reads `Φ 0`, which is `1`.
  have h_value : Φ 0 = 1 := stdColDatum_one_one 𝔠
  simpa [thetaIntegral, pairTheta_target_zero, Z, h_value, quotMeasure_real_univ_eq_one_of_isEmpty]
    using h_identity

/-- For a fixed Schwartz vector on the space with one hyperbolic plane added, the square of the
normalized equal-rank period is the same at any two tame characters of the given weight.
This is the constancy expressed by `exists_normalizedEqualRankPeriod_sq_eq`. -/
lemma normalizedEqualRankPeriod_sq_eq (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) (𝔠₁ 𝔠₂ : SplitTameChar E μ) :
    normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠₁ v ^ 2 =
      normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠₂ v ^ 2 := by
  let ratio (𝔠 : SplitTameChar E μ) : ℝ := normalizedEqualRankPeriod (hyperbolicSum Unit J) 𝔠 v
  obtain ⟨B, y, hy, h_exch₁⟩ := ramifiedThetaIntegral_eq_constant_from_zeroPartner μ hm J hv
  obtain ⟨C, ξ, h_exch₂⟩ := exists_sourceThetaPeriod_from_zeroPartner μ hm J hv hy
  have h_square (𝔠 : SplitTameChar E μ) : ratio 𝔠 ^ 2 = B * C * ‖ξ‖ ^ 2 := by
    -- Both identities concern the theta kernel of `f`, integrated once over each group.
    let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ m
    let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
    obtain ⟨c₁, hc₁, h_target⟩ : ∃ c₁ : ℂ, B * ‖c₁‖ ^ 2 = lValueProdInt 𝔠 k * ratio 𝔠 ∧
        ∀ g : G E 1, ramifiedThetaIntegral J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g = c₁ := h_exch₁ 𝔠
    obtain ⟨c₂, hc₂, h_source⟩ : ∃ c₂ : ℂ, C * ‖c₂‖ ^ 2 = lValueProdInt 𝔠 (-k) * ratio 𝔠 ∧
        ∀ g : G E 1, ξ = c₂ * ∫ h, pairTheta J J rankCharacter rankCharacter f (h, g) ∂J.quotMeasure := h_exch₂ 𝔠
    have h_prod : ξ = c₂ * c₁ := eq_mul_of_integral_pairTheta J rankCharacter f h_target h_source
    have h_inverse : lValueProdInt 𝔠 k * lValueProdInt 𝔠 (-k) = 1 := by
      simp [lValueProdInt_natCast, lValueProdInt_neg_natCast, (lValueProd_pos 𝔠 k).ne']
    calc ratio 𝔠 ^ 2 = (lValueProdInt 𝔠 k * ratio 𝔠) * (lValueProdInt 𝔠 (-k) * ratio 𝔠) := by
          rw [mul_mul_mul_comm, h_inverse, one_mul, sq]
      _ = B * C * ‖ξ‖ ^ 2 := by
          simp only [ratio, ← hc₁, ← hc₂, h_prod, norm_mul]
          ring
  exact (h_square 𝔠₁).trans (h_square 𝔠₂).symm

/-- The value on the first floor. Let `J` be the standard positive definite space of rank `2 k` and
`k ≤ μ` at every infinite place. Some Schwartz vector `v` for `(H ⊕ J, H ⊕ J)` has an equal rank
ratio that is one number `C ≠ 0` for all tame characters of weight `μ`. -/
lemma exists_positive_normalizedEqualRankPeriod_const (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ ∃ C > (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, normalizedEqualRankPeriod (hyperbolicSum Unit (stdSpace E m)) 𝔠 v =
          C := by
  obtain h_empty | ⟨⟨𝔠₀⟩⟩ := isEmpty_or_nonempty (SplitTameChar E μ)
  · exact ⟨vacVector, isSchwartzVector_vacVector, 1, one_pos, h_empty.elim⟩
  obtain ⟨v, hv, h_ne⟩ := exists_normalizedEqualRankPeriod_ne_zero μ hm hμ 𝔠₀
  -- The ratio of `v` is nonnegative and has constant square, so it is a nonzero constant.
  have h_nonneg (𝔠 : SplitTameChar E μ) :
      0 ≤ normalizedEqualRankPeriod (hyperbolicSum Unit (stdSpace E m)) 𝔠 v :=
    div_nonneg (sq_nonneg _) (lValueProdInt_pos 𝔠 _).le
  refine ⟨v, hv, _, lt_of_le_of_ne (h_nonneg 𝔠₀) h_ne.symm,
    fun 𝔠 ↦ (sq_eq_sq₀ (h_nonneg 𝔠) (h_nonneg 𝔠₀)).1
      (normalizedEqualRankPeriod_sq_eq μ hm _ hv 𝔠 𝔠₀)⟩

/-- Adding a plane. Let `W` have even rank and let `A` be an adapted splitting `W' = W ⊕ H` with `H`
a hyperbolic plane (its frames are orthonormal at the infinite and integral at the finite places).
Each Schwartz vector `v` for `(W, W)` has a Schwartz vector `v'` for `(W', W')` whose equal rank
ratio is `C` times the ratio `|I(v)(1)| ^ 2 / L_*(rk W / 2)` of `v`. The constant `C > 0` is the
same for all tame characters `𝔠` of weight `μ`. It is the value of `planeExchangeSize A A` at the
measure factor of a single Haar test, while `v'` is furnished by the cone integral lifting theorem.
Here `I(v)` is the theta integral `ramifiedThetaIntegral` with
real part `v` and the function `χ⁻¹(det)` at the ramified places, `χ = 𝔠.semilocalChar`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma exists_normalizedEqualRankPeriod_add_plane {W : Space E n s} (μ : InfinitePlace E → ℤ)
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (h_even : 2 ∣ card n)
    {v : PairFock E s s} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' s', IsSchwartzVector v' ∧ ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ,
      normalizedEqualRankPeriod W' 𝔠 v' = C * normalizedEqualRankPeriod W 𝔠 v := by
  -- Choose `v'` whose cone integral has the theta integrals of `v`. On `W'` the theta integral is
  -- constant, so it equals its constant term.
  let d := card n / 2
  have hd : card n = 2 * d := (Nat.mul_div_cancel' h_even).symm
  have hd' : card n' = 2 * (d + 1) := by simp [A.card_eq, hd, mul_add, add_comm]
  have h_idx : targetRankSubHalfCommonRank (card n) (card n) = d := by unfold targetRankSubHalfCommonRank; omega
  obtain ⟨f₀, hf₀, h₀, h_top⟩ := exists_lineStabilizerTest (E := E) (t' := s')
  let measureFactor := lineStabilizerMeasureFactor A f₀
  let C := planeExchangeSize A A measureFactor
  obtain ⟨hC, h_plane⟩ :=
    planeExchangeSize_spec A A (emptySum Empty n) (emptySum Empty n') h_even μ f₀ hf₀ h₀ h_top
  obtain ⟨v', hv', h_cone⟩ :=
    exists_cone_preserving_ramifiedThetaIntegral A A μ (emptySum Empty n) h_even (z := d + 1) (by positivity) hv
  refine ⟨v', hv', C, hC, fun 𝔠 ↦ ?_⟩
  let κ := planeExchangeFactor A A (emptySum Empty n) (emptySum Empty n') 𝔠 measureFactor
  obtain ⟨-, hκ, h_all⟩ := h_plane 𝔠
  rw [h_idx] at hκ
  have h_term : planeConstantTerm 𝔠 W' A (emptySum Empty n') v' 0 1 1 =
      κ * ramifiedThetaIntegral W W 𝔠 (cone A A μ (d + 1) v')
        (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 :=
    by simpa only [removePlaneVector, h_idx] using h_all v' hv' 0 nofun 1
  have h_const (g : G E s') : ramifiedThetaIntegral W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) g =
      ramifiedThetaIntegral W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 :=
    equalRankRamifiedThetaIntegral_isConstant A 𝔠 ⟨d + 1, hd'⟩ hv' g
  -- With no extra rows, `stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0` unfolds to
  -- `stdColDatum 𝔠.semilocalChar 1`.
  have h_value : ramifiedThetaIntegral W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 =
      κ * ramifiedThetaIntegral W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1 := calc
    _ = ∫ q, ramifiedThetaIntegral W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1)
          (lineRadical A q * A.levi (Matrix.GeneralLinearGroup.scalar Unit 1, 1))
          ∂radicalMeasure := by
        simp_rw [h_const (_ * _)]
        simp
    _ = κ * ramifiedThetaIntegral W W 𝔠 (cone A A μ (d + 1) v')
          (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := h_term
    _ = κ * ramifiedThetaIntegral W W 𝔠 v (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := by
        rw [h_cone]
  rw [normalizedEqualRankPeriod, normalizedEqualRankPeriod, h_value, norm_mul, mul_pow,
    show (card n / 2 : ℤ) = d by omega, show (card n' / 2 : ℤ) = d + 1 by omega]
  field_simp [(lValueProdInt_pos 𝔠 d).ne', (lValueProdInt_pos 𝔠 (d + 1)).ne']
  linear_combination ‖ramifiedThetaIntegral W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1‖ ^ 2 * hκ

/-- Let `Y` have even rank and let `A` be an adapted splitting `Y = W ⊕ H` with `H` a hyperbolic
plane (its frames are orthonormal at the infinite and integral at the finite places). Let `Y₁` be
any space with the signs of `Y`, `𝔠` a tame character and `v` a Schwartz vector (all Fock moments
finite). Then the equal rank ratio `|I(1)| ^ 2 / L_*(rank / 2)` is the same for `Y₁` and `Y`, where
`I` is the theta integral of `v` and `𝔠.semilocalChar⁻¹(det)` for the pair `(Y₁, Y₁)`, resp.
`(Y, Y)`, and `L_* = lValueProdInt 𝔠` is a product of partial L-values of `𝔠`. -/
lemma normalizedEqualRankPeriod_eq_of_signs_eq {W : Space E n s} {μ : InfinitePlace E → ℤ}
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {Y : Space E n' s'} (A : Y.Splitting W Unit) [IsBaseAdapted A] (Y₁ : Space E n' s')
    (h_even : 2 ∣ card n') (𝔠 : SplitTameChar E μ) {v : PairFock E s' s'}
    (hv : IsSchwartzVector v) :
    normalizedEqualRankPeriod Y₁ 𝔠 v = normalizedEqualRankPeriod Y 𝔠 v := by
  -- Changing the space moves the point and multiplies by a number of modulus one; the theta
  -- integral of `Y` is constant.
  obtain ⟨c, hc⟩ := Y.landherr Y₁
  let γ := Y.landherrPoint Y₁ c hc
  obtain ⟨u, h_move⟩ := exists_ramifiedThetaIntegral_eq_circle_smul_of_same_signs Y₁ Y Y₁ Y c γ
    (Y.landherrPoint_spec Y₁ c hc).1 𝔠
  simp [normalizedEqualRankPeriod, h_move, equalRankRamifiedThetaIntegral_isConstant A 𝔠 h_even hv,
    Circle.norm_coe]

/-- The value of the equal rank ratio. Let `rk W = 2 k + 2 q`, where `q` is the number of negative
signs of `W`, and `k ≤ μ` at every infinite place. There are a Schwartz vector (all Fock moments
finite) `v` for `(H ⊕ W, H ⊕ W)`, with `H` a hyperbolic plane, and `C > 0` such that
`|I(v)(1)| ^ 2 / L_*(rk W / 2 + 1) = C` for every tame character `𝔠` of weight `μ`. Here `I(v)` is
the theta integral `ramifiedThetaIntegral` with real part `v` and the function `χ⁻¹(det)` at the ramified
places, `χ = 𝔠.semilocalChar`, and `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`
for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma exists_normalizedEqualRankPeriod_eq_const (W : Space E n s) (μ : InfinitePlace E → ℤ) (k : ℕ)
    (h_rank : card n = 2 * k + 2 * negCount s) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
      IsSchwartzVector v ∧ ∃ C > (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, normalizedEqualRankPeriod (hyperbolicSum Unit W) 𝔠 v = C := by
  -- The space `H ⊕ W` has the signs of `E ^ (2 k) ⊕ H ^ (q + 1)`: climb from the first floor.
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := ⟨1 + k + negCount s, by simp +arith [h_rank]⟩
  induction hq : negCount s generalizing n with
  | zero =>
    obtain rfl : s = 1 := funext fun i ↦ (Int.units_eq_one_or (s i)).resolve_right fun h ↦
      (card_eq_zero_iff.1 hq).false ⟨i, h⟩
    obtain ⟨v, hv, C, hC, h_first⟩ :=
      exists_positive_normalizedEqualRankPeriod_const μ (m := n) (by rw [h_rank, hq]; rfl) hμ
    refine ⟨v, hv, C, hC, fun 𝔠 ↦ ?_⟩
    rw [normalizedEqualRankPeriod_eq_of_signs_eq (removePlanes Unit (stdSpace E n)) _ h_even 𝔠 hv,
      h_first]
  | succ q ih =>
    let W₀ := hyperbolicSum (Fin q) (stdSpace E (Fin (2 * k)))
    have h_neg : negCount (Sum.elim (hyperbolicSigns (Fin q)) (1 : Fin (2 * k) → ℤˣ)) = q := by
      simp [negCount_sumElim, negCount_one_and_neg_one]
    have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ (Fin q ⊕ Fin q) ⊕ Fin (2 * k)) :=
      ⟨1 + k + q, by simp +arith⟩
    obtain ⟨v, hv, C, hC, h_below⟩ := ih W₀ (by simp +arith [h_neg]) h_even₀ h_neg
    -- Add a plane to `H ⊕ W₀` so that the new space `Y` has the signs of `H ⊕ W`.
    obtain ⟨Y, A, _⟩ : ∃ (Y : Space E ((Unit ⊕ Unit) ⊕ n) (Sum.elim (hyperbolicSigns Unit) s))
        (A : Y.Splitting (hyperbolicSum Unit W₀) Unit), IsBaseAdapted A :=
      exists_isBaseAdapted Unit _ _ (by simp +arith [h_rank, hq])
        (by simp +arith [hq, negCount_sumElim, negCount_one_and_neg_one])
    obtain ⟨v', hv', C', hC', h_up⟩ := exists_normalizedEqualRankPeriod_add_plane μ A h_even₀ hv
    refine ⟨v', hv', C' * C, mul_pos hC' hC, fun 𝔠 ↦ ?_⟩
    rw [normalizedEqualRankPeriod_eq_of_signs_eq A _ h_even 𝔠 hv', h_up, h_below]

end EqualRankValue

end Exchange

end
