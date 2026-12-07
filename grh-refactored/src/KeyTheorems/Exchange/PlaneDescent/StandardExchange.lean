module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaPeriods
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.OppositeSigns
public import Representations.UnitaryGroups.Adelic.Reduction.DefiniteClassSums
public import AutomorphicTheory.Weil.DualPair.Flip
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanNormalizedSections
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanFrameSections
public import KeyTheorems.Exchange.TopOfTower.UnitaryFrameCoordinates
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanData
public import KeyTheorems.Exchange.PlaneDescent.RemovingPlanes
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace Exchange
open Weil
open ThetaLift
open Exchange
end Exchange
namespace Weil.Exchange.IsSchwartzVector
end Weil.Exchange.IsSchwartzVector

@[expose] public section

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

/-!
## The exchange identity for matched functions

`Exchange.exchange_of_matches` compares the theta integrals to U(W) from two spaces V and V' of
complementary ranks. The identity at the top of the tower descends by removing planes
(`exists_standardExchangeAt_of_even_rank`), passes from standard data to all matched functions
(`ramifiedThetaIntegral_eq_smul_of_areMatched`), and is translated from `(W, V'⁻)` back to `(V', W)`
(`adjointIntegralPhase_spec`).

## Relation to the literature

Source: new. The exchange identity for matched functions, assembled for this proof.
-/

section ExchangeCore

open Matrix MeasureTheory NumberField Fintype Fock CoordChange Weil Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] {n r b : Type} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}

variable (E s u) in
/-- Passing to adjoint maps: the change of coordinates that carries data for the pair `(V', W)` to
data for `(W, V'⁻)`. Here `W` has signs `s`, `V'` has signs `u` and the opposite space `V'⁻` has
signs `-u`. At each real place the map conjugates and transposes the matrix, with the signs from
`homSigns u s`. At finite places it conjugates and transposes the matrix and multiplies it by the
integral unit of norm minus one. -/
abbrev adjointCoords : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) :=
  flipCoords (E := E) (s := s) star_normNegOne_mul_self (t := u) rfl

/-- On finite adelic matrices `adjointCoords` is the conjugate transpose, scaled by the integral
unit `normNegOne` of norm `-1`. -/
lemma adjointCoords_finEquiv_apply (x : b × n → 𝔸f E) (i : n × b) :
    (adjointCoords E s u).finEquiv x i = (normNegOne (E := E) : Ô E) * star (x i.swap) :=
  rfl

/-- The real vector `y^ad` for `(W, V'⁻)` that belongs to a real vector `y` for `(V', W)`: the image
of `y` under the real part of `adjointCoords`. -/
def adjointFockVector (y : PairFock E u s) : PairFock E s (-u) := (adjointCoords E s u).realMap y

private lemma nnnorm_adjointCoords_realEquiv (x : InfinitePlace E × b × n → ℂ) :
    ‖(adjointCoords E s u).realEquiv x‖₊ = ‖x‖₊ := by
  have h_coord (i : InfinitePlace E × n × b) :
      ‖(adjointCoords E s u).realEquiv x i‖₊ = ‖x (i.1, i.2.swap)‖₊ := by
    simp [adjointCoords, flipCoords, starCoordEquiv, nnnorm, Prod.map, abs_unit_intCast]
  refine eq_of_forall_ge_iff fun c ↦ ?_
  simp only [pi_nnnorm_le_iff, h_coord, Prod.forall, Prod.swap_prod_mk]
  exact forall_congr' fun _ ↦ forall_comm

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange Exchange Weil.Exchange.IsSchwartzVector in
/-- Let `V'`, `W` have signs `u`, `s` and let `y` be a vector of the real Fock space of `(V', W)` all
of whose moments are finite. Then so are all moments of `adjointFockVector y`, the vector for `(W, V'⁻)`
obtained by passing to adjoint maps; the opposite space `V'⁻` has signs `-u`. -/
lemma _root_.Weil.Exchange.IsSchwartzVector.adjointFockVector {y : PairFock E u s} (hy : IsSchwartzVector y) :
    IsSchwartzVector (adjointFockVector y) := by
  -- The real part `f.realEquiv` of the change of coordinates preserves the norm and the measure.
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  have h_norm (x : InfinitePlace E × b × n → ℂ) : ‖f.realEquiv x‖₊ = ‖x‖₊ :=
    nnnorm_adjointCoords_realEquiv (s := s) (u := u) x
  have h_measure : MeasurePreserving f.realEquiv (normalizedVolume _) (normalizedVolume _) :=
    Heisenberg.IsVacuum.measurePreserving_equiv (realHeisenberg 1) (realHeisenberg 1)
      f.vac_realEquiv
  intro N
  calc fockMoment N (Exchange.adjointFockVector y)
      = ∫⁻ x, (1 + ‖f.realEquiv x‖ₑ) ^ N * ‖y (f.realEquiv x)‖ₑ ∂normalizedVolume _ := by
        simp only [enorm, h_norm]
        rfl
    _ = fockMoment N y := h_measure.lintegral_comp_emb f.realEquiv.measurableEmbedding
        fun x ↦ (1 + ‖x‖ₑ) ^ N * ‖y x‖ₑ
    _ ≠ ⊤ := hy N

/-- `UnitaryGroups.G.neg` carries the rational points of `V'` onto those of the opposite space
`V'⁻ = flipSpace V'`. -/
lemma neg_mem_flipSpace_Gamma_iff (V' : Space E b u) (g : G E u) :
    G.neg g ∈ (flipSpace V').Γ ↔ g ∈ V'.Γ := by
  simp [flipSpace, Space.mem_Gamma_iff_range, ← map_inv, ← smul_one_eq_diagonal, ← mul_assoc,
    ← star_mul]

/-- The norm-minus-one integral unit at the ramified places of `𝔠`. -/
def normNegOneAtRamifiedPlaces {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) :
    (SemilocalField.O : Subring (LocProd 𝔠.ramifiedPlaces))ˣ :=
  normNegOne.map ((evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O).toMonoidHom

/-- The scalar on the finite function under adjoint transport, given by the semilocal character
of the norm-minus-one integral unit raised to `rank`. -/
def normNegOneCharacterPow {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (rank : ℕ) : Circle :=
  ⟨𝔠.semilocalChar (normNegOneAtRamifiedPlaces 𝔠) ^ rank, mem_sphere_zero_iff_norm.mpr
    (by simp [TameLocalChar.norm_eq_one, IsIntegralUnit, isIntegralUnit_iff_isUnit.2])⟩

omit [Fintype r] [DecidableEq r] in
/-- Let `σ` split `n` into `b` and `r`, let `𝔠` be a tame character: a character `ν = 𝔠.character`
of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set `S = 𝔠.ramifiedPlaces` of split
places, and let `y` lie in the real Fock space of `(V', W)`. Put
`a = normNegOneCharacterPow 𝔠 (card b)`, a scalar of modulus one. Let `Ψ` be a Schwartz–Bruhat function on left invertible matrices that
is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹` and `Ψ` on the first columns of
`k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`, and there
`Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `V'⁻ = flipSpace V'` be the opposite space, `adjointCoords` the
passage to adjoint maps from `(V', W)` to `(W, V'⁻)`, and `y^ad = adjointFockVector y` the image of `y`.
Then the datum with real part `y^ad`, the function `x ↦ Ψ xᵀ` at the conjugates of `S`
(`𝔠.readsAt.star`) and the vacuum elsewhere is `a` times the image of the datum with real part `y`,
the function `Ψ` at `S` (`𝔠.readsAt`) and the vacuum elsewhere. -/
lemma localDatum_adjointFockVector_eq_smul (W : Space E n s) (V' : Space E b u) (σ : b ⊕ r ≃ n)
    {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ‖(normNegOneCharacterPow 𝔠 (card b) : ℂ)‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        localDatum W (flipSpace V') (adjointFockVector y)
            (fun x : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ xᵀ) 𝔠.readsAt.star =
          (normNegOneCharacterPow 𝔠 (card b) : ℂ) • (adjointCoords E s u).map (localDatum V' W y Ψ 𝔠.readsAt) := by
  classical
  let : Finite r := Finite.of_injective (σ ∘ Sum.inr) (σ.injective.comp Sum.inr_injective)
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  let ε := normNegOneAtRamifiedPlaces 𝔠
  refine ⟨Circle.norm_coe _, fun Φ Ψ hΨ hΦΨ ↦ ?_⟩
  -- The flip transposes the matrix and scales it by `ε`, dividing `Ψ` by
  -- `𝔠.semilocalChar ε ^ card b`.
  have h_scale (x : b × n → 𝔸f E) :
      Ψ ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ =
        (normNegOneCharacterPow 𝔠 (card b) : ℂ) * Ψ ((vecToMatrix (f.finEquiv x)).map
          (evalPlaces 𝔠.ramifiedPlaces)) := by
    have h_matrix : (vecToMatrix (f.finEquiv x)).map (evalPlaces 𝔠.ramifiedPlaces) =
      (ε.val : LocProd 𝔠.ramifiedPlaces) •
        ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ := by
      simp [f, adjointCoords_finEquiv_apply, vecToMatrix, starRingEnd_apply, ← ext_iff, ε,
        normNegOneAtRamifiedPlaces]
    rw [h_matrix]
    exact matchedColFn_eq_detChar_mul_scalarTranslate hΦΨ ε _
  rw [map_integrated, flipCoords_map_schrodingerOp _ _ V' W (flipSpace V') 𝔠.readsAt.disjoint_star _
    (hΨ := 𝔠.readsAt.isSchwartzBruhat hΨ), ← map_smul, Space.smul_schrodingerOp]
  exact congrArg
    (fun Ξ : (b × n → 𝔸f E) → ℂ ↦
      (W.hom (flipSpace V')).integrated (adjointFockVector y)
        ((W.hom (flipSpace V')).schrodingerOp (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E))) Ξ
          (W.hom (flipSpace V')).vacElem))
    (funext h_scale)

/-- The rank-`card b` power of the semilocal character on the norm-minus-one unit, multiplied by
the global flip phase for `rankTwist 𝔠.character⁻¹ n`. -/
noncomputable def adjointIntegralPhase (W : Space E n s) (V' : Space E b u)
    {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) : ℂ :=
  normNegOneCharacterPow 𝔠 (card b) * pairThetaFlipPhase star_normNegOne_mul_self rfl V' W
    (flipSpace V') 1 (rankTwist 𝔠.character⁻¹ n)

omit [Fintype r] [DecidableEq r] in
/-- Let `W` have even rank, split by `σ` into `b` and `r`, let `𝔠` be a tame character: a character
`ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places, and put `rankCharacter = rankTwist ν⁻¹ n = ν⁻¹ υ ^ (rk W / 2)`. Put
`d = adjointIntegralPhase W V' 𝔠`, a scalar of modulus one. Let `Ψ` be a Schwartz–Bruhat function on
left invertible matrices that is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹`
and `Ψ` on the first columns of `k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`,
and there `Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `V'⁻ = flipSpace V'` be the opposite space and
`y^ad = adjointFockVector y` the image of `y` under passage to adjoint maps. Then for `g` in the adelic
group `U(W) = G E s`, `rankCharacter (det g)` times `conjugateRamifiedThetaIntegral`, the theta integral of `(W, V'⁻)` over `[U(V'⁻)]`
with characters `ν υ ^ (rk W / 2)`, `υ ^ rk V'`, real part `y^ad` and `x ↦ Ψ xᵀ` at the conjugates of
`S`, is `d` times the integral over the quotient `[U(V')]` of the theta kernel `pairTheta` of
`(V', W)` with characters `rankCharacter`, `rankCharacter`, real part `y` and `Ψ` at `S`. -/
lemma adjointIntegralPhase_spec (W : Space E n s) (V' : Space E b u)
    (σ : b ⊕ r ≃ n)
    (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ‖adjointIntegralPhase W V' 𝔠‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        ∀ g : G E s,
        (rankTwist 𝔠.character⁻¹ n).val g.det * conjugateRamifiedThetaIntegral W (flipSpace V') 𝔠 (adjointFockVector y) Ψ g =
          adjointIntegralPhase W V' 𝔠 * ∫ h : G E u, pairTheta V' W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
            (localDatum V' W y Ψ 𝔠.readsAt) (h, g) ∂V'.quotMeasure := by
  -- The flip changes the theta kernel by a constant `d` and the datum by a constant `a`.
  let d := pairThetaFlipPhase star_normNegOne_mul_self rfl V' W (flipSpace V') 1 (rankTwist 𝔠.character⁻¹ n)
  obtain ⟨hd, h_flip⟩ :=
    pairThetaFlipPhase_spec star_normNegOne_mul_self rfl V' W (flipSpace V') 1
      (by simp [flipSpace, G.adeleMatrix_one, ← ext_iff]) (rankTwist 𝔠.character⁻¹ n)
  let a : ℂ := normNegOneCharacterPow 𝔠 (card b)
  obtain ⟨ha, h_datum⟩ := localDatum_adjointFockVector_eq_smul W V' σ 𝔠 y
  change ‖a * d‖ = 1 ∧ _
  refine ⟨by rw [norm_mul, ha, hd, mul_one], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  obtain ⟨k, hk⟩ := h_even
  -- `G.neg` carries the integral over `[U(V'⁻)]` to the one over `[U(V')]`; compare the characters.
  have h_neg (F : G E (-u) → ℂ) :
      ∫ h : G E (-u), F h ∂(flipSpace V').quotMeasure =
        ∫ h : G E u, F (G.neg h) ∂V'.quotMeasure :=
    (Space.isForm_neg_iff_and_integral_neg V' (flipSpace V') (neg_mem_flipSpace_Gamma_iff V')).2 F
  rw [conjugateRamifiedThetaIntegral, thetaIntegral, h_datum Φ Ψ hΨ hΦΨ, h_neg, ← integral_const_mul,
    ← integral_const_mul]
  congr with h
  -- As `card n = 2 * k`, the characters of the two kernels differ by `rankCharacter (det g)`.
  rw [adjointIntegralPhase, mul_assoc, ← h_flip _ _ h g h.neg (by simp [G.adeleMatrix_neg, G.adeleMatrix_one])]
  simp [pairTheta, pairWeil, pairChar_apply, circleChar_inv_apply, G.det_neg, rankTwist, hk,
    pow_mul', field]

/-- Let `W` have even rank `rk V' + rk V` (`σ`, `h_even`), let `𝔠` be a tame character: a character
`ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places, put `χ = 𝔠.semilocalChar`, and let `v`, `y` be real Schwartz
vectors. The standard functions `stdRowDatum σ χ z`, `stdColDatum χ z` send `x` to `χ⁻¹` of the
determinant of `z` stacked on `x`, resp. of `z * x`. Suppose that `ramifiedThetaIntegral` is `c` times
`conjugateRamifiedThetaIntegral` on them for all `z` with integral entries. Then the same holds for all matched `Φ`, `Ψ`
with `Ψ` locally constant, and `Ψ` has compact support in the left invertible matrices. -/
lemma ramifiedThetaIntegral_eq_smul_of_areMatched (W : Space E n s) (V : Space E r t) (V' : Space E b u)
    (σ : b ⊕ r ≃ n) (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {v : PairFock E s t} {y : PairFock E s u} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y)
    {c : ℂ}
    (h_std : StandardExchangeAt W V V' 𝔠 σ v y c)
    {Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ) :
    Ψ ∈ schwartzBruhat HasLeftInv ∧ ramifiedThetaIntegral W V 𝔠 v Φ = c • conjugateRamifiedThetaIntegral W V' 𝔠 y Ψ := by
  -- The difference `𝒟 Ψ` of the two sides is equivariant, so its kernel is a stable space; it
  -- contains a standard datum, which generates.
  let M := sameSectionSecondProjection 𝔠 σ
  obtain ⟨𝒟, h𝒟, h_diff⟩ :=
    exists_equivariantLift_for_ramifiedThetaDifference W V V' 𝔠 σ h_even hv hy c
  let k : GL n (LocProd 𝔠.ramifiedPlaces) := 1
  have hk : k ∈ intGL n SemilocalField.O := one_mem _
  have h_primitive := (isPrimitiveMatrix_firstCols σ hk).1
  let z := invFirstRows σ k
  have hz : IsIntMatrix SemilocalField.O z := fun i j ↦
    (mem_intGL.1 hk).2 (σ (Sum.inl i)) j
  have h_inv : z * firstCols σ k = 1 := invFirstRows_mul_firstCols σ k
  obtain ⟨h_mem, h_value⟩ :=
    h_diff (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ hz)
  have h_std_ker : stdColDatum 𝔠.semilocalChar z ∈ M ⊓ 𝒟.ker :=
    ⟨h_mem, by simp [h_value, h_std z hz]⟩
  -- The standard datum is taken with multiplicity `1`.
  obtain ⟨hΨ_mem, hΨ_ker : 𝒟 Ψ = 0⟩ :=
    match_mem_of_stdColDatum h𝒟.comp_mul_mem_ker (inf_le_left.trans h𝒟.le_schwartzBruhat) hΨ hΦΨ
      h_std_ker h_primitive hz h_inv 1 (by simp) one_ne_zero
  obtain ⟨-, hΨ_value⟩ := h_diff hΨ hΦΨ
  exact ⟨h𝒟.le_schwartzBruhat hΨ_mem, sub_eq_zero.1 (hΨ_value.symm.trans hΨ_ker)⟩

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk V' + rk V` (`σ`,
`h_even`) and as many negative signs (`negCount`) as `V ⊕ V'⁻`, with `V'⁻` the opposite space
(`h_signs`). For real Schwartz vectors `z` for `(W₀, W₀)` and `y` for `(W, V')` there is a vector `v`
for `(W, V)`. Both vectors are Schwartz, and there is a positive real `C` such that each tame character `𝔠` of weight `μ` has a number `c` with (a) and (b). (a)
`C |c| ^ 2` is `L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`,
where `I(z)` is the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `χ = 𝔠.semilocalChar`. (b)
On the standard functions `stdRowDatum σ χ`, `stdColDatum χ` of each integral matrix (`χ⁻¹` of the
determinant that it completes), `ramifiedThetaIntegral` over `[U(V)]` at `v` is `c` times `conjugateRamifiedThetaIntegral` over
`[U(V')]` at `y`. -/
lemma exists_standardExchangeAt_of_even_rank (W : Space E n s) (V' : Space E b u)
    (μ : InfinitePlace E → ℤ) (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E s u}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount u + negCount s = card b + negCount t) (h_even : 2 ∣ card n) :
    ∃ v : PairFock E s t, ∃ denominator > (0 : ℝ),
      IsSchwartzVector v ∧ IsSchwartzVector y ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
        denominator * ‖c‖ ^ 2 = lValueProdInt 𝔠 (targetRankSubHalfCommonRank (card n) (card r)) *
            normalizedEqualRankPeriod (hyperbolicSum Unit W) 𝔠 z ∧
        StandardExchangeAt W V V' 𝔠 σ v y c := by
  -- The tower is `W`, `W₀`, `W₀ ⊕ H ^ rk V'`. Take `w` on `W₀` with zero term `y`, and on top the
  -- vectors `x`, `x'` of the large triple, where `x'` has zero term `w`.
  let A : (hyperbolicSum Unit W).Splitting W Unit := removePlanes Unit W
  let w := zeroSliceSection A V' y
  obtain ⟨hw, hw_zero⟩ := zeroSliceSection_spec A V' hy
  have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := by simpa using h_even.add (dvd_refl 2)
  let W₀ : Space E ((Unit ⊕ Unit) ⊕ n) (hyperbolicSigns Unit ⊕ᵥ s) := hyperbolicSum Unit W
  let σ' := (Equiv.sumAssoc b b ((Unit ⊕ Unit) ⊕ n)).symm
  let J : Matrix (b ⊕ ((Unit ⊕ Unit) ⊕ n)) (b ⊕ ((Unit ⊕ Unit) ⊕ n)) ℂ :=
    signMatrix (u ⊕ᵥ (hyperbolicSigns Unit ⊕ᵥ s))
  let x₀ := fromRows (1 : Matrix b b ℂ) (0 : Matrix ((Unit ⊕ Unit) ⊕ n) b ℂ)
  let gramInverse := smoothMatrixInverse (x₀ᴴ * J * x₀)
  obtain ⟨k, bump, hW⟩ := exists_contDiff_witt_and_bump (ι := InfinitePlace E)
    (J := J) (x₀ := x₀) (IsHermitianInvolution.isHermitian (J := J))
    (by simp [J, x₀, gram_signMatrix_fromRows_one_zero, IsHermitianInvolution.det_ne_zero])
  let x' := standardExchangeLowerSection (removePlanes b W₀) V' bump μ w
  let ρ : GInf E (u ⊕ᵥ (hyperbolicSigns Unit ⊕ᵥ s)) → ℝ := realFramePeriodWeight gramInverse bump
  obtain ⟨hx'_zero, hx, hx', hK, h_top⟩ :=
    hW.standardExchangeAt_spec (removePlanes b W₀) A V' σ' h_even₀ μ hw hz
  -- Remove the `rk V' + 1` planes; zero terms are taken in stages.
  have h_signs₀ : negCount (u ⊕ᵥ (hyperbolicSigns Unit ⊕ᵥ s)) = card (b ⊕ Unit) + negCount t := by
    simpa +arith [negCount_sumElim, negCount_one_and_neg_one] using h_signs
  have h_zero_term : realSlice ((removePlanes b W₀).symm.comp A) V' 0 x' = y := by
    rw [realSlice_zero_comp V' W (removePlanes b W₀).symm A x', hx'_zero, hw_zero]
  rw [← h_zero_term]
  let K := periodExchangeScale (removePlanes b W₀) V' ρ
  obtain ⟨v, scale, hscale, hv, hy', h_bottom⟩ :=
    exists_standardExchangeAt_removePlanes V' (V'.sum W₀) ((removePlanes b W₀).symm.comp A)
      (denominator := K⁻¹ ^ 2)
      (ℓ := fun 𝔠 ↦ normalizedEqualRankPeriod W₀ 𝔠 z)
      V σ h_signs₀ h_even hx hx' (fun 𝔠 ↦ ⟨_, h_top 𝔠⟩)
  exact ⟨v, K⁻¹ ^ 2 * scale, mul_pos (by positivity) hscale, hv, hy', h_bottom⟩

/-- Extend the standard exchange with fixed coefficient `c` to all matched local data.
The adjoint changes the orientation of the smaller integral and multiplies `c` by
`adjointIntegralPhase W V' 𝔠`. -/
lemma thetaIntegral_eq_mul_of_standardExchangeAt (W : Space E n s) (V : Space E r t)
    (V' : Space E b u) (σ : b ⊕ r ≃ n) (h_even : 2 ∣ card n)
    {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ} {c : ℂ}
    {v : PairFock E s t} {y : PairFock E u s} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y)
    (h_std_data : StandardExchangeAt W V (flipSpace V') 𝔠 σ v (adjointFockVector y) c)
    {Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ)
    (g : G E s) :
    let rankCharacter := rankTwist 𝔠.character⁻¹ n
    thetaIntegral W V rankCharacter 1 (localDatum W V v Φ 𝔠.readsAt) g =
      (c * adjointIntegralPhase W V' 𝔠) *
        ∫ h : G E u, pairTheta V' W rankCharacter rankCharacter (localDatum V' W y Ψ 𝔠.readsAt) (h, g)
          ∂V'.quotMeasure := by
  let d := adjointIntegralPhase W V' 𝔠
  obtain ⟨-, h_form⟩ := adjointIntegralPhase_spec W V' σ h_even 𝔠 y
  obtain ⟨hΨ_mem, h_eq⟩ := ramifiedThetaIntegral_eq_smul_of_areMatched W V (flipSpace V') σ h_even hv
    hy.adjointFockVector h_std_data hΨ hΦΨ
  -- In `ramifiedThetaIntegral` the second character enters as its inverse at `det g`.
  calc thetaIntegral W V (rankTwist 𝔠.character⁻¹ n) 1 (localDatum W V v Φ 𝔠.readsAt) g
      = (rankTwist 𝔠.character⁻¹ n).val g.det * ramifiedThetaIntegral W V 𝔠 v Φ g := by
        rw [ramifiedThetaIntegral, thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil, pairChar_apply, field]
    _ = c * ((rankTwist 𝔠.character⁻¹ n).val g.det *
          conjugateRamifiedThetaIntegral W (flipSpace V') 𝔠 (adjointFockVector y) Ψ g) := by
        rw [h_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ = c * d * ∫ h : G E u, pairTheta V' W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
          (localDatum V' W y Ψ 𝔠.readsAt) (h, g) ∂V'.quotMeasure := by
        rw [h_form Φ Ψ hΨ_mem hΦΨ g, mul_assoc]

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk V' + rk V` (`σ`,
`h_even`) and as many negative signs as `V'` and `V` together (`h_signs`). Let `z` for `(W₀, W₀)` and
`y` for `(V', W)` be real Schwartz vectors. There are `C` and a Schwartz vector `v` for `(W, V)` such
that each tame character `𝔠` of weight `μ` has a standard-exchange coefficient `c₀`. The coefficient in (a) and (b) is
`c = c₀ * adjointIntegralPhase W V' 𝔠`, which includes the phase from reversing the smaller
integral. Put `ν = 𝔠.character`,
`S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar` and `rankCharacter = ν⁻¹ υ ^ (rk W / 2)`, where `υ` is the
splitting character of the Weil data on norm-one ideles (`upsilonU1`). (a) `C |c| ^ 2` is
`L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`, where `I(z)` is
the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2)
∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` and `L_*(-e) = L_*(e)⁻¹` (`lValueProdInt`). (b) For all matched
functions `Φ`, `Ψ` with `Ψ` locally constant, the integral over `[U(V)]` of the theta kernel of
`(W, V)` with characters `rankCharacter`, `1` at `(v, Φ)` is `c` times the integral over `[U(V')]` of the theta
kernel of `(V', W)` with characters `rankCharacter`, `rankCharacter` at `(y, Ψ)`, as functions on `U(W) = G E s`. -/
lemma exchange_of_matches (W : Space E n s) (V : Space E r t) (V' : Space E b u) (μ : InfinitePlace E → ℤ)
    (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E u s}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount s = negCount t + negCount u) (h_even : 2 ∣ card n) :
    ∃ C > (0 : ℝ), ∃ v : PairFock E s t, IsSchwartzVector v ∧ ∀ 𝔠 : SplitTameChar E μ,
      let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ n
      ∃ standardCoefficient : ℂ,
        let c := standardCoefficient * adjointIntegralPhase W V' 𝔠
        -- (a) the modulus of the constant
        C * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (targetRankSubHalfCommonRank (card n) (card r)) * normalizedEqualRankPeriod (hyperbolicSum Unit W) 𝔠 z ∧
        -- (b) the identity of theta integrals, for all matched functions
        ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
          (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
          IsLocallyConstant Ψ → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ → ∀ g : G E s,
          thetaIntegral W V rankCharacter 1 (localDatum W V v Φ 𝔠.readsAt) g =
            c * ∫ h : G E u, pairTheta V' W rankCharacter rankCharacter (localDatum V' W y Ψ 𝔠.readsAt) (h, g)
              ∂V'.quotMeasure := by
  -- Descend on standard data for `(W, V, V'⁻)`, pass to all matched functions, and return to
  -- `(V', W)`.
  have h_signs_flip : negCount (-u) + negCount s = card b + negCount t := by
    linarith [negCount_neg_add u]
  obtain ⟨v, C, hC, hv, -, h_std⟩ :=
    exists_standardExchangeAt_of_even_rank W (flipSpace V') μ V σ hz hy.adjointFockVector h_signs_flip
      h_even
  refine ⟨C, hC, v, hv, fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_std_data⟩ := h_std 𝔠
  let d := adjointIntegralPhase W V' 𝔠
  obtain ⟨hd, -⟩ := adjointIntegralPhase_spec W V' σ h_even 𝔠 y
  refine ⟨c, by rw [norm_mul, hd, mul_one, hc], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  exact thetaIntegral_eq_mul_of_standardExchangeAt W V V' σ h_even hv hy h_std_data hΨ hΦΨ g

end ExchangeCore

end Exchange

end
