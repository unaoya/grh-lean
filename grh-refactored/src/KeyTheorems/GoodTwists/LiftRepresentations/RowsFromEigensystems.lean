module

public import KeyTheorems.GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels
public import KeyTheorems.GoodTwists.LiftRepresentations.JumpBounds
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.YoungDiagram.Indices.RowIndices
public import New.YoungDiagram.Indices.LiftRanks
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import New.YoungDiagram.Grids.Parameters
public import New.ThetaLift.SingleLifts.ParamWOrdering
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems

/-!
# Main summand conditions on Hodge–Tate jumps and existence of main summands for Hecke eigensystems

An eigenform with the specified labels has an attached Galois representation. Twisting it by the
inverse descent character produces a main summand. The trace of each lifted eigensystem is the
trace of the twisted summand plus a string of inverse cyclotomic characters.

* `GoodTwists.Selmer.mainSummandRep_spec` obtains the trace identity from the Frobenius limits.
* `GoodTwists.Selmer.exists_isMainSummand_of_eigenform` supplies the attached representation and its
  local conditions from the weights, level and local labels of an eigenform.
* `GoodTwists.Selmer.map_jumps_sub_eq_map_parameter` computes the shifted jumps from the
  Harish-Chandra parameter.

## Relation to the literature

Source: new. Main summands for the Hecke eigensystems of the theta lifts, shown for this proof. The
references below concern ingredients.

The Galois representation of each eigenform in a space of theta lifts has the trace of a twisted
block, which does not depend on the twist, plus a string of powers of the inverse cyclotomic
character. This shape follows from the unramified theta correspondence. Related work: Rallis,
Langlands' functoriality and the Weil representation, 1982; Khare–Larsen–Savin, Functoriality and
the inverse Galois problem, 2008; Arias-de-Reyna–Dieulefait–Shin–Wiese, Compatible systems of
symplectic Galois representations III, 2015.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open PoincareMap

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

section RowsExist

open Matrix Polynomial Fintype Filter Data GaloisRep AutChar LinearMap Space Subtype
  SiegelWeil Finset

section FrobeniusTraces

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
  {O : DescentPair E r n} {p : ℕ} [ThePrime p]

omit [DecidableEq r] [CMType E] [WeilData E] in
/-- Let `r` and `n` be nonempty. Suppose that, for all `X`, the Hecke polynomial at `w` of rank `n`
with eigenvalues `s` equals `qPochhammer q t (α X) = ∏_{l < t} (1 - q ^ l α X)` times the Hecke
polynomial of rank `r` with eigenvalues `z` at `β X`, where `q` is the norm of `w`. Comparing the
linear terms gives `s 1 = β z 1 + (∑_{i < t} q ^ i) α z 0`. -/
lemma apply_one_eq_of_heckePolyEval_eq (r_pos : 0 < Fintype.card r) (n_pos : 0 < Fintype.card n)
    {w : FinPlace E} {s z : ℕ → ℂ} {t : ℕ} {α β : ℂ} (h_eq : ∀ X : ℂ,
      heckePolyEval n w s X = qPochhammer w.q t (α * X) * heckePolyEval r w z (β * X)) :
    s 1 = β * z 1 + (∑ i ∈ Finset.range t, (w.q : ℂ) ^ i) * α * z 0 := by
  have deriv_eq : -deriv (fun X ↦ heckePolyEval n w s X) 0 = -deriv (fun X ↦
      qPochhammer w.q t (α * X) * heckePolyEval r w z (β * X)) 0 := by rw [funext h_eq]
  simp (disch := fun_prop) only [heckePolyEval, qPochhammer, smul_eq_mul, deriv_fun_mul,
    deriv_fun_finsetProd, deriv_fun_sum, deriv_fun_pow] at deriv_eq
  simpa [← sum_mul, zero_pow_eq, n_pos, r_pos, sum_range_succ'] using deriv_eq

/-- Let the nonzero form `y` of the descent pair `V` of ranks `0 < r < n` lift the system `b` of
Hecke eigenvalues, and let `H` be its Hecke polynomial at a split place `w` of norm `q` away from
the places of `V` and their conjugates. Then minus the coefficient of `X ^ (n - 1)` in `H` is
`q ^ t ν / ν' * b w 1 + (∑_{i < t} q ^ i) ν`. Here `t = n - r`, `ν = V.charW.frobValue r w` and
`ν' = V.charV.frobValue n w`: for a character `χ` of `U(1)` and rank `N`, `χ.frobValue` is the value
at a uniformizer at `w` of the Hecke character `x ↦ χ(x / x̄) υ(x) ^ (-N)`, times `q ^ (N / 2)`. -/
lemma neg_coeff_eq_of_hasLiftHeckePolynomial [DecidableEq n] (r_pos : 0 < Fintype.card r)
    {V : DescentPair E r n} {y : V.FormV} {b : FinPlace E → ℕ → ℂ}
    (hy_lifts : V.HasLiftHeckePolynomial y b)
    (hy_ne : (y : Gf E n → WeylIndex n V.columnCount → ℂ) ≠ 0) {w : FinPlace E}
    (hw_split : star w ≠ w) (hw_off : w ∉ V.places.conjClosure) {H : ℂ[X]}
    (hH : HasHeckePolyAt (y : Gf E n → WeylIndex n V.columnCount → ℂ) w hw_split H) :
    -H.coeff (Fintype.card n - 1) =
      w.q ^ V.rankDiff * V.charW.frobValue r w / V.charV.frobValue n w * b w 1 +
        (∑ i ∈ Finset.range V.rankDiff, (w.q : ℂ) ^ i) * V.charW.frobValue r w := by

  have monic : H.IsMonicOfDegree (card n) := hH.isMonicOfDegree hy_ne
  -- `y` is spherical at `w` with Hecke eigenvalues `s j`
  obtain ⟨y_sph, s, rfl : H = heckePoly w.q (card n) s, y_hecke⟩ := hH
  obtain ⟨-, poly_s⟩ := hasHeckePolynomial_of_heckeSplit y_sph y_hecke
  obtain ⟨-, poly_lift⟩ := hy_lifts w hw_split hw_off
  set ν : ℂ := V.charW.frobValue r w
  -- `y` is nonzero, so its Hecke polynomial at `w` is that of the lift of `b`
  have hecke_eq (X : ℂ) : heckePolyEval n w s X = qPochhammer w.q V.rankDiff (ν * X) *
      heckePolyEval r w (b w) (w.q ^ V.rankDiff * ν / V.charV.frobValue n w * X) :=
    (smul_left_inj hy_ne).1 ((poly_s X).symm.trans (poly_lift X))
  have s_zero : s 0 = 1 := by simpa using ((isMonicOfDegree_iff _ _).1 monic).2
  have b_zero : b w 0 = 1 := by
    simpa [heckePolyEval, qPochhammer, zero_pow_eq, s_zero] using (hecke_eq 0).symm
  have coeff_eq : -(heckePoly w.q (card n) s).coeff (card n - 1) = s 1 := by
    simp [Nat.sub_sub_self V.rank_lt.pos]
  rw [coeff_eq, apply_one_eq_of_heckePolyEval_eq r_pos V.rank_lt.pos hecke_eq, b_zero, mul_one]

/-- The identity of traces at Frobenius elements. Let `O` be a descent pair over `E` of ranks
`r < n` with character `μ = O.u1Char`. Assume that `r` and `n - r` are odd and
`r - (n - r) = 2 a`. Let the descent pair `V` have character `μ ϑ`, with
`ϑ` tame, and let the eigenform `y` on `V` with Hecke polynomials `H` lift the system `b` of Hecke
eigenvalues. Then for most Frobenius elements `g = x.frob` at places `w = x.place`, minus the
coefficient of `X ^ (n - 1)` in `H w`, times `normalizingAvatar V g`, equals `θ₀(g) θ(g) b w 1`
plus the sum of the first `n - r` powers of the inverse cyclotomic character at `g`. An avatar is
the `p`-adic Galois character of an algebraic Hecke character; `θ₀` and `θ` are those of
`hϑ.inv.toAlgebraic 0 0`, that is `ϑ⁻¹(x / x̄)`, and of `O.hasWeight.inv.toAlgebraic 0 a`,
that is `μ⁻¹(x / x̄) |x| ^ a`; `normalizingAvatar V` is the one made in the same way from the
inverse of the character `V.charW` of the space of rank `r`, with weight `-r`. Complex numbers are
carried to `p`-adic ones by the isomorphism `ι.ιℓ`. -/
lemma eventually_trace_frob_eq_of_hasLiftHeckePolynomial (ι : PadicIso p) [DecidableEq n]
    (hOdd : Odd (Fintype.card r) ∧ Odd O.rankDiff) {a : ℤ}
    (ha : (Fintype.card r - O.rankDiff : ℤ) = 2 * a) {ϑ : AutChar E}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hϑ : ϑ.HasWeight 0 ψ)
    {V : DescentPair E r n} (hμ : V.u1Char = O.u1Char * ϑ) {y : V.FormV} {b : FinPlace E → ℕ → ℂ}
    (hy_lifts : V.HasLiftHeckePolynomial y b) {H : FinPlace E → ℂ[X]}
    (hy_eig : IsEigenform (y : Gf E n → WeylIndex n V.columnCount → ℂ) H) :
    ∀ᶠ x : FrobeniusDatum E in mostFrobenii E,
      -((normalizingAvatar V x.frob).val * ι.ιℓ ((H x.place).coeff (Fintype.card n - 1))) =
        ((hϑ.inv.toAlgebraic 0 0).avatar x.frob).val *
            (((O.hasWeight.inv.toAlgebraic 0 a).avatar x.frob).val * ι.ιℓ (b x.place 1)) +
          ∑ e ∈ Finset.range V.rankDiff, cyclotomicInv p E (PadicAlgCl p) x.frob ^ e := by
  classical
  have n_even : 2 ∣ card n := by
    have h_rank := O.rank_lt
    grind
  obtain ⟨hy_ne, hH⟩ := hy_eig
  set θ₀ : AlgHeckeChar E := hϑ.inv.toAlgebraic 0 0
  set θ : AlgHeckeChar E := O.hasWeight.inv.toAlgebraic 0 a
  filter_upwards [eventually_mostFrobenii
      (hH.and (eventually_notMem_star_notMem p (.image V.placeAt ⊤))) fun _ ↦ id,
    θ₀.eventually_avatar_frob, θ.eventually_avatar_frob] with
    x ⟨hx_eig, hx_off, hx_star_off, hℓ⟩ avatar_θ₀ avatar_θ
  obtain ⟨hw_split, hx_poly⟩ := hx_eig x.prime_q
  have hw_off : x.place ∉ V.places.conjClosure := by aesop
  -- the values of `θ₀` and `θ` at the place multiply to `q ^ (n - r) / ν'`, where `ν'` is the
  -- `frobValue` of `V.charV`
  have char_eq : (x.place.q : ℂ) ^ V.rankDiff / V.charV.frobValue n x.place =
      heckeCoeff θ₀.val.1 ∅ x.place * heckeCoeff θ.val.1 ∅ x.place := by
    simp [θ₀, θ, HasWeight.toAlgebraic, field, heckeCoeff, hμ, ← ha,
      AutChar.frobValue, zpow_sub₀, Exchange.spaceChar_rankTwist n_even, FinPlace.coe_q_eq_sq_sqrt,
      pow_sub₀, O.rank_lt.le]
    ring
  have ν_ne : V.charW.frobValue r x.place ≠ 0 := by
    simp [AutChar.frobValue]
  have normalised_eq : (V.charW.frobValue r x.place)⁻¹ * -(H x.place).coeff (card n - 1) =
      heckeCoeff θ₀.val.1 ∅ x.place * heckeCoeff θ.val.1 ∅ x.place * b x.place 1 +
        ∑ e ∈ .range V.rankDiff, (x.place.q : ℂ) ^ e := by
    rw [neg_coeff_eq_of_hasLiftHeckePolynomial hOdd.1.pos hy_lifts hy_ne hw_split hw_off hx_poly,
      ← char_eq]
    field
  rw [avatar_θ₀, avatar_θ, cyclotomicInv_frob x hℓ,
    normalizingAvatar_eq_of_isFrob_inv x.isPlaceOver hℓ 1 (by simpa using x.isFrob_inv)]
  simpa [mul_assoc] using congrArg ι.ιℓ normalised_eq

end FrobeniusTraces

section DescentPair

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] {O : DescentPair E r n} {p : ℕ}
  [ThePrime p] {L : LevelPlaces E} {level : LiftLevel E} {ranks : LiftRankBounds}
  {weights : LiftWeightSchedule E} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {order groupOrder : ℕ}

/-- Let `O` be a descent pair over the CM field `E`: two spaces of dimensions
`r < n`, a character `μ = O.u1Char` of `U(1)` of weight `O.weight`, and chosen places
`O.chosenPlace i`. Put `t = O.rankDiff = n - r` and assume `r - t = 2 a`. Let `c` give for each
chosen place a polynomial over its residue field, admissible for `O` and the trivial twist
(`IsLiftSetting`). Let `R` be an `r`-dimensional `p`-adic Galois representation of `E` that is
conjugate self-dual, unramified off the places that `O` allows (empty extra level), has jumps
(Hodge–Tate weights) `J`, and whose inertia at the chosen places acts through the roots of `c`
(`IsRepOfType`). Lower the jumps at each embedding `σ` by `a - cmSign σ * O.weight v`, with `v` the
place of `σ` and `cmSign σ = ±1`, and suppose that they obey the numerical conditions
`IsMainSummandWeights`. Then `R` twisted by the avatar of `O.hasWeight.inv.toAlgebraic 0 a`, the
algebraic Hecke character `μ⁻¹(x / x̄) |x| ^ a`, is like a main summand (`IsConjSelfDualWithInertiaBounds`) with
the lowered jumps and string length `t`. -/
lemma IsRepOfType.isMainSummandLike_twistByChar [PadicIso p]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {J : (E →+* ℂ) → Multiset ℤ}
    {R : GalRep p E r} (hR : IsRepOfType level.placesAboveLevel O (Fintype.card r) J c ∅ R)
    (hO : level.IsLiftSetting ranks ω O c L 1)
    (h_level : level.IsSplit) (h_order : HasLiftTameOrder level ω order)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    (h_off : ∀ w ∉ level.chosenPlaces, ω w = 1)
    {a : ℤ} (ha : (Fintype.card r - O.rankDiff : ℤ) = 2 * a)
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (Fintype.card r) O.rankDiff fun σ : E →+* ℂ ↦ (J σ).map fun u : ℤ ↦ u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    IsConjSelfDualWithInertiaBounds level.placesAboveLevel level groupOrder ranks weights O.rankDiff (fun σ : E →+* ℂ ↦
        (J σ).map fun u : ℤ ↦ u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)))
      (twistByChar (O.hasWeight.inv.toAlgebraic 0 a).avatar R) := by
  -- the tame part of `O.u1Char⁻¹` is trivial off the chosen places, as it is a power of the specified tame character
  have ψ_inv_eq_one : ∀ w : FinPlace E, w ∉ level.chosenPlaces → O.tamePart⁻¹ w = 1 := by
    intro w hw
    obtain ⟨j, -, hψ⟩ := hO.tameExponent_spec
    simp [hψ, h_off w hw]

  have h_weight_eq : (O.rankDiff - 1 : ℕ) + (2 * a - 0) = (card r - 1 : ℕ) := by
    grind [IsLiftSetting]
  have h_type (σ : E →+* ℂ) (u : ℤ) : u + -(O.hasWeight.inv.toAlgebraic 0 a).val.2.toAdd σ =
      u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
    simp [HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic, cmSign, apply_ite, sub_eq_add_neg]
    grind
  -- the twist is a representation of a type, its jumps lowered by the infinity type of the
  -- character
  have h_twist_type := hR.twist_avatar O.hasWeight.inv 0 a h_weight_eq
    (fun v hv ↦ ⟨ψ_inv_eq_one v (fun h ↦ hv (h_level.chosen_above_level h)),
      ψ_inv_eq_one (star v) (fun h ↦ hv
        ((star_mem_placesAbovePrimes level.levelPrime).1 (h_level.chosen_above_level h)))⟩)
    (fun i ↦ ψ_inv_eq_one _ (h_level.chosen_conj_disjoint _ (hO.chosenPlace_mem i)))
  simp only [h_type] at h_twist_type
  exact h_twist_type.isMainSummandLike hO h_level h_order h_rank h_short h_groupOrder hJ

/-- Multiply `R` by the avatar of the inverse descent character with exponent
`(card r - O.rankDiff) / 2` on the norm. -/
noncomputable def mainSummandRep (ι : PadicIso p) (O : DescentPair E r n)
    (R : GalRep p E r) : GalRep p E r :=
  twistByChar (O.hasWeight.inv.toAlgebraic 0 ((Fintype.card r - O.rankDiff : ℤ) / 2)).avatar R

/-- Let `O` be a descent pair of ranks `r < n`, with weight `w` and `t = n - r`. Assume that the
labels `c` are admissible for `O` and the trivial twist (`IsLiftSetting`), and that `R` is a
representation with these labels, jumps `J` and empty level (`IsRepOfType`) whose trace at each `g`
is the limit of the Hecke eigenvalues `b v 1` along most Frobenius elements tending to `g`, at
places `v`, carried to `p`-adic numbers by the isomorphism `ι.ιℓ : ℂ ≃+* ℚ̄_p`. Assume also that the
jumps `J σ`, lowered by `(r - t) / 2 - cmSign σ * w v` with `v` the infinite place of `σ` and
`cmSign σ` equal to `1` on the CM type and `-1` off it, obey the numerical conditions
`IsMainSummandWeights`. The resulting main summand has the required local properties and gives
the traces of the representations attached to the lifts of `b` for all tame twists of `O`. -/
lemma mainSummandRep_spec (ι : PadicIso p) [DecidableEq n]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (hO : level.IsLiftSetting ranks ω O c L 1)
    (h_level : level.IsSplit) (h_order : HasLiftTameOrder level ω order)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    (h_off : ∀ w ∉ level.chosenPlaces, ω w = 1)
    (b : FinPlace E → ℕ → ℂ) (J : (E →+* ℂ) → Multiset ℤ)
    (R : GalRep p E r) (hR : IsRepOfType level.placesAboveLevel O (Fintype.card r) J c ∅ R)
    (h_trace : ∀ g : Gal(Ω/E), Tendsto (fun x : FrobeniusDatum E ↦ ι.ιℓ (b x.place 1))
      (mostFrobeniiAt E g) (nhds (R g).val.trace))
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (Fintype.card r) O.rankDiff fun σ : E →+* ℂ ↦ (J σ).map fun u : ℤ ↦ u - ((Fintype.card r - O.rankDiff) / 2 -
        cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O b (mainSummandRep ι O R) := by
  -- `T` is `R` twisted by the avatar of the algebraic character `θ` made from `O.u1Char⁻¹`. The
  -- identity of traces at `g` is the limit of the identities at Frobenius elements tending to `g`.
  obtain ⟨r_odd, t_odd⟩ := hO.odd
  have h_dvd : 2 ∣ (card r - O.rankDiff : ℤ) := by grind
  let a := (card r - O.rankDiff : ℤ) / 2
  have ha : (card r - O.rankDiff : ℤ) = 2 * a := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel h_dvd).symm
  let θ : AlgHeckeChar E := O.hasWeight.inv.toAlgebraic 0 a
  refine ⟨⟨_, hR.isMainSummandLike_twistByChar hO h_level h_order h_rank h_short h_groupOrder h_off ha hJ⟩, ?_⟩
  intro ϑ ψ hϑ V y H S hμ hy_lifts hy_eig hS g
  -- the avatar of `θ₀` is `ϑ.invAvatar`
  let θ₀ : AlgHeckeChar E := hϑ.inv.toAlgebraic 0 0
  -- `S` is attached to `H`, and `normalizingAvatar V` is continuous
  have lim_lift : Tendsto
      (fun x ↦ -((normalizingAvatar V x.frob).val * ι.ιℓ ((H x.place).coeff (card n - 1))))
      (mostFrobeniiAt E g)
      (nhds (-((normalizingAvatar V g).val * (S g).val.charpoly.coeff (card n - 1)))) :=
    ((tendsto_mostFrobeniiAt fun s ↦ (normalizingAvatar V s).val).mul
      (hS.tendsto_charpoly_coeff g (card n - 1))).neg
  have lim_summand : Tendsto
      (fun x ↦ (θ₀.avatar x.frob).val * ((θ.avatar x.frob).val * ι.ιℓ (b x.place 1)))
      (mostFrobeniiAt E g) (nhds ((θ₀.avatar g).val * ((θ.avatar g).val * (R g).val.trace))) :=
    (tendsto_mostFrobeniiAt fun s ↦ (θ₀.avatar s).val).mul
      ((tendsto_mostFrobeniiAt fun s ↦ (θ.avatar s).val).mul (h_trace g))
  let string (s : Gal(Ω/E)) : PadicAlgCl p :=
    ∑ e ∈ .range V.rankDiff, cyclotomicInv p E (PadicAlgCl p) s ^ e
  have lim_string : Tendsto (fun x : FrobeniusDatum E ↦ string x.frob) (mostFrobeniiAt E g)
      (nhds (string g)) := tendsto_mostFrobeniiAt string
  have trace_eq : -((normalizingAvatar V g).val * (S g).val.charpoly.coeff (card n - 1)) =
      (θ₀.avatar g).val * ((θ.avatar g).val * (R g).val.trace) + string g :=
    tendsto_nhds_unique_of_eventuallyEq lim_lift (lim_summand.add lim_string)
      ((eventually_trace_frob_eq_of_hasLiftHeckePolynomial ι hO.odd ha hϑ hμ hy_lifts hy_eig).filter_mono
        inf_le_left)
  -- the trace of `S g` is minus the coefficient of `X ^ (n - 1)` in its characteristic polynomial
  have trace_S : (S g).val.trace = -(S g).val.charpoly.coeff (card n - 1) := by
    simp [trace_eq_neg_charpoly_nextCoeff (S g).val, nextCoeff, O.rank_lt.pos.ne']
  simpa [mainSummandRep, trace_S, θ₀, θ, a, Units.smul_def] using trace_eq

/-- An eigenform with the specified labels defines a main summand for its Hecke eigensystem. -/
theorem exists_isMainSummand_of_eigenform (ι : PadicIso p) [DecidableEq n]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (hO : level.IsLiftSetting ranks ω O c L 1)
    (h_level : level.IsSplit) (h_order : HasLiftTameOrder level ω order)
    (h_rank : ∃ a : ℕ, ranks.r = 3 ^ (a + 1))
    (h_short : AvoidsShortTamePowers order p ranks.r ranks.m)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    (h_off : ∀ w ∉ level.chosenPlaces, ω w = 1)
    {b : FinPlace E → ℕ → ℂ} {κ : Weight E}
    {f : Gf E r → WeylIndex r κ.1 → ℂ}
    (hf : f ∈ (stdSpace E r).AlgebraicForm κ)
    (h_eig : IsEigenform f (fun w ↦ heckePoly w.q (card r) (b w)))
    (h_sph : ∀ v ∉ (Set.range O.chosenPlace).conjClosure,
      f ∈ sphericalAt (rightRegular ℂ (Gf E r) (WeylIndex r κ.1 → ℂ)) v)
    {s : ℕ} {u : Fin s → ℕ}
    (h_label : ∀ i : O.ChosenIndex, HasProductLabel f
      (O.isConjApart_chosenPlace.star_ne i i) (faithfulChar (ResField (O.chosenPlace i)))
      (card r) (c i) 1 u)
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight (card r) O.rankDiff
      fun σ : E →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    ∃ T : GalRep p E r, IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O b T := by
  let _ : Nonempty r := Fintype.card_pos_iff.mp hO.odd.1.pos
  obtain ⟨R : GalRep p E r, hR⟩ :=
    (sphericalCompat_std Classical.ofNonempty hf h_eig).1
  have h_above (i : O.ChosenIndex) :
      O.chosenPlace i ∈ level.placesAboveLevel ∧ star (O.chosenPlace i) ∈ level.placesAboveLevel := by
    obtain ⟨l, hl⟩ := h_level.chosen_above_level (hO.chosenPlace_mem i)
    exact ⟨⟨l, hl⟩, ⟨l, by simpa using hl⟩⟩
  have h_type : IsRepOfType level.placesAboveLevel O (card r) (jumps κ (card r)) c ∅ R := by
    simpa using isRepOfType_of_hasProductLabel (S := ∅) h_above hf h_eig hR
      (fun v _ hv ↦ h_sph v hv) h_label
  refine ⟨mainSummandRep ι O R, mainSummandRep_spec ι hO h_level h_order h_rank
    h_short h_groupOrder h_off b _ R h_type (fun g ↦ ?_) hJ⟩
  have h_trace : (R g).val.trace = -(R g).val.charpoly.coeff (card r - 1) :=
    trace_eq_neg_charpoly_coeff _
  have h_coeff (w : FinPlace E) :
      b w 1 = -(heckePoly w.q (card r) (b w)).coeff (card r - 1) := by
    simp [Nat.sub_sub_self hO.odd.1.pos]
  simpa only [h_trace, h_coeff, map_neg, id_eq] using
    (hR.tendsto_charpoly_coeff g (card r - 1)).neg

omit [WeilData E] [EmbeddedNumberField E] in
/-- For an odd string length, shifting the jumps gives the expression in the integral half
Harish-Chandra parameter. -/
lemma map_jumps_sub_eq_map_parameter {rank string : ℕ} (ht : Odd string)
    {d : NumberField.InfinitePlace E → ℕ → ℕ} {κ : NumberField.InfinitePlace E → ℤ}
    (parameter : NumberField.InfinitePlace E → ℕ → ℤ)
    (h_parameter : ∀ v q, q < rank → 2 * parameter v q =
      2 * (κ v + ∑ h ∈ Finset.Ioo q rank, (d v h : ℤ)) + rank - 1 - 2 * q)
    (σ : E →+* ℂ) (w : ℤ) :
    (jumps (d, κ) rank σ).map (fun x : ℤ ↦ x - ((rank - string) / 2 + cmSign σ * w)) =
      (Multiset.range rank).map fun q : ℕ ↦
        (string / 2 - cmSign σ * (parameter (NumberField.InfinitePlace.mk σ) q + w) : ℤ) := by
  rw [jumps, Multiset.map_map]
  refine Multiset.map_congr rfl fun q hq ↦ ?_
  set v : NumberField.InfinitePlace E := NumberField.InfinitePlace.mk σ
  have h_param := h_parameter v q (Multiset.mem_range.1 hq)
  simp only [Function.comp_apply, cmSign, Nat.cast_sum, apply_ite Units.val, Units.val_neg,
    Units.val_one]
  grind

end DescentPair

end RowsExist

end Selmer
end GoodTwists
