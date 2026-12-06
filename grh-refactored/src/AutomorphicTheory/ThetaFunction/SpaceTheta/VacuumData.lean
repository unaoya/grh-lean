module

public import AutomorphicTheory.ThetaFunction.General.QuadraticAutomorphisms
public import AutomorphicTheory.ThetaFunction.SpaceTheta.CyclotomicThetaProduct
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumLattice

/-!
# The integral vacuum θ°: integrality and bounds of its values, standard data at p

Fix the parameters `P`, the field `E = P.E s` and a hermitian space `V` of rank `n` over it. The
integral vacuum θ° = `CyclotomicTower.Parameters.intVacuum` is the vacuum scaled by `vacuumScale ^ n`. The
factor `CyclotomicTower.Parameters.vacuumScale` is provided by
`CyclotomicTower.Parameters.vacuumBoundConst_spec` for the standard space of rank one. To obtain
it, a multiple of the vacuum is written as a sum of translates of one vector. For a standard space,
the values of θ° at the points `Weil.finVec x` are integral at every prime, have bounded conjugates,
and are not all zero. A vector `f` is read as the function `f y = θ(ϱ(y) f)` of adelic vectors `y`.

## Main definitions and results

* `CyclotomicTower.Parameters.standardData V δ`: the module of standard data at a prime `p`. Its scalars are the
  complex numbers that the `p`-adic place sends to integers, and it is spanned by the translates
  `V.finHeisenbergOp x θ°`, for the `x` with `δ x` integral above `p`.
* `CyclotomicTower.Parameters.norm_intVacuum_le_one`: the values of θ° at the points `Weil.finVec x` are integral
  at every prime.
* `CyclotomicTower.Parameters.norm_ringEquiv_intVacuum_le`: their conjugates under the automorphisms of `ℂ` are
  bounded; `CyclotomicTower.Parameters.norm_gal_intVacuum_le` is the case of automorphisms over `K`.
* `CyclotomicTower.Parameters.norm_dataInner_self_le`: a bound for `f` at these points bounds its squared norm
  `UnitaryGroups.Space.dataInner f f`, the mean of `|f y| ^ 2` over adelic vectors modulo rational ones.

Notions from other files:
* `CyclotomicTower.Parameters`: The fixed parameters: a multiple `q₀` of `1680 = 16 · 3 · 5 · 7` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `CyclotomicTower.Parameters.E`: The field E = K(ζ) obtained from K = ℚ(√-d) by adjoining a primitive root of
  unity ζ of order `P.q₁ s`.
* `UnitaryGroups.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `UnitaryGroups.Space.vacElem`: The vacuum: the product of the Gaussian and a twisted indicator of a lattice,
  as an element of 𝒮(V).
* `UnitaryGroups.Space.IsStd`: The space `V` is standard: all its signs are `+1` and its point is the identity
  matrix.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space

@[expose] public section


noncomputable section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

/-! ## The integral vacuum in rank one -/

section RankOne

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is
the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. The twisted
translate `twistedTranslate 1 u θ`, of degree one, is `z ↦ exp (-π (z ū + |u|² / 2) / A) θ (z + u)`,
with `A` the area of the lattice. For the torsion points `u = x Ω₀`, `x ∈ K`, the conjugates over
`K` of its values at `z = 0` are bounded. -/
lemma norm_gal_torsion_value_le (P : Parameters) (σ : Gal(ℂ/K P)) (x : K P) :
    ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤
      normTwistedThetaBound P.d := by
  -- This evaluation requires the transport of one point only.
  obtain ⟨n, w, -, h_translate⟩ := P.cmCurve.exists_transportedThetaPeriod (P.cmCurve.galConjugate σ)
    σ (P.cmCurve.galConjugate_a₁ σ) P.cmPeriod
    (by simp [latticeModule_cmCurve, QuadField.mem_scaledIdeal, quadInt]) {x}
  have h_value : σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0) =
      (P.cmCurve.galConjugate σ).twistedTranslate 1
        (x * (2 * (n : ℂ) ^ 2 * w)) (P.cmCurve.galConjugate σ).θ 0 := by
    simpa using congrArg PowerSeries.constantCoeff (h_translate x (Finset.mem_singleton_self x))
  rw [h_value]
  exact normTwistedThetaBound_spec _ _

/-- With `f` the number of infinite places of `E = P.E s` and `q₁ = P.q₁ s`, one has
`(q₁ ^ 2) ^ f ≤ exp (q₁) ^ (2 * q₁)`. -/
lemma sq_q₁_pow_card_infinitePlace_le (P : Parameters) (s : ℕ) :
    (((P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) ≤
      rexp (P.q₁ s) ^ (2 * P.q₁ s) := by
  -- The number of infinite places is at most `q₁`, and `q₁ ≤ exp q₁`.
  have hf : card (NumberField.InfinitePlace (P.E s) × Unit) ≤ P.q₁ s := by
    grw [card_prod, card_unit, mul_one, ← Core.numInfPlaces, numInfPlaces_E, Nat.totient_le,
      mul_comm]
  have h_exp : (P.q₁ s : ℝ) ≤ rexp (P.q₁ s) := by linarith [add_one_le_exp (P.q₁ s : ℝ)]
  grw [hf, ← pow_mul, Nat.cast_pow, h_exp]
  exact one_le_pow₀ NeZero.one_le

/-- A supplied Fourier expansion proves integrality and the conjugate bound for its scale. -/
lemma vacuumBounds_of_fourierExpansion (P : Parameters) (s : ℕ)
    {F : 𝒮 (stdSpace (P.E s) Unit)}
    (hF : IsThetaProduct (stdSpace (P.E s) Unit) P.cmCurve P.cmPeriod 1 F)
    {c : ℂ} {Γ : Type} [Fintype Γ] {a : Γ → Unit → 𝔸f (P.E s)} {b : Unit → 𝔸f (P.E s)}
    (h_card : card Γ = (P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit))
    (hc : c • (stdSpace (P.E s) Unit).vacElem = ∑ j : Γ,
      (stdSpace (P.E s) Unit).finHeisenbergOp (a j)
        ((stdSpace (P.E s) Unit).ϱ (finVec b) F)) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    -- (b) their conjugates are bounded
    ∀ (σ : Gal(ℂ/K P)) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (P.vacuumBoundConst * P.q₁ s ^ 2) := by
  let M := P.torsionValueBound
  have hM (σ : Gal(ℂ/K P)) (x : K P) :
      ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M := by
    let b := normTwistedThetaBound P.d
    have hb := norm_gal_torsion_value_le P
    exact (le_ciSup (⟨b, Set.forall_mem_range.mpr (hb σ)⟩) x).trans
      (le_ciSup (⟨b, Set.forall_mem_range.mpr (fun τ ↦ ciSup_le (hb τ))⟩) σ)
  set N : ℕ := P.q₁ s
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  -- A value of `F` is a product of `N²` torsion values of `θ`.
  have h_value (σ : Gal(ℂ/K P)) (z : Unit → 𝔸f (P.E s)) :
      ‖σ (F (finVec z))‖ ≤ rexp M ^ (N * N) := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec z) :=
      (V.range_apply_finVec_eq_range_ratShift_entireTheta hF.mem_finitePart).le ⟨z, rfl⟩
    have h_theta : F (finVec z) = V.θ (V.ϱ (finVec (finiteImage (-γ))) F) := by
      rw [← entireTheta_zero, V.entireTheta_rho, neg_neg, hγ]
    calc ‖σ (F (finVec z))‖
      _ = ∏ k : Fin N, ‖σ (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (-γ ()) 0)‖ ^ N := by
        rw [h_theta, hF.theta_translate]
        simp [N]
      _ ≤ ∏ _k : Fin N, rexp M ^ N := by
        gcongr
        exact (hM σ _).trans (by linarith [add_one_le_exp M])
      _ = rexp M ^ (N * N) := by simp [pow_mul]
  refine ⟨fun p _ _ x ↦ ?_, fun σ x ↦ ?_⟩
  · exact V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) hc x
  · let y (j : Γ) := finTranslatePoint (a j) b x
    have h_expand : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := hc
    have hxy : c * V.vacElem (finVec x) =
        ∑ j : Γ, stdLattice.selfDualAddChar (P.E s) (finTranslatePhase (a j) b x) *
          F (finVec (y j)) := by
      simpa only [← h_expand, V.smul_apply, y] using V.sum_finHeisenbergOp_apply_eq a b x F
    calc ‖σ (c * V.vacElem (finVec x))‖
      _ ≤ ∑ k : Γ, ‖σ (F (finVec (y k)))‖ := by
        grw [hxy, map_sum, norm_sum_le]
        simp [norm_map_selfDualAddChar]
      _ ≤ card Γ * rexp M ^ (N * N) := (sum_le_sum fun k _ ↦ h_value σ _).trans_eq (by simp)
      _ ≤ rexp N ^ (2 * N) * rexp ⌈M⌉₊ ^ (N * N) := by
        grw [h_card, sq_q₁_pow_card_infinitePlace_le P s, ← Nat.le_ceil M]
      _ = rexp ((⌈M⌉₊ + 2 : ℕ) * N ^ 2) := by
        simp only [← exp_nat_mul, ← exp_add]
        grind

/-- The rank-one Fourier expansion supplies a nonzero scale for the fixed vacuum bound. -/
lemma vacuumBoundConst_spec (P : Parameters) (s : ℕ) : ∃ c ≠ (0 : ℂ),
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    -- (b) their conjugates are bounded
    ∀ (σ : Gal(ℂ/K P)) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (P.vacuumBoundConst * P.q₁ s ^ 2) := by
  let V := stdSpace (P.E s) Unit
  obtain ⟨F, hF, c, hc_ne, Γ, _, a, b, h_card, hc⟩ :=
    exists_isThetaProduct_cmCurve_and_vacuumExpansion V
  exact ⟨c, hc_ne, P.vacuumBounds_of_fourierExpansion s hF h_card hc⟩

end RankOne

/-!
## The integral vacuum θ° and the module of standard data at p

These are the data to which the integrality of jets (`CyclotomicTower.Parameters.norm_jet_jetSeries_le_one`)
applies.
-/

section StandardDataDefs

open NumberField Valued Submodule Fintype

/-- The scalar `c` normalises the vacuum of the standard space of rank one: it is nonzero, and the
values of `c • vacElem` at finite points are integral with bounded conjugates. -/
structure IsVacuumScale (P : Parameters) (s : ℕ) (c : ℂ) : Prop where
  /-- The scalar is nonzero. -/
  ne_zero : c ≠ 0
  /-- The values of `c • vacElem` are integral at every prime. -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1
  /-- Their conjugates over `K` have norm at most `exp (C * q₁ ^ 2)`, where `C` is
  `vacuumBoundConst`. -/
  norm_gal_le (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2)

open scoped Pointwise in
/-- Any nonzero Fourier coefficient at the supplied representative of the rank-one period
quotient is a scale with integral vacuum values and the fixed bound on their conjugates. -/
lemma isVacuumScale_weilFourierCoefficient (P : Parameters) (s : ℕ)
    {F : 𝒮 (stdSpace (P.E s) Unit)}
    (hF : IsThetaProduct (stdSpace (P.E s) Unit) P.cmCurve P.cmPeriod 1 F)
    {Y Γ : Type} [Fintype Y] [Fintype Γ] {y : Y → Unit → P.E s} {γ : Γ → Unit → P.E s}
    (hy : IsRepresentativeSystem y ((P.q₁ s : P.E s)⁻¹ • idealLattice (P.E s) Unit)
      (idealLattice (P.E s) Unit))
    (hγ : IsRepresentativeSystem γ (idealLattice (P.E s) Unit)
      (star (P.q₁ s : P.E s) • idealLattice (P.E s) Unit))
    {i : Y} (hi : (stdSpace (P.E s) Unit).weilFourierCoefficient γ F (y i) ≠ 0) :
    P.IsVacuumScale s ((stdSpace (P.E s) Unit).weilFourierCoefficient γ F (y i)) := by
  have h_theta : IsThetaFunction (star (P.q₁ s : P.E s) • idealLattice (P.E s) Unit)
      (Space.entireTheta F) := by simpa using hF.isThetaFunction
  obtain ⟨-, h_card, h_average⟩ := weilFourierCoefficient_vacuumExpansion
    (δ := (P.q₁ s : P.E s)) (N := P.q₁ s ^ 2) (by simp [mul_mem]) (NeZero.ne _) (by simp [sq])
    h_theta hF.theta_eq_one hy hγ
  obtain ⟨h_int, h_gal⟩ := P.vacuumBounds_of_fourierExpansion s hF h_card (h_average i)
  exact ⟨hi, h_int, h_gal⟩

/-- The nonzero scale of the rank-one vacuum with integral finite values and conjugate bound
`exp (P.vacuumBoundConst * P.q₁ s ^ 2)`, chosen from `vacuumBoundConst_spec`.
For a supplied nonzero Fourier coefficient use `isVacuumScale_weilFourierCoefficient`. -/
def vacuumScale (P : Parameters) (s : ℕ) : ℂ :=
  (P.vacuumBoundConst_spec s).choose

/-- The rank-one vacuum scale is nonzero, gives integral values, and has the
conjugate bound in `IsVacuumScale`. -/
theorem isVacuumScale_vacuumScale (P : Parameters) (s : ℕ) :
    P.IsVacuumScale s (P.vacuumScale s) := by
  obtain ⟨h_ne, h_int, h_conj⟩ := (P.vacuumBoundConst_spec s).choose_spec
  exact ⟨h_ne, h_int, h_conj⟩

variable {P : Parameters} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε)

/-- The integral vacuum: the vacuum of a space of rank `n` times `vacuumScale ^ n`. -/
def intVacuum : 𝒮 V := P.vacuumScale s ^ card n • V.vacElem

/-- Projection on vacuum at the places of `S` and their conjugates fixes an integral vacuum
translated by a finite vector that is integral at those places. -/
lemma projOn_finHeisenbergOp_intVacuum_of_integral {x : n → 𝔸f (P.E s)}
    {S : Set (FinPlace (P.E s))}
    (hx : x ∈ integralAfter (1 : NumberField.RingOfIntegers P.K) (· ∈ S.conjClosure)) :
    V.projOn S (V.finHeisenbergOp x (P.intVacuum V)) = V.finHeisenbergOp x (P.intVacuum V) := by
  have h_box : x ∈ integralBox n S.conjClosure :=
    mem_integralBox.2 fun i ↦ idem_mul_mem_Ô.2 (mem_integralAfter_one_iff.1 hx i)
  simp [intVacuum, V.projOn_finHeisenbergOp_vacElem, h_box]

/-- Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the
`p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ`
makes integral above `p`. -/
def standardData {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.K) : Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (intVacuum V) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

end StandardDataDefs

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `Weil.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.

`Gal(ℂ/K)` is the group of automorphisms of `ℂ` over `K = ℚ(√-d)`.
-/

section IntegralVacuum

open Fintype Space

/-- The scale of the integral rank-one vacuum is nonzero. -/
@[simp] lemma vacuumScale_ne_zero (P : Parameters) (s : ℕ) : vacuumScale P s ≠ 0 :=
  (P.isVacuumScale_vacuumScale s).ne_zero

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space (P.E s) n ε} [V.IsStd]

/-- At a finite point `finVec x`, the integral vacuum of a standard space is the product over the
coordinates `x i` of the values of the scaled vacuum of rank one. -/
lemma intVacuum_finVec_eq_prod {x : n → 𝔸f (P.E s)} : intVacuum V (finVec x) =
    ∏ i : n, P.vacuumScale s * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit ↦ x i) := by
  simp [intVacuum, vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
    finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]

/-- The values of the integral vacuum of rank `n` at the points `finVec x`, with archimedean part
zero, are integral at every prime. -/
lemma norm_intVacuum_le_one {x : n → 𝔸f (P.E s)} {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (intVacuum V (finVec x))‖ ≤ 1 := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (by simp) fun _ _ ↦ (P.isVacuumScale_vacuumScale s).norm_le_one p _

/-- The conjugates over `K` of the values of the integral vacuum of rank `n` have modulus at most
`exp (C q₁² n)`, with the constant `C = vacuumBoundConst` of the case of rank one. -/
lemma norm_gal_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : Gal(ℂ/K P)) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact (P.isVacuumScale_vacuumScale s).norm_gal_le σ _

open UnitaryGroups.Space in
/-- A bound on a vector of a standard space at points `finVec x` holds at every adelic point.
Rational translations preserve its absolute value and reduce a dense set to those points. -/
lemma _root_.UnitaryGroups.Space.norm_apply_le_of_norm_apply_finVec_le {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd]
    {f : 𝒮 V} {M : ℝ} (h_bound : ∀ x : n → 𝔸f E, ‖f (finVec x)‖ ≤ M) :
    ∀ y : n → 𝔸 E, ‖f y‖ ≤ M := by
  refine isClosed_property (.piMap fun _ ↦ denseRange_Φ.prodMap denseRange_id)
    (isClosed_le (by fun_prop) continuous_const) fun (p : n → E × 𝔸f (E)) ↦ ?_
  let γ (i : n) : E := -(p i).1
  let x : n → 𝔸f (E) := finCoord fun i ↦ (0, (γ i : 𝔸f (E)) + (p i).2)
  have h_point : V.vecAtPoint γ + Pi.map (fun _ ↦ Prod.map (RingHom.pi Φ) id) p = finVec x := by
    simp [γ, x, vecAtPoint, IsStd.point_eq_one, finVec.eq_unfold, funext_iff, Prod.add_def]
  rw [← V.apply_vecAtPoint_add _ γ, h_point]
  simpa [Heisenberg.norm_eq_one] using h_bound x

/-- Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic
vector `y`, with `θ` the theta functional. If `|f|` is at most `M` at all points `finVec x`, whose
archimedean part is zero, then `dataInner f f`, the mean of `|f|²`, has modulus at most `M ^ 2`. -/
lemma norm_dataInner_self_le {f : 𝒮 V} {M : ℝ}
    (h_bound : ∀ x : n → 𝔸f (P.E s), ‖f (finVec x)‖ ≤ M) :
    ‖V.dataInner f f‖ ≤ M ^ 2 := by
  rw [V.dataInner_eq_quotMean]
  refine norm_quotMean_le _ fun y ↦ ?_
  have h := Space.norm_apply_le_of_norm_apply_finVec_le (V := V) (f := f) h_bound y
  simpa [sq] using pow_le_pow_left₀ (norm_nonneg _) h 2

end IntegralVacuum

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end
