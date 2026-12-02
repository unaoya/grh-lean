module

public import New.ThetaFunction.JetScale.VacuumRoot
public import Lib.Weil.Construction.AlgebraicMultiplier
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.CM.ChowlaSelberg -- shake: keep
public import Lib.Weil.ThetaExpansions.FourierInversion
public import New.Setting.CMConstants.CMCurve
public import New.NumberTheory.Fields.WeilData
public import New.NumberTheory.Fields.AdelicRepresentatives

/-! # The period and the scale of a theta jet -/

@[expose] public section

noncomputable section

section PeriodDefs

open Real NeZero

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-- The fixed denominator in `periodFactor`, chosen by the Chowla–Selberg formula for
`cmCurve`. It has norm one at every finite place and satisfies the conjugate area equation
`area_mul_norm_chowlaSelbergUnit_sq`. -/
def chowlaSelbergUnit : ℂ := P.cmCurve.chowla_selberg.choose

lemma norm_iota_chowlaSelbergUnit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ P.chowlaSelbergUnit‖ = 1 :=
  P.cmCurve.chowla_selberg.choose_spec.1 p

/-- The Chowla–Selberg formula for the conjugates of `cmCurve`: for every automorphism `σ` of `ℂ`
over `K`, the area of the lattice conjugate by `σ`, times `‖σ u‖²` for `u = chowlaSelbergUnit`, is
`π exp(c) 2π / √d`, where `c = chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`. -/
lemma area_mul_norm_chowlaSelbergUnit_sq (σ : Gal(ℂ/P.K)) :
    (P.cmCurve.galConjugate σ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2 =
      π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d) :=
  P.cmCurve.chowla_selberg.choose_spec.2 σ

/-- The number `√(2π / √d)`, as a unit of `ℂ`. -/
def areaScale : ℂˣ := Units.mk0 √(2 * π / √P.d) (by simp [pi_nonneg, ne])

/-- The quotient of `vacuumRoot` by `chowlaSelbergUnit`. Here `vacuumRoot` is `(chiFin α)⁻¹ ^ (1/f)`
with the principal branch of the complex power, `f` is the number of infinite places of `E`, and
`chiFin` is the character `x ↦ υ(x) |x| ^ (-1/2)` of the finite ideles, `υ` the splitting character
of the Weil data. The denominator is a unit at every `p`-adic place of `ℂ`, so the two numbers have
the same absolute value there. -/
def periodFactor : ℂ := P.vacuumRoot s / P.chowlaSelbergUnit

/-- The number `periodFactor * √(2π / √d) / Ω₀`. Taylor series of theta functions are taken at
multiples of this scale. -/
def jetScale : ℂ := P.periodFactor s * P.areaScale / P.cmPeriod

end New.Parameters

end PeriodDefs

section PeriodAtFinitePlaces

open Finset ComplexConjugate NumberField

namespace New.Parameters

/-- The rational representative of `α⁻¹` at modulus `p N`, with `N α` integral. -/
noncomputable def vacuumRootRepresentative (P : Parameters) (s p : ℕ) {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 (P.E s))) : P.E s :=
  let N := minimumCommonDenominator (fun _ : Unit ↦ (P.α s).val)
  finAdeleRepresentativeModulo basis (p * N) (P.α s)⁻¹.val

/-- After multiplication by `α`, the representative is integral and is a unit above `p`. -/
lemma vacuumRootRepresentative_spec {P : Parameters} {s p k : ℕ} [Fact p.Prime]
    (basis : Module.Basis (Fin k) ℤ (𝓞 (P.E s))) (φ : P.E s →+* ℂ_[p]) :
    let y := P.vacuumRootRepresentative s p basis
    (P.α s).val * y ∈ Ô (P.E s) ∧ ‖adeleExtension φ ((P.α s).val * y)‖ = 1 := by
  intro y
  let N := minimumCommonDenominator (fun _ : Unit ↦ (P.α s).val)
  have hN := minimumCommonDenominator_spec (fun _ : Unit ↦ (P.α s).val)
  let pInv : 𝔸f (P.E s) := ((p : P.E s)⁻¹ : P.E s)
  let z := finAdeleRepresentativeError basis (p * N) (P.α s)⁻¹.val
  have h_rep := finAdeleRepresentativeModulo_spec basis (mul_ne_zero (Fact.out : p.Prime).ne_zero hN.1)
    (P.α s)⁻¹.val
  have h_diff : (y : 𝔸f (P.E s)) - (P.α s)⁻¹.val = (p * N : ℕ) * z := h_rep.2
  have hy : pInv * ((P.α s).val * y - 1) ∈ Ô (P.E s) := by
    have h_eq : pInv * ((P.α s).val * y - 1) = ((N : 𝔸f (P.E s)) * (P.α s).val) * z := by
      have h_inverse : (P.α s).val * (P.α s)⁻¹.val = 1 := (P.α s).mul_inv
      have hp : pInv * (p : 𝔸f (P.E s)) = 1 := by
        rw [← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))) p, ← map_mul,
          inv_mul_cancel₀ (NeZero.ne _), map_one]
      rw [← h_inverse, ← mul_sub, h_diff, Nat.cast_mul]
      calc
        _ = (pInv * (p : 𝔸f (P.E s))) * (((N : 𝔸f (P.E s)) * (P.α s).val) * z) := by ring
        _ = _ := by rw [hp, one_mul]
    exact h_eq ▸ mul_mem (hN.2 ()) h_rep.1
  have h_decomp : (P.α s).val * y = 1 + p * (pInv * ((P.α s).val * y - 1)) := by
    rw [← mul_assoc, ← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))), ← map_mul,
      mul_inv_cancel₀ (NeZero.ne _), map_one, one_mul, add_sub_cancel]
  have h_small : ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖ < 1 :=
    calc ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖
      _ = ‖(p : ℂ_[p])‖ * ‖adeleExtension φ (pInv * ((P.α s).val * y - 1))‖ := by
        rw [map_mul, map_natCast, norm_mul]
      _ ≤ ‖(p : ℂ_[p])‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_adeleExtension_le_one φ hy)
      _ < 1 := norm_p_lt_one
  have h_int : (P.α s).val * y ∈ Ô (P.E s) := by
    rw [h_decomp]
    exact add_mem (one_mem _) (mul_mem (natCast_mem _ p) hy)
  refine ⟨h_int, ?_⟩
  -- In an ultrametric field, `‖1 + x‖ = 1` for `‖x‖ < 1`.
  rw [h_decomp, map_add, map_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (norm_one.trans_ne h_small.ne'), norm_one, max_eq_left h_small.le]

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The trace of `z` from `E` to `K`, as a complex number, is the sum of its images under the
embeddings of the CM type. -/
lemma coe_trace_eq_sum (z : P.E s) :
    Algebra.trace P.K (P.E s) z = ∑ τ : InfinitePlace (P.E s), Φ τ z := by
  -- Apply `Φ 1`, which fixes `K`, to the trace as a sum over the Galois group.
  rw [← P.phi_algebraMap s 1, trace_eq_sum_automorphisms, map_sum,
    ← (P.galOfPlace s).toEquiv.sum_comp]
  simp [← phi_mul]

/-- The finite image of `x` in `E` is the adele `α⁻¹ x`, with `α = P.α s` the idele of `𝔞₀`. -/
lemma finiteImage_id_eq_inv_alpha_mul (x : P.E s) :
    finiteImage id x = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x := rfl

/-- If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`,
then the trace of `z` from `E` to `K` is an integer of `K`. -/
lemma isIntegral_relativeTrace {z : P.E s}
    (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    IsIntegral ℤ (Algebra.trace P.K (P.E s) z) := by
  obtain ⟨-, h_span, -⟩ := relDifferent_spec (isPrimitiveRoot_zetaInt (P := P) (s := s))
  have h_le : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ Ideal.span {P.relDifferentGen s} := h_span.ge
  have h_bot : Ideal.span {P.relDifferentGen s} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (mod_cast P.relDifferentGen_ne_zero s)
  have h_mem : z ∈ ((Ideal.span {P.relDifferentGen s} : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.mem_spanSingleton]
    exact ⟨⟨_, hz⟩, mul_inv_cancel_right₀ (P.relDifferentGen_ne_zero s) z⟩
  -- The trace maps the inverse different into `𝓞 K`.
  obtain ⟨c, hc⟩ := Submodule.mem_one.1
    ((differentialIdeal_le_iff (K := P.K) (L := P.E s) h_bot).1 h_le ⟨z, h_mem, rfl⟩)
  exact hc ▸ c.isIntegral_coe

/-- The trace as an integer of the base field. -/
noncomputable def integralRelativeTrace {z : P.E s} (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    𝓞 P.K := ⟨Algebra.trace P.K (P.E s) z, isIntegral_relativeTrace hz⟩

/-- Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles
`finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E`
of integral adeles. Then the hermitian product `∑ τ, Φ τ x * conj (Φ τ y)` lies in `quadInt d`, the
ring of integers of `K` inside `ℂ`. -/
lemma sum_mul_conj_mem_quadInt {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s))
    (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y) ∈ quadInt P.d := by
  -- The number `x ȳ P'(ζ)` is integral: it is `α ᾱ P'(ζ)`, a unit at every finite place, times
  -- `α⁻¹ x` and the conjugate of `α⁻¹ y`.
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor : algebraMap (P.E s) (𝔸f (P.E s)) (x * star y * (P.relDifferentGen s).val) =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (finiteImage id x * star (finiteImage id y)) := by
    have h_one : (P.α s).val * (P.α s)⁻¹.val * (star (P.α s).val * star (P.α s)⁻¹.val) = 1 := by
      simp [← star_mul']
    have h_conj : star (algebraMap (P.E s) (𝔸f (P.E s)) y) =
        algebraMap (P.E s) (𝔸f (P.E s)) (star y) := by simp
    simp only [finiteImage_id_eq_inv_alpha_mul, map_mul, star_mul', h_conj]
    linear_combination -(algebraMap (P.E s) (𝔸f (P.E s)) x *
      algebraMap (P.E s) (𝔸f (P.E s)) (star y) * (P.relDifferentGen s).val) * h_one
  have h_int : IsIntegral ℤ (x * star y * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, h_factor]
    exact mul_mem h_gen (mul_mem hx (star_mem_Ô hy))
  let c := integralRelativeTrace h_int
  have hc : (c : P.K) = Algebra.trace P.K (P.E s) (x * star y) := rfl
  exact ⟨c, show ((c : P.K) : ℂ) = _ by simp [hc, coe_trace_eq_sum]⟩

open scoped Classical in
omit [PadicPlace p] in
/-- The image of the idele `α` of `𝔞₀` under the extension of an embedding `φ : E →+* ℂ_[p]` to the
finite adeles: it is `φ(P'(ζ))⁻¹`, with `P'(ζ) = relDifferentGen`, if the prime of `E` induced by
`φ` divides `betaKInE = (1 + √-d) / 2`, and `1` otherwise. -/
lemma adeleExtension_alpha (φ : P.E s →+* ℂ_[p]) :
    adeleExtension φ (P.α s).val =
      (if P.betaKInE s ∈ (placeOfEmb φ).asIdeal then (φ (P.relDifferentGen s))⁻¹ else 1) := by
  let e : ℂ_[p] := adeleExtension φ (idem {w | P.betaKInE s ∈ w.asIdeal})
  have h_expand : adeleExtension φ (P.α s).val = e * (φ (P.relDifferentGen s))⁻¹ + (1 - e) := by
    simp [α, e]
  rw [h_expand]
  split_ifs with h_mem <;> simp [e, adeleExtension, h_mem]

/-- At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the
finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for
every `τ` in the CM type. For an embedding `φ : E →+* ℂ_[p]`, the map `adeleExtension φ` takes the
component of an adele at the prime of `E` induced by `φ` and applies the extension of `φ` to the
completion at that prime. -/
lemma norm_iota_vacuumRoot (τ : P.Φ s) :
    ‖ιₚ (P.vacuumRoot s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  -- All conjugates of `P'(ζ)` over `K` have the same absolute value under `ιₚ`.
  have h_norm_gen_eq (u : P.Φ s) : ‖ιₚ (conj (Φ u (P.relDifferentGen s).val))‖ =
      ‖ιₚ (conj (Φ 1 (P.relDifferentGen s).val))‖ := by
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ 1
    have h_norm : ‖φ (galOfPlaceInt u (P.relDifferentGen s)).val‖₊ =
        ‖φ (P.relDifferentGen s).val‖₊ := (isEquiv_placeOfEmb φ).eq_iff.2
      (valuation_map_relDifferentGen (galOfPlaceInt u) (MulAction.injective _) (placeOfEmb φ))
    simpa [φ, NNReal.eq_iff, starRingEnd_apply (R := P.E s), ← phi_mul] using h_norm
  -- So the absolute value of `α` at the place of `y ↦ ιₚ (u ȳ)` does not depend on `u`.
  have h_norm_alpha_eq (u : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ := by
    have h_fixed (v : P.Φ s) : Φ v (P.betaKInE s).val = quadGen P.d := P.phi_algebraMap s v _
    simp [adeleExtension_alpha, apply_ite norm, h_norm_gen_eq, h_fixed,
      starRingEnd_apply (R := P.E s)]
  -- Compare `f`-th powers, `f` the number of infinite places: `‖ιₚ (chiFin α)‖` is the product
  -- of these absolute values over all `u`.
  have h_chi : ‖ιₚ (chiFin (P.α s))‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ ^ Fintype.card (P.Φ s) := by
    simp only [WeilData.norm_map_chiFin, h_norm_alpha_eq, prod_const, card_univ]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) = ‖ιₚ (chiFin (P.α s))‖⁻¹ := by
    rw [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv]
  rw [h_chi, ← inv_pow] at h_pow
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) Fintype.card_ne_zero).1 h_pow

/-- At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot`
generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. -/
lemma span_vacuumRoot_eq (τ : P.Φ s) :
    Submodule.span embValRing {P.vacuumRoot s} =
      Submodule.span embValRing
        {conj (Φ τ y) | (y : P.E s) (_ : (P.α s).val * y ∈ Ô (P.E s))} := by
  -- With `φ` the embedding `y ↦ ιₚ (τ ȳ)`, extended to the finite adeles, we have
  -- `‖φ y‖ = ‖φ (α y)‖ ‖ιₚ vacuumRoot‖`. So each `τ ȳ` is an integral multiple of `vacuumRoot`,
  -- and a unit multiple if `‖φ (α y)‖ = 1`.
  let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
  have h_alpha_ne : adeleExtension φ (P.α s).val ≠ 0 := ((P.α s).isUnit.map _).ne_zero
  have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦
    h_alpha_ne (norm_eq_zero.1 (by simpa [h_zero, φ, eq_comm] using norm_iota_vacuumRoot τ))
  have h_ratio (y : P.E s) : ‖ιₚ (conj (Φ τ y) / P.vacuumRoot s)‖ =
      ‖adeleExtension φ ((P.α s).val * y)‖ := by
    simp [φ, norm_iota_vacuumRoot τ, starRingEnd_apply y, mul_comm]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · refine withNumberedIntegralBasis (E := P.E s) fun k basis ↦ ?_
    let y := P.vacuumRootRepresentative s p basis
    obtain ⟨h_int, h_one⟩ := vacuumRootRepresentative_spec basis φ
    have h_unit : ‖ιₚ (conj (Φ τ y) / P.vacuumRoot s)‖ = 1 := (h_ratio y).trans h_one
    have h_inv_norm_le : ‖ιₚ (P.vacuumRoot s / conj (Φ τ y))‖ ≤ 1 := by
      rw [← inv_div, map_inv₀, norm_inv, h_unit, inv_one]
    have h_ne : conj (Φ τ y) ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_unit
    rw [Submodule.span_singleton_le_iff_mem, ← div_mul_cancel₀ (P.vacuumRoot s) h_ne]
    exact Submodule.smul_mem _ (⟨_, h_inv_norm_le⟩ : embValRing)
      (Submodule.subset_span ⟨y, h_int, rfl⟩)
  · rintro - ⟨y, hy, rfl⟩
    have h_mem : conj (Φ τ y) / P.vacuumRoot s ∈ embValRing :=
      (h_ratio y).trans_le (norm_adeleExtension_le_one φ hy)
    exact Submodule.mem_span_singleton.2 ⟨⟨_, h_mem⟩, div_mul_cancel₀ (conj (Φ τ y)) h_root⟩

/-- Dividing `vacuumRoot` by a `p`-adic unit preserves its norm, the inverse norm of the
finite idele `α` at the place of `weightEmbedding ιₚ τ`. -/
lemma norm_iota_vacuumRoot_div (τ : P.Φ s) {u : ℂ} (hu : ‖ιₚ u‖ = 1) :
    ‖ιₚ (P.vacuumRoot s / u)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  rw [map_div₀, norm_div, hu, div_one, norm_iota_vacuumRoot τ]

/-- At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `periodFactor` equals that of
`vacuumRoot`. It is the inverse of the absolute value of the idele `P.α s` of the Weil data at the
place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`. -/
lemma norm_iota_periodFactor (τ : P.Φ s) :
    ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ :=
  norm_iota_vacuumRoot_div τ (P.norm_iota_chowlaSelbergUnit p)

/-- If `α⁻¹ y` is integral, then `(vacuumRoot / u) * conj (τ y)` is integral at any
`p`-adic place at which `u` is a unit. -/
lemma norm_vacuumRoot_div_mul_conj_le_one {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    (τ : P.Φ s) {u : ℂ} (hu : ‖ιₚ u‖ = 1) : ‖ιₚ ((P.vacuumRoot s / u) * conj (Φ τ y))‖ ≤ 1 := by
  rw [map_mul, norm_mul, norm_iota_vacuumRoot_div τ hu]
  simpa [finiteImage_id_eq_inv_alpha_mul, starRingEnd_apply y] using
    norm_adeleExtension_le_one (weightEmbedding ιₚ τ) hy

/-- For `y` in `𝔞₀` (that is, `α⁻¹ y` is an integral adele) the coefficients
`periodFactor * conj (τ y)` of the linear form `z ↦ periodFactor * y† z` are integral at the
`p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_periodFactor_mul_conj_le_one {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    (τ : P.Φ s) : ‖ιₚ (P.periodFactor s * conj (Φ τ y))‖ ≤ 1 :=
  norm_vacuumRoot_div_mul_conj_le_one hy τ (P.norm_iota_chowlaSelbergUnit p)

variable (P s) in
/-- If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate
`E = P.E s` over `K`, then `vacuumRoot` is a unit at the `p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_iota_vacuumRoot_eq_one (hp : ¬p ∣ P.q₁ s) : ‖ιₚ (P.vacuumRoot s)‖ = 1 := by
  -- With `τ = Φ 1`, the number `vacuumRoot` generates the module spanned by the `τ ȳ` with `y` in
  -- `𝔞₀⁻¹`. The integrality of `α⁻¹` gives `𝔞₀⁻¹ ⊆ 𝓞 E`. Separately, the ideal `𝔞₀⁻¹`
  -- contains `q₁`, which has norm one at `p`.
  have h_span : Submodule.span embValRing {P.vacuumRoot s} = Submodule.span embValRing
      {conj (Φ (1 : P.Φ s) y) | (y : P.E s) (_ : (P.α s).val * y ∈ Ô (P.E s))} :=
    span_vacuumRoot_eq (p := p) 1
  have h_le : ‖ιₚ (P.vacuumRoot s)‖ ≤ 1 := by
    have h_int : Submodule.span embValRing {P.vacuumRoot s} ≤ (1 : Submodule embValRing ℂ) := by
      rw [h_span, Submodule.span_le]
      rintro - ⟨y, hy, rfl⟩
      have h_norm : ‖ιₚ (conj (Φ (1 : P.Φ s) y))‖ ≤ 1 := by
        simpa [starRingEnd_apply y] using
          norm_adeleExtension_le_one (weightEmbedding ιₚ 1) (mul_mem inv_alpha_mem hy)
      exact Submodule.mem_one.2 ⟨⟨_, h_norm⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 (h_int (Submodule.mem_span_singleton_self _))
    rw [← hc]
    exact c.prop
  obtain ⟨c, hc⟩ : ∃ c : embValRing, c • P.vacuumRoot s = P.q₁ s := by
    rw [← Submodule.mem_span_singleton, h_span]
    exact Submodule.subset_span ⟨P.q₁ s, by simpa [mul_comm] using q₁_mul_alpha_mem, by simp⟩
  have h_norm_q₁ : ‖(P.q₁ s : ℂ_[p])‖ = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp).norm_natCast_eq_one ℂ_[p]
  have h_ge : 1 ≤ ‖ιₚ (P.vacuumRoot s)‖ :=
    calc 1 = ‖ιₚ c‖ * ‖ιₚ (P.vacuumRoot s)‖ := by
          rw [← norm_mul, ← map_mul, ← smul_eq_mul, ← Subring.smul_def, hc, map_natCast, h_norm_q₁]
      _ ≤ ‖ιₚ (P.vacuumRoot s)‖ := mul_le_of_le_one_left (norm_nonneg _) c.prop
  exact h_le.antisymm h_ge

variable (P s) in
/-- If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate
`E = P.E s` over `K`, then `periodFactor` is a unit at the `p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_iota_periodFactor_eq_one (hp : ¬p ∣ P.q₁ s) : ‖ιₚ (P.periodFactor s)‖ = 1 := by
  rw [periodFactor, map_div₀, norm_div, norm_iota_chowlaSelbergUnit, div_one]
  exact P.norm_iota_vacuumRoot_eq_one s hp

end New.Parameters

end PeriodAtFinitePlaces

namespace New.Parameters

open Real NeZero

/-- The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta
functions are taken, is nonzero. -/
@[simp] lemma jetScale_ne_zero {P : Parameters} {s : ℕ} : jetScale P s ≠ 0 := by
  -- `periodFactor` is the quotient of `vacuumRoot` by the unit `chowlaSelbergUnit` of the formula
  -- of Chowla and Selberg, and both are nonzero by their norms.
  have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, ne_of_gt, rootDiscr_pos, ne] using (P.norm_gal_vacuumRoot s 1).symm
  have h_unit : P.chowlaSelbergUnit ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, pi_ne_zero, ne] using P.area_mul_norm_chowlaSelbergUnit_sq 1
  simp [jetScale, periodFactor, h_root, h_unit]

end New.Parameters

end
