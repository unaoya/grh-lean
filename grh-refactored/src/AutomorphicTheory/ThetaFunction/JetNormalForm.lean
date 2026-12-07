module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm
public import AutomorphicTheory.ThetaFunction.Bridge.Scale
public import AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts

/-! # The normal form of the Taylor series of standard data -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open NumberField ComplexConjugate Finset Fintype

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

section Factorization

open Space Fintype QuadField CMLattice
open scoped Pointwise

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

/-- Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral
combination of images of the integral vacuum under the finite Heisenberg operators of points that
`δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j`
forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at
the places above `p`. For these, the Taylor series of the theta function of `f` at
`δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an
integral series in the parameters of the curve at the forms `u_j† z`. -/
lemma exists_jetSeries_map_eq_thetaProd_pow_mul {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
        (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) f).map ιₚ =
          P.cmCurve.thetaProd (daggerForms u) m ^ N * H := by
  let useOrbit := decide (p ∣ P.q₁ s)
  let b := squareFrameBase P s useOrbit
  let I := squareFrameIndex P s useOrbit
  let w : I → P.E s := squareFrameVector P s useOrbit
  obtain ⟨hb, hw⟩ : p.Coprime b ∧ IsTightFrame w 1 (b * b) := squareFrameVector_spec P s p
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  have hbb_ne := mul_ne_zero hb_ne hb_ne
  have hb_int : ((b : P.E s) : 𝔸f (P.E s)) ∈ Ô (P.E s) := by simp
  have hb_norm_E : (b : P.E s) * star (b : P.E s) = (b * b : ℕ) := by simp
  obtain ⟨Y, _, pt, hpt⟩ := exists_isRepresentativeSystem_inv_smul (n := n) hb_int hbb_ne hb_norm_E
  obtain ⟨Γ, _, period, hperiod⟩ :=
    exists_isRepresentativeSystem_star_smul (n := n) hb_int hbb_ne hb_norm_E
  obtain ⟨q, hq⟩ := Function.ne_iff.1 V.entireTheta_vacElem_ne_zero
  let J := Y × Γ
  let y (j : J) := finiteImage (period j.2 - pt j.1)
  let a (j : J) := vacuumExpansionCoefficient V hb (pt j.1) (period j.2)
  have h_exp : IsVacuumExpansion p V b w _ y a :=
    isVacuumExpansion_of_fourierRepresentatives p V hb hw hpt hperiod hq
  have hw_int : ∀ i : I, finiteImage w i ∈ Ô (P.E s) := h_exp.isTightFrame.finiteImage_mem
  -- `M k` consists of the vectors for which the claim holds with the resolution `w / (b k)`.
  let μ (k : ℕ) : I × n → InfinitePlace (P.E s) × n → ℂ_[p] :=
    daggerForms (singleCoordDivVector w (b * k))
  let M (k : ℕ) : Submodule embValRing (𝒮 V) := formsWithIntegralJetQuotient V (μ k)
    (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) (P.cmCurve.thetaProd (μ k) (fun _ ↦ k * k) ^ N)
  obtain ⟨m, hm, hf_mem⟩ : ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → f ∈ M k := by
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      -- Use one rational family for all translates by `x + y j` and clear denominators on `J × n`.
      obtain ⟨γ, hγ⟩ := exists_rho_finiteImage_family_eq_and_mem_integralAfter h_exp.mem_finitePart
        (x := fun j ↦ x + y j) (fun j ↦
          add_mem hx (mem_integralAfter_of_nsmul_mem hb (h_exp.nsmul_mem_stdLattice j)))
      let γ' (c : J × n) := γ c.1 c.2
      have h_integral : finiteImage γ' ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal :=
        fun c ↦ (hγ c.1).2 c.2
      let m := finiteAdeleCoprimeDenominator p (finiteImage fun c ↦ algebraMap P.K (P.E s) δ * γ' c)
      obtain ⟨hm, h_denominator⟩ := rationalTranslationDenominator_spec h_integral
      refine ⟨m * b, hm.mul_right hb, fun k hk h_dvd ↦ ?_⟩
      rw [h_exp.intVacuum_eq_sum, map_sum]
      refine sum_mem fun j _ ↦ ?_
      let c := heisenbergTranslationPhase (p := p) x (y j)
      rw [(V.finHeisenbergOp x).map_smul_of_tower, finHeisenbergOp_rho_eq_smul (p := p)]
      refine (M k).smul_mem (a j) ((M k).smul_mem c ?_)
      rw [← (hγ j).1]
      exact mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod hδ_ne hN hk
        (fun i ↦ mul_neg_sum_mul_conj_mem_cmCurve_lattice
          (h_denominator (j, i.2)) (hw_int i.1) hb_ne h_dvd)
        (h_exp.jetSeries_eq_prod (γ j) (conj δ))
    | zero => exact ⟨1, by simp, fun k _ _ ↦ zero_mem (M k)⟩
    | add g g' _ _ hg hg' =>
      rcases hg, hg' with ⟨⟨m, hm, hg⟩, ⟨m', hm', hg'⟩⟩
      exact ⟨m * m', hm.mul_right hm', fun k hk h_dvd ↦ add_mem
        (hg k hk (dvd_of_mul_right_dvd h_dvd)) (hg' k hk (dvd_of_mul_left_dvd h_dvd))⟩
    | smul c g _ hg =>
      exact hg.imp fun m ⟨hm, hg⟩ ↦ ⟨hm, fun k hk h_dvd ↦ (M k).smul_mem c (hg k hk h_dvd)⟩
  have hm_ne : m ≠ 0 := ne_zero_of_prime_coprime hm
  -- Membership of `f` in `M m` is the asserted factorization for the resolution `w / (b m)`.
  exact ⟨I × n, inferInstance, singleCoordDivVector w (b * m), fun _ ↦ m * m,
    h_exp.isTightFrame.isResolution hb_ne hm_ne,
    finiteImage_singleCoordDivVector_mem hw_int (hb.mul_right hm), hf_mem m hm_ne dvd_rfl⟩

end Factorization

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

/-- Let `α = P.α s` be the finite idele of `E = P.E s` that makes the integral adeles self-dual in
the construction of the Weil representation; the product of `α` and the integer `P.q₁ s` is integral
at every place. Let `p` be a prime that does not divide `P.q₁ s`, and `y` a vector over `E`. If all
coordinates of the adelic vector `finiteImage y = α⁻¹ y` are integral at the places above `p`, then
so are all coordinates of `y`. -/
lemma isIntegralAbove_of_finiteImage_mem (hp_not_dvd : ¬p ∣ P.q₁ s) {y : n → P.E s}
    (hy : finiteImage y ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (i : n) : IsIntegralAbove p (y i) := by
  intro w hw
  have h_unit : Valued.v (P.q₁ s : LocField w) = 1 := by
    simpa using v_algebraMap_eq_one (w.2.notMem_of_isCoprime_of_mem
      ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hp_not_dvd).cast hw)
  have hα : Valued.v ((P.α s).1 w) ≤ 1 := by
    have h_int : Valued.v ((P.q₁ s : LocField w) * (P.α s).1 w) ≤ 1 := mem_Ô.1 q₁_mul_alpha_mem w
    rwa [map_mul, h_unit, one_mul] at h_int
  have h_global : algebraMap (P.E s) (𝔸f (P.E s)) (y i) = (P.α s).1 * finiteImage y i := by
    simp [finiteImage, WeilData.α]
  calc w.valuation (P.E s) (y i) = Valued.v ((P.α s).1 w) * Valued.v (finiteImage y i w) := by
        simpa using congrArg (fun x : 𝔸f (P.E s) ↦ Valued.v (x w)) h_global
    _ ≤ 1 := mul_le_one' hα (by simpa using hy i w hw)

/-- **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic
extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity
matrix), and let `p` be non-split: the character `chiK` of `ℚ(√-d)` is not `1` at `p`. Let `f` be
standard data of level one, a `p`-integral combination of the translates of the integral vacuum by
points integral above `p`, and let `c` be `p`-integral. With
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant), let `F` be the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, in the variables `z_(τ,i)` (place, coordinate). Then `F` has the normal form
(`HasNormalForm`) `F(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑_e ∑_j l e j * Γ_e ^ p ^ j)`: the series `W`
has coefficients in the valuation ring `PadicComplexInt p` of `ℂ_[p]`, as are all `l e j`. Here `e` runs
over `partnerExponents P.d p` (`e` odd, or any `e` if `p = d`), the coupling `Γ_e` is the sum of all
`z_(τ,i) ^ p ^ e * z_(τ',i)` with `τ' = P.partner s p e τ` the place `τ` moved by the class of
`-p ^ e`, and `ϖ` has valuation `varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and
`1 / (2 p - 2)` if `p = d`. -/
theorem hasNormalForm_jetSeries_atRoot [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : chiK P.d p ≠ 1) {f : 𝒮 V}
    (hf : f ∈ standardData V 1) {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) {ϖ : ℂ_[p]}
    (h_root : ϖ ^ (primeNorm P.d p - 1) = (piPrimeInt P.d * -P.cmCurve.piPrimeLeadingUnit⁻¹ : PadicComplexInt p)) :
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      ∃ coeff : ℕ → ℕ → PadicComplexInt p,
        HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ coeff
          ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by
  -- A resolution writes the series as a theta product times an integral series; such series have
  -- the normal form, and scaling by a `p`-integral number keeps it.
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (P.chiK_eq_one_of_dvd Fact.out h_dvd)
  have h_scale : ‖ιₚ (c * P.periodFactor s)‖ ≤ 1 := by
    rwa [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
  let scale : PadicComplexInt p :=
    ⟨ιₚ (c * P.periodFactor s), PadicComplexInt.mem_iff_norm_le_one.mpr h_scale⟩
  obtain ⟨hϖ, -, h_normalForm_thetaProd⟩ := P.hasNormalForm_atRoot s hp_nonsplit h_root
  obtain ⟨J, _, u, m, h_resolution, hu, H, hH, h_theta⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul (N := 1) one_ne_zero (by simp) hf
  have h_integral (j : J) : ∀ i : n, IsIntegralAbove p (u j i) :=
    isIntegralAbove_of_finiteImage_mem hp_not_dvd (hu j)
  have h_series : (V.jetSeries (P.areaScale / P.cmPeriod) f).map ιₚ =
      P.cmCurve.thetaProd (daggerForms u) m * H := by simpa using h_theta
  have h_factor : c * P.jetScale s = c * P.periodFactor s * (P.areaScale / P.cmPeriod) := by
    rw [jetScale, mul_assoc, mul_div_assoc]
  rw [h_factor, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
  exact ⟨hϖ, _, (h_normalForm_thetaProd u m h_resolution h_integral H hH).rescale scale⟩

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
