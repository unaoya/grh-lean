module

public import New.ThetaFunction.FormalGroup.ThetaProducts
public import New.ThetaFunction.Vacuum.Scale
public import New.ThetaFunction.Vacuum.StandardDataProducts

/-! # The normal form of the Taylor series of standard data -/

@[expose] public section

open NumberField ComplexConjugate Finset Fintype

namespace New.Parameters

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
has coefficients in the valuation ring `valRingCp p` of `ℂ_[p]`, as are all `l e j`. Here `e` runs
over `partnerExponents P.d p` (`e` odd, or any `e` if `p = d`), the coupling `Γ_e` is the sum of all
`z_(τ,i) ^ p ^ e * z_(τ',i)` with `τ' = P.partner s p e τ` the place `τ` moved by the class of
`-p ^ e`, and `ϖ` has valuation `varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and
`1 / (2 p - 2)` if `p = d`. -/
theorem hasNormalForm_jetSeries_atRoot [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : chiK P.d p ≠ 1) {f : 𝒮 V}
    (hf : f ∈ standardData V 1) {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) {ϖ : ℂ_[p]}
    (h_root : ϖ ^ (primeNorm P.d p - 1) = (piPrimeInt P.d * -P.cmCurve.piPrimeLeadingUnit⁻¹ : valRingCp p)) :
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      ∃ coeff : ℕ → ℕ → valRingCp p,
        HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ coeff
          ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by
  -- A resolution writes the series as a theta product times an integral series; such series have
  -- the normal form, and scaling by a `p`-integral number keeps it.
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (P.chiK_eq_one_of_dvd Fact.out h_dvd)
  have h_scale : ‖ιₚ (c * P.periodFactor s)‖ ≤ 1 := by
    rwa [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
  let scale : valRingCp p := ⟨ιₚ (c * P.periodFactor s), h_scale⟩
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

end New.Parameters
