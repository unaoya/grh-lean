module

public import Lib.CM.Integrality.LogTheta
public import Lib.Weil.ThetaExpansions.ThetaJets

/-!
# Resolutions of the identity and power series in the compositions `y(μ_i z)`

This file is about families of vectors `u j` in `Eⁿ`, taken `m j` times, with
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by `InfinitePlace E × n`, where `u j`
is read as such a vector through the CM type, and about power series composed with linear forms
`μ_i z`: products of the series `θ(μ_i z)`, for the theta function `θ` of a lattice `C`, and
integral series in the `y(μ_i z)`, for the parameter `y` of the elliptic curve of `C`.

The following imported notions occur in the statements.

* `Φ w` is the complex embedding of the CM type at the infinite place `w` of `E`.
* `ιₚ` is a fixed embedding of `ℂ` into `ℂ_p`, and `valRingCp p` is the closed unit ball of `ℂ_p`.
* `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the series
  `y(μ_i z)`, where `y` is the Taylor series of the parameter `C.translatedY` of the curve.

## Main definitions and results

* `New.dagger`: the coefficients of the linear form `y† z` of a vector `y` in `Eⁿ`;
  `New.daggerForms`: the same for a family of vectors, read in `ℂ_p`.
* `New.IsResolution`: families of vectors `u j`, taken `m j` times, with
  `z = ∑ m j (u j† z) u j` (Parseval frames).
* `New.IsIntegralAbove`: elements of `E` that are integral at all places above `p`; they are
  quotients of elements of `𝓞 E` by natural numbers prime to `p`
  (`New.IsIntegralAbove.coprimeDenominator_spec`).
* `New.CMLattice.thetaProd`: the product of copies of `θ` along linear forms.
* `New.CMLattice.rescale_thetaProd`, `New.CMLattice.rescale_mem_multiSeriesRing`: scaling the
  variables scales the linear forms in a product of copies of `θ` and in an integral series in
  copies of the parameter.
* `New.CMLattice.pderiv_mem_multiSeriesRing`: for integral linear forms, partial derivatives
  preserve the ring of such series.

## Relation to the literature

A resolution of the identity is a Parseval frame.
-/

/-! ## Resolutions of the identity, integrality above a prime, and products of theta series -/

@[expose] public section

section Resolution

open NumberField ComplexConjugate IsDedekindDomain

namespace New
variable {E n J : Type} [DecidableEq n] [Field E] [CMType E] [Fintype J]

/-- The coefficient at the coordinate `x = (w, c)` of the linear form
`y† z = ∑ conj (Φ w (y c)) z (w, c)`, where `Φ w` is the embedding of the CM type at the infinite
place `w` and the sum is over all pairs `(w, c)`. -/
def dagger (y : n → E) (x : InfinitePlace E × n) : ℂ := conj (Φ x.1 (y x.2))

/-- The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity:
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in
coordinates. Here `u j` is read as the vector with coordinates `Φ w (u j c)`, where `Φ w` is the
embedding of the CM type at the infinite place `w`, and `dagger (u j)` gives the coefficients of
the linear form `u j† z`. -/
def IsResolution (u : J → n → E) (m : J → ℕ) : Prop :=
  ∀ x y : InfinitePlace E × n,
    ∑ j : J, m j * (Φ x.1 (u j x.2) * dagger (u j) y) = if x = y then 1 else 0

/-- The element `y` of the number field `E` is integral at all places above `p`. A finite place
`w : FinPlace E` is a nonzero prime of `𝓞 E` (a point of `HeightOneSpectrum (𝓞 E)`), `w.asIdeal` is
its underlying ideal and `w.valuation E` is its adic valuation on `E`. -/
def IsIntegralAbove (p : ℕ) (y : E) : Prop :=
  ∀ w : FinPlace E, ↑p ∈ w.asIdeal → w.valuation E y ≤ 1

variable {p : ℕ} [Fact p.Prime]

/-- If `N y` is an algebraic integer for a natural number `N` prime to `p`, then `y` is integral at
all places above `p`. -/
lemma isIntegralAbove_of_isIntegral_mul {E : Type} [Field E] [CMType E] {N : ℕ} {y : E}
    (hN : ¬p ∣ N) (hy : IsIntegral ℤ (N * y)) : IsIntegralAbove p y := by
  intro v hv
  have hN_val : v.valuation E (N : E) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) E), v.valuation_eq_one_iff_notMem]
    exact mt (v.natCast_mem_iff_dvd hv).1 hN
  have h_val : v.valuation E (N * y) ≤ 1 := v.valuation_le_one (⟨N * y, hy⟩ : 𝓞 E)
  rwa [map_mul, hN_val, one_mul] at h_val

/-- Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to
clear a family of finite adeles integral at the places above `p`. -/
lemma div_pow_padicValNat_coprime_and_mul_mem_Ô
    {E I : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    {M : ℕ} (hM : M ≠ 0) {x : I → 𝔸f E}
    (h_clear : ∀ i, (M : 𝔸f E) * x i ∈ Ô E)
    (hx : ∀ i (w : FinPlace E), ↑p ∈ w.asIdeal → Valued.v (x i w) ≤ 1) :
    let N := M / p ^ padicValNat p M
    p.Coprime N ∧ ∀ i, (N : 𝔸f E) * x i ∈ Ô E := by
  let k := padicValNat p M
  let N := M / p ^ k
  have h_factor : p ^ k * N = M := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hp : p.Prime := Fact.out
  have h_coprime : p.Coprime N := by
    simpa only [N, k, M.factorization_def hp] using Nat.coprime_ordCompl hp hM
  refine ⟨h_coprime, fun i ↦ mem_Ô.2 fun w ↦ ?_⟩
  by_cases hw : ↑p ∈ w.asIdeal
  · have h_nat := mem_Ô.1 (natCast_mem (Ô E) N) w
    have h_product : Valued.v ((N : 𝔸f E) w * x i w) ≤ 1 :=
      (map_mul Valued.v _ _).trans_le (mul_le_one' h_nat (hx i w hw))
    exact h_product
  · have h_unit : Valued.v (p : LocField w) = 1 := by simpa using v_algebraMap_eq_one hw
    have h_local : Valued.v (((M : 𝔸f E) * x i) w) ≤ 1 := mem_Ô.1 (h_clear i) w
    rw [← h_factor, Nat.cast_mul, Nat.cast_pow] at h_local
    simpa [h_unit] using h_local

/-- Remove the entire `p`-part of a common denominator of a finite family of finite adeles. -/
noncomputable def finiteAdeleCoprimeDenominator {I : Type*} [Finite I] (p : ℕ)
    (x : I → 𝔸f E) : ℕ :=
  let D := minimumCommonDenominator x
  D / p ^ padicValNat p D

/-- The prime-to-`p` denominator clears a family that is integral above `p`. -/
lemma finiteAdeleCoprimeDenominator_spec {I : Type*} [Finite I] {x : I → 𝔸f E}
    (hx : ∀ i (w : FinPlace E), ↑p ∈ w.asIdeal → Valued.v (x i w) ≤ 1) :
    let N := finiteAdeleCoprimeDenominator p x
    p.Coprime N ∧ ∀ i, (N : 𝔸f E) * x i ∈ Ô E := by
  have hM := minimumCommonDenominator_spec x
  exact div_pow_padicValNat_coprime_and_mul_mem_Ô hM.1 hM.2 hx

/-- The prime-to-`p` denominator of a number field element. -/
noncomputable def IsIntegralAbove.coprimeDenominator (p : ℕ) (y : E) : ℕ :=
  finiteAdeleCoprimeDenominator p (fun _ : Unit ↦ algebraMap E (𝔸f E) y)

/-- For an element integral above `p`, the denominator prime to `p` clears all denominators. -/
lemma IsIntegralAbove.coprimeDenominator_spec {y : E} (hy : IsIntegralAbove p y) :
    let N := IsIntegralAbove.coprimeDenominator p y
    p.Coprime N ∧ IsIntegral ℤ ((N : E) * y) := by
  obtain ⟨h_coprime, h_clear⟩ := finiteAdeleCoprimeDenominator_spec (p := p)
    (x := fun _ : Unit ↦ algebraMap E (𝔸f E) y) fun _ w hw ↦ by
    change Valued.v (algebraMap E (LocField w) y) ≤ 1
    rw [v_algebraMap_eq_valuation]
    exact hy w hw
  refine ⟨h_coprime, algebraMap_mem_Ô.1 ?_⟩
  simpa only [IsIntegralAbove.coprimeDenominator, map_mul, map_natCast] using h_clear ()

/-- An element integral above `p` is integral under every embedding into `ℂ_p`. -/
lemma IsIntegralAbove.norm_le_one {y : E} (hy : IsIntegralAbove p y) (σ : E →+* ℂ_[p]) :
    ‖σ y‖ ≤ 1 :=
  (isEquiv_placeOfEmb σ).le_one_iff_le_one.2 (hy _ (natCast_mem_placeOfEmb σ))

/-- If `y` is integral above `p`, then the complex conjugate of its image under any complex
embedding `τ` has norm at most one in `ℂ_p`, read there by `ιₚ`. -/
lemma IsIntegralAbove.norm_conj_le_one [PadicPlace p] {y : E} (hy : IsIntegralAbove p y)
    (τ : E →+* ℂ) : ‖ιₚ (conj (τ y))‖ ≤ 1 :=
  hy.norm_le_one (ιₚ.comp ((starRingEnd ℂ).comp τ))

/-- The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. -/
noncomputable def daggerForms [PadicPlace p] (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    ℂ_[p] :=
  ιₚ (dagger (u j) x)

/-- Let `∑ m_j u_j u_j† = 1` (`IsResolution u m`), where `u j` in `Eⁿ` is read as the complex vector
with coordinates `Φ w (u j c)`, and fix `x = (w, c)`. Suppose the integral elements `ν j` of `ℂ_p`
are the images of `Φ w (u j c)` under the embedding `ιₚ` of `ℂ`, and the integral vectors `μ j` are
the coefficients `daggerForms u j` of the forms `u_j† z`, read in `ℂ_p` by `ιₚ`. Then
`∑ m_j ν_j (μ_j z) = z_x` as power series over the valuation ring `valRingCp p` of `ℂ_p`. -/
lemma IsResolution.sum_smul_linearSeries [PadicPlace p] [Fintype n] {u : J → n → E} {m : J → ℕ}
    (hu : IsResolution u m) (x : InfinitePlace E × n) {ν : J → valRingCp p}
    {μ : J → InfinitePlace E × n → valRingCp p}
    (hν : ∀ j : J, (ν j : ℂ_[p]) = ιₚ (Φ x.1 (u j x.2)))
    (hμ : ∀ (j : J) (y : InfinitePlace E × n), (μ j y : ℂ_[p]) = daggerForms u j y) :
    ∑ j : J, (m j * ν j) • linearSeries (μ j) = MvPowerSeries.X x := by
  have h_entry (y : InfinitePlace E × n) : ∑ j, m j * ν j * μ j y = if x = y then 1 else 0 := by
    ext
    simpa [hν, hμ, daggerForms, mul_assoc, apply_ite] using congrArg ιₚ (hu x y)
  simp [linearSeries, Finset.smul_sum, smul_smul, Finset.sum_comm (γ := J), ← Finset.sum_smul,
    h_entry]

/-- The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`,
as a power series with coefficients in `ℂ_p`. Here `C` is a lattice in `ℂ` with a point `t` of
order two, stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`; `C.θ` is the twisted
translate by `t` of its sigma function, normalized by `θ(0) = 1`; `taylorVia ιₚ f` is the Taylor
series of `f` at `0`, its coefficients read in `ℂ_p` by the embedding `ιₚ` of `ℂ`; and
`linearSeries (μ j)` is the linear form `μ_j z = ∑ μ j x * z x`. -/
noncomputable def CMLattice.thetaProd [PadicPlace p] {d : ℕ} (C : CMLattice d) {X : Type}
    [Fintype X] (μ : J → X → ℂ_[p]) (m : J → ℕ) : MvPowerSeries X ℂ_[p] :=
  ∏ j : J, (taylorVia ιₚ C.θ).subst (linearSeries (μ j)) ^ m j

end New

end Resolution

/-! ## Scaling and derivatives of series composed with linear forms -/

section ThetaRing

open MvPowerSeries

namespace New

section LinearForms
variable {R X : Type} [CommRing R]

/-- Scaling every variable by `a` in the power series `g.subst (linearSeries c)`, i.e. `g` evaluated
at the linear form `∑ c_i z_i`, gives `g.subst (linearSeries (a • c))`. -/
lemma rescale_subst_linearSeries_eq_subst_smul [Fintype X] (a : R) (c : X → R) (g : PowerSeries R) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = g.subst (linearSeries (a • c)) := by
  rw [rescale_subst_linearSeries_eq_mul]
  rfl

/-- Applying a ring homomorphism `φ` to the coefficients turns a scaling of the variables by `a`
into a scaling by `φ a`. -/
lemma map_rescale {S : Type} [CommRing S] (φ : R →+* S) (a : R) (F : MvPowerSeries X R) :
    map φ (rescale (fun _ : X ↦ a) F) = rescale (fun _ : X ↦ φ a) (map φ F) := by
  ext α
  simp [Finsupp.prod]

end LinearForms

namespace CMLattice

/-- Scaling all variables of the product by `a` multiplies each linear form `μ_i` by `a`. -/
lemma rescale_thetaProd {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I X : Type} [Fintype I] [Fintype X] (a : ℂ_[p]) (μ : I → X → ℂ_[p]) (m : I → ℕ) :
    rescale (fun _ : X ↦ a) (C.thetaProd μ m) = C.thetaProd (a • μ) m := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]

section

variable {p : ℕ} [Fact p.Prime]
variable [PadicPlace p] {J : Type} [Fintype J]

/-- Multiplying the linear forms `μ_j` by `s` turns the product `Θ(z) = ∏ θ(μ_j z) ^ m j` of copies
of the theta series of `C` into `Θ(s z)`. -/
lemma thetaProd_smul {d : ℕ} (C : CMLattice d) {X : Type} [Fintype X]
    (μ : J → X → ℂ_[p]) (m : J → ℕ) (s : ℂ_[p]) :
    C.thetaProd (s • μ) m = (C.thetaProd μ m).rescale fun _ : X ↦ s :=
  (C.rescale_thetaProd s μ m).symm

end

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X]

/-- Let `d` be any natural number and `C` a lattice in `ℂ` that is stable under the ring of integers
of `ℚ(√-d)`, with a point `t` of order two. Let `y` be the Taylor series at `0`, read in `ℂ_p`, of
the function `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁ ^ 2 = 12 ℘(t)`,
so that `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the
`y(μ_i z)`. If `H(z)` is such a series in the `y(μ_i z)`, then `H(a z)` is such a series in the
`y((a μ_i) z)`. -/
lemma rescale_mem_multiSeriesRing {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]} (a : ℂ_[p])
    (hH : H ∈ C.multiSeriesRing μ) :
    rescale (fun _ : X ↦ a) H ∈ C.multiSeriesRing (a • μ) := by
  -- Write `H` as `G(y(μ_i z))`; then `H(a z)` is `G(y((a μ_i) z))`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  refine C.mem_multiSeriesRing_iff.2 ⟨G, ?_⟩
  have h_rescale (i : I) : rescale (fun _ : X ↦ a)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
        (taylorVia ιₚ C.translatedY).subst (linearSeries ((a • μ) i)) := by
    rw [rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]
  rw [rescale_eq_subst, subst_comp_subst_apply (C.hasSubst_translatedY_subst μ) (.smul_X _)]
  simp only [← rescale_eq_subst, h_rescale]

/-- For linear forms `μ_i` with coefficients of norm at most one, partial derivatives preserve the
ring `C.multiSeriesRing μ` of power series with integral coefficients in the `y(μ_i z)`. Here `d`
is a prime congruent to `7` modulo `8`, the lattice `C` is stable under the ring of integers of
`ℚ(√-d)`, and `y` is the Taylor series of the parameter `C.translatedY` of its elliptic curve. -/
lemma pderiv_mem_multiSeriesRing [PrimeSevenModEight d]
    {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}
    (hμ : ∀ (i : I) (x : X), ‖μ i x‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) (x : X) :
    pderiv x H ∈ C.multiSeriesRing μ := by
  -- Write `H` as `G(y(μ_i z))` for an integral series `G`. By the chain rule it is enough to
  -- treat the derivatives of `G` and of each `y(μ_i z)`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [pderiv_subst (C.hasSubst_translatedY_subst μ)]
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · exact C.mem_multiSeriesRing_iff.2 ⟨pderiv i G, by rw [map_pderiv]⟩
  · -- The derivative of `y` lies in the ring `C.integralSeriesRing` of integral series in `y`.
    rw [pderiv_subst_linearSeries]
    exact C.smul_mem_multiSeriesRing (hμ i x) (subst_mem_multiSeriesRing μ
      (C.derivative_mem_integralSeriesRing C.isSeriesGenerator_translatedY.generator_mem) i)

end CMLattice

end New

end ThetaRing
