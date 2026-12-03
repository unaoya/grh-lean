module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.MinorJetDivisibility
public import AutomorphicTheory.ThetaFunction.JetNormalForm
public import AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts
public import AutomorphicTheory.ThetaFunction.ThetaProducts.ProductJetIntegrality

/-!
# Integrality and divisibility of the derivatives of standard data

This file bounds the valuations of the derivatives of the Taylor series of standard data along
homogeneous integral polynomials.

* Standard data of level `δ` at `p` (`standardData`): the span over the `p`-integral complex numbers
  (`embValRing`) of the translates of the integral vacuum by the points `x` for which `δ * x` is
  integral above `p`.
* `V.jetSeries a f`: the Taylor series at `0` of the theta function of `f`, with the variables
  scaled by `a`; the scale `P.jetScale s` is `periodFactor * areaScale / cmPeriod`.
* `jet R Q F`: the derivative `Q(∂) F` at `0`.
* The normal form (`HasNormalForm`): after scaling the variables by `ϖ`, an integral series times
  the exponential of a multiple of the coupling series of the pairs of partner places.
* `ιₚ`: the embedding of `ℂ` into `ℂ_[p]` that comes with `PadicPlace p`.

## Main definitions and results

* `CyclotomicTower.Parameters.norm_jet_jetSeries_le_pow`: a lower bound for the valuations of the derivatives of
  the Taylor series of standard data along homogeneous integral polynomials.
* `CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot`: at a non-split prime the Taylor series of
  standard data of level one has the normal form.
* `CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges`: the bound with removed columns and charges
  for the derivatives along the entries of the Schur matrices.
-/

/-!
## Integrality of the derivatives of standard data at all primes

The theta function of standard data of level `δ`, taken at `conj δ * (areaScale / cmPeriod) * z`, is
a power of the product of copies of `θ` along a resolution of the identity times an integral series
in copies of the parameter.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

section JetIntegrality

open NumberField ComplexConjugate

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

/-- **Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of
`K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix
as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the
combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in
`ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that
`δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the
theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in
`embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F`
at `0` (`jet`) has norm at most one in `ℂ_[p]`. -/
lemma norm_jet_jetSeries_le_one {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ)
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype)
      (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f))‖ ≤ 1 := by
  -- The theta function at `conj δ * (areaScale / cmPeriod) * z` is a power of the product of copies
  -- of `θ` along a resolution `u` times an integral series `H` in the parameters. Scaling `z` by
  -- `a = d * periodFactor` turns the forms `u† z` into `d` times integral forms `ν`. The exponent
  -- is `N = δ δ̄`, the degree of multiplication by `δ` on the curve.
  obtain ⟨N, -, h_area_mul⟩ := exists_isIsogeny_of_mul_mem_lattice
    (P.cmCurve.mul_mem_of_quadInt (a := δ) ⟨δ, rfl⟩)
  have hN : δ * conj (δ : ℂ) = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos _).ne') h_area_mul
  obtain ⟨J, _, u, m, -, hu, H, hH, h_series⟩ := exists_jetSeries_map_eq_thetaProd_pow_mul hδ hN hf
  let a : ℂ := P.d * P.periodFactor s
  let ν : J → InfinitePlace (P.E s) × n → ℂ_[p] := ιₚ (P.periodFactor s) • daggerForms u
  let H' : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p] := H.rescale fun _ ↦ ιₚ a
  have hν (j : J) (x : InfinitePlace (P.E s) × n) : ‖ν j x‖ ≤ 1 :=
    norm_periodFactor_mul_daggerForms_le_one (hu j) x
  have h_forms : ιₚ a • daggerForms u = (P.d : ℂ_[p]) • ν := by rw [map_mul, map_natCast, mul_smul]
  have hH' : H' ∈ P.cmCurve.multiSeriesRing ((P.d : ℂ_[p]) • ν) := by
    simpa only [h_forms] using P.cmCurve.rescale_mem_multiSeriesRing (ιₚ a) hH
  have h_scale : star (δ : ℂ) * P.d * P.jetScale s =
      a * (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) := by
    simp only [a, jetScale, starRingEnd_apply]
    ring
  have h_scaled : (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ =
      P.cmCurve.thetaProd ((P.d : ℂ_[p]) • ν) m ^ N * H' :=
    calc _ = (P.cmCurve.thetaProd (daggerForms u) m ^ N * H).rescale fun _ ↦ ιₚ a := by
          rw [h_scale, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
      _ = _ := by rw [map_mul, map_pow, CMLattice.rescale_thetaProd, h_forms]
  rw [map_jet, h_scaled, MvPolynomial.map_map]
  exact P.cmCurve.norm_jet_thetaProd_pow_mul_le_one hν m N hH' (fun x : embValRing ↦ x.property) Q

/-- **Integrality at all primes.** Let `V` be a standard hermitian space over `E = P.E s`, and let
`f` be standard data of level `δ ≠ 0` at `p` on it (`standardData V δ`): a `p`-integral combination
of the translates of the integral vacuum by the points that `δ` makes integral above `p`. Let
`jetScale = periodFactor * √(2π / √d) / Ω₀`, where `P.K = ℚ(√-d)`, `Ω₀ 𝓞_K` is the lattice of its CM
curve and `periodFactor` is a normalising constant attached to `E`. Let `Q` be a homogeneous
polynomial of degree `l` with `p`-integral coefficients (in `embValRing`). Then the `p`-adic
norm of the derivative `Q(∂)` at `0` of the Taylor series at scale `c * jetScale` is at most
`‖ιₚ (c / (conj δ * d))‖ ^ l`. This includes the case `c = 0`. -/
theorem norm_jet_jetSeries_le_pow {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ) (c : ℂ)
    {Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing} {l : ℕ} (hQ : Q.IsHomogeneous l) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype) (V.jetSeries (c * P.jetScale s) f))‖ ≤
      ‖ιₚ (c / (star (δ : ℂ) * P.d))‖ ^ l := by
  -- Scaling the variables by `c / (conj δ * d)` multiplies the derivative by the `l`-th power.
  have h_ne : star (δ : ℂ) * P.d ≠ 0 := mul_ne_zero (star_ne_zero.2 (mod_cast hδ)) (NeZero.ne _)
  have h_scale : c * P.jetScale s =
      c / (star (δ : ℂ) * P.d) * (star (δ : ℂ) * P.d * P.jetScale s) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h_ne]
  rw [h_scale, V.jetSeries_mul_eq_rescale, jet_rescale (hQ.map _), map_mul, map_pow, norm_mul,
    norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_jet_jetSeries_le_one hδ hf Q)

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end JetIntegrality

/-!
## The normal form and the divisibility of standard data

At a non-split prime, which is automatically prime to `q₁`, the Taylor series of standard data of
level one is a product of copies of `θ` along a resolution of the identity that is integral above
the prime, times an integral series, so it has the normal form. Scaling by an integral number keeps
the normal form, and the count of the divisibility of series in normal form applies to it.
-/

section StandardDataNormalForm

open NumberField ComplexConjugate Finset Fintype

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

variable [Fintype n] [DecidableEq n] [PadicPlace p] {n' : Type} [Fintype n'] [DecidableEq n']
  {κ : P.Φ s → ℕ → ℕ}

/-- **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level
one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number.
Let `F` be the Taylor series of the theta function of `f` at `c * jetScale * z`, where
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant); its variable `(τ, b, a)` is the entry `(b, a)` of the matrix `z_τ`. The Schur matrix of
the diagrams `κ` is the matrix of the map of Weyl modules of shape `κ` that the family `z` induces,
in the bases of chosen standard fillings; `schurJet κ F i' i` is the derivative at `0` of `F` along
the polynomial at its entry `(i', i)`. Let `κ` fit the ranks.

Remove the columns of height one at the places of `erasedPlaces`, and give charges
`p ^ chargeExp τ h b` (place, height, row) such that, for each `e` in `partnerExponents P.d p` with
partner `τ' = -p ^ e τ` of `τ`, each row `b` and each height `h`: if `τ ∈ erasedPlaces`, or `h = 1`
and `τ' ∈ erasedPlaces`, then `chargeExp τ 1 b` or `chargeExp τ' h b` is nonzero
(`IsChargeExponent`). Let `N = card n'` and `B` the number of boxes of `κ` in columns of height
below `N`. Then the sum `fillingCharge chargeExp i'` of the exponents over the boxes of the filling
`i'`, plus the valuation of the derivative, is at least the predicted divisibility of the remaining
diagrams, plus the gain `gammaPrime P.d p` for each removed box among these `B`, less
`directionJetFactorialLoss p f₀ N B`, where `f₀` is the number of infinite places. -/
theorem norm_schurJet_jetSeries_le_of_charges_factorialLoss
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ}
    (hp_nonsplit : chiK P.d p ≠ 1) (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ)
    (h_charge : ∀ e ∈ partnerExponents P.d p,
      IsChargeExponent (P.partner s p e) erasedPlaces chargeExp)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
        (c * P.jetScale s) f) i' i)‖ ≤
      p ^ (fillingCharge chargeExp i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
          directionJetFactorialLoss p (card (P.Φ s)) N B) : ℝ) := by
  -- Bound the Schur entry by a derivative along a product of minors, then use the normal form.
  obtain ⟨ϖ, h_root⟩ := P.cmCurve.exists_formalParamScale (p := p)
  obtain ⟨hϖ, coeff, h_form⟩ := hasNormalForm_jetSeries_atRoot hp_nonsplit hf hc h_root
  set F : MvPowerSeries (P.Φ s × n' × n) ℂ :=
    ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries (c * P.jetScale s) f
  rw [map_schurJet_apply_of_fitsRanks hκ ιₚ F i' i]
  simpa only [one_mul] using
    (mul_norm_schurJet_le_of_minorProd_bound hκ (F.map ιₚ) i' i (c := 1) zero_le_one fun y ↦
      (one_mul _).trans_le (P.norm_jet_minorProd_le_of_charges_factorialLoss s hp_nonsplit hϖ h_form
        erasedPlaces chargeExp h_charge i' y))

/-- The bound on each Schur jet with the factorial loss replaced by
`card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1))`, where `N` is the target rank and `B`
counts the boxes below height `N` before columns are erased. -/
theorem norm_schurJet_jetSeries_le_of_charges
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ}
    (hp_nonsplit : chiK P.d p ≠ 1) (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ)
    (h_charge : ∀ e ∈ partnerExponents P.d p,
      IsChargeExponent (P.partner s p e) erasedPlaces chargeExp)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
        (c * P.jetScale s) f) i' i)‖ ≤
      p ^ (fillingCharge chargeExp i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by
  intro N B
  refine (norm_schurJet_jetSeries_le_of_charges_factorialLoss hp_nonsplit hκ hf hc
    erasedPlaces chargeExp h_charge i' i).trans
    (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  linarith [directionJetFactorialLoss_le p (card (P.Φ s)) N B]

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end StandardDataNormalForm
