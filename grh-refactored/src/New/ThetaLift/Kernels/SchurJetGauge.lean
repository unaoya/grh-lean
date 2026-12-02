module

public import New.ThetaFunction.IntegralVacuum
public import New.ThetaLift.Kernels.KernelGauge
public import New.ThetaLift.Kernels.DiagonalWeight
public import New.ThetaFunction.SpaceTheta.StandardDataStability
public import New.JetEstimates.Divisibility
public import New.ThetaLift.Chains.VacuumDatumCombinations

/-!
# p-adic gauge bounds for one theta lift

This file derives `p`-adic gauge bounds for a theta lift between definite spaces
from bounds on the entries of its jet matrix.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.Parameters.omega_mem_raises_of_schurJet_le`: a standard datum translated by `(1, x * d * y)`,
  with `d` diagonal at the places above `p` that define the gauge and `x`, `y` integral above `p`,
  raises gauges by at most `max B 0` for any bound `B` on the weighted entries of the jet matrices.
* `New.Parameters.mem_raises_of_standardData`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`; its jet
  matrix is `schurJet κ (jetSeries _ c f)`, with derivatives scaled by `c`.
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.

## Related modules

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.JetEstimates.Size` for the local lift bounds and the conjugate size bounds, respectively.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

@[expose] public section

section OneLift

open New G Matrix Function Kernel Fintype NeZero Parameters IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

namespace New.Parameters

/-- Let `E = P.E s` (a CM field) and `Gf` its finite adelic unitary group. Take the theta kernel
(`thetaKernel`) of scale `c` and level `K`, for the standard definite spaces of ranks `n`, `n'` over
`E`. Its characters `a`, `b` have exponents `ea`, `eb`, and its weight `(κ, e)` has `κ τ h` columns
of height `h` at `τ` and lifts from rank `n` to `n'` (`IsLiftWeight`). Let `Ψ`, in the span
`finitePart` of vacuum translates, be standard for `δ`: a `p`-integral combination of translates of
the integral vacuum by points that `δ` makes integral above `p`. Let `x`, `y` in `Gf` be integral
above `p`. Suppose that, for each infinite place `τ`, the embedding `z ↦ ιₚ (Φ_τ (conj z))` of `E`
(`weightEmbedding`), extended to finite adeles (`adeleExtension`) and applied entrywise, sends `d`
to the diagonal matrix `u τ`, and that for every standard `f` and entry `(i', i)` of its jet matrix,
`‖ιₚ entry‖` times `diagonalWeight ea u i'` is at most `B`.

Then the translate `ω (1, x * d * y) Ψ` lies in `raises 1 1 B`: for all finite points `g`, `h`,
applying it after translation by `(g, h)` to a vector `ξ` gives a vector of gauge at `h` at most
`max B 0` times the gauge of `ξ` at `g`. -/
lemma omega_mem_raises_of_schurJet_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      diagonalWeight ea u i' *
        ‖ιₚ
          (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f) i' i)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by
  -- Gauges do not change under rational points acting on both the point and the vector, nor under
  -- points integral above `p` on the right. This moves the two gauges to `d⁻¹` and `1`, where the
  -- claim is an entrywise bound.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  let k : Kernel n n' κ e ea K V.finitePart := thetaKernel hκ c ha hb K
  intro g g' ξ
  -- Weak approximation: `g₀ = γ * g`, `g₁ = ε * (g' * x * d)` and `d * g₁ * d⁻¹` are integral
  -- above `p` for suitable rational `γ`, `ε`.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  obtain ⟨ε, hε, hεd⟩ := exists_mul_mem_integralAbove p (g' * x * d) d
  set g₀ : Gf (P.E s) n := (stdSpace (P.E s) n).embFin γ * g with hg₀
  set g₁ : Gf (P.E s) n' := (stdSpace (P.E s) n').embFin ε * (g' * x * d) with hg₁
  set Ψ' : V.finitePart := k.ω (g₀, g₁ * y) Ψ with hΨ'
  have h_std : Ψ'.val ∈ standardData V δ := pairWeil_mem_standardData ha hb hΨ hγ (mul_mem hε hy)
  set η : WeylIndex n κ → ℂ := (stdSpace (P.E s) n).weightRep κ e γ ξ
  -- At `weightEmbedding ιₚ τ` the point `d` acts by a diagonal matrix, so the operator from the
  -- gauge at `1` to the gauge at `d⁻¹` is the jet matrix with its rows scaled by the weights.
  let A : Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ_[p] :=
    (∏ τ : NumberField.InfinitePlace (P.E s), (∏ b : n', u τ b) ^ ea τ) •
      (diagonal (fun i' : WeylIndex n' κ ↦ ∏ τ, ∏ h, ∏ j, ∏ t, u τ ((i' τ).val h j t)) *
        (schurJet κ (V.jetSeries c Ψ'.val)).map ιₚ)
  have hA (i' : WeylIndex n' κ) (i : WeylIndex n κ) : ‖A i' i‖ ≤ max B 0 :=
    le_max_of_le_left <| by
      simpa [A, diagonalWeight, Finset.prod_mul_distrib, mul_assoc]
        using h_bound Ψ'.val h_std i' i
  calc weylGauge κ ea (g' * 1) (k.jetMap (k.ω (g, g') (k.ω (1, x * d * y) Ψ)) ξ)
    _ = weylGauge κ ea ((stdSpace (P.E s) n').embFin ε * g') (k.jetMap Ψ' η) := by
      rw [← weylGauge_embFin (γ := ε), ← k.equivariant γ ε]
      simp [hΨ', hg₀, hg₁, k.omega_omega, mul_assoc, η]
    _ = weylGauge κ ea d⁻¹ (k.jetMap Ψ' η) := by
      rw [← weylGauge_mul_of_mem_integralAbove (hk := div_mem hx hεd)]
      simp [hg₁, ← mul_assoc, div_eq_mul_inv]
    _ = ‖A *ᵥ ιₚ ∘ η‖ := by
      simp [A, V, k, thetaKernel, ιₚ.map_mulVec, weylGauge, comp_def, weylRep, hu, Units.smul_def,
        schur_diagonal_eq_prod]
    _ ≤ max B 0 * ‖ιₚ ∘ η‖ := norm_mulVec_le_of_nonneg (le_max_right B 0) hA _
    _ = max B 0 * weylGauge κ e 1 η := by simp [weylGauge, weylRep]
    _ = max B 0 * weylGauge κ e (g * 1) ξ := by
      rw [← weylGauge_embFin (g := g * 1) (γ := γ), ← weylGauge_mul_of_mem_integralAbove (hk := hγ),
        one_mul, mul_one]

/-- Take the theta kernel (`New.thetaKernel`) of scale `c * P.jetScale s`, at any level `K`, of the
standard definite spaces of ranks `n`, `n'` over the CM field `P.E s`, with characters `a`, `b` of
exponents `ea`, `eb` and weight `(κ, e)` (`IsLiftWeight`). Here `P.jetScale s` is the scale at
which Taylor series of theta functions are taken and `P.d` is the prime with `P.K = ℚ(√(-P.d))`.
For an integer `δ ≠ 0` of `P.K`, a standard datum `Φ` for `δ` is a combination, with coefficients
integral under `ιₚ`, of translates of the integral vacuum by the vectors that `δ` makes integral
above `p`. Such a `Φ` lies in `raises 1 1` of `(‖ιₚ c‖ / ‖ιₚ (star δ * P.d)‖) ^ L`, where
`L = boxes κ (card n')` counts the boxes in columns of height below `card n'`: for all finite points
`g`, `h`, its kernel translated by `(g, h)` multiplies the `p`-adic gauge (`New.weylGauge`) from
`g` to `h` by at most this factor. -/
lemma mem_raises_of_standardData {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0)
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) :
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
        ((‖ιₚ c‖ / ‖ιₚ (star (δ : ℂ) * P.d)‖) ^ boxes κ (card n')) := by
  -- Apply `omega_mem_raises_of_schurJet_le` with `x = d = y = 1`; the entrywise bound is
  -- `norm_jet_jetSeries_le_pow`.
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le hΦ (one_mem _) (one_mem _) (u := 1) (by simp)
    fun f hf i' i ↦ ?_
  -- The entries of the Schur matrix are homogeneous polynomials with integral coefficients.
  let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
    schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
  have h_map : Q.map embValRing.subtype =
      schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
    simp [Q, map_schur hκ.1]
  have hQ : Q.IsHomogeneous (boxes κ (card n')) :=
    .of_map embValRing.subtype_injective (by simpa only [h_map] using isHomogeneous_schur hκ.1 i' i)
  have h_entry (F : MvPowerSeries (P.Φ s × n' × n) ℂ) :
      schurJet κ F i' i = jet ℂ (Q.map embValRing.subtype) F := by simp [h_map, schurJet]
  rw [h_entry, diagonalWeight_one, one_mul]
  simpa only [map_div₀, norm_div] using norm_jet_jetSeries_le_pow hδ hf c hQ

/-- At the identity, the Schur jet estimate gives the kernel gauge with the exact factorial loss. -/
lemma mem_raises_predictedDivisibility_factorialLoss {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp : chiK P.d p ≠ 1) (hc : ‖ιₚ c‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        directionJetFactorialLoss p (card (P.Φ s)) N (boxes κ N)) : ℝ)) := by
  -- Apply the Schur entry bound with every column retained and no charges.
  intro N
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le hΦ (one_mem _) (one_mem _) (d := 1) (u := 1) (by simp)
    fun f hf i' i ↦ ?_
  simpa [N, diagonalWeight_one, eraseHeightOne_empty, fillingCharge_zero] using
    norm_schurJet_jetSeries_le_of_charges_factorialLoss hp hκ.1 hf hc ∅ 0 (by simp [IsChargeExponent]) i' i

/-- One lift at a prime `p` that is not split in `P.K = ℚ(√(-P.d))`. Take the theta kernel
(`New.thetaKernel`) of weight `(κ, e)` and scale `c * P.jetScale s`, with `c` integral at `p`, at
any level `K`. A standard datum `Φ` for `δ = 1` multiplies the `p`-adic gauge by at most
`p ^ (-(D - f * N ^ 3 * (1 + log_p (max L 1))))`, in the sense of `New.Kernel.raises`. Here
`f = card (P.Φ s)` is the number of infinite places, `N = card n'` and `L` is the number of boxes of
`κ` in columns of height below `N`.

The term `D` is `New.predictedDivisibility`. -/
lemma mem_raises_predictedDivisibility {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp : chiK P.d p ≠ 1) (hc : ‖ιₚ c‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ)) := by
  intro N
  have hExact := mem_raises_predictedDivisibility_factorialLoss
    (K := K) (ha := ha) (hb := hb) (hκ := hκ) hp hc hΦ
  have hBound : (p : ℝ) ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
      directionJetFactorialLoss p (card (P.Φ s)) N (boxes κ N))) ≤
      p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ)))) := by
    apply Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out)
    linarith [directionJetFactorialLoss_le p (card (P.Φ s)) N (boxes κ N)]
  simpa only [one_smul] using
    (thetaKernel hκ (c * P.jetScale s) ha hb K).smul_mem_raises (z := 1) hExact
      (by simpa only [map_one, norm_one, one_mul] using hBound)

/-- Take the theta kernel (`New.thetaKernel`) of weight `(κ, e)`, with `κ` giving the column numbers
of the diagrams, and of scale `c * P.jetScale s`, where `P.jetScale s` is the scale of Taylor series
of theta functions and `‖ιₚ c‖ ≤ 1` for the chosen embedding `ιₚ : ℂ →+* ℂ_[p]`. Let `f` be a datum
such that `d • f` is standard for the natural number `N ≠ 0`. If `d * (N * P.d) ^ L` divides `M`,
where `L` is the number of boxes of `κ` in columns of height below `card n'`, then `M • f` does not
increase the `p`-adic gauge `New.weylGauge` (`New.Kernel.raises` with bound `1`). -/
lemma smul_mem_raises_of_dvd {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e} {N d M : ℕ} [NeZero N]
    (f : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N)
    (hc : ‖ιₚ c‖ ≤ 1) (hM_dvd : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises (p := p) 1 1 1 := by
  -- Write `M = d * (N * P.d) ^ boxes * q`. The datum `d • f` is standard for `N`, so it raises
  -- gauges by at most `(‖ιₚ c‖ / ‖ιₚ (N * P.d)‖) ^ boxes`; `(N * P.d) ^ boxes` cancels the divisor.
  obtain ⟨q, rfl⟩ := hM_dvd
  rw [mul_rotate, Nat.cast_mul, mul_smul]
  refine smul_mem_raises _ (mem_raises_of_standardData NeZero.out hf) ?_
  -- After `‖ιₚ c‖ ≤ 1`, what remains is `‖ιₚ q‖ ≤ 1` for a natural number `q`.
  grw [hc]
  simpa [mul_pow, field, NeZero.ne] using norm_natCast_le_one ℂ_[p] q

end New.Parameters

end OneLift
