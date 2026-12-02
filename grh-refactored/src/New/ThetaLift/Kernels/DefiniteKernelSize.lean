module

public import New.ThetaFunction.IntegralVacuum
public import New.ThetaLift.Kernels.DefiniteKernelScale
public import New.JetEstimates.Size
public import New.ThetaLift.Kernels.SchurJetGauge

/-!
# Integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. It bounds their finite-place valuations and the conjugates of homogeneous
polynomial inputs on polydiscs, using the normalization in
`New.ThetaLift.Kernels.DefiniteKernelScale`.

## Main definitions and results

* `New.Rows.IsModKernelScale`, `New.Rows.modKernelScale_spec`: after one
  normalising constant, kernels with `p`-integral input are `p`-integral and, under bounds on the
  sizes of the input, their conjugates are bounded.

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
-/

@[expose] public section

noncomputable section

namespace New.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- Clearing the denominator `δ` and evaluating at integral points gives a normalized theta
kernel of norm at most one at `p`. -/
lemma norm_modKernelScaleAt_mul_modKernelStdSpace_le_one {P : Parameters} {s δ d : ℕ}
    (hδ : δ ≠ 0)
    {a b : AutChar (P.E s)} {ea eb : InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {𝔪 : Modulus (P.E s)}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace (P.E s) × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * δ) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf (P.E s) L} {h : Gf (P.E s) N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScaleAt P s δ d L N * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by
  -- Once its denominator `δ ^ denomExp` is cleared, the datum is standard at `p`, and the action
  -- of `g`, `h` keeps it so. The normalised kernel is a jet of its Taylor series.
  obtain ⟨Q₀, hQ₀ : Q₀.map embValRing.subtype = Q⟩ := hQ_int
  let denomExp : ℕ := 2 * Core.numInfPlaces (P.E s) * card (N × L)
  let V : Space (P.E s) (N × L) (homSigns 1 1) := (stdSpace (P.E s) L).hom (stdSpace (P.E s) N)
  let f : 𝒮 V := ((δ ^ denomExp : ℕ) : ℂ) • P.vacuumScale s ^ card (N × L) •
    (vacuumDatum (stdSpace (P.E s) L) (stdSpace (P.E s) N) 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) L) (stdSpace (P.E s) N) a b ((1, g), 1, h)
  have h_std : f ∈ standardData V δ := smul_vacuumDatum_mem_standardData hq hΨ hp
  -- Since `f` is standard of level `δ`, the scale of its series is `star δ * P.d * jetScale`.
  have jet_eq : jet ℂ Q (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) (ω f)) =
      modKernelScaleAt P s δ d L N * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h := by
    simp only [f, ω, V, smul_smul, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScaleAt, denomExp]
  rw [← jet_eq, ← hQ₀]
  exact norm_jet_jetSeries_le_one (by exact_mod_cast hδ) (pairWeil_mem_standardData ha hb h_std hg hh) _

/-- Let the automorphic characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite
places and residue characters `ψ`, `ψ'`, let `𝔪` contain `q * D.M ^ 2`, let the values of `Ψ` be
integral at all primes coprime to `q`, and let `Q` be homogeneous of degree `d`. Let `p` be a prime
coprime to `q`; the instance `PadicPlace p` chooses an embedding `ιₚ : ℂ → ℂ_p`, with valuation ring
`embValRing ⊆ ℂ`. If the finite adelic points `g`, `h` are integral above `p` and `Q` has
coefficients in `embValRing`, then the kernel times `modKernelScale L N D d` has `p`-adic norm at
most `1`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le_one {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by
  simpa only [modKernelScale_eq_modKernelScaleAt] using
    (norm_modKernelScaleAt_mul_modKernelStdSpace_le_one (P := P) (s := D.towerExp)
      (pow_ne_zero _ (NeZero.ne D.M)) ha hb hq hΨ hQ hp hg hh hQ_int)

/-- Growth of a homogeneous polynomial `Q` of degree `d` under an automorphism `σ` of `ℂ`: a bound
`B` for `‖σ (Q z)‖` on the polydisc `‖σ (z i)‖ ≤ ρ` gives the bound `B * t ^ d` on the polydisc
`‖σ (z i)‖ ≤ t * ρ`. -/
lemma norm_map_eval_le_of_isHomogeneous {ι : Type*} {Q : MvPolynomial ι ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {ρ B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) {t : ℝ} (ht : 0 < t)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖σ (z i)‖ ≤ t * ρ) :
    ‖σ (Q.eval z)‖ ≤ B * t ^ d := by
  -- Scale `z` by `u = σ⁻¹ (t⁻¹)`: this divides `σ z` by `t` and `σ (Q z)` by `t ^ d`.
  let u : ℂ := σ.symm (t : ℂ)⁻¹
  have h_eval : Q.eval (fun i ↦ u * z i) = u ^ d * Q.eval z := by
    simpa [aeval_bind₁, aeval_eq_eval, -coe_aeval_eq_eval] using
      congrArg (aeval z) (isHomogeneous_iff_aeval_smul_X.1 hQ u (by simp [u, ht.ne']))
  have h_scaled : ‖σ (Q.eval fun i ↦ u * z i)‖ ≤ B :=
    hB _ fun i ↦ by simpa [u, abs_of_pos ht, inv_mul_le_iff₀ ht] using hz i
  rw [h_eval] at h_scaled
  simpa [u, abs_of_pos ht, inv_mul_le_iff₀ (pow_pos ht d), mul_comm B] using h_scaled

/-- Let `M = D.M` be the principal level of the data `D` and `d ≤ M`. For every automorphism `σ` of
`ℂ`, the number `‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω` times `2 * d + 2` is at most `(M ^ 4) ^ 2`. Here `P.d`
is the prime with `K = ℚ(√-P.d)`, and `Ω = P.bigOmega D.towerExp` is
`exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant of the field `D.E` (`γ` is Euler's
constant). -/
lemma norm_map_sq_div_bigOmega_mul_le {P : Parameters} {D : Data P} {d : ℕ} (hd : d ≤ D.M)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2) ≤ (D.M ^ 4) ^ 2 := by
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  -- `σ` fixes the natural numbers, and the claim follows from the sizes of the logarithms.
  grw [show ‖σ (D.M ^ 2 * P.d)‖ = D.M ^ 2 * P.d by simp, hd]
  exact D.le_of_hasLogBound

/-- A radius controlling the quadratic jet scale at degree `d`. -/
def IsKernelPolydiscRadius (P : Parameters) (s δ d : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ((δ : ℝ) * P.d) ^ 2 / P.bigOmega s * (2 * d + 2) ≤ ρ ^ 2

/-- A homogeneous polynomial bounded on a polydisc has exponential growth on the quadratic
balls determined by the jet scale and its degree. -/
lemma hasConjugateGrowth_of_polydisc {P : Parameters} {s δ d : ℕ} {ι : Type*}
    [Fintype ι] {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ)
    {ρ B : ℝ} (hρ : IsKernelPolydiscRadius P s δ d ρ)
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) :
    HasConjugateGrowth σ Q (‖σ ((δ : ℂ) * P.d)‖ ^ 2 / P.bigOmega s) d 0 B := by
  -- The hypothesis on `z` puts `σ z` in the polydisc of radius `exp R * M ^ 4`.
  intro z R hz
  have hΩ : 0 < P.bigOmega s := bigOmega_pos
  have coord_le (i : ι) : ‖σ (z i)‖ ^ 2 ≤ (exp R * ρ) ^ 2 := calc
    _ ≤ ∑ j, ‖σ (z j)‖ ^ 2 := single_le_sum (f := fun j ↦ ‖σ (z j)‖ ^ 2) (by simp) (mem_univ i)
    _ ≤ R * (‖σ ((δ : ℂ) * P.d)‖ ^ 2 / P.bigOmega s * (2 * d + 2)) := by rwa [mul_comm R]
    _ ≤ (exp R * ρ) ^ 2 := by
      rw [mul_pow]
      gcongr
      · nlinarith [add_one_le_exp R]
      · simpa using hρ.2
  rw [zero_add, exp_nat_mul]
  exact norm_map_eval_le_of_isHomogeneous hQ σ hB (exp_pos R)
    fun i ↦ le_of_sq_le_sq (coord_le i) (mul_nonneg (exp_nonneg _) hρ.1.le)

/-- The constants in the bound for the conjugates of the theta kernel are at most `exp D.x₁`. The
data `D` for the parameters `P` fix a cut-off `D.x₁` (a large integer), a rank `D.r` (a power of
`3`), a level `D.M` and a CM field `D.E = P.E s` with `s = D.towerExp`, generated over
`K = ℚ(√-P.d)` by a root of unity of order `P.q₁ s`; `P.Φ s` is the set of its infinite places, and
`P.constantBound` bounds the constants that depend on `P` only. Let `L`, `N` have at most
`D.gap = 2 * D.r ^ 8` elements, let `d ≤ D.M`, and let the ideal `𝔪` of `𝓞 D.E` contain `D.M ^ 2`.
The three factors are the cleared denominator, the number of matrices over
`𝔪.ResidueRing = 𝓞 D.E / 𝔪`, and the exponential in `Parameters.jetSizeBound`. -/
lemma M_pow_mul_card_mul_exp_le {P : Parameters} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.vacuumConjugateExponent D.towerExp (card (N × L)) +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp D.x₁ := by
  let k : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let e : ℝ := P.vacuumConjugateExponent D.towerExp (card (N × L)) +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_card : (card (N × L → 𝔪.ResidueRing) : ℝ) ≤ (D.M ^ 2) ^ k := by
    rw [card_fun, card_eq_nat_card (α := 𝔪.ResidueRing), pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (𝔪.card_residueRing_le h𝔪 one_le) _
  have h_pow : ((D.M : ℝ) ^ 2) ^ k = exp (k * (2 * log D.M)) := by
    simp [exp_nat_mul, two_mul, sq, exp_add, exp_log, NeZero.pos]
  -- Insert the three size bounds; the rest is a comparison of logarithmic sizes.
  have h_log : k * (2 * log D.M) + k * (2 * log D.M) + e ≤ D.x₁ := by
    simp only [k, e, vacuumConjugateExponent, card_prod]
    norm_cast
    grw [le_abs_self P.constantBound, hd, hL, hN]
    exact D.le_of_hasLogBound
  grw [h_card, h_pow, ← exp_add, ← exp_add, h_log]

/-- The conjugate norm of the normalized theta kernel is bounded by the actual denominator,
residue matrix count and vacuum and polynomial factors. -/
lemma norm_map_modKernelScaleAt_mul_modKernelStdSpace_le {P : Parameters} {s δ d : ℕ}
    {a b : AutChar (P.E s)} {ea eb : P.Φ s → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {𝔪 : Modulus (P.E s)}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (P.Φ s × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {ρ B : ℝ} (hρ : IsKernelPolydiscRadius P s δ d ρ)
    (hB : ∀ z : P.Φ s × N × L → ℂ, (∀ i, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    ‖σ (modKernelScaleAt P s δ d L N * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      (δ : ℝ) ^ (2 * Core.numInfPlaces (P.E s) * card (N × L)) *
        card (N × L → 𝔪.ResidueRing) *
        exp (P.vacuumConjugateExponent s (card (N × L)) +
          card (P.Φ s × N × L) * log (2 * d + 2)) * A * B := by
  let denomExp : ℕ := 2 * Core.numInfPlaces (P.E s) * card (N × L)
  let V : Space (P.E s) (N × L) (homSigns 1 1) := (stdSpace (P.E s) L).hom (stdSpace (P.E s) N)
  let f₀ : 𝒮 V := P.vacuumScale s ^ card (N × L) • (vacuumDatum _ _ 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) L) (stdSpace (P.E s) N) a b ((1, g), 1, h)
  let J : ℂ := jet ℂ Q (V.jetSeries ((δ : ℂ) * P.d * P.jetScale s) (ω f₀))
  have jet_eq : modKernelScaleAt P s δ d L N * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h =
      (δ : ℂ) ^ denomExp * J := by
    simp only [J, V, ω, f₀, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScaleAt, denomExp, mul_assoc]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (fun _ ↦ by simpa using hρ.1.le))
  -- The coefficients of `f₀` have total size at most `card (N × L → 𝔪.ResidueRing) * A`; the free
  -- exponent is taken to be `0`, and `ha`, `hb` enter as instance arguments.
  let e : ℝ := P.vacuumConjugateExponent s (card (N × L)) +
    card (P.Φ s × N × L) * log (2 * d + 2)
  have h_jet : ‖σ J‖ ≤ card (N × L → 𝔪.ResidueRing) * A * exp e * B := by
    simpa only [jetSizeBound, add_zero] using P.norm_jet_le_of_isVacuumCombination
      (isVacuumCombination_vacuumDatum A hA) g h le_rfl
      (hasConjugateGrowth_of_polydisc hQ σ hρ hB)
  calc _ = (δ : ℝ) ^ denomExp * ‖σ J‖ := by simp [jet_eq]
    _ ≤ (δ : ℝ) ^ denomExp * (card (N × L → 𝔪.ResidueRing) * A * exp e * B) := by gcongr
    _ = (δ : ℝ) ^ denomExp * card (N × L → 𝔪.ResidueRing) * exp e * A * B := by ring

/-- Let `L`, `N` have at most `D.gap = 2 * D.r ^ 8` elements and let `d ≤ D.M`. Let the automorphic
characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite places and residue
characters `ψ`, `ψ'` (`HasWeight`), and let `𝔪` contain `D.M ^ 2`. Let all conjugates of the values
of `Ψ` have norm at most the integer `A`, and let `Q` be homogeneous of degree `d` with
`‖σ (Q z)‖ ≤ B` whenever all `‖σ (z i)‖ ≤ D.M ^ 4`. Then the `σ`-conjugate of
`modKernelScale L N D d` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      exp D.x₁ * A * B := by
  rw [modKernelScale_eq_modKernelScaleAt]
  have hρ : IsKernelPolydiscRadius P D.towerExp (D.M ^ 2) d (D.M ^ 4) :=
    ⟨pow_pos (by exact_mod_cast NeZero.pos D.M) _, by simpa using norm_map_sq_div_bigOmega_mul_le hd σ⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  calc
    _ ≤ ((D.M ^ 2 : ℕ) : ℝ) ^ (2 * Core.numInfPlaces D.E * card (N × L)) *
        card (N × L → 𝔪.ResidueRing) *
        exp (P.vacuumConjugateExponent D.towerExp (card (N × L)) +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) * A * B :=
      norm_map_modKernelScaleAt_mul_modKernelStdSpace_le ha hb hA hQ σ hρ hB g h
    _ ≤ _ := by
      push_cast
      grw [M_pow_mul_card_mul_exp_le hL hN hd h𝔪]

/-- The scale built from the denominator, vacuum constant and jet scale is nonzero,
gives integral values at finite places, and bounds all conjugates by the residue and jet factors. -/
theorem modKernelScale_spec_of_modulus
    {P : Parameters} {s δ ell : ℕ} (hδ : δ ≠ 0)
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {a b : AutChar (P.E s)} {ea eb : P.Φ s → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (𝔪 : Modulus (P.E s)) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (P.Φ s × N × L) ℂ) (hQ : Q.IsHomogeneous ell) :
    let C := modKernelScaleAt P s δ ell L N
    let K₀ (g : Gf (P.E s) L) (h : Gf (P.E s) N) :=
      modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h
    C ≠ 0 ∧
      (∀ (q p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((q * δ : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal → p.Coprime q →
        (∀ x, Ψ x ∈ Seesaw.integralAway q) →
        ∀ g ∈ integralAbove L p, ∀ h ∈ integralAbove N p,
          Q ∈ (MvPolynomial.map embValRing.subtype).range →
          ‖ιₚ (C * K₀ g h)‖ ≤ 1) ∧
      (∀ (_ : (δ : 𝓞 (P.E s)) ∈ 𝔪.ideal) (ρ : ℝ),
        IsKernelPolydiscRadius P s δ ell ρ →
        ∀ (σ : ℂ ≃+* ℂ) (A : ℕ) (B : ℝ),
          (∀ (σ' : ℂ ≃+* ℂ) x, ‖σ' (Ψ x)‖ ≤ A) →
          (∀ z, (∀ i, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) →
        ∀ g h, ‖σ (C * K₀ g h)‖ ≤
          (δ : ℝ) ^ (2 * Core.numInfPlaces (P.E s) * Fintype.card (N × L)) *
          Fintype.card (N × L → 𝔪.ResidueRing) *
          Real.exp (P.vacuumConjugateExponent s (Fintype.card (N × L)) +
            Fintype.card (P.Φ s × N × L) * Real.log (2 * ell + 2)) * A * B) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [modKernelScaleAt, hδ, NeZero.ne]
  · intro q p hpFact hPlace hq hp hΨ g hg h hh hQ_int
    exact norm_modKernelScaleAt_mul_modKernelStdSpace_le_one hδ ha hb hq hΨ hQ hp hg hh hQ_int
  · intro _ ρ hρ σ A B hA hB g h
    exact norm_map_modKernelScaleAt_mul_modKernelStdSpace_le ha hb hA hQ σ hρ hB g h

/-- The scale `c = modKernelScale L N D d` is nonzero and satisfies both estimates of
`IsModKernelScale` for the theta kernel `modKernelStdSpace` on the standard spaces `I_L`, `I_N`
over `D.E`, built from a function `Ψ` on matrices modulo `𝔪` and a homogeneous polynomial `Q`
of degree `d`. If `𝔪` contains `q * D.M ^ 2`, the
values of `Ψ` are integral away from `q`, and the points `g`, `h` and the coefficients of `Q` are
integral at a prime `p` coprime to `q`, then `c` times the kernel is integral at `p`. If `L`, `N`
have at most `D.gap` elements, `d ≤ D.M`, `𝔪` contains `D.M ^ 2`, `A` bounds the conjugates of the
values of `Ψ` and `B` bounds `σ ∘ Q` on the polydisc `‖σ (z i)‖ ≤ D.M ^ 4`, then the `σ`-conjugate
of `c` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma modKernelScale_spec (L N : Type) [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq N] {P : Parameters} (D : Data P) (d : ℕ) :
    (modKernelScale L N D d) ≠ 0 ∧ IsModKernelScale L N D d (modKernelScale L N D d) :=
  ⟨modKernelScale_ne_zero L N D d,
    norm_modKernelScale_mul_modKernelStdSpace_le_one, norm_modKernelScale_mul_modKernelStdSpace_le⟩

end New.Rows

end
