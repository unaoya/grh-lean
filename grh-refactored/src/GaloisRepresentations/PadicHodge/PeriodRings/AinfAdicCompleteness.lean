module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import GaloisRepresentations.PadicHodge.PeriodRings.AxTheorem
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfIteratedTheta

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace PadicHodge.Period.Ainf
end PadicHodge.Period.Ainf
namespace PadicHodge.Period.OFlat
end PadicHodge.Period.OFlat
namespace PadicHodge.Period.Witt
end PadicHodge.Period.Witt

@[expose] public section

noncomputable section

namespace PadicHodge.Period
open NumberFields.Period

section ThetaKernel

open WittVector IsLocalRing MulSemiringAction Variety ZMod Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

open Ideal Period.Witt Function RingHom PadicComplex Pi OFlat NeZero Fact SModEq IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

variable {c a δ y : Ainf}

open Ainf Multiplicative

variable {t g}

/-! ### Primes and adic completeness of `A_inf` -/

/-- `p` is a prime element of `A_inf`, because `A_inf / p = O^♭` is a domain. -/
lemma Ainf.prime_p : Prime (p : Ainf) := by
  -- `p ∣ x` means that the constant coefficient of `x` in the domain `O^♭` is zero
  refine ⟨p_nonzero p OFlat, fun h_unit ↦ ?_,
    fun x y h_dvd ↦ by simpa [p_dvd_iff, -constantCoeff_apply] using h_dvd⟩
  -- `p` does not divide `1`, whose constant coefficient is not zero
  simpa [p_dvd_iff] using isUnit_iff_dvd_one.mp h_unit

/-- If `p` does not divide `δ`, every non-unit of `A_inf` lies in the radical of `(p, δ)`. -/
lemma Ainf.mem_radical_of_not_isUnit (h : ¬IsUnit a) (hδ : ¬↑p ∣ δ) :
    a ∈ radical (span {↑p, δ}) := by
  -- The constant coefficient `a₀` of `a` is a non-unit of `O^♭` and that of `δ` is not zero, so
  -- `δ₀ ∣ a₀ ^ n` for some `n`, which says `a ^ n ∈ (p, δ)`.
  have h_a0 : ¬IsUnit (constantCoeff a) := mt isUnit_iff_isUnit_constantCoeff.mpr h
  have h_δ0 : constantCoeff δ ≠ 0 := mt p_dvd_iff.mpr hδ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, constantCoeff δ ∣ constantCoeff a ^ n := OFlat.exists_dvd_pow h_a0 h_δ0
  exact ⟨n, by rwa [mem_span_pair_iff, map_pow]⟩

/-- For every `n : ℕ` and `x ∈ A_inf` the equation `φ c - ξ ^ n * c = x` has a solution `c ∈ A_inf`,
by the Artin–Schreier–Witt equations over the absolutely integrally closed ring `O^♭`. -/
lemma Ainf.exists_frobEnd_sub_xi_pow_mul_eq (n : ℕ) (x : Ainf) :
    ∃ c : Ainf, frobEnd c - xi ^ n * c = x := by
  have h_aic : IsAbsIntegrallyClosed OFlat := OFlat.isAbsIntegrallyClosed
  simpa only [frobEnd_eq_frobenius] using artin_schreier_witt (xi ^ n) x

/-- Let a, c be non-units of A_inf and δ, y ∈ A_inf with δ not divisible by p. If for every m
there is x with y − δx ∈ (a, c)^m, then δ divides y. -/
lemma dvd_of_forall_exists_sub_mem_span_pow (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬↑p ∣ δ)
    (h_approx : ∀ m : ℕ, ∃ x : Ainf, y - δ * x ∈ span {a, c} ^ m) :
    δ ∣ y := by
  -- Apply `dvd_of_mem_of_constantCoeff_dvd` to the ideal `I = ⋂ m, (p ^ m, δ)`, which contains `δ`.
  refine dvd_of_mem_of_constantCoeff_dvd (I := ⨅ m : ℕ, span {↑(p ^ m), δ}) (by aesop) ?_ ?_ y
    (mem_iInf.mpr fun m ↦ ?_)
  · -- `p * x ∈ I → x ∈ I`, since `p` is a prime that does not divide `δ`; membership of `x` in
    -- `(p ^ m, δ)` is written `∃ b, δ ∣ x + b * p ^ m`
    simp only [mem_iInf, mem_span_insert', mem_span_singleton, Nat.cast_pow]
    intro x hx m
    obtain ⟨b, hb⟩ : ∃ b : Ainf, δ ∣ ↑p * x + b * ↑p ^ (m + 1) := hx (m + 1)
    have h_eq : ↑p * x + b * ↑p ^ (m + 1) = ↑p * (x + b * ↑p ^ m) := by ring
    rw [h_eq] at hb
    exact ⟨b, (prime_p.left_dvd_or_dvd_right_of_dvd_mul hb).resolve_left hδ⟩
  · -- `I ⊆ (p, δ)`: take `m = 1`
    intro x hx
    simpa [mem_span_pair_iff] using mem_iInf.mp hx 1
  · -- `y ∈ (p ^ m, δ)`: the non-units `a`, `c` lie in the radical of `(p, δ)`, which is contained
    -- in the radical of `(p ^ m, δ)`; so a power of `(a, c)` lies in `(p ^ m, δ)`
    have hp_mem_rad : (p : Ainf) ∈ radical (span {↑(p ^ m), δ}) :=
      mem_radical_iff.mpr ⟨m, subset_span (by simp)⟩
    have hδ_mem_rad : δ ∈ radical (span {↑(p ^ m), δ}) :=
      mem_radical_iff.mpr ⟨1, subset_span (by simp)⟩
    have h_rad : radical (span {↑p, δ}) ≤ radical (span {↑(p ^ m), δ}) :=
      radical_le_radical_iff.mpr (span_le.mpr (pair_subset hp_mem_rad hδ_mem_rad))
    have h_ac : span {a, c} ≤ radical (span {↑(p ^ m), δ}) := span_le.mpr <| pair_subset
      (h_rad (mem_radical_of_not_isUnit ha hδ)) (h_rad (mem_radical_of_not_isUnit hc hδ))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, span {a, c} ^ N ≤ span {↑(p ^ m), δ} :=
      exists_pow_le_of_le_radical_of_fg h_ac (Submodule.fg_span (by simp))
    obtain ⟨x, hx⟩ := h_approx N
    have h_δx : δ * x ∈ span {↑(p ^ m), δ} := mul_mem_right x _ (subset_span (by simp))
    exact (Submodule.sub_mem_iff_left _ h_δx).mp (hN hx)

/-- For a non-unit `a`, the map `(x j) ↦ (x j - a * x (j + 1))` on sequences in `A_inf` is onto. -/
lemma Ainf.shiftDiff_surjective (h : ¬IsUnit a) : Surjective (shiftDiff Ainf a) := by
  -- View sequences in `Ainf` as Witt vectors over `ℕ → OFlat` and apply
  -- `Witt.exists_map_sub_mul_map_eq` with the identity and the shift: modulo `p` the equation is
  -- the one solved in `OFlat.shiftDiff_surjective_of_not_isUnit`.
  intro b
  have h_perfect : PerfectRing (ℕ → OFlat) p := ⟨(bijective_frobenius _ p).comp_left⟩
  let shift : (ℕ → OFlat) →+* (ℕ → OFlat) := .pi fun n ↦ evalRingHom _ (n + 1)
  have h_mod_p : Surjective (shiftDiff OFlat (constantCoeff a)) :=
    OFlat.shiftDiff_surjective_of_not_isUnit (mt isUnit_iff_isUnit_constantCoeff.mpr h)
  -- the Witt vector over `ℕ → O^♭` whose `i`-th coordinate is `n ↦ (b n).coeff i`
  let B : WittVector p (ℕ → OFlat) := ⟨fun i n ↦ (b n).coeff i⟩
  obtain ⟨y, hy⟩ := exists_map_sub_mul_map_eq (a := B) 1 shift
    (algebraMap Ainf (WittVector p (ℕ → OFlat)) a) h_mod_p
  -- the components of the solution `y` form the required sequence
  refine ⟨fun n ↦ y.map (evalRingHom _ n), funext fun n ↦ ?_⟩
  -- the `n`-th component of `hy` is the `n`-th equation `y n - a * y (n + 1) = b n`; the two sides
  -- agree only after unfolding `WittVector.map` coordinatewise, hence `using!`
  simpa [B] using! congrArg (WittVector.map (evalRingHom _ n)) hy

/-- `ξ` is a prime element of `A_inf`: it generates the kernel of `θ`, whose target `O_C` is a
domain. -/
lemma Ainf.prime_xi : Prime xi := by
  refine ⟨fun h_zero ↦ not_p_dvd_xi (by simp [h_zero]),
    fun h_unit ↦ (h_unit.map theta).ne_zero theta_xi, fun x y h_dvd ↦ ?_⟩
  · rw [← theta_eq_zero_iff_xi_dvd, map_mul, mul_eq_zero] at h_dvd
    rwa [← theta_eq_zero_iff_xi_dvd, ← theta_eq_zero_iff_xi_dvd]

/-- Each `g ∈ G_p` commutes with `φ` and `θ`, so `τ` divides every conjugate `g' • τ` by
`tau_dvd_of_theta_frobEnd`; hence `g • τ` is associated to `τ`. -/
lemma associated_smul_tau : Associated (g • tau) tau := by
  refine associated_smul_of_dvd g fun g' ↦ tau_dvd_of_theta_frobEnd fun j ↦ ?_
  rw [← Commute.iterate_right (smul_frobEnd g'), theta_smul, iterate_succ_apply, frobEnd_tau,
    theta_iterate_frobEnd_mu, smul_zero]

/-- Every `m = (n, g)` in `FrobGal = ℕ × G_p`, acting as φⁿ g, maps `ξ` into the ideal `(p, ξ)`. -/
lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := by
  -- For `m = (n, g)`: `ξ` divides `g • ξ` as `θ` commutes with `G_p`, and `m • ξ = φ ^ n (g • ξ)`,
  -- whose constant coefficient is a power of that of `g • ξ`.
  obtain ⟨n, g⟩ := m
  have h_xi_dvd : xi ∣ g • xi := by rw [← theta_eq_zero_iff_xi_dvd, theta_smul, theta_xi, smul_zero]
  have h_act : (n, g) • xi = frobEnd^[n.toAdd] (g • xi) := FrobGal.smul_def n.toAdd g xi
  rw [mem_span_pair_iff, h_act, constantCoeff_iterate_frobEnd]
  exact dvd_pow (map_dvd constantCoeff h_xi_dvd) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- If a and c are non-units of A_inf, then A_inf is complete and separated for the adic
topology of the ideal (a, c). -/
lemma Ainf.isAdicComplete_span_pair (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (span {a, c}) Ainf := by
  -- Limits exist because `shiftDiff` is onto for both generators.
  refine { isPrecomplete_of_shiftDiff_surjective
    (shiftDiff_surjective ha) (shiftDiff_surjective hc) with haus' := fun x hx ↦ ?_ }
  -- Separation: write a nonzero `x` in all powers of `(a, c)` as `p ^ n * y` with `p ∤ y`.
  by_contra hx₀
  obtain ⟨n, y, hy, rfl⟩ : ∃ (n : ℕ) (y : Ainf), y.coeff 0 ≠ 0 ∧ x = ↑p ^ n * y :=
    exists_eq_pow_p_mul x hx₀
  have hy_p : ¬↑p ∣ y := by rwa [p_dvd_iff]
  have hδ : ¬↑p ∣ xi * y := prime_p.not_dvd_mul not_p_dvd_xi hy_p
  -- `0` approximates `x` to every order, so any `δ` with `p ∤ δ` divides `x`; take `δ = ξ * y`
  have h_mem (m : ℕ) : ↑p ^ n * y - xi * y * 0 ∈ span {a, c} ^ m := by simpa [zero] using hx m
  have h_dvd : xi * y ∣ ↑p ^ n * y := dvd_of_forall_exists_sub_mem_span_pow ha hc hδ fun m ↦
    ⟨0, h_mem m⟩
  -- cancelling `y` gives `ξ ∣ p ^ n`, that is `θ (p ^ n) = 0`, which is false
  have h_xi : xi ∣ ↑p ^ n := (mul_dvd_mul_iff_right (right_ne_zero_of_mul hx₀)).mp h_dvd
  have h_theta : theta (↑p ^ n) = 0 := theta_eq_zero_iff_xi_dvd.mpr h_xi
  exact pow_ne_zero n (NeZero.ne (p : OC)) (by simpa using h_theta)

lemma Ainf.isAdicComplete_span_singleton (h : ¬IsUnit a) : IsAdicComplete (span {a}) Ainf := by
  simpa using isAdicComplete_span_pair h h

/-- `A_inf` is complete and separated for the `(p, ξ)`-adic topology. -/
instance : IsAdicComplete (span {↑p, xi}) Ainf :=
  Ainf.isAdicComplete_span_pair prime_p.not_isUnit prime_xi.not_isUnit

end ThetaKernel

end PadicHodge.Period

end
