module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import GaloisRepresentations.PadicHodge.PeriodRings.AxTheorem
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel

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

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-- If `r` is nilpotent, then `shiftDiff R r` is bijective on sequences in `R`: it is `1` minus the
nilpotent operator `r • shift`. -/
lemma existsUnique_shiftDiff_eq_of_pow_eq_zero {R : Type} [CommRing R] {r : R} {N : ℕ}
    (hr : r ^ N = 0) (b : ℕ → R) :
    ∃! a : ℕ → R, shiftDiff R r a = b := by
  have h_nil : IsNilpotent (r • LinearMap.funLeft R R Nat.succ : Module.End R (ℕ → R)) :=
    ⟨N, by simp [smul_pow, hr]⟩
  -- `shiftDiff R r` is the unit `1 - r • shift` of `Module.End R (ℕ → R)`
  exact ((Module.End.isUnit_iff _).mp h_nil.isUnit_one_sub).existsUnique b

/-- If `t ∈ O^♭` is not a unit, then each coordinate `PreTilt.coeff k t` of `t` in `O_C / p` is
nilpotent. -/
lemma OFlat.exists_pow_coeff_eq_zero (h : ¬IsUnit t) (k : ℕ) :
    ∃ N : ℕ, PreTilt.coeff k t ^ N = 0 := by
  -- With `μ₀` the constant coefficient of `μ = ξ * τ`, some `t ^ N` is divisible by `μ₀ ^ p ^ k`,
  -- whose `k`-th coordinate is the zeroth one of `μ₀`, that is `θ μ` modulo `p`; and `θ ξ = 0`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, constantCoeff mu ^ p ^ k ∣ t ^ N :=
    exists_dvd_pow h (pow_ne_zero _ constantCoeff_mu_ne_zero)
  rw [← xi_mul_tau] at hN
  -- `theta_xi` in the unfolded form that the simplifier meets
  have h_xi : fontaineTheta OC p xi = 0 := theta_xi
  refine ⟨N, ?_⟩
  simpa [OFlat, ← iterate_frobenius, PreTilt.coeff_iterate_frobenius', h_xi,
    ← mk_fontaineTheta] using map_dvd (PreTilt.coeff k) hN

/-- If `t ∈ O^♭` is not a unit, then `O^♭` is `t`-adically separated. -/
lemma OFlat.isHausdorff_span_singleton_of_not_isUnit (h : ¬IsUnit t) :
    IsHausdorff (span {t}) OFlat := by
  -- An element `x` divisible by all powers of `t` has all coordinates zero, since each coordinate
  -- of `t` is nilpotent.
  choose N hN using exists_pow_coeff_eq_zero h
  refine ⟨fun x hx ↦ Perfection.ext fun k ↦ ?_⟩
  have h_coeff_dvd : PreTilt.coeff k (t ^ N k) ∣ PreTilt.coeff k (x - 0) :=
    map_dvd (PreTilt.coeff k) (smodEq_span_pow_iff_dvd.mp (hx (N k)))
  rw [map_pow, hN k, zero_dvd_iff, sub_zero] at h_coeff_dvd
  exact h_coeff_dvd.trans (map_zero (PreTilt.coeff k)).symm

/-- If `t ∈ O^♭` is not a unit, then the map `(x_j) ↦ (x_j - t x_{j+1})` on sequences in `O^♭` is
surjective. -/
lemma OFlat.shiftDiff_surjective_of_not_isUnit (h : ¬IsUnit t) :
    Surjective (shiftDiff OFlat t) := by
  -- Solve the equation in each coordinate, where `t` is nilpotent; by uniqueness the solutions
  -- are compatible under Frobenius, so they form a sequence in `O^♭`.
  intro b
  choose N hN using exists_pow_coeff_eq_zero h
  have h_exists (k : ℕ) : ∃! u : ℕ → ModP OC p,
      shiftDiff (ModP OC p) (PreTilt.coeff k t) u = fun n ↦ PreTilt.coeff k (b n) :=
    existsUnique_shiftDiff_eq_of_pow_eq_zero (hN k) _
  choose u hu h_unique using h_exists
  have h_frob (k : ℕ) : u (k + 1) ^ p = u k := by
    apply h_unique k
    -- raise the equation for `k + 1` to the power `p`
    simpa [funext_iff, shiftDiff, sub_pow_char, mul_pow] using congrArg (· ^ p) (hu (k + 1))
  -- for each `n`, the coordinates `u k n` form an element of the tilt
  let y : ℕ → OFlat := fun n ↦ ⟨fun k ↦ u k n, fun k ↦ congrFun (h_frob k) n⟩
  exact ⟨y, funext fun n ↦ Perfection.ext fun k ↦ congrFun (hu k) n⟩

lemma OFlat.isHausdorff_and_shiftDiff_surjective (h : ¬IsUnit t) :
    IsHausdorff (span {t}) OFlat ∧ Surjective (shiftDiff OFlat t) :=
  ⟨OFlat.isHausdorff_span_singleton_of_not_isUnit h, OFlat.shiftDiff_surjective_of_not_isUnit h⟩

/-- Let `a ∈ A_inf` be killed by `θ ∘ φ ^ j` for every `j`, write `x₀` for the constant coefficient
in `O^♭` of `x ∈ A_inf`, and let `μ₀ = a₀ * c` with `c ∈ O^♭`. Then `c ^ p ^ n` divides `μ₀` for
every `n`. -/
private lemma pow_pow_dvd_constantCoeff_mu_of_eq_mul (n : ℕ) (a : Ainf)
    (ha : ∀ j : ℕ, theta (frobEnd^[j] a) = 0) (c : OFlat)
    (h_eq : constantCoeff mu = constantCoeff a * c) : c ^ p ^ n ∣ constantCoeff mu := by
  -- Induction on `n`: `a = ξ * b`, and `φ b` satisfies the hypotheses with `c ^ p` in place of `c`.
  induction n generalizing a c with
  | zero => simp [h_eq]
  | succ n ih =>
    obtain ⟨b, rfl⟩ : xi ∣ a := theta_eq_zero_iff_xi_dvd.mp (ha 0)
    -- `θ (φ ^ (j + 1) ξ) = p ≠ 0`, so `θ (φ ^ (j + 1) b) = 0`
    have hb (j : ℕ) : theta (frobEnd^[j] (frobEnd b)) = 0 := by
      have h_prod : theta (frobEnd^[j + 1] xi) * theta (frobEnd^[j + 1] b) = 0 := by
        simpa [← RingHom.coe_pow] using ha (j + 1)
      rw [theta_iterate_frobEnd_xi, mul_eq_zero] at h_prod
      exact h_prod.resolve_left (NeZero.ne (p : OC))
    -- `μ = ξ * τ` gives `τ₀ = b₀ * c`; raise this to the power `p`, using `φ τ = μ`
    have h_tau : constantCoeff tau = constantCoeff b * c := by
      rw [← xi_mul_tau, map_mul, map_mul, mul_assoc] at h_eq
      exact mul_left_cancel₀ (mt p_dvd_iff.mpr not_p_dvd_xi) h_eq
    have h_eq' : constantCoeff mu = constantCoeff (frobEnd b) * c ^ p := by
      rw [← frobEnd_tau, constantCoeff_frobEnd, constantCoeff_frobEnd, h_tau, mul_pow]
    simpa [← pow_mul, ← pow_succ'] using ih (frobEnd b) hb (c ^ p) h_eq'

/-- If a ∈ A_inf satisfies θ(φ^j a) = 0 for all j ≥ 0, then μ divides a in A_inf. -/
lemma mu_dvd_of_theta_frobEnd {a : Ainf} (h_theta : ∀ j : ℕ, theta (frobEnd^[j] a) = 0) :
    mu ∣ a := by
  -- Let `I` be the ideal of all elements killed by every `θ ∘ φ ^ j`, and write `x₀` for the
  -- constant coefficient of `x`. By `dvd_of_mem_of_constantCoeff_dvd` it is enough to show
  -- `μ₀ ∣ x₀` for `x ∈ I`.
  let I : Ideal Ainf := ⨅ j : ℕ, ker (theta.comp (frobEnd ^ j))
  have h_mu : mu ∈ I := by
    simp [I, theta_iterate_frobEnd_mu]
  -- `I` is saturated for `p`, since `φ p = p` and `p ≠ 0` in `O_C` (`NeZero.ne p`).
  have h_sat : ∀ x : Ainf, (p : Ainf) * x ∈ I → x ∈ I := by simp [I, NeZero.ne p, iterate_fixed]
  have ha : a ∈ I := by simpa [I] using h_theta
  refine dvd_of_mem_of_constantCoeff_dvd h_mu h_sat (fun x hx ↦ ?_) a ha
  -- `O^♭` is a valuation ring, so if `μ₀ ∤ x₀` then `μ₀ = x₀ * c` with `c` a non-unit. Every power
  -- of `c` divides `μ₀`, and `O^♭` is `c`-adically separated, so `μ₀ = 0`, which is false.
  by_contra h_not_dvd
  obtain ⟨c, h_eq⟩ : constantCoeff x ∣ constantCoeff mu :=
    (ValuationRing.dvd_total (constantCoeff mu) (constantCoeff x)).resolve_left h_not_dvd
  have hc : ¬IsUnit c := fun hc ↦ h_not_dvd (by rw [h_eq, hc.mul_right_dvd])
  have hx_theta : ∀ j : ℕ, theta (frobEnd^[j] x) = 0 := by simpa [I] using hx
  have h_dvd (n : ℕ) : c ^ n ∣ constantCoeff mu :=
    (pow_dvd_pow c (n.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans
      (pow_pow_dvd_constantCoeff_mu_of_eq_mul n x hx_theta c h_eq)
  have h_smod (n : ℕ) : constantCoeff mu ≡ 0 [SMOD (span {c} ^ n • ⊤ : Ideal OFlat)] :=
    smodEq_span_pow_iff_dvd.mpr (by simpa using h_dvd n)
  exact constantCoeff_mu_ne_zero
    ((OFlat.isHausdorff_span_singleton_of_not_isUnit hc).haus' _ h_smod)

/-- If a in A_inf satisfies θ(φ^j a) = 0 for all j ≥ 1, then τ = [ε^{1/p}] − 1 divides a in
A_inf. -/
lemma tau_dvd_of_theta_frobEnd (h_theta : ∀ j : ℕ, theta (frobEnd^[j + 1] a) = 0) :
    tau ∣ a := by
  -- `φ a` is killed by every `θ ∘ φ ^ j`, so `φ τ = μ` divides `φ a`; then apply the bijection `φ`.
  have h_phi : frobEnd tau ∣ frobEnd a := by simpa using mu_dvd_of_theta_frobEnd h_theta
  exact (map_dvd_iff (MulEquiv.ofBijective (frobEnd : Ainf →+* Ainf) frobEnd_bijective)).mp h_phi

end ThetaKernel

end PadicHodge.Period

end
