module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import GaloisRepresentations.PadicHodge.PeriodRings.AxTheorem
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf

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

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open WittVector IsLocalRing MulSemiringAction Variety ZMod Set

variable {p : ℕ} [ThePrime p]

/-- The ℤ_p-algebra homomorphism A_inf = W(O^♭) → W(k), for k the residue field of O^♭, that
applies the residue map O^♭ → k to each Witt coordinate. -/
noncomputable def toWittResidue : Ainf →ₐ[ℤ_[p]] WittVector p (ResidueField OFlat) :=
  ⟨map (residue OFlat), wittVector_map_algebraMap (residue OFlat)⟩

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

/-- For k perfect of characteristic p, the prime p divides a Witt vector `a` in W(k) if and only
if its zeroth coordinate vanishes. -/
lemma Witt.p_dvd_iff : ↑p ∣ a ↔ constantCoeff a = 0 := by
  simp [← Ideal.mem_span_singleton, ← ker_constantCoeff]

omit [PerfectRing k p] in
/-- A Witt vector `a` in W(k), for `k` of characteristic `p`, is a unit if and only if its zeroth
coordinate is a unit in k. -/
lemma Ainf.isUnit_iff_isUnit_constantCoeff : IsUnit a ↔ IsUnit (constantCoeff a) :=
  ⟨fun h ↦ h.map constantCoeff, fun h ↦ ⟨mkUnit h.unit_spec.symm, rfl⟩⟩

/-- Let `F`, `G` be ring endomorphisms of a perfect ring `k` of characteristic `p` and `s₀` the
reduction of `s ∈ W(k)` modulo `p`. If `x ↦ F x - s₀ * G x` is onto `k`, then
`b ↦ W(F) b - s * W(G) b` is onto `W(k)`. -/
lemma Witt.exists_map_sub_mul_map_eq (F G : k →+* k) (s : WittVector p k)
    (h_surj : Function.Surjective fun x : k ↦ F x - constantCoeff s * G x) :
    ∃ b : WittVector p k, map F b - s * map G b = a := by
  -- Successive approximation modulo powers of `p` for the additive map
  -- `Φ b = map F b - s * map G b`, which commutes with multiplication by `p`: by
  -- `mem_range_of_approx` it is enough to write each `x` as `Φ b + p * y`.
  let Φ : WittVector p k →+ WittVector p k :=
    (map F).toAddMonoidHom - (AddMonoidHom.mulLeft s).comp (map G).toAddMonoidHom
  refine mem_range_of_approx (π := (p : WittVector p k)) (π' := (p : WittVector p k)) Φ
    (map_natCast_smul Φ _ _ p) id (fun x ↦ ?_) a
  -- modulo `p` the equation is solved by `h_surj`; lift the solution by Teichmüller
  obtain ⟨t, ht⟩ := h_surj (constantCoeff x)
  obtain ⟨y, hy⟩ : ↑p ∣ x - Φ (teichmuller p t) := by
    simpa [Φ, p_dvd_iff, map_sub, map_mul, sub_eq_zero] using ht.symm
  exact ⟨teichmuller p t, y, sub_eq_iff_eq_add'.1 hy⟩

open Ideal Period.Witt Function RingHom PadicComplex Pi OFlat NeZero Fact SModEq IsUltrametricDist

/-- Artin–Schreier–Witt equations: let k be a non-zero perfect, absolutely integrally closed ring of
characteristic p, and let φ be the Frobenius of W(k). Then for all a, s in W(k) the equation
φ(y) − sy = a has a solution y in W(k). -/
lemma Witt.artin_schreier_witt [Nontrivial k] [h : IsAbsIntegrallyClosed k] (s a : WittVector p k) :
    ∃ y : WittVector p k, WittVector.frobenius y - s * y = a := by
  -- Modulo `p` the left side is `x ↦ x ^ p - s₀ * x`, with `s₀` the reduction of `s`; this map is
  -- onto since `k` is absolutely integrally closed.
  rw [frobenius_eq_map_frobenius]
  exact exists_map_sub_mul_map_eq _ 1 s (h.exists_pow_sub_mul_eq p _)

/-- In W(k), the power p ^ m divides `a - c` if and only if `a` and `c` have the same first
`m` Witt coordinates. -/
lemma Witt.pow_dvd_sub_iff_coeff_eq {m : ℕ} :
    (p : WittVector p k) ^ m ∣ a - c ↔ ∀ i < m, a.coeff i = c.coeff i := by
  rw [← mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    le_coeff_eq_iff_le_sub_coeff_eq_zero]

/-- In W(k), `a` lies in the ideal (p, c) if and only if the zeroth coordinate of `c` divides that
of `a`. -/
lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by
  simp [span_insert, ← ker_constantCoeff, sup_comm, map_span, mem_span_singleton,
    ← comap_map_of_surjective', constantCoeff_surjective]

/-- Let I be an ideal of W(k), k perfect of characteristic p, such that px ∈ I implies x ∈ I. If
c ∈ I and its zeroth Witt coordinate divides that of every element of I, then c generates I. -/
lemma Witt.dvd_of_mem_of_constantCoeff_dvd {I : Ideal (WittVector p k)} (hc : c ∈ I)
    (h_sat : ∀ x : WittVector p k, (p : WittVector p k) * x ∈ I → x ∈ I)
    (h_mod_p : ∀ a ∈ I, constantCoeff c ∣ constantCoeff a) :
    ∀ a ∈ I, c ∣ a := by
  -- Successive approximation: each `x ∈ I` is `c * b + p * y` with `y` again in `I`.
  have step (x : I) :
      ∃ (b : WittVector p k) (y : I), (x : WittVector p k) = c * b + p * (y : WittVector p k) := by
    obtain ⟨x, hx⟩ := x
    -- modulo `p` the element `c` divides `x`
    obtain ⟨y, b, hx_eq⟩ : ∃ y b : WittVector p k, y * p + b * c = x :=
      mem_span_pair.mp (mem_span_pair_iff.mpr (h_mod_p x hx))
    -- `p * y = x - b * c` lies in `I`, so `y` does
    have h_py : (p : WittVector p k) * y = x - b * c := by linear_combination hx_eq
    have hy : y ∈ I := h_sat y (by simpa [h_py] using I.sub_mem hx (I.mul_mem_left b hc))
    exact ⟨b, ⟨y, hy⟩, by linear_combination -hx_eq⟩
  intro a ha
  obtain ⟨b, hb⟩ := mem_range_of_approx (AddMonoidHom.mulLeft c)
    (mul_smul_comm (p : WittVector p k) c) I.subtype step ⟨a, ha⟩
  exact ⟨b, hb.symm⟩

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

/-- On `A_inf = W(O^♭)` the Frobenius `φ` of the action of `ℕ × G_p` is the Frobenius of Witt
vectors, since `φ` acts on `O^♭` as `x ↦ x ^ p`. -/
lemma frobEnd_eq_frobenius : frobEnd a = WittVector.frobenius a := by
  ext n
  -- `φ` acts on the Witt coordinates
  show frobEnd (a.coeff n) = (WittVector.frobenius a).coeff n
  rw [OFlat.frobEnd_apply, coeff_frobenius_charP]

lemma smul_teichmuller : m • teichmuller p t = teichmuller p (m • t) :=
  map_teichmuller p (toRingHom FrobGal OFlat m) t

@[simp]
lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p := by
  rw [show frobEnd (teichmuller p t) = teichmuller p (frobEnd t) from smul_teichmuller _ t,
    OFlat.frobEnd_apply, map_pow]

lemma iterate_frobEnd_teichmuller (j : ℕ) (x : OFlat) :
    frobEnd^[j] (teichmuller p x) = teichmuller p (x ^ p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => simp [iterate_succ_apply', ih, ← map_pow, ← pow_mul, ← pow_succ]

/-- The untilt of `φ ^ n g t` is `(g t^♯) ^ p ^ n`. -/
lemma untilt_ofAdd_smul (n : ℕ) (g : Gp p) (t : OFlat) :
    ((Multiplicative.ofAdd n, g) • t).untilt = (g • t.untilt) ^ p ^ n := by
  -- `(n, g)` acts on `O^♭` by the map that `g` induces on the tilt, then by `x ↦ x ^ p ^ n`
  show (tiltMap (toRingHom (Gp p) OC g) t ^ p ^ n).untilt = _
  rw [map_pow, untilt_tiltMap, toRingHom_apply]

lemma untilt_frobGal_smul : (m • t).untilt = (m.2 • t.untilt) ^ p ^ m.1.toAdd := by
  simpa using untilt_ofAdd_smul m.1.toAdd m.2 t

@[simp]
lemma theta_smul : theta (g • a) = g • theta a := by
  -- `g` acts on Witt coordinates by `tiltMap`, raised to the power `p ^ 0 = 1`.
  have h_act : g • a = a.map (tiltMap (toRingHom _ _ g)) := WittVector.ext fun n ↦ pow_one _
  rw [h_act, fontaineTheta_map_tiltMap, toRingHom_apply]

lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p := by
  rw [frobEnd_eq_frobenius, constantCoeff_apply, constantCoeff_apply, coeff_frobenius_charP]

lemma constantCoeff_iterate_frobEnd (n : ℕ) :
    constantCoeff (frobEnd^[n] a) = constantCoeff a ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', constantCoeff_frobEnd, ih, ← pow_mul, ← pow_succ]

variable {c a δ y : Ainf}

open Ainf Multiplicative

/-- Let `a ∈ A_inf` divide each of its conjugates `g' • a` under the Galois group `G_p`. Then
for every `g ∈ G_p` the conjugate `g • a` is associated to `a`. -/
lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a := by
  -- apply `g` to `a ∣ g⁻¹ • a`
  have h_inv : g • a ∣ g • (g⁻¹ • a) := map_dvd (toRingHom (Gp p) Ainf g) (h g⁻¹)
  rw [smul_inv_smul] at h_inv
  exact associated_of_dvd_dvd h_inv (h g)

/-- `ℤ_p = W(𝔽_p)` acts faithfully on `W(k)`, for every perfect ring `k` of characteristic `p`. -/
instance : FaithfulSMul ℤ_[p] (WittVector p k) := by
  simpa [faithfulSMul_iff_algebraMap_injective, algebraMap_toAlgebra] using
    map_injective _ (castHom_injective k)

/-- Let c ∈ A_inf with θ(c) = 0, and let c₀ ∈ O^♭ be its reduction modulo p. If c₀^♯ divides p
in the integers of C_p, then c generates the kernel of θ. -/
lemma theta_eq_zero_iff_dvd_of_untilt_dvd {c a : Ainf} (hc : theta c = 0)
    (hc_dvd : (constantCoeff c).untilt ∣ (p : OC)) :
    theta a = 0 ↔ c ∣ a := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb⟩ ↦ by simp [hb, hc]⟩
  -- Apply `dvd_of_mem_of_constantCoeff_dvd` to the ideal `ker θ`, saturated for `p` as `p ≠ 0` in
  -- the domain `OC`.
  have h_sat : ∀ x : Ainf, (p : Ainf) * x ∈ ker theta → x ∈ ker theta := by simp [ne p]
  refine dvd_of_mem_of_constantCoeff_dvd (I := ker theta) (mem_ker.mpr hc) h_sat
    (fun x hx ↦ ?_) a ha
  -- modulo `p`, `θ x` is the untilt of the reduction of `x`, and `θ x = 0`
  have h_dvd : ↑p ∣ (constantCoeff x).untilt := by
    simp [← Quotient.eq_zero_iff_dvd, ← mk_fontaineTheta, mem_ker.mp hx]
  -- divisibility in `O^♭` can be read on the untilts
  exact untilt_dvd_iff.mp (hc_dvd.trans h_dvd)

/-- `A_inf = W(O^♭)` acts faithfully on `W(C^♭)`, as `O^♭` embeds in its fraction field `C^♭`. -/
instance : FaithfulSMul Ainf WittCFlat := by
  simpa [faithfulSMul_iff_algebraMap_injective, algebraMap_toAlgebra] using
    map_injective _ (IsFractionRing.injective OFlat CFlat)

/-- If `p` does not divide `a` in `A_inf`, then `a` becomes a unit in the Witt vectors `W(C^♭)` of
the fraction field `C^♭` of `O^♭`. -/
lemma isUnit_algebraMap_wittCFlat_of_not_p_dvd (h : ¬↑p ∣ a) :
    IsUnit (algebraMap Ainf WittCFlat a) := by
  -- The constant coefficient `a₀` of `a` is not zero, so it is a unit of the field `C^♭`; and a
  -- Witt vector over a perfect field is a unit when its constant coefficient is.
  have h_ne : constantCoeff a ≠ 0 := mt p_dvd_iff.mpr h
  simp_all [WittCFlat, algebraMap_toAlgebra, isUnit_iff_isUnit_constantCoeff]

/-- A Witt vector over a domain of characteristic `p` whose coordinates are fixed by `x ↦ x ^ p` is
a `p`-adic integer. -/
lemma exists_algebraMap_eq_of_frobenius_eq {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
    (a : WittVector p k) (h_frobenius : WittVector.frobenius a = a) :
    ∃ c : ℤ_[p], algebraMap ℤ_[p] (WittVector p k) c = a := by
  -- Every coordinate is a root of `X ^ p - X`, which splits over `ZMod p`; as `k` is a domain, the
  -- coordinate comes from `ZMod p`.
  have h_coeff_mem (n : ℕ) : ∃ z : ZMod p, castHom dvd_rfl k z = a.coeff n := by
    have h_root : a.coeff n ^ p = a.coeff n := by rw [← coeff_frobenius_charP, h_frobenius]
    exact (GaloisField.splits_zmod_X_pow_sub_X p).mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt)
      (by simpa [sub_eq_zero] using h_root)
  choose z hz using h_coeff_mem
  -- The Witt vector over `ZMod p` with coordinates `z` is a `p`-adic integer.
  refine ⟨equiv p ⟨z⟩, ?_⟩
  ext n
  simp [algebraMap_toAlgebra, hz]

/-- The Frobenius `φ` is bijective on `A_inf`, because `O^♭` is a perfect ring. -/
lemma frobEnd_bijective : Bijective (frobEnd : Ainf → Ainf) := by
  rw [funext frobEnd_eq_frobenius]
  exact frobenius_bijective p OFlat

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

/-- Fontaine's `θ : A_inf → O_C` is onto, because `O_C` is absolutely integrally closed. -/
lemma theta_surjective : Surjective theta := fontaineTheta_surjective_of_isAbsIntegrallyClosed

@[simp]
lemma frobEnd_tau : frobEnd tau = mu := by simp [tau, mu, epsTilt]

/-- `θ τ = ζ_p - 1` is not zero, where `ζ_p = (ε^{1/p})^♯` is a primitive `p`-th root of unity. -/
@[simp]
lemma theta_tau_ne_zero : theta tau ≠ 0 := by
  have h_prim : IsPrimitiveRoot epsRoot.untilt p := by
    simpa [epsRoot, ne] using isPrimitiveRoot_untilt_epsPow (Multiplicative.ofAdd (p : ℚ)⁻¹)
  simp [tau, sub_eq_zero, h_prim.ne_one (Fact.out : p.Prime).one_lt]

lemma iterate_frobEnd_mu (j : ℕ) : frobEnd^[j] mu = teichmuller p (epsTilt ^ p ^ j) - 1 := by
  simp [mu, ← iterate_frobEnd_teichmuller]

@[simp]
lemma theta_iterate_frobEnd_mu (j : ℕ) : theta (frobEnd^[j] mu) = 0 := by
  -- `(ε ^ p ^ j)^♯ = (ε^♯) ^ p ^ j = 1`
  simp [iterate_frobEnd_mu]

/-- `θ μ = 0`, since `μ = [ε] - 1` and `ε^♯ = 1`. -/
lemma theta_mu : theta mu = 0 := by simpa using theta_iterate_frobEnd_mu 0

/-- `θ (φ ^ j ξ) = p` for all `j ≥ 1`. -/
lemma theta_iterate_frobEnd_xi (j : ℕ) : theta (frobEnd^[j + 1] xi) = p := by
  -- `φ ^ (j + 1) ξ = ∑_{i < p} [ε ^ p ^ j] ^ i`, and `θ [ε ^ p ^ j] = 1`, so the sum goes to `p`
  have h_iter :
      frobEnd^[j + 1] xi = ∑ i ∈ Finset.range p, teichmuller p (epsTilt ^ p ^ j) ^ i := by
    rw [xi, ← RingHom.coe_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    -- `φ ^ (j + 1) [ε^{1/p}] = [(ε^{1/p}) ^ p ^ (j + 1)] = [ε ^ p ^ j]`
    rw [map_pow, RingHom.coe_pow, iterate_frobEnd_teichmuller, epsTilt, ← pow_mul, ← pow_succ']
  simp [h_iter]

/-- `θ ξ = 0`, because `θ ξ * θ τ = θ μ = 0` and `θ τ ≠ 0`. -/
@[simp]
lemma theta_xi : theta xi = 0 := by
  exact (mul_eq_zero.mp (by rw [← map_mul, xi_mul_tau, theta_mu])).resolve_right theta_tau_ne_zero

/-- `τ` reduces to zero in the Witt vectors of the residue field of `O^♭`. -/
lemma toWittResidue_tau : toWittResidue tau = 0 := by
  -- `τ` is not a unit: otherwise `μ = φ τ` and `θ μ` are units, but `θ μ = 0`.
  have h_tau : ¬IsUnit tau := by
    intro h_unit
    have h_mu : IsUnit mu := by simpa using h_unit.map frobEnd
    exact (h_mu.map theta).ne_zero theta_mu
  -- so the constant coefficient `ε^{1/p} - 1` of `τ` is not a unit, and `ε^{1/p}` has residue `1`
  have h_coeff : ¬IsUnit (constantCoeff tau) := mt isUnit_iff_isUnit_constantCoeff.mpr h_tau
  rw [tau, map_sub, map_one, constantCoeff_apply, teichmuller_coeff_zero] at h_coeff
  have h_res : residue OFlat epsRoot = 1 := by
    have h_zero : residue OFlat (epsRoot - 1) = 0 := by
      rwa [← residue_ne_zero_iff_isUnit, not_not] at h_coeff
    rwa [map_sub, map_one, sub_eq_zero] at h_zero
  have h_teich : toWittResidue (teichmuller p epsRoot) = teichmuller p (residue OFlat epsRoot) :=
    map_teichmuller p (residue OFlat) epsRoot
  simp [tau, h_teich, h_res]

/-- `ξ - [ξ₀]` is `p` times a unit, where `ξ₀` is the constant coefficient of `ξ`. -/
lemma associated_p_xi_sub_teichmuller : Associated ↑p (xi - teichmuller p (constantCoeff xi)) := by
  -- The difference vanishes modulo `p`, so it is `p * u`; we show that `toWittResidue u = 1`.
  obtain ⟨u, hu⟩ : ↑p ∣ xi - teichmuller p (constantCoeff xi) := by
    rw [p_dvd_iff, map_sub]
    simp
  -- `toWittResidue` kills `τ`, so it sends `[ε^{1/p}]`, and each of the `p` terms of the sum `ξ`,
  -- to `1`
  have h_teich : toWittResidue (teichmuller p epsRoot) = 1 := by
    simpa [tau, sub_eq_zero] using toWittResidue_tau
  have h_xi : toWittResidue xi = p := by simp [xi, h_teich]
  -- hence the reduction of `ξ` modulo `p` lies in the maximal ideal of `O^♭`
  have h_res : residue OFlat (xi.coeff 0) = 0 := by
    simpa [CharP.cast_eq_zero, toWittResidue] using congrArg constantCoeff h_xi
  -- so the reduction of `hu` reads `p = p * toWittResidue u`
  have h_red : (p : WittVector p (ResidueField OFlat)) = p * toWittResidue u := by
    simpa [h_res, ← h_xi, toWittResidue] using congrArg toWittResidue hu
  have h_one : toWittResidue u = 1 := (left_eq_mul₀ (p_nonzero p _)).mp h_red
  -- so `u` has a unit as reduction, and is a unit
  have h_unit : IsUnit (toWittResidue u) := by simp [h_one]
  have h_u : IsUnit u := isUnit_iff_isUnit_constantCoeff.mpr
    ((isUnit_map_iff (residue OFlat) (constantCoeff u)).mp (h_unit.map constantCoeff))
  exact ⟨h_u.unit, hu.symm⟩

/-- The untilt of the constant coefficient of `ξ` divides `p`. This follows by applying `θ` to
`associated_p_xi_sub_teichmuller` and using `θ ξ = 0`. -/
lemma untilt_constantCoeff_xi_dvd_p : xi.constantCoeff.untilt ∣ p := by
  have h_dvd : theta (xi - teichmuller p (constantCoeff xi)) ∣ theta p :=
    (associated_p_xi_sub_teichmuller.map theta).dvd'
  -- `θ (ξ - [ξ₀]) = -ξ₀^♯`, since `θ ξ = 0`

  simpa using h_dvd

variable {t g}

/-- If `g⁻¹` acts on the integers of `ℚ̄_p` as `x ↦ x ^ p ^ n` modulo the maximal ideal, then
`φ ^ n g` acts trivially on the Witt vectors of the residue field of `O^♭`. -/
lemma toWittResidue_smul_of_isFrob {n : ℕ} (h_isFrob : IsFrob (intQpBar p) (p ^ n) g⁻¹) (a : Ainf) :
    toWittResidue ((ofAdd n, g) • a) = toWittResidue a := by
  -- `g⁻¹ • y ≡ y ^ p ^ n` modulo the maximal ideal: true on the integers of `ℚ̄_p`, and a closed
  -- condition on `ℂ_p` (balls are open and closed)
  have h_frob (y : ℂ_[p]) : dist y 0 ≤ 1 → dist (g⁻¹ • y - y ^ p ^ n) 0 < 1 := by
    induction y using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_imp (isOpen_closedBall _ one_ne_zero) <| (isClosed_ball 0 1).preimage <|
        (continuous_const_smul _).fun_sub (continuous_pow _)
    | ih y =>
      obtain ⟨-, h_cong⟩ := h_isFrob
      intro h_le
      have h_y_le : (intQpBar p).valuation y ≤ 1 := by
        simpa using (Selmer.valuation_intQpBar_le_iff y 1).mpr (by simpa using h_le)
      have h_norm : ‖g⁻¹ • y - y ^ p ^ n‖ < 1 := by simpa using h_cong y h_y_le
      -- the embedding of `ℚ̄_p` in `ℂ_p` commutes with `g⁻¹`, powers and differences
      simpa [↓smul_coe_Cp, coe_eq, ← map_pow, ← map_sub] using h_norm
  refine WittVector.ext fun i ↦ ?_
  let x : OFlat := a.coeff i
  -- the `i`-th coordinates are the residues of `(φ ^ n g) • x` and `x`; suppose that their
  -- difference is a unit of `O^♭`
  suffices h_res : residue OFlat ((ofAdd n, g) • x) = residue OFlat x from h_res
  rw [← sub_eq_zero, ← map_sub]
  by_contra h_ne
  have h_unit : IsUnit ((ofAdd n, g) • x - x) := (residue_ne_zero_iff_isUnit _).mp h_ne
  -- it is the constant coefficient of a difference of Teichmüller lifts, which is then a unit
  have hx : IsUnit (teichmuller p ((ofAdd n, g) • x) - teichmuller p x) := by
    rwa [isUnit_iff_isUnit_constantCoeff, map_sub]
  -- so its image under `θ` has norm at least `1`, against `h_frob` at the point `y₀ = g • x^♯`
  let y₀ : ℂ_[p] := ((g • x.untilt : OC) : ℂ_[p])
  have h_norm_ge : 1 ≤ dist (g⁻¹ • y₀ - y₀ ^ p ^ n) 0 := by
    simpa [y₀, norm_sub_rev, untilt_frobGal_smul, PadicComplexInt.dvd_iff_norm_le,
      isUnit_iff_dvd_one] using hx.map theta
  have hy₀ : dist y₀ 0 ≤ 1 := by
    rw [dist_zero_right]
    exact PadicComplexInt.mem_iff_norm_le_one.mp (g • x.untilt : OC).property
  exact (h_frob y₀ hy₀).not_ge h_norm_ge

/-- `p` does not divide `τ`: otherwise the reduction `ε^{1/p} - 1` of `τ` modulo `p` is zero, so
`ε^{1/p} = 1` and `θ τ = 0`. -/
lemma not_p_dvd_tau : ¬↑p ∣ tau := by
  intro h_dvd
  rw [tau, p_dvd_iff, map_sub, map_one, sub_eq_zero] at h_dvd
  have h_eps : epsRoot = 1 := by simpa using h_dvd
  exact theta_tau_ne_zero (by simp [tau, h_eps])

/-- The reduction `ε - 1` of `μ` modulo `p` is not zero. -/
lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0 := by
  simp [← frobEnd_tau, constantCoeff_frobEnd, ← p_dvd_iff, not_p_dvd_tau, ne p,
    -constantCoeff_apply]

/-- Fontaine's description of the kernel of `θ : A_inf → O_C`: for `a ∈ A_inf`, `θ a = 0` if and
only if `ξ` divides `a`. -/
lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a :=
  theta_eq_zero_iff_dvd_of_untilt_dvd theta_xi untilt_constantCoeff_xi_dvd_p

/-- `p` does not divide `ξ`: otherwise it divides `ξ τ = μ`, whose reduction modulo `p` is not
zero. -/
@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi := by
  intro h
  exact constantCoeff_mu_ne_zero (p_dvd_iff.mp (by simpa [← xi_mul_tau] using h.mul_right tau))

/-- In `O^♭` every non-zero element divides a power of any given non-unit. -/
lemma OFlat.exists_dvd_pow {u : OFlat} (hu : ¬IsUnit u) (ht : t ≠ 0) : ∃ n : ℕ, t ∣ u ^ n := by
  -- Units, zero and divisibility in `OFlat` can be read on the untilts in `OC`.
  simp_all [OFlat, ← zero_dvd_iff, ← untilt_dvd_iff, OC.exists_dvd_pow, ← theta_teichmuller,
    isUnit_iff_dvd_one]

end ThetaKernel

end PadicHodge.Period

end
