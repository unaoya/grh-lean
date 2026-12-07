module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfIteratedTheta
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.Crystalline.HodgeTateJumps
public import GaloisRepresentations.PadicHodge.CrystallineRegularity.Regularity

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`PadicHodge.Period.exists_Ainf_eq_of_contraction`.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

@[expose] public section

section PeriodMatrixBasis

namespace PadicHodge.Lift
open ClassField.Lift NumberFields.Lift

open Period Ainf BPlus Fintype RingHom Function Algebra Matrix Amax Fact Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

@[simp]
lemma tau_ne_zero : tau ≠ 0 := ne_zero_of_map theta_tau_ne_zero

/-! ### Lifting the exponent -/

/-- If `x - 1` is not a unit of `A_inf` and `p ∤ m`, then `1 + x + ⋯ + x ^ (m - 1)` is a unit. -/
lemma isUnit_geom_sum {x : Ainf} {m : ℕ} (hx : ¬IsUnit (x - 1)) (hm : ¬p ∣ m) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  -- The sum is `m` modulo `x - 1`, and `A_inf` is `(x - 1)`-adically complete.
  have h_complete : IsAdicComplete (span {x - 1}) Ainf := isAdicComplete_span_singleton hx
  have hm_unit : IsUnit (m : Ainf) := by
    simp [Ainf.isUnit_iff_isUnit_constantCoeff, CharP.isUnit_natCast_iff (out : p.Prime), hm]
  have h_sum : x - 1 ∣ ∑ i ∈ .range m, x ^ i - m := by
    simpa using (Finset.range m).dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one x i
  exact isUnit_of_dvd_sub hm_unit h_sum

/-- Lifting the exponent. Let f: A_inf → R be a surjective ring map, v a non-unit dividing x − 1,
with p·f(x − 1)·f(v) dividing f(x − 1)^p. For n ≠ 0, f(x^n − 1) divides p^{v_p(n)} f(x − 1). -/
lemma lifting_the_exponent {R : Type*} [CommRing R] {f : Ainf →+* R} (hf : Surjective f)
    (x v : Ainf) {n : ℕ} (hv : ¬IsUnit v) (hvx : v ∣ x - 1)
    (h_dvd : p * f (x - 1) * f v ∣ f (x - 1) ^ p) (hn : n ≠ 0) :
    f (x ^ n - 1) ∣ p ^ padicValNat p n * f (x - 1) := by
  -- Write `n = n' * p ^ k` with `p ∤ n'` and `x ^ n' = 1 + (x - 1) * s`. Raising to the power
  -- `p ^ k` gives `f (x ^ n - 1) = p ^ k * f (x - 1) * f (s + v * y)`, and `s + v * y` is a unit.
  set s : Ainf := ∑ i ∈ .range (n.divMaxPow p), x ^ i with hs
  obtain ⟨y, hy⟩ : ∃ y : Ainf, (1 + f (x - 1) * f s) ^ p ^ padicValNat p n =
      1 + p ^ padicValNat p n * f (x - 1) * (f s + f v * f y) :=
    hf.exists.mp (ZMod.exists_one_add_mul_pow_prime_pow_eq out (map_dvd f hvx) h_dvd (f s) _)
  have hs_unit : IsUnit s := isUnit_geom_sum (fun h_unit ↦ hv (isUnit_of_dvd_unit hvx h_unit))
    (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn)
  -- `A_inf` is `v`-adically complete, so an element congruent to a unit modulo `v` is a unit.
  have h_complete : IsAdicComplete (span {v}) Ainf := isAdicComplete_span_singleton hv
  have h_unit : IsUnit (s + v * y) := isUnit_of_dvd_sub hs_unit (by simp : v ∣ s + v * y - s)
  have h_geom : (x - 1) * s = x ^ n.divMaxPow p - 1 := by rw [hs, mul_geom_sum]
  have h_pow : x ^ n = (1 + (x - 1) * s) ^ p ^ padicValNat p n := by
    simp [h_geom, ← pow_mul, Nat.divMaxPow_mul_pow_padicValNat]
  have h_eq : f (x ^ n - 1) = p ^ padicValNat p n * f (x - 1) * f (s + v * y) := by
    calc f (x ^ n - 1) = (1 + f (x - 1) * f s) ^ p ^ padicValNat p n - 1 := by simp [h_pow]
      _ = p ^ padicValNat p n * f (x - 1) * f (s + v * y) := by
          rw [hy, add_sub_cancel_left, map_add f, map_mul f]
  rw [h_eq]
  exact (h_unit.map f).mul_right_dvd.mpr dvd_rfl

namespace Chart

/-- Let `b` be in `B⁺` and let `φ` be `frobEnd`. If `φ(τ) ^ n` divides `φ(b)`, then `τ ^ n` divides
`b`. The case `n = 1`: if `φ(τ)` divides `φ(a)`, then `θ(φ^j a) = 0` for all `j ≥ 1`, which gives
`τ ∣ a`. -/
lemma tau_pow_dvd_of_frobEnd_tau_pow_dvd {b : BPlus} {n : ℕ}
    (h_dvd : frobEnd (ainfToBPlus tau) ^ n ∣ frobEnd b) : ainfToBPlus tau ^ n ∣ b := by
  have h_mu : (mu : Ainf) ≠ 0 := ne_zero_of_map constantCoeff_mu_ne_zero
  have h_nzd : frobEnd (ainfToBPlus tau) ∈ nonZeroDivisors BPlus := by simp [h_mu]
  have h_one (a : BPlus) (h_dvd_one : frobEnd (ainfToBPlus tau) ∣ frobEnd a) :
      ainfToBPlus tau ∣ a := by
    obtain ⟨q, hq⟩ := h_dvd_one
    have h_theta : ∀ j : ℕ, thetaBPlus (frobEnd^[j + 1] a) = 0 := by simp [hq]
    exact a.dvd_of_thetaBPlus_frobEnd_eq_zero tau_dvd_of_theta_frobEnd h_theta
  exact pow_dvd_of_map (map_mul frobEnd _) h_nzd h_one h_dvd

/-- `E τ` and `μ` are associated in `A_inf`, as `E` is `ξ` up to a unit and `ξ τ = μ`. -/
lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu := by
  rw [← xi_mul_tau]
  exact c.associated_E_xi.mul_right tau

/-- `E` is associated in `A_inf` to its translate `g E` by any `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
lemma associated_smul_E (g : Gp p) : Associated c.E.val (g • c.E.val) := by
  -- `E` generates the kernel of `θ`, which every `g` preserves, so `E` divides each translate.
  have h_dvd (g : Gp p) : c.E.val ∣ g • c.E.val := by
    simp [c.associated_E_xi.dvd_iff_dvd_left, ← theta_eq_zero_iff_xi_dvd, theta_E]
  exact (associated_smul_of_dvd g h_dvd).symm

/-- For every `a`, the element `[ε] ^ p ^ a - 1 = φ^a μ` of `A_inf` is associated to the product
of `τ = [ε^{1/p}] - 1` and the `φ^b E = c.frobE b` for `b ≤ a`. Here `[ε]` is the Teichmüller lift
of `epsTilt`. -/
lemma associated_teichmuller_pow_p_pow_sub_one (a : ℕ) :
    Associated (WittVector.teichmuller p epsTilt ^ p ^ a - 1)
      (tau * ∏ b ∈ Finset.range (a + 1), (c.frobE b).val) := by
  -- `φ^b μ` is `φ^b τ · φ^b E` up to a unit, since `E τ` and `μ` are associated, and
  -- `φ^(b + 1) τ = φ^b μ`.
  have h_step (b : ℕ) : Associated (frobEnd^[b] mu) (frobEnd^[b] tau * (c.frobE b).val) := by
    have h_map := c.associated_E_mul_tau_mu.map (frobEnd ^ b : Ainf →+* Ainf)
    rw [map_mul, RingHom.coe_pow] at h_map
    rw [frobE, c.coe_phi_pow, mul_comm]
    exact h_map.symm
  rw [← map_pow, ← iterate_frobEnd_mu]
  induction a with
  | zero => simpa using h_step 0
  | succ a ih =>
    refine (h_step (a + 1)).trans ?_
    rw [Finset.prod_range_succ, ← mul_assoc, Function.iterate_succ_apply, frobEnd_tau]
    exact ih.mul_right _

/-- For a chart `c`, take `S` to be its ring inside `A_inf` and `φ` the Frobenius of `S`. The chart
is a Λ-algebra map Λ[[X]] → A_inf sending a series X^e A + p to `E`, which is ξ times a unit. Then
for `n ≠ 0`, the element `[ε] ^ n - 1` of `A_inf` is associated to the product of
`τ = [ε^{1/p}] - 1` with the `φ^a(E) = c.frobE a` for `a ≤ v_p(n)`, where `[ε]` is the Teichmüller
lift of `epsTilt`, ε = (1, ζ_p, ζ_{p²}, …) ∈ O^♭. -/
lemma associated_teichmuller_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    Associated (WittVector.teichmuller p epsTilt ^ n - 1)
      (tau * ∏ a ∈ Finset.range (padicValNat p n + 1), (c.frobE a).val) := by
  -- Write `n = m p ^ v` with `p ∤ m` and `x = [ε] ^ p ^ v`. Then `x ^ m - 1` is `x - 1` times the
  -- unit `1 + x + ⋯ + x ^ (m - 1)`.
  refine Associated.trans ?_ (c.associated_teichmuller_pow_p_pow_sub_one (padicValNat p n))
  set x : Ainf := WittVector.teichmuller p epsTilt ^ p ^ padicValNat p n with hx
  have h_theta : theta (x - 1) = 0 := by simp [hx, theta_teichmuller, untilt_epsTilt]
  have h_unit : IsUnit (∑ i ∈ .range (n.divMaxPow p), x ^ i) :=
    isUnit_geom_sum (fun h_unit ↦ (h_unit.map theta).ne_zero h_theta)
      (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn)
  have h_pow : WittVector.teichmuller p epsTilt ^ n = x ^ n.divMaxPow p := by
    rw [hx, ← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [h_pow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ h_unit

/-- For `n ≠ 0`, the element `[ε] ^ n - 1` divides `τ E (p ^ v_p(n) + β z)` in `A_inf` for some
`β`. -/
lemma exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : Ainf,
      tau * c.E * (p ^ padicValNat p n + β * c.z) = α * (.teichmuller p epsTilt ^ n - 1) := by
  -- `[ε] ^ n - 1` is `τ E` times the product of the `φ^a E`, `1 ≤ a ≤ v_p(n)`, up to a unit, and
  -- each `φ^a E` is `p` modulo `z`.
  obtain ⟨α, hα⟩ : WittVector.teichmuller p epsTilt ^ n - 1 ∣
      tau * ∏ a ∈ Finset.range (padicValNat p n + 1), (c.frobE a).val :=
    (c.associated_teichmuller_pow_sub_one hn).dvd
  have h_factor (a : ℕ) :
      Ideal.Quotient.mk (span {c.z.val}) (c.frobE a).val = Ideal.Quotient.mk (span {c.z.val}) p :=
    mk_span_eq_iff_dvd_sub.mpr (c.dvd_iff_coe_dvd.mp (c.z_dvd_frobE_sub_p a))
  obtain ⟨β, hβ⟩ : c.z.val ∣
      ∏ a ∈ Finset.range (padicValNat p n), (c.frobE (a + 1)).val - p ^ padicValNat p n := by
    rw [← mk_span_eq_iff_dvd_sub, map_prod, map_pow]
    simp only [h_factor, Finset.prod_const, Finset.card_range]
  rw [Finset.prod_range_succ', show (c.frobE 0).val = c.E by simp [frobE]] at hα
  exact ⟨α, β, by linear_combination hα - tau * c.E * hβ⟩

end Chart

end PadicHodge.Lift

end PeriodMatrixBasis
