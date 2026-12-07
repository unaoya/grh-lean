module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf
public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineRings
public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineDivisibility

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace PadicHodge.Period.Amax
end PadicHodge.Period.Amax
namespace PadicHodge.Period.BPlus
end PadicHodge.Period.BPlus
namespace PadicHodge.Period.BdRPlus
end PadicHodge.Period.BdRPlus

@[expose] public section

noncomputable section

section BdRPlus

namespace PadicHodge.Period
open NumberFields.Period

open algebraMap Adic Ideal Polynomial IsLocalization.Away IsScalarTower Algebra Amax Function BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

/-! ### Approximation by `A_inf` and the kernel of `θ` on `B⁺` -/

/-- Let `p` be a prime (`ThePrime p`), let `e` in `A_inf` divide `μ = [ε] - 1`, and let `y` be in
`B⁺ = A[1/p]`, where `A` is the period ring `Amax`. If `e ^ n • y` lies in the image `amaxImage` of
`A` in `B⁺`, then so does `p ^ (2 * n) * y`. -/
lemma amaxImage.p_pow_mul_mem_of_dvd_mu {e : Ainf} {n : ℕ} (he_dvd_mu : e ∣ mu)
    (h_mem : e ^ n • y ∈ amaxImage) : p ^ (2 * n) * y ∈ amaxImage := by
  obtain ⟨c, hc⟩ : ∃ c : Amax, (c : BPlus) = e ^ n • y := h_mem
  -- `e` divides `μ = ξ τ`, and `τ` divides `ξ - p`.
  obtain ⟨t, ht⟩ : e ∣ xi * (xi - p) := by
    grw [← xi_mul_tau, tau_dvd_xi_sub_p] at he_dvd_mu
    exact he_dvd_mu
  obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Amax), p ^ m * (p ^ (2 * n) * y) = (b : BPlus) :=
    BPlus.exists_p_pow_mul_eq_amax
  -- With `X = ξ / p` and `g = X (X - 1)` we have `p² g = ξ (ξ - p) = e t`.
  let g : Amax := xiDivP * (xiDivP - 1)
  have h_g : (p : Amax) ^ 2 * g = e * t :=
    calc (p : Amax) ^ 2 * g = p * xiDivP * (p * xiDivP - p) := by ring
      _ = ((xi * (xi - p) : Ainf) : Amax) := by simp
      _ = e * t := by rw [ht, algebraMap.coe_mul]
  have h_g_bplus : (p : BPlus) ^ 2 * g = e * t := by
    simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap Amax BPlus) h_g
  have h_mul_eq : g ^ n * b = p ^ m * (t ^ n * c) := by
    apply injective_Amax_BPlus
    calc ((g ^ n * b : Amax) : BPlus)
        = g ^ n * (p ^ m * (p ^ (2 * n) * y)) := by simp [hb]
      _ = p ^ m * ((p ^ 2 * g) ^ n * y) := by ring
      _ = p ^ m * (t ^ n * (e ^ n * y)) := by
        rw [h_g_bplus]
        ring
      _ = ((p ^ m * (t ^ n * c) : Amax) : BPlus) := by
        simp [hc, smul_def, ← IsScalarTower.algebraMap_apply]
  -- A monic polynomial in `X` is regular modulo `pᵐ`; hence `pᵐ ∣ b`, and `pᵐ` cancels in `hb`.
  have h_dvd : (p : Amax) ^ m ∣ aeval xiDivP ((.X * (.X - C 1)) ^ n : Ainf[X]) * b :=
    ⟨t ^ n * c, by simpa [g] using h_mul_eq⟩
  obtain ⟨b', rfl⟩ : (p : Amax) ^ m ∣ b :=
    b.p_pow_dvd_of_dvd_aeval_mul ((monic_X.mul (monic_X_sub_C 1)).pow n) m h_dvd
  have h_cancel : (p : BPlus) ^ m * ((b' : Amax) : BPlus) = p ^ m * (p ^ (2 * n) * y) := by
    rw [hb]
    push_cast
    rfl
  exact ⟨b', (BPlus.isUnit_p.pow m).mul_left_cancel h_cancel⟩

/-- Let `p` be a prime (`ThePrime p`) and `B⁺ = A[1/p]`, where `A` is the period ring `Amax`. For
`y` in `B⁺` and natural numbers `k`, `n` there are `m`, an element `a` of `A_inf` and an element `w`
of the image `amaxImage` of `A` in `B⁺` with `p ^ m * y = a + p ^ (m + k) * μ ^ n * w`, where
`μ = [ε] - 1`. -/
lemma BPlus.exists_Ainf_approx (y : BPlus) (k n : ℕ) :
    ∃ (m : ℕ) (a : Ainf), ∃ w ∈ amaxImage, p ^ m * y = (a : BPlus) + p ^ (m + k) * mu ^ n * w := by
  obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Amax), p ^ m * y = (b : BPlus) := y.exists_p_pow_mul_eq_amax
  obtain ⟨d, c, w, hw⟩ : ∃ (d : ℕ) (c : Ainf) (w : Amax),
      (c : Amax) = p ^ d * (b - p ^ (m + k + n + n) * w) :=
    b.exists_algebraMap_eq_p_pow_mul_sub (m + k + n + n)
  -- Split the error term twice, to gain the factor `τⁿ ξⁿ = μⁿ` at the price of `p²ⁿ`.
  obtain ⟨a, z, hz⟩ : ∃ (a : Ainf) (z : Amax), p ^ n * w = a + tau ^ n * z :=
    w.exists_p_pow_mul_eq_add exists_tau_dvd_xi_sub_p_mul n
  obtain ⟨a', z', hz'⟩ : ∃ (a' : Ainf) (z' : Amax), p ^ n * z = a' + xi ^ n * z' :=
    z.exists_p_pow_mul_eq_add ⟨0, by simp⟩ n
  have h_mu : (mu : Amax) = xi * tau := by rw [← xi_mul_tau, algebraMap.coe_mul]
  have h_w : p ^ (n + n) * w = p ^ n * a + tau ^ n * a' + mu ^ n * z' :=
    calc p ^ (n + n) * w = p ^ n * (p ^ n * w) := by ring
      _ = p ^ n * a + tau ^ n * (p ^ n * z) := by
        rw [hz]
        ring
      _ = p ^ n * a + tau ^ n * a' + mu ^ n * z' := by
        rw [hz', h_mu]
        ring
  -- Substitute this into `pᵈ b = c + p ^ (d + m + k) * (p²ⁿ w)` and map to `BPlus`.
  have h_b : p ^ d * b =
      c + p ^ (d + m + k) * (p ^ n * a + tau ^ n * a') + p ^ (d + m + k) * mu ^ n * z' := by
    linear_combination -hw + (p : Amax) ^ (d + m + k) * h_w
  refine ⟨d + m, c + p ^ (d + m + k) * (p ^ n * a + tau ^ n * a'), (z' : BPlus), ⟨z', rfl⟩, ?_⟩
  rw [pow_add, mul_assoc, hb]
  simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap Amax BPlus) h_b

/-- For `a` in `A_inf` and every `j`, applying the Frobenius `φ` (`frobEnd`) `j` times to the image
of `a` in the period ring `B⁺ = Amax[1/p]` gives the image of `φ^j a`. Here `Amax` is Colmez's
`A_max`, the p-adic completion of `A_inf[X]/(pX − ξ)`, and `A_inf` maps to `B⁺` through `Amax`. -/
@[simp]
lemma BPlus.iterate_frobEnd_algebraMap (j : ℕ) : frobEnd^[j] (a : BPlus) = frobEnd^[j] a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply, iterate_succ_apply, frobEnd_algebraMap, ih]

/-- Let `ν` be in `A_inf` and `s : ℕ → ℕ`, and suppose `ν` divides every `a` in `A_inf` with
`θ (φ^[s j] a) = 0` for all `j`, where `φ` is the Frobenius. Then `ν` divides in `B⁺` every `y`
with `θ (φ^[s j] y) = 0` for all `j`. -/
lemma BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero (y : BPlus) {ν : Ainf} {s : ℕ → ℕ}
    (hν : ∀ {a : Ainf}, (∀ j : ℕ, theta (frobEnd^[s j] a) = 0) → ν ∣ a)
    (hθ : ∀ j : ℕ, thetaBPlus (frobEnd^[s j] y) = 0) :
    ↑ν ∣ y := by
  -- Write `pⁿ y = a + pⁿ μ z`. All `θ φ^(s j)` kill `μ`, so `a` passes the same test as `y`.
  obtain ⟨n, a, z, -, hy⟩ :
      ∃ (n : ℕ) (a : Ainf), ∃ z ∈ amaxImage, p ^ n * y = a + p ^ n * mu * z := by
    simpa using y.exists_Ainf_approx 0 1
  have hθ_mu : ∀ j : ℕ, theta (frobEnd^[s j] mu) = 0 := by simp
  have hμ : ν ∣ mu := hν hθ_mu
  have ha : ν ∣ a := by
    refine hν fun j ↦ ?_
    have h_eq : thetaBPlus (frobEnd^[s j] (a + p ^ n * mu * z : BPlus)) =
        thetaBPlus (frobEnd^[s j] (p ^ n * y)) := by
      rw [hy]
    simpa [hθ, iterate_frobEnd_algebraMap] using h_eq
  have h_dvd_p_pow_mul : (ν : BPlus) ∣ p ^ n * y := by
    rw [hy]
    exact dvd_add (map_dvd (algebraMap Ainf BPlus) ha)
      (((map_dvd (algebraMap Ainf BPlus) hμ).mul_left _).mul_right _)
  -- `p` is a unit of `BPlus`.
  have hp_unit : IsUnit ((p : BPlus) ^ n) := BPlus.isUnit_p.pow n
  rwa [hp_unit.dvd_mul_left] at h_dvd_p_pow_mul

/-- For `y` in `B⁺`, `θ y = 0` if and only if `ξ` divides `y` in `B⁺`; that is, the kernel of
`θ : B⁺ → ℂ_p` is `ξ B⁺`. -/
@[local simp ←]
lemma thetaBPlus_eq_zero_iff : thetaBPlus y = 0 ↔ ↑xi ∣ y := by
  constructor
  · intro hy
    -- On `A_inf` the kernel of `θ` is generated by `ξ`. This passes to `B⁺` by
    -- `dvd_of_thetaBPlus_frobEnd_eq_zero` with no Frobenius twist, that is, for `s = 0`.
    refine y.dvd_of_thetaBPlus_frobEnd_eq_zero (s := 0) (fun {a} ha ↦ ?_) fun _ ↦ hy
    have h_theta : theta a = 0 := ha 0
    exact theta_eq_zero_iff_xi_dvd.mp h_theta
  · rintro ⟨c, rfl⟩
    simp [theta_xi]

/-- Let `a ∈ A_inf`. An element `y` of `B⁺` divisible by `(ξ - p a) ^ n` for every `n` is zero. -/
lemma BPlus.eq_zero_of_forall_pow_dvd (a : Ainf)
    (h_pow_dvd : ∀ n : ℕ, algebraMap Ainf BPlus (xi - p * a) ^ n ∣ y) :
    y = 0 := by
  -- Write `p ^ n * y = p ^ k * c` with `c` in `A = Amax` not divisible by `p`. As
  -- `ξ - p a = p (X - a)`, all powers of `X - a` divide `c`, hence its nonzero image in the
  -- polynomial ring `A / p`: absurd.
  by_contra hy
  obtain ⟨n, b, hb⟩ := y.exists_p_pow_mul_eq_amax
  have hb_ne : b ≠ 0 := by
    rintro rfl
    have h_zero : (p : BPlus) ^ n * y = 0 := by rwa [algebraMap.coe_zero] at hb
    exact hy ((BPlus.isUnit_p.pow n).mul_right_eq_zero.mp h_zero)
  have h_not_dvd : ¬∀ m : ℕ, (p : Amax) ^ m ∣ b := mt Adic.eq_zero_of_forall_pow_dvd hb_ne
  obtain ⟨k, c, rfl, hc⟩ := exists_eq_pow_mul_of_not_forall_dvd _ b h_not_dvd
  -- `F : A → (A_inf / (p, ξ))[X]` has kernel `p A` and sends `P (ξ / p)` to the reduction of `P`
  obtain ⟨F, hF, hF_ker⟩ := Amax.exists_reduction_mod_p (p := p)
  -- divisibility holds in `BPlus`, where `p` is a unit
  have h_loc (m : ℕ) : algebraMap Amax BPlus (aeval Amax.xiDivP ((.X - C a) ^ m)) ∣ ↑c := by
    have h_dvd : algebraMap Ainf BPlus (xi - p * a) ^ m ∣ y := h_pow_dvd m
    grw [algebraMap_apply _ Amax, Dvd.intro_left _ hb] at h_dvd
    simpa [← mul_sub, mul_pow, IsUnit.pow] using h_dvd
  -- the quotient lies in `A`, since `(X - a) ^ m` is monic (`Amax.p_pow_dvd_of_dvd_aeval_mul`)
  have h_int (m : ℕ) : aeval Amax.xiDivP ((.X - C a) ^ m) ∣ c := by
    -- `hw : c = (X - a) ^ m * w` in `B⁺`
    obtain ⟨w, hw⟩ := h_loc m
    obtain ⟨l, d, hd⟩ := w.exists_p_pow_mul_eq_amax
    have h_mul_eq : aeval Amax.xiDivP ((.X - C a) ^ m) * d = p.cast ^ l * c := by
      apply injective_Amax_BPlus
      calc ((aeval Amax.xiDivP ((.X - C a) ^ m) * d : Amax) : BPlus)
          = algebraMap Amax BPlus (aeval Amax.xiDivP ((.X - C a) ^ m)) * (p ^ l * w) := by
            rw [algebraMap.coe_mul, ← hd]
        _ = p ^ l * c := by
            rw [hw]
            ring
        _ = ((p.cast ^ l * c : Amax) : BPlus) := by
            push_cast
            rfl
    obtain ⟨e, he⟩ : (p : Amax) ^ l ∣ d :=
      d.p_pow_dvd_of_dvd_aeval_mul ((monic_X_sub_C a).pow m) l ⟨c, h_mul_eq⟩
    have hw_eq : w = (e : BPlus) := by
      have h_mul : (p : BPlus) ^ l * w = (p : BPlus) ^ l * e := by
        rw [hd, he]
        push_cast
        rfl
      exact (BPlus.isUnit_p.pow l).mul_left_cancel h_mul
    refine ⟨e, injective_Amax_BPlus ?_⟩
    show (c : BPlus) = ((aeval Amax.xiDivP ((.X - C a) ^ m) * e : Amax) : BPlus)
    rw [hw, hw_eq, algebraMap.coe_mul]
  -- a nonzero polynomial is not divisible by `X - a` to its root multiplicity plus one
  have hFc_ne : F c ≠ 0 := fun h_zero ↦ hc ((hF_ker c).mpr h_zero)
  set r : ℕ := rootMultiplicity (Ideal.Quotient.mk (span {(p : Ainf), xi}) a) (F c) + 1
  have h_map : F (aeval Amax.xiDivP ((.X - C a) ^ r)) ∣ F c := map_dvd F (h_int r)
  rw [hF] at h_map
  have h_dvd_F : (Polynomial.X - C (Ideal.Quotient.mk (span {(p : Ainf), xi}) a)) ^ r ∣ F c := by
    simpa using h_map
  exact pow_rootMultiplicity_not_dvd hFc_ne _ h_dvd_F

-- The module `Ainf` is given explicitly in `IsHausdorff.eq_iff_smodEq`, so that the separatedness
-- used is that of `Ainf`, not of `Amax`.
open scoped Classical in
instance : FaithfulSMul Ainf BPlus := by
  refine .of_injective (ofId Ainf BPlus) (injective_Amax_BPlus.comp ?_)
  -- elements with the same image in `Amax` agree modulo every `(p, ξ) ^ m`
  -- (`mem_span_pow_of_p_pow_dvd`), and `Ainf` is `(p, ξ)`-adically separated
  simp_all [Injective, IsHausdorff.eq_iff_smodEq (I := span {↑p, xi}) (M := Ainf),
    mem_span_pow_of_p_pow_dvd, SModEq.sub_mem]

lemma BPlus.mu_ne_zero : (mu : BPlus) ≠ 0 := mod_cast ne_zero_of_map constantCoeff_mu_ne_zero

open scoped Classical in
/-- The isomorphism of `ℚ_p`-algebras `B⁺ ⧸ span {ξ} ≃ₐ[ℚ_[p]] ℂ_[p]` induced by the surjective
map `θ : B⁺ → ℂ_p`, whose kernel is generated by `ξ`. -/
def thetaEquiv :=
  (quotientEquivAlgOfEq ℚ_[p] (by aesop (add simp mem_span_singleton) : span {↑xi} = _)).trans
    (quotientKerAlgEquivOfSurjective thetaBPlus_surjective)

/-- The ring homomorphism `θ` from `B_dR⁺` to `ℂ_p`: the projection to `B⁺ / ξ B⁺` followed by
the isomorphism `thetaEquiv` of that quotient with `ℂ_p`. -/
def thetaBdR : BdRPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  AlgHom.comp thetaEquiv ⟨(AdicCompletion.evalOneₐ (span {(algebraMap Ainf BPlus) xi})).toRingHom,
    by tauto⟩

/-- On `B⁺`, `θ` of `B_dR⁺` is `θ` of `B⁺`. -/
@[simp]
lemma thetaBdR_algebraMap_BPlus : thetaBdR y = thetaBPlus y := (rfl)

/-- On `A_inf`, `θ` of `B_dR⁺` is Fontaine's `θ` followed by the inclusion of `O_C` into `ℂ_p`. -/
@[simp]
lemma thetaBdR_ainf : thetaBdR a = (theta a).val := thetaBPlus_ainf a

/-- For `y` in `B⁺` and a natural number `n`, `ξ ^ n` divides the image of `y` in `B_dR⁺` if and
only if `ξ ^ n` divides `y` in `B⁺`. -/
lemma BdRPlus.xi_pow_dvd_iff {n : ℕ} : (xi : BdRPlus) ^ n ∣ y ↔ (xi : BPlus) ^ n ∣ y :=
  pow_dvd_iff (y := y)

open BdRPlus

/-- Every element of `B_dR⁺` is congruent modulo `ξ ^ n` to an element of `B⁺`. -/
lemma BdRPlus.exists_xi_pow_dvd_sub (x : BdRPlus) (n : ℕ) :
    ∃ y : BPlus, (xi : BdRPlus) ^ n ∣ x - y :=
  Adic.exists_approx x n

/-- For every `x` in `B_dR⁺` and every natural number `n` there are a natural number `m` and `r`
in `A_inf` such that `ξ ^ n` divides `p ^ m * x - r` in `B_dR⁺`. -/
lemma BdRPlus.exists_Ainf_approx (x : BdRPlus) (n : ℕ) :
    ∃ m : ℕ, ∃ r : Ainf, (xi : BdRPlus) ^ n ∣ p ^ m * x - r := by
  -- approximate `x` by `z ∈ BPlus`, and `p ^ m * z` by `a` modulo `μ ^ n = (ξ τ) ^ n`
  -- `hz : x - z = ξ ^ n * c`
  obtain ⟨z, c, hz⟩ := x.exists_xi_pow_dvd_sub n
  obtain ⟨m, a, v, -, ha⟩ : ∃ (m : ℕ) (a : Ainf), ∃ v ∈ amaxImage,
      p ^ m * z = a + p ^ m * mu ^ n * v := by
    simpa using z.exists_Ainf_approx 0 n
  refine ⟨m, a, ?_⟩
  -- in `B_dR⁺`, `p ^ m z = a + p ^ m ξ ^ n τ ^ n v`, as `μ = ξ τ`
  have h_z : (p : BdRPlus) ^ m * z = a + p ^ m * (xi ^ n * tau ^ n) * v := by
    simpa [← xi_mul_tau, mul_pow, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap BPlus BdRPlus) ha
  -- so `p ^ m x - a = p ^ m (x - z) + p ^ m μ ^ n v`, and `ξ ^ n` divides `x - z`
  have h_eq : (p : BdRPlus) ^ m * x - a = xi ^ n * (p ^ m * c + p ^ m * tau ^ n * v) := by
    linear_combination (p : BdRPlus) ^ m * hz + h_z
  rw [h_eq]
  exact dvd_mul_right _ _

/-- For `x` in `B_dR⁺`, `θ x = 0` if and only if `ξ` divides `x`: the kernel of
`θ : B_dR⁺ → ℂ_p` is `ξ B_dR⁺`. -/
@[local simp ←]
lemma thetaBdR_eq_zero_iff : thetaBdR x = 0 ↔ ↑xi ∣ x := by
  -- `x = y + ξ c` with `y ∈ B⁺`; both sides of the statement for `x` are those for `y`, and there
  -- the statement is `thetaBPlus_eq_zero_iff`
  -- `hc : x - y = ξ ^ 1 * c`
  obtain ⟨y, c, hc⟩ := x.exists_xi_pow_dvd_sub 1
  have hx : x = y + xi * c := by linear_combination hc
  have h_theta : thetaBdR x = thetaBPlus y := by simp [hx, theta_xi]
  have h_dvd_y : (xi : BdRPlus) ∣ y ↔ (xi : BPlus) ∣ y := by
    simpa only [pow_one] using xi_pow_dvd_iff (y := y) (n := 1)
  have h_dvd : (xi : BdRPlus) ∣ x ↔ (xi : BPlus) ∣ y := by
    rw [hx, dvd_add_left (dvd_mul_right _ _), h_dvd_y]
  rw [h_theta, h_dvd, thetaBPlus_eq_zero_iff]

/-- An element `x` of `B_dR⁺` is a unit if and only if `θ x ≠ 0`. -/
@[simp]
lemma BdRPlus.isUnit_iff : IsUnit x ↔ thetaBdR x ≠ 0 := by
  constructor
  · intro hx_unit
    exact (hx_unit.map thetaBdR).ne_zero
  · intro hx
    -- if `θ b = (θ x)⁻¹`, then `x * b ≡ 1` modulo `ξ`; by `ξ`-adic completeness `x * b` is a unit
    obtain ⟨b, hb⟩ : ∃ b : BPlus, thetaBPlus b = (thetaBdR x)⁻¹ := thetaBPlus_surjective _
    have h_theta : thetaBdR (x * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, thetaBdR_algebraMap_BPlus, hb, mul_inv_cancel₀ hx, sub_self]
    have h_dvd : (xi : BdRPlus) ∣ x * b - 1 := thetaBdR_eq_zero_iff.mp h_theta
    -- The `ξ`-adic completeness of `B_dR⁺` is given explicitly.
    have h_unit : IsUnit (x * b) :=
      @isUnit_of_dvd_sub _ _ _ _ _ isAdicComplete isUnit_one h_dvd
    exact isUnit_of_mul_isUnit_left h_unit

/-- Every nonzero element of `B_dR⁺` is a power of `ξ` times a unit. -/
lemma BdRPlus.exists_associated_xi_pow (hx : x ≠ 0) : ∃ n : ℕ, Associated (xi ^ n : BdRPlus) x := by
  -- `x = ξ ^ n * u` with `ξ ∤ u`, that is, `θ u ≠ 0`: so `u` is a unit
  have h_not_dvd : ¬∀ m : ℕ, (xi : BdRPlus) ^ m ∣ x :=
    fun h_all ↦ hx (Adic.eq_zero_of_forall_pow_dvd h_all)
  obtain ⟨n, u, rfl, hu⟩ := exists_eq_pow_mul_of_not_forall_dvd (xi : BdRPlus) x h_not_dvd
  have hu_unit : IsUnit u := by
    rw [isUnit_iff, Ne, thetaBdR_eq_zero_iff]
    exact hu
  exact ⟨n, associated_mul_unit_right _ _ hu_unit⟩

open scoped Classical in
instance [FaithfulSMul R BPlus] : FaithfulSMul R BdRPlus := by
  -- an element of `BPlus` that vanishes in `BdRPlus` is divisible by all powers of `ξ`
  refine .of_injective (toAlgHom R BPlus BdRPlus) ((injective_iff_map_eq_zero _).2 fun y hy ↦ ?_)
  apply BPlus.eq_zero_of_forall_pow_dvd 0
  intro n
  have hy_zero : (y : BdRPlus) = 0 := by simpa using hy
  have h_dvd : (xi : BdRPlus) ^ n ∣ y := by
    rw [hy_zero]
    exact dvd_zero _
  simpa using xi_pow_dvd_iff.mp h_dvd

/-! ### `B_dR⁺` is a discrete valuation ring; the period rings are domains -/

/-- The element `ξ` is prime in `B_dR⁺`. -/
lemma BdRPlus.prime_xi : Prime (xi : BdRPlus) := by
  simp [Prime, Ainf.prime_xi.ne_zero, -isUnit_map_iff]

instance : IsDomain BdRPlus := by
  have h_nontrivial : Nontrivial BdRPlus := ⟨xi, 0, prime_xi.ne_zero⟩
  -- nonzero `x`, `y` are associated to powers of `ξ`, so `x * y` is too, and `ξ` is not nilpotent
  have h_noZeroDivisors : NoZeroDivisors BdRPlus := by
    refine ⟨?_⟩
    by_contra! ⟨x, y, hxy, hx, hy⟩
    obtain ⟨m, hm⟩ := exists_associated_xi_pow hx
    obtain ⟨n, hn⟩ := exists_associated_xi_pow hy
    have h_assoc : Associated ((xi : BdRPlus) ^ m * xi ^ n) (x * y) := hm.mul_mul hn
    -- `A_inf → B_dR⁺` is injective, and `ξ ≠ 0` in the domain `A_inf`
    simp [hxy, ← map_pow, ← map_mul, Ainf.prime_xi.ne_zero] at h_assoc
  exact NoZeroDivisors.to_isDomain _

instance : IsDiscreteValuationRing BdRPlus :=
  .ofHasUnitMulPowIrreducibleFactorization
    ⟨(xi : BdRPlus), prime_xi.irreducible, exists_associated_xi_pow⟩

instance : IsDomain BPlus := .of_faithfulSMul _ BdRPlus

instance : IsDomain Amax := injective_Amax_BPlus.isDomain

instance : CharZero Amax := thetaAmax.charZero

instance : IsDomain Bmax := isDomain _ mu_ne_zero

/-- The natural map from `B⁺ = Amax[1/p]` to Colmez's period ring `B = B⁺[1/μ]` (`Bmax`) is
injective, since `B⁺` is a domain and `μ ≠ 0`. Here `Amax` is the p-adic completion of
`A_inf[X]/(pX − ξ)`, and `μ = [ε] − 1` (`mu`), where `[ε]` is a Teichmüller lift. -/
lemma injective_BPlus_Bmax : Injective ((↑) : BPlus → Bmax) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors mu_ne_zero)

/-- Let `Λ` be a ring that is complete for a maximal ideal `I = (p)`, and let the period ring `A`
be a `Λ`-algebra. Then `A` has an `I`-adic topological basis over `Λ` (`NumberFields.Lift.AdicBasis`):
vectors whose finite combinations are dense, with coordinate forms. -/
lemma Amax.nonempty_adicBasis (Λ : Type) [CommRing Λ] [Algebra Λ Amax] {I : Ideal Λ}
    (hI_span : I = span {(p : Λ)}) [I.IsMaximal] [IsAdicComplete I Λ] :
    Nonempty (Lift.AdicBasis I Amax) := by
  -- `Lift.exists_adicBasis` for the generators `0, p` of `I` (in this order) and no given vectors;
  -- its hypotheses then only ask that `p` is regular on `Amax`
  have hI : I = span {0, (p : Λ)} := hI_span.trans span_insert_zero.symm
  have h_regular : ∀ a b : Amax, (p : Λ) • a = (0 : Λ) • b → ∃ c : Amax, a = (0 : Λ) • c := by
    simp [NeZero.ne, smul_def]
  exact (Lift.exists_adicBasis hI h_regular ∅ (by simp) (by simp)).nonempty

end PadicHodge.Period

end BdRPlus

end
