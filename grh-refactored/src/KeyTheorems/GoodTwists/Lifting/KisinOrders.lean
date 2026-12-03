module

public import Lib.PadicHodge.Kisin.FrameTheorem

/-!
# Orders on localized Kisin lattices

A vector is in `L.withOrders i c` when it is at the letter `i` and the values at each
level `a` and jump `u` lie in `hodgeFil (c a u)`.

## Relation to the literature

Source: new. Orders on localized Kisin lattices, part of the local loss bound of this proof.
-/

@[expose] public section

open New

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart
end New.Lift.KummerChart
namespace New.Lift.KummerChart.JumpLattice
end New.Lift.KummerChart.JumpLattice
namespace New.Lift.KummerChart.JumpLattice.Hom
end New.Lift.KummerChart.JumpLattice.Hom

namespace GoodTwists
namespace Lift
section  -- declarations of `New.Lift.KummerChart`
open New.Lift.KummerChart
open New.Lift
open New.Lift.KummerChart

open Period MulAction Pointwise Submodule Set FrobGroup NeZero MulSemiringAction Polynomial Finset
  Algebra LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

/-- The cost c_a(n) of the step n at p_a = φ^a(E): c_a(n) = v_p(n) + d + 3a, with v_p(0) = 0. Here
d = `k.differentBound` is 0 if the ramification index e of the chart is 1, and v_p(e) + 1
otherwise. -/
def _root_.New.Lift.KummerChart.cost (a : ℕ) (n : ℤ) : ℕ := padicValInt p n + (k.differentBound + 3 * a)

/-- For a unit `ω` and an integer `n`, the elements `ω ^ |n| - 1` and `ω ^ n - 1` are associated:
for negative `n` they differ by the unit `-ω ^ n`. -/
lemma _root_.New.Lift.KummerChart.associated_pow_natAbs_sub_one {R : Type*} [CommRing R] (ω : Rˣ) (n : ℤ) :
    Associated (ω.val ^ n.natAbs - 1) ((ω ^ n).val - 1) := by
  cases n with
  | ofNat m => simp
  | negSucc m => exact ⟨-ω⁻¹ ^ (m + 1), by simp [sub_mul, ← mul_pow]⟩

/-- If `g` in the Galois group `Γ'` of the chart multiplies `E` by `ω`, then `ω - 1` is divisible
by the product `k.zTau` of the coordinate `z` with the element `τ = [ε^{1/p}] - 1` of `A_inf`. -/
lemma _root_.New.Lift.KummerChart.zTau_dvd_sub_one_of_mul_eq_smul_E {g : k.subgroup} {ω : Ainf}
    (hω : k.E.val * ω = toGp g.val • k.E.val) : k.zTau ∣ ω - 1 := by
  have h_dvd : k.zTau * k.E.val ∣ toGp g.val • k.E.val - k.E.val :=
    zTau_mul_E_dvd_smul_sub ⟨inr g.val, g, rfl⟩ k.E
  rwa [← hω, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at h_dvd

/-- Let `g` in the Galois group `Γ'` of the Kummer chart multiply the coordinate `z` by
`[ε] ^ p ^ a` and `E` by `ω`. Then `θ (ω - 1)` divides `p ^ (d + a) θ(δ)` in `O_C`. Here `θ` is
Fontaine's map `A_inf → O_C`, `δ = k.zTau` is the product of `z` with the element
`τ = [ε^{1/p}] - 1` of `A_inf`, and `d = differentBound` bounds the different of the chart. -/
lemma _root_.New.Lift.KummerChart.theta_sub_one_dvd_pow_mul_theta_zTau {g : k.subgroup} {ω : Ainf}
    (hz : toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp g.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by
  -- Apply Taylor's formula at `z` to a polynomial `F` with `F(z) = E G` and
  -- `θ F'(z) ∣ p ^ differentBound`, divide by `E` and apply `θ`.
  obtain ⟨F, ⟨G, hG : aeval k.z F = k.E * G⟩, hF'⟩ := k.exists_derivative_dvd_p_pow
  obtain ⟨u, hu⟩ : ∃ u : Ainfˣ, k.E.val * tau * u = mu := k.associated_E_mul_tau_mu
  let w : Ainf :=
    tau * u * (∑ j ∈ Finset.range (p ^ a), WittVector.teichmuller p epsTilt ^ j) * k.z.val
  have h_diff : toGp g.val • k.z.val - k.z.val = k.E.val * w := by
    rw [hz, ← sub_one_mul, ← mul_geom_sum, ← mu, ← hu]
    ring
  have h_theta_w : theta w = theta tau * theta u * p ^ a * theta k.z := by simp [w]
  have h_aeval : aeval (toGp g.val • k.z.val) F = toGp g.val • aeval k.z.val F :=
    aeval_algHom_apply (AlgHom.mk (toRingHom (Gp p) Ainf (toGp g.val)) (fixes g).1) k.z.val F
  obtain ⟨r, h_taylor⟩ : ∃ r : Ainf, aeval (k.z.val + k.E.val * w) F =
      aeval k.z.val F + aeval k.z.val F.derivative * (k.E.val * w) + r * (k.E.val * w) ^ 2 := by
    obtain ⟨r, hr⟩ := (F.map (algebraMap (WittFq k.f) Ainf)).binomExpansion k.z.val (k.E.val * w)
    exact ⟨r, by simpa only [derivative_map, eval_map_algebraMap] using hr⟩
  have h_div : ω * toGp g.val • G.val =
      G.val + (aeval k.z F.derivative).val * w + k.E.val * (r * w ^ 2) := by
    rw [add_eq_of_eq_sub' h_diff.symm, h_aeval] at h_taylor
    have hFz : aeval k.z.val F = k.E.val * G.val := by simp [hG]
    simp only [hFz, aeval_subalgebra_coe, smul_mul', ← hω] at h_taylor ⊢
    apply mul_left_cancel₀ k.E_ne_zero
    linear_combination h_taylor
  -- `θ` kills `E`, and `g` fixes `θ G`
  have h_theta : theta (ω - 1) * theta G = theta (aeval k.z F.derivative).val * theta w := by
    simpa [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes g), sub_mul, sub_eq_iff_eq_add'] using
      congrArg theta h_div
  calc theta (ω - 1) ∣ theta (aeval k.z F.derivative).val * theta w := Dvd.intro _ h_theta
    _ ∣ p ^ k.differentBound * theta w := mul_dvd_mul_right hF' _
    _ = p ^ (k.differentBound + a) * theta k.zTau * theta u := by
      rw [h_theta_w, zTau, map_mul]
      ring
    _ ∣ p ^ (k.differentBound + a) * theta k.zTau := (u.isUnit.map theta).mul_right_dvd.2 dvd_rfl

/-- Let `r` in `A_inf` be divisible by `k.zTau`, the product of the coordinate `z` of the Kummer
chart with the element `τ = [ε^{1/p}] - 1` of `A_inf`. Then `p θ(r) θ(z)` divides `θ(r) ^ p` in
`O_C`, for Fontaine's map `θ : A_inf → O_C`. -/
lemma _root_.New.Lift.KummerChart.p_mul_theta_mul_theta_z_dvd_pow {r : Ainf} (hr : k.zTau ∣ r) :
    p * theta r * theta k.z ∣ theta r ^ p := by
  -- For `r = τ z d`: `p θτ ∣ θτ ^ p` as `(θτ + 1) ^ p = 1`, and `θz ^ 2 ∣ θz ^ p`, `θd ∣ θd ^ p`.
  obtain ⟨d, rfl⟩ := hr
  have h_root : (theta tau + 1) ^ p = 1 := by
    simp [tau, ← map_pow, show PreTilt.untilt (epsRoot ^ p) = 1 from untilt_epsTilt]
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq P.out (theta tau) 1
  have h_tau : p * theta tau ∣ theta tau ^ p := ⟨-t, by linear_combination h_root - ht⟩
  calc p * theta (k.zTau * d) * theta k.z
      = p * theta tau * theta k.z ^ 2 * theta d := by
        rw [zTau, map_mul, map_mul]
        ring
    _ ∣ theta tau ^ p * theta k.z ^ p * theta d ^ p :=
        mul_dvd_mul (mul_dvd_mul h_tau (pow_dvd_pow _ P.out.two_le))
          (dvd_pow_self _ P.out.ne_zero)
    _ = theta (k.zTau * d) ^ p := by rw [zTau, map_mul, map_mul, mul_pow, mul_pow]

/-- For the product `k.zTau` of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1` in `A_inf`,
the image under `θ` divides `p ^ (2 a)` times the image under `thetaPhiInv a = θ ∘ φ^{-a}`. -/
lemma _root_.New.Lift.KummerChart.theta_zTau_dvd_pow_mul_thetaPhiInv :
    theta k.zTau ∣ p ^ (2 * a) * thetaPhiInv a k.zTau := by
  cases a with
  | zero => simp [thetaPhiInv]
  | succ a =>
    have h_sq : theta k.zTau ∣ p ^ 2 := by
      grw [zTau, map_mul, k.theta_z_dvd_p, tau_dvd_xi_sub_p]
      simp [sq]
    exact (h_sq.trans (pow_dvd_pow _ (by lia))).mul_right _

/-- The data for the step n ≠ 0 of the depth lemma at p_a = φ^a(E) (`k.frobE a`): an element g of
the Galois group Γ' of the chart (`k.galMonoid`) that multiplies p_a by a unit ω and acts trivially
on the ring S of the chart modulo p_a, the quotient X of ω^n − 1 by δ = zτ (`k.zTau`), and an
inverse υ of X modulo p_a up to the factor p^c, c = `cost a n`. -/
structure _root_.New.Lift.KummerChart.IsDepthStep (a : ℕ) (n : ℤ) (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf) : Prop where
  /-- g multiplies p_a by ω. -/
  smul_frobE : g • (k.frobE a).val = ω.val * (k.frobE a).val
  /-- g acts trivially on S modulo p_a. -/
  frobE_dvd_smul_sub : ∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val
  /-- υX ≡ p^c modulo p_a. -/
  frobE_dvd_mul_sub_pow : (k.frobE a).val ∣ υ * X - p ^ cost a n
  /-- δX = ω^n − 1. -/
  zTau_mul_eq_pow_sub_one : k.zTau * X = (ω ^ n).val - 1

/-- For an integer n ≠ 0 there are g in the Galois group Γ' of the Kummer chart (`k.galMonoid`), a
unit ω of A_inf and υ, X in A_inf that form a depth step at p_a = φ^a(E): g p_a = ω p_a, g acts
trivially on the ring S = Λ⟦z⟧ of the chart modulo p_a, υX ≡ p^c modulo p_a, and δX = ω^n − 1. Here
δ = `k.zTau` is the product of the coordinate z with the element τ = [ε^{1/p}] − 1 of A_inf. The
exponent c = `cost a n` is v_p(n) + d + 3a, where d = `k.differentBound` is 0 if the ramification
index e of the chart is 1, and v_p(e) + 1 otherwise. -/
lemma _root_.New.Lift.KummerChart.exists_isDepthStep (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf), IsDepthStep a n g ω υ X := by
  -- Take `g` with `g z = [ε] ^ p ^ a z` and `g E = E ω`; the unit asked for is `φ ^ a ω`. Taylor's
  -- formula bounds `θ ω - 1`, `lifting_the_exponent` bounds `θ (ω ^ n - 1)`, and cancelling
  -- `θ φ⁻ᵃ zTau ≠ 0` shows that `θ φ⁻ᵃ X` divides `p ^ cost`; `υ` lifts the quotient.
  obtain ⟨g, hz⟩ : ∃ g : k.subgroup,
      toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val :=
    k.exists_smul_z (p ^ a)
  obtain ⟨ω, hω⟩ : ∃ ω : Ainfˣ, k.E.val * ω = toGp g.val • k.E.val :=
    k.associated_smul_E (toGp g.val)
  have h_dvd : k.zTau ∣ ω - 1 := zTau_dvd_sub_one_of_mul_eq_smul_E hω
  have h_assoc := associated_pow_natAbs_sub_one ω n
  obtain ⟨X, hX⟩ : k.zTau ∣ φ ^ a • ((ω ^ n).val - 1) := by
    have h_dvd_zpow : k.zTau ∣ (ω ^ n).val - 1 :=
      (h_dvd.trans (sub_one_dvd_pow_sub_one ω.val n.natAbs)).trans h_assoc.dvd
    exact (k.zTau_dvd_phi_pow_smul a).trans
      (_root_.map_dvd (toRingHom (FrobGroup Γ) Ainf (φ ^ a)) h_dvd_zpow)
  have h_lte : theta (ω ^ n.natAbs - 1) ∣ p ^ padicValNat p n.natAbs * theta (ω - 1) :=
    lifting_the_exponent theta_surjective ω k.z k.not_isUnit_z (dvd_of_mul_left_dvd h_dvd)
      (p_mul_theta_mul_theta_z_dvd_pow h_dvd) (Int.natAbs_ne_zero.2 hn)
  have hX_dvd : thetaPhiInv a X ∣ p ^ cost a n := by
    have h_ne : thetaPhiInv a k.zTau ≠ 0 := mt frobE_dvd_iff.2 (not_frobE_dvd_zTau a)
    rw [← mul_dvd_mul_iff_left h_ne]
    calc thetaPhiInv a k.zTau * thetaPhiInv a X
        = theta ((ω ^ n).val - 1) := by rw [← map_mul, ← hX, thetaPhiInv_phi_pow]
      _ ∣ p ^ padicValNat p n.natAbs *
          (p ^ (k.differentBound + a) * (p ^ (2 * a) * thetaPhiInv a k.zTau)) := by
        grw [h_assoc.dvd', h_lte, theta_sub_one_dvd_pow_mul_theta_zTau a hz hω,
          theta_zTau_dvd_pow_mul_thetaPhiInv a]
      _ = thetaPhiInv a k.zTau * p ^ cost a n := by
        rw [cost, padicValInt]
        ring
  obtain ⟨υ, hυ⟩ : ∃ υ : Ainf, (p : OC) ^ cost a n = thetaPhiInv a X * theta υ :=
    theta_surjective.exists.1 hX_dvd
  let g' : k.galMonoid := ⟨inr g.val, g, rfl⟩
  have hg' (r : Ainf) : g' • r = toGp g.val • r := JumpLattice.inr_smul g.val
  let ω' : Ainfˣ := Units.map (toRingHom (FrobGroup Γ) Ainf (φ ^ a)).toMonoidHom ω
  refine ⟨g', ω', φ ^ a • υ, X, ?_, fun s ↦ ?_, ?_, ?_⟩
  · rw [val_frobE, smul_phi_pow_comm, hg', ← hω]
    simp [ω', mul_comm]
  · -- it is enough that `g z ≡ z`, and `[ε] ^ p ^ a = φ ^ a [ε] ≡ 1` modulo `p_a`
    have hz_dvd : (k.frobE a).val ∣ toGp g.val • k.z.val - k.z.val := by
      simp [hz, frobE_dvd_iff, ← New.Lift.iterate_frobEnd_teichmuller, ← phi_pow_smul]
    rw [hg']
    exact k.dvd_smul_sub_of_fixesLambda hz_dvd (fixes g).1 s
  · simp [frobE_dvd_iff, hυ, mul_comm]
  · simp [ω', ← hX, smul_sub, ← map_zpow]

omit [KummerChart Γ] in
/-- The image under `thetaPhiInv a = θ ∘ φ^{-a}` of the Teichmüller lift `[ε]` of
`epsTilt = (1, ζ_p, ζ_{p²}, …)` is a primitive `p ^ a`-th root of unity. -/
lemma _root_.New.Lift.KummerChart.isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt :
    IsPrimitiveRoot (thetaPhiInv a (WittVector.teichmuller p epsTilt)) (p ^ a) := by
  let s : Multiplicative ℚ := .ofAdd ((p : ℚ) ^ a)⁻¹
  have h_image : (epsPow s).untilt = thetaPhiInv a (WittVector.teichmuller p epsTilt) := by
    simp [s, ← theta_teichmuller, ← thetaPhiInv_phi_pow a, phi_pow_smul, ne, ← map_pow,
      ← ofAdd_nsmul]
  have h_den : s.toAdd.den = p ^ a := by simp [s, ne]
  simpa only [h_image, h_den] using isPrimitiveRoot_untilt_epsPow s

/-- If `ζ` is a primitive `q`-th root of unity in a domain, `q ∣ N` and `q ∤ m`, then the sum of
`(ζ ^ m) ^ l` over `l < N` vanishes. -/
lemma _root_.New.Lift.KummerChart.sum_pow_eq_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {q N m : ℕ} (hζ : IsPrimitiveRoot ζ q) (hN : q ∣ N) (hm : ¬q ∣ m) :
    ∑ l : Fin N, (ζ ^ m) ^ l.val = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.2 (mt (hζ.pow_eq_one_iff_dvd m).1 hm) : ζ ^ m - 1 ≠ 0)
  rw [← sum_range, mul_geom_sum, pow_right_comm, (hζ.pow_eq_one_iff_dvd N).2 hN]
  simp

/-- The Galois elements for the step n = 0 of the depth lemma. There are p^c elements t_l of the
Galois group Γ' of the chart (`k.galMonoid`) such that for every s in the ring S of the chart and
every g in Γ' one has g(∑_l t_l s) ≡ ∑_l t_l s modulo p_a = φ^a(E) (`k.frobE a`). The exponent
c = `cost a 0` is d + 3a, where d = `k.differentBound` is 0 if the ramification index e of the chart
is 1, and v_p(e) + 1 otherwise. -/
lemma _root_.New.Lift.KummerChart.exists_frobE_dvd_smul_sum_sub_sum (a : ℕ) :
    ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
      (k.frobE a).val ∣
        g • ∑ l : Fin (p ^ cost a 0), t l • s.val - ∑ l : Fin (p ^ cost a 0), t l • s.val := by
  -- Modulo `k.frobE a`, that is after `thetaPhiInv a`, write `s` as a polynomial `∑ w m • z ^ m`.
  -- The element `t l` multiplies `z` by `ζ ^ l`, with `ζ` a primitive `p ^ a`-th root of unity,
  -- so the sum over `l` keeps only the `m` divisible by `p ^ a`; `k.galMonoid` fixes these terms.
  have h_exists (l : Fin (p ^ cost a 0)) : ∃ t : k.subgroup,
      toGp t.val • k.z.val = WittVector.teichmuller p epsTilt ^ l.val * k.z.val :=
    k.exists_smul_z l.val
  choose t ht using h_exists
  refine ⟨fun l ↦ ⟨_, t l, rfl⟩, ?_⟩
  rintro ⟨_, g, rfl⟩ s
  let w (i : Fin (p ^ a * k.e)) := (k.weierstrassRemainder a s).coeff i
  have h_dvd : k.frobE a ∣ s - ∑ i : Fin (p ^ a * k.e), w i • k.z ^ i.val :=
    ⟨k.weierstrassQuotient a s, k.sub_sum_weierstrassRemainder a rfl s⟩
  have hw : thetaPhiInv a s = ∑ m : Fin (p ^ a * k.e), thetaPhiInv a (w m • k.z.val ^ m.val) := by
    simpa [frobE_dvd_iff, k.dvd_iff_coe_dvd, sub_eq_zero] using h_dvd
  let avg (y : OC) : OC := ∑ l : Fin (p ^ cost a 0), toGp (t l).val • y
  let term (m : Fin (p ^ a * k.e)) : OC := thetaPhiInv a (w m • k.z.val ^ m.val)
  suffices h_term : ∀ m : Fin (p ^ a * k.e), toGp g.val • avg (term m) = avg (term m) by
    have h_avg : avg (thetaPhiInv a s) = ∑ m : Fin (p ^ a * k.e), avg (term m) := by
      simpa only [avg, hw, smul_sum] using sum_comm
    have h_fix : toGp g.val • avg (thetaPhiInv a s) = avg (thetaPhiInv a s) := by
      simp only [h_avg, smul_sum, h_term]
    simpa [avg, frobE_dvd_iff, sub_eq_zero] using h_fix
  intro m
  by_cases h_dvd : p ^ a ∣ m
  · -- `z ^ p ^ a = φ ^ a z` has image `θ z`, which all of `k.galMonoid` fixes
    obtain ⟨n, hn⟩ := h_dvd
    simp only [avg, term, hn, pow_mul, ← phi_pow_smul_z]
    simp [smul_def', ← thetaPhiInv_smul, fixes]
  · -- `ζ ^ m ≠ 1` and `a ≤ cost a 0`, so the geometric sum vanishes, and both sides with it
    let ζ : OC := thetaPhiInv a (WittVector.teichmuller p epsTilt)
    have h_geom : ∑ l : Fin (p ^ cost a 0), (ζ ^ m.val) ^ l.val = 0 :=
      sum_pow_eq_zero_of_isPrimitiveRoot (isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt a)
        (pow_dvd_pow p (by simp +arith [cost])) h_dvd
    have h_eigen (l : Fin (p ^ cost a 0)) :
        toGp (t l).val • term m = (ζ ^ m.val) ^ l.val * term m := by
      simp [ht, ζ, term, pow_right_comm _ _ m.val, ← thetaPhiInv_smul, mul_pow, smul_def', fixes,
        mul_left_comm]
    simp [avg, h_eigen, ← sum_mul, h_geom]

section  -- declarations of `New.Lift.KummerChart.JumpLattice`
open New.Lift.KummerChart.JumpLattice
open New.Lift.KummerChart.JumpLattice

/-! ### Lattices with given orders -/

/-- The submodule of the x in A_inf·𝒩 (`L.kisinLocAinf`, for 𝒩 the Kisin module with all φ^a E
inverted) at the letter i with μ(φ^{−a}x) ∈ t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
`i.stepBack a` and all forms μ of type u at that letter. Such x are said to have orders c at i.
A letter is a unit of the field with p^f elements, and `i.stepBack a` is the letter whose p^a-th
power is i. The jumps at a letter j are the elements of `L.jumpSet j`, a finite set of integers that
contains the Hodge–Tate jumps of L above j. -/
def _root_.New.Lift.KummerChart.JumpLattice.withOrders : Submodule Ainf L.Ambient :=
  L.kisinLocAinf ⊓ L.letterPart i ⊓
    { carrier :=
        {x : L.Ambient |
          ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
            L.valueAt a μ x ∈ hodgeFil (c a u)}
      add_mem' := fun hx hy a u hu μ hμ ↦ by simpa using add_mem (hx a u hu μ hμ) (hy a u hu μ hμ)
      zero_mem' := fun a u _ μ _ ↦ by simp
      smul_mem' := fun r x hx a u hu μ hμ ↦ by
        have hr : phiInvToBdR a r ∈ hodgeFil 0 := algebraMap_mem_hodgeFil_zero
        simpa using mul_mem_hodgeFil hr (hx a u hu μ hμ) }

/-- The elements of `L.kisinLoc`, the Kisin module with all `φ^a E` inverted, that lie at the letter
`i` and have the orders `stdOrders l`, which are `0` at `p_a = φ^a E` for `a < l` and `-u` on
the jump `u` for `a ≥ l`. -/
abbrev _root_.New.Lift.KummerChart.JumpLattice.stdOrdersPart (l : ℕ) (i : Letter) : Submodule k.S L.Ambient :=
  L.kisinLoc ⊓ (L.withOrders i (stdOrders l)).restrictScalars k.S

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := rfl

@[simp]
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_zero : L.valueAt 0 μ x = μ x := by simp [valueAt]

/-- If `r` divides `k.frobE a` = φ^a E and `r • x` lies in `L.kisinLocAinf`, then so does `x`. So a
divisor of φ^a E can be cancelled in `L.kisinLocAinf`, where φ^a E is inverted. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.mem_kisinLocAinf_of_smul_of_dvd_frobE {r : Ainf} (hr : r ∣ (k.frobE a).val)
    (hrx : r • x ∈ L.kisinLocAinf) : x ∈ L.kisinLocAinf :=
  mem_saturateBy_of_smul hr (Submonoid.subset_closure (mem_range_self a)) hrx

/-- `(k.frobE a).val • x` lies in `L.kisinLocAinf` if and only if `x` does. So the element
`k.frobE a` = φ^a E can be cancelled in `L.kisinLocAinf`, where it is inverted. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.frobE_smul_mem_kisinLocAinf_iff :
    (k.frobE a).val • x ∈ L.kisinLocAinf ↔ x ∈ L.kisinLocAinf :=
  ⟨mem_kisinLocAinf_of_smul_of_dvd_frobE dvd_rfl, smul_mem _ _⟩

lemma _root_.New.Lift.KummerChart.JumpLattice.mem_kisinLocAinf_of_mem_kisinLoc (hx : x ∈ L.kisinLoc) : x ∈ L.kisinLocAinf := hx.1

lemma _root_.New.Lift.KummerChart.JumpLattice.kisinModule_le_kisinLoc : L.kisinModule ≤ L.kisinLoc :=
  fun _ ⟨h_span, h_val⟩ ↦ ⟨mem_saturateBy_of_mem h_span, h_val⟩

/-- Induction on `L.kisinLoc`, the Kisin module with all `p_a = φ^a E` inverted: a property that
holds on the Kisin module `L.kisinModule` and passes from `p_a • y` to `y` holds on `L.kisinLoc`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.kisinLoc_induction {C : L.Ambient → Prop} (hx : x ∈ L.kisinLoc)
    (h_base : ∀ y ∈ L.kisinModule, C y)
    (h_step : ∀ a : ℕ, ∀ y ∈ L.kisinLoc, C ((k.frobE a).val • y) → C y) : C x := by
  have h_span := mem_kisinLocAinf_of_mem_kisinLoc hx
  revert hx
  exact saturateBy_induction (C := fun y ↦ y ∈ L.kisinLoc → C y) h_span
    (fun z hz_span ⟨_, hz_val⟩ ↦ h_base z ⟨hz_span, hz_val⟩)
    fun a z ih hz ↦ h_step a z hz (ih (smul_mem _ (k.frobE a) hz))

/-- The Kisin module `L.kisinLoc` with all `φ^a E` inverted is stable under multiplication and
division by the integer powers of `k.frobEUnit a`, which is `φ^a E` as a unit of `W(C^♭)`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.frobEUnit_zpow_smul_mem_kisinLoc_iff :
    k.frobEUnit a ^ n • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc := by
  -- `k.frobEUnit a` stabilises `L.kisinLoc`, hence so do its integer powers.
  have h_stab (y : L.Ambient) : k.frobEUnit a • y ∈ L.kisinLoc ↔ y ∈ L.kisinLoc := by
    refine ⟨fun ⟨h_span, h_val⟩ ↦
      ⟨frobE_smul_mem_kisinLocAinf_iff.1 h_span, fun μ hμ ↦ ?_⟩, smul_mem _ (k.frobE a)⟩
    simpa [phiInvToBdR, smul_def'] using
      div_mem (h_val μ hμ) (phiInvToBdR_mem_valueField (k.frobE a))
  exact mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 h_stab) n) x

open New.Lift.KummerChart.JumpLattice.Hom in
/-- The scalar extension `F.wittMap` to W(C^♭) of a map F: L → L′ of lattice data sends
`L.kisinLocAinf`, the A_inf-span of the Kisin module with all φ^a E inverted, into
`L'.kisinLocAinf`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLocAinf {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLocAinf) : F.wittMap x ∈ L'.kisinLocAinf :=
  let ⟨s, hs, hsx⟩ := hx
  ⟨s, hs, by simpa using F.wittMap_mem_kisinAinf hsx⟩

open New.Lift.KummerChart.JumpLattice.Hom in
/-- The scalar extension `F.wittMap` to W(C^♭) of a map F: L → L′ of lattice data sends
`L.kisinLoc`, the Kisin module with all φ^a E inverted, into `L'.kisinLoc`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLoc {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLoc) : F.wittMap x ∈ L'.kisinLoc := by
  -- `F.wittMap` respects the Kisin modules, and `φ^a E` can be cancelled in `L'.kisinLoc`.
  refine kisinLoc_induction (C := fun y : L.Ambient ↦ F.wittMap y ∈ L'.kisinLoc) hx
    (fun y hy ↦ kisinModule_le_kisinLoc (F.wittMap_mem_kisinModule hy)) fun a y _ h_smul ↦ ?_
  have h_unit : k.frobEUnit a ^ (1 : ℤ) • F.wittMap y ∈ L'.kisinLoc := by
    simpa [smul_def'] using h_smul
  exact frobEUnit_zpow_smul_mem_kisinLoc_iff.mp h_unit

/-- The A_inf-span `L.kisinAinf` of the Kisin module is stable under the Galois group Γ' of the
chart (`k.galMonoid`). -/
lemma _root_.New.Lift.KummerChart.JumpLattice.galMonoid_smul_mem_kisinAinf (hx : x ∈ L.kisinAinf) : g • x ∈ L.kisinAinf := by
  obtain ⟨_, γ, rfl⟩ := g
  exact smul_mem_kisinAinf (fun h hh ↦ mul_mem (mul_mem γ.prop hh) (inv_mem γ.prop)) hx

lemma _root_.New.Lift.KummerChart.JumpLattice.galMonoid_smul_frobE_dvd_frobE (g : k.galMonoid) : g • (k.frobE a).val ∣ (k.frobE a).val := by
  obtain ⟨_, γ, rfl⟩ := g
  change toGp γ.val • (k.frobE a).val ∣ (k.frobE a).val
  exact (associated_smul_of_dvd (toGp γ.val) fun σ ↦ by
    simp [frobE_dvd_iff, frobE_dvd_iff.1 dvd_rfl]).dvd

/-- The A_inf-span `L.kisinLocAinf` of the Kisin module with all φ^a E inverted is stable under the
Galois group Γ' of the chart (`k.galMonoid`). -/
lemma _root_.New.Lift.KummerChart.JumpLattice.galMonoid_smul_mem_kisinLocAinf (hx : x ∈ L.kisinLocAinf) : g • x ∈ L.kisinLocAinf := by
  have h_step (a : ℕ) (y : L.Ambient) (hy : g • (k.frobE a).val • y ∈ L.kisinLocAinf) :
      g • y ∈ L.kisinLocAinf := by
    rw [smul_distrib_smul] at hy
    exact mem_kisinLocAinf_of_smul_of_dvd_frobE (galMonoid_smul_frobE_dvd_frobE g) hy
  -- the base case is the stability of `L.kisinAinf`
  exact saturateBy_induction hx (fun y hy ↦ mem_saturateBy_of_mem (galMonoid_smul_mem_kisinAinf hy))
    h_step

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

lemma _root_.New.Lift.KummerChart.JumpLattice.withOrders_le_kisinLocAinf : L.withOrders i c ≤ L.kisinLocAinf :=
  inf_le_left.trans inf_le_left

lemma _root_.New.Lift.KummerChart.JumpLattice.withOrders_le_letterPart : L.withOrders i c ≤ L.letterPart i :=
  inf_le_left.trans inf_le_right

/-- If `x` has orders `c` at the letter `i`, `u` is a jump at the letter `i.stepBack a` and `μ`
is a form of type `u` at that letter, then `L.valueAt a μ x` lies in `hodgeFil (c a u)`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_mem_hodgeFil_of_mem_withOrders (hx : x ∈ L.withOrders i c)
    (hu : u ∈ L.jumpSet (i.stepBack a)) (hμ : μ ∈ L.formsOfType (i.stepBack a) u) :
    L.valueAt a μ x ∈ hodgeFil (c a u) :=
  (mem_withOrders_iff.1 hx).right.right a u hu μ hμ

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- An element with orders `c` also has all smaller orders `c'`; only the values at the
jumps are compared. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' :=
  mem_withOrders_of_mem_hodgeFil hx fun a u hu h_lt ↦ absurd h_lt (h_le a u hu).not_gt

/-- Let x lie in the A_inf-span `L.ainfLattice` of 1 ⊗ L, at the letter i, and let μ be a form of
type u at the letter `i.stepBack a`, a steps before i. Then μ(φ^{−a}x) lies in t^{−u}B_dR^+. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_mem_hodgeFil_of_mem_ainfLattice (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (hx : x ∈ L.ainfLattice) (hi : x ∈ L.letterPart i) : L.valueAt a μ x ∈ hodgeFil (-u) := by
  -- The bound on `μ ∘ letterProj` extends from the generators of `L.ainfLattice` to all of it, and
  -- `(φ ^ a)⁻¹ • x` is its own projection.
  have h_span : L.ainfLattice ≤
      ((hodgeFil (-u)).restrictScalars Ainf).comap (μ ∘ₗ L.letterProj (i.stepBack a)) :=
    span_le.2 (range_subset_iff.2 hμ.2)
  have h_letter : L.letterProj (i.stepBack a) ((φ ^ a)⁻¹ • x) = (φ ^ a)⁻¹ • x :=
    mem_letterPart_iff_letterProj.1 (phi_pow_smul_mem_letterPart_iff.1 (by simpa))
  rw [valueAt_def, ← h_letter]
  exact h_span (smul_mem_ainfLattice (φ ^ a)⁻¹ hx)

open New.Lift.KummerChart.JumpLattice.Hom in
/-- Let F: L → L' be an equivariant map of lattice data, and let the jump set `L'.jumpSet j` lie in
`L.jumpSet j` for every letter j. Then the scalar extension `F.wittMap` of F to W(C^♭) sends
elements with orders c at the letter i to elements with orders c at i. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.Hom.wittMap_mem_withOrders {i : Letter} {c : ℕ → ℤ → ℤ} {L' : JumpLattice O} {x : L.Ambient}
    (F : L.Hom L') (hU : L'.jumpSet ≤ L.jumpSet) (hx : x ∈ L.withOrders i c) :
    F.wittMap x ∈ L'.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨F.wittMap_mem_kisinLocAinf h_span, ?_, fun a u hu μ hμ ↦ ?_⟩
  · rw [mem_letterPart_iff_letterProj] at h_letter ⊢
    rw [← wittMap_letterProj, h_letter]
  · -- The pull-back of `μ` along `F` is a form on `L` of the same type.
    have h_pull : μ ∘ₗ F.wittMap ∈ L.formsOfType (i.stepBack a) u :=
      ⟨F.comp_wittMap_mem_forms hμ.1, fun t ↦ by simpa using hμ.2 _⟩
    simpa [← valueAt_comp_wittMap] using h_exp a u (hU _ hu) _ h_pull

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-- Let i be a letter and let x in `L.Ambient` = W(C^♭) ⊗ L have orders c at i: x lies in the
A_inf-span `L.kisinLocAinf` of the Kisin module `L.kisinLoc` with all φ^a E inverted, and in the
part at i, and its values μ(φ^{−a}x) lie in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
`i.stepBack a` and all forms μ of type u there. Let p_b = φ^b E, as the unit `k.frobEUnit b` of
W(C^♭). Then p_b^m x has at i the orders c raised by m at p_b, that is, for a = b, and unchanged for
a ≠ b. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.frobEUnit_zpow_smul_mem_withOrders_add {i : Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c) :
    k.frobEUnit b ^ m • x ∈
      L.withOrders i fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0 := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨?_, ?_, fun a u hu μ hμ ↦ ?_⟩
  · have h_stab : ∀ y : L.Ambient, k.frobEUnit b • y ∈ L.kisinLocAinf ↔ y ∈ L.kisinLocAinf :=
      fun _ ↦ frobE_smul_mem_kisinLocAinf_iff (a := b)
    exact (mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 h_stab) m) x).2 h_span
  · rw [mem_letterPart_iff_letterProj] at h_letter ⊢
    simp [h_letter]
  · rw [valueAt_frobEUnit_zpow_smul]
    obtain rfl | hba := eq_or_ne b a
    · simpa [add_comm] using mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil b m)
        (h_exp b u hu μ hμ)
    · -- Otherwise `p_b` is prime to `p_a`, so its powers do not change the order.
      simpa [hba, mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne hba.symm)]
        using h_exp a u hu μ hμ

/-- Let `x` have orders `c` at the letter `i`, and let `p_b = φ^b E` be the unit `k.frobEUnit b`.
Then `p_b ^ m • x` has orders `c'` if, at the jumps `u`, `c' b u ≤ c b u + m` and
`c' a u ≤ c a u` for `a ≠ b`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.frobEUnit_zpow_smul_mem_withOrders (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0) :
    k.frobEUnit b ^ m • x ∈ L.withOrders i c' :=
  mem_withOrders_of_le (frobEUnit_zpow_smul_mem_withOrders_add b m hx) h_le

/-- Every element of `L.kisinLocAinf` has a multiple by a non-zero element of A_inf in the
A_inf-span of 1 ⊗ L, that is, lies in `L.fracSpan`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.kisinLocAinf_le_fracSpan : L.kisinLocAinf ≤ L.fracSpan :=
  fun _ hx ↦ saturateBy_induction hx kisinAinf_le_fracSpan
    fun _ _ hy ↦ mem_saturateBy_of_smul dvd_rfl (by simp) hy

/-- For x in `L.kisinLocAinf`, a form μ (Γ'-equivariant on 1 ⊗ L) and g in Γ', the map
`L.valueAt a μ` = μ ∘ φ^{−a} sends gx − x to gv − v, where v is its value on x. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_smul_sub {a : ℕ} {μ : L.Functional} {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) :
    L.valueAt a μ (g • x - x) = g • L.valueAt a μ x - L.valueAt a μ x := by
  have h_comm : (φ ^ a)⁻¹ • g • x = g • (φ ^ a)⁻¹ • x := by
    simp [inv_smul_eq_iff, ← smul_phi_pow_comm]
  rw [map_sub, valueAt_def, valueAt_def, h_comm,
    form_gal_smul g hμ (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan hx))]

/-- If x has orders c at the letter i and g lies in the Galois group Γ' of the chart, then gx − x
has orders c at i. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.smul_sub_mem_withOrders (hx : x ∈ L.withOrders i c) (g : k.galMonoid) :
    g • x - x ∈ L.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
    sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩
  rw [valueAt_smul_sub h_span hμ.1]
  exact sub_mem (galMonoid_smul_mem_hodgeFil g (h_exp a u hu μ hμ)) (h_exp a u hu μ hμ)

/-! ### Divisibility of `g x - x` by `zTau` -/


/-- An element `g` of `k.galMonoid` (the image of `Γ'` under `inr`) that comes from
`γ` in `Γ'` acts on `B_dR` through the image of `γ` in `G_p`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.galMonoid_smul_eq_toGp_smul {g : k.galMonoid} {γ : k.subgroup} (hγ : inr γ.val = g.val)
    (y : BdR) : g • y = toGp γ.val • y := by
  rw [show g = ⟨inr γ.val, γ, rfl⟩ from Subtype.ext hγ.symm]
  rfl

/-- Divide the displacement of `x` by `zτ` in the ambient module. -/
def _root_.New.Lift.KummerChart.JumpLattice.zTauDisplacementQuotient (g : k.galMonoid) (x : L.Ambient) : L.Ambient :=
  k.zTauUnit⁻¹ • (g • x - x)

/-- Let `x` in `L.Ambient = W(C^♭) ⊗ L` lie in the Kisin module `L.kisinModule` of the Galois
lattice `L`, and let `g` be an element of the Galois group `Γ'` of the Kummer chart `k`. Then
`g x - x` is `δ = k.zTau` times a vector of `L.kisinAinf`, the `A_inf`-span of the Kisin module. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.zTauDisplacementQuotient_spec {x : L.Ambient} (g : k.galMonoid) (hx : x ∈ L.kisinModule) :
    zTauDisplacementQuotient g x ∈ L.kisinAinf ∧
      k.zTau • zTauDisplacementQuotient g x = g • x - x := by
  have h_eq : k.zTau • zTauDisplacementQuotient g x = g • x - x := by
    rw [zTauDisplacementQuotient, ← zTauUnit_smul, smul_inv_smul]
  refine ⟨?_, h_eq⟩
  -- Divisibility by `zTau` is tested with crystalline forms. Their values on `x` lie in
  -- `bicommutant` up to a power `E ^ n`, so `g` moves them, times `E ^ (2 * n)`, by multiples of
  -- `zTau`.
  obtain ⟨-, n, h_values⟩ := mem_kisinModule_iff_crysForms.mp hx
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, inr γ.val = g.val := g.prop
  have h_cancel {m : ℕ} {r : Ainf}
      (h_dvd : Chart.ainfToBPlus k.zTau ∣ Chart.ainfToBPlus (k.E.val ^ m * r)) : k.zTau ∣ r := by
    rw [zTau, ← pow_one k.z.val] at h_dvd ⊢
    exact k.chart.tau_mul_z_pow_dvd_of_dvd_E_pow_mul h_dvd
  have h_mem : g • x - x ∈ k.zTau • L.kisinAinf :=
    mem_smul_kisinAinf_of_crysForms h_cancel
      (sub_mem (galMonoid_smul_mem_kisinAinf hx.1) hx.1) (n := 2 * n) fun μ hμ ↦ by
      -- the forms are equivariant: `μ (g x) = γ (μ x)`
      rw [map_sub, form_gal_smul g hμ.1 (kisinAinf_le_fracSpan hx.1), galMonoid_smul_eq_toGp_smul hγ]
      exact pow_smul_gal_sub_mem_span_of_dvd (k.tau_mul_z_dvd_smul_sub (fixes γ)) (h_values μ hμ)
  obtain ⟨y, hy, h_y⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 h_mem
  simpa [zTauDisplacementQuotient, ← h_y, ← zTauUnit_smul] using hy

/-- Let L be a Galois lattice over the Kummer chart k, inside `L.Ambient` = W(C^♭) ⊗ L, let x lie in
its Kisin module `L.kisinLoc`, in which φ^a E is inverted for every a ≥ 0, and let g lie in the
Galois group Γ' of k. Then (zτ)^{−1}(gx − x) lies in `L.kisinLocAinf`, the A_inf-span of
`L.kisinLoc`.

This is a form of the known triviality of the Galois action on Kisin modules modulo the variable. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.zTauUnit_inv_smul_sub_mem_kisinLocAinf {x : L.Ambient} (g : k.galMonoid)
    (hx : x ∈ L.kisinLoc) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.kisinLocAinf := by
  refine kisinLoc_induction (C := fun y ↦ k.zTauUnit⁻¹ • (g • y - y) ∈ L.kisinLocAinf) hx
    (fun y hy ↦ ?_) fun a y hy ih ↦ ?_
  · -- For `y ∈ L.kisinModule` the quotient lies in `L.kisinAinf`.
    exact mem_saturateBy_of_mem (zTauDisplacementQuotient_spec g hy).1
  · -- With `g p_a = p_a + zTau E r`, the quotient for `p_a y` is `p_a` times the quotient for `y`
    -- plus `E r g y`, which lies in `L.kisinLocAinf`.
    obtain ⟨r, hr⟩ : ∃ r : Ainf, g • (k.frobE a).val - k.frobE a = k.zTau * k.E * r :=
      zTau_mul_E_dvd_smul_sub g (k.frobE a)
    have h_expand : g • (k.frobE a).val • y - (k.frobE a).val • y =
        (k.frobE a).val • (g • y - y) + k.zTau • (k.E * r) • g • y := by
      rw [smul_distrib_smul, eq_add_of_sub_eq' hr, add_smul, mul_assoc, mul_smul k.zTau, smul_sub,
        add_sub_right_comm]
    have h_split : k.zTauUnit⁻¹ • (g • (k.frobE a).val • y - (k.frobE a).val • y) =
        (k.frobE a).val • k.zTauUnit⁻¹ • (g • y - y) + (k.E * r) • g • y := by
      rw [h_expand, smul_add, ← zTauUnit_smul, inv_smul_smul, smul_comm]
    have h_error : (k.E * r) • g • y ∈ L.kisinLocAinf :=
      smul_mem _ _ (galMonoid_smul_mem_kisinLocAinf (mem_kisinLocAinf_of_mem_kisinLoc hy))
    rwa [← frobE_smul_mem_kisinLocAinf_iff (a := a), ← add_mem_cancel_right h_error, ← h_split]

/-! ### Frobenius, values and retractions -/

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

/-- The A_inf-module `L.kisinAinf` is spanned by the Kisin module `L.kisinModule`. This is a part of
`frame_theorem`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.span_kisinModule : span Ainf (L.kisinModule : Set L.Ambient) = L.kisinAinf :=
  L.frame_theorem.kisinAinf_eq_span_kisinModule.symm

/-- The A_inf-span of the Kisin module `L.kisinLoc` with all φ^a E inverted is `L.kisinLocAinf`,
which is defined as the set of x that some product of the φ^a E sends into `L.kisinAinf`, the
A_inf-span of the Kisin module `L.kisinModule`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.span_kisinLoc : span Ainf (L.kisinLoc : Set L.Ambient) = L.kisinLocAinf := by
  have h_base : L.kisinAinf ≤ span Ainf (L.kisinLoc : Set L.Ambient) :=
    span_kisinModule.ge.trans (span_mono kisinModule_le_kisinLoc)
  have h_step (a : ℕ) (y : L.Ambient)
      (hy : (k.frobE a).val • y ∈ span Ainf (L.kisinLoc : Set L.Ambient)) :
      y ∈ span Ainf (L.kisinLoc : Set L.Ambient) := by
    -- `p_a⁻¹` maps `L.kisinLoc`, hence its span, into itself
    let f : L.Ambient →ₗ[Ainf] L.Ambient := k.frobEUnit a ^ (-1 : ℤ) • LinearMap.id
    have h_maps : MapsTo f L.kisinLoc L.kisinLoc :=
      fun z hz ↦ frobEUnit_zpow_smul_mem_kisinLoc_iff.2 hz
    simpa [f, ← frobEUnit_smul] using mapsTo_span h_maps hy
  exact span_eq_of_le _ (fun x ↦ mem_kisinLocAinf_of_mem_kisinLoc)
    fun x hx ↦ saturateBy_induction hx h_base h_step

/-- An S-linear map f: A_inf → S preserves linear relations among elements v_i of `L.fracSpan` on
which all Γ'-equivariant forms take values in the field 𝒦₀ = `valueField 0`. This is a part of
`frame_theorem`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.sum_map_smul_eq_zero_of_mem_valueFieldPoints (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 :=
  L.frame_theorem.sum_map_smul_eq_zero f v b hv h_zero

/-- An S-linear map f: A_inf → S preserves linear relations among elements v_i of `L.kisinLoc`, the
Kisin module with all φ^a E inverted: if ∑ b_i v_i = 0 with b_i in A_inf, then ∑ f(b_i) v_i = 0. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.sum_map_smul_eq_zero_of_mem_kisinLoc (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.kisinLoc)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 := by
  refine sum_map_smul_eq_zero_of_mem_valueFieldPoints f (fun i ↦ ?_) h_zero
  exact ⟨kisinLocAinf_le_fracSpan (hv i).1, (hv i).2⟩

/-- The element τ^h multiplies the A_inf-span `L.ainfLattice` of 1 ⊗ L into `L.kisinAinf`, the
A_inf-span of the Kisin module. Here τ = `tau` is [ε^{1/p}] − 1, and h = `L.jumpBound` is the least
natural number with all Hodge–Tate jumps of L over Γ' in [−h, h]. This is a part of
`frame_theorem`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.tau_pow_smul_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.ainfLattice) :
    tau ^ L.jumpBound • x ∈ L.kisinAinf :=
  L.frame_theorem.tau_pow_smul_mem_kisinAinf x hx

/-- Let L be a Galois lattice over the Kummer chart and a ≥ 0. Let μ be a form, that is, an
A_inf-linear map `L.Ambient` = W(C^♭) ⊗ L → B_dR that is Γ'-equivariant on 1 ⊗ L, and let x lie in
the Kisin module `L.kisinLoc` with all φ^b E inverted. Then the value `valueAt a μ x` = μ(φ^{−a}x)
lies in `valueField a`, the subfield of B_dR generated over the fixed field of Γ' by the images of
the ring `k.bicommutant` and of φ^{−a}S. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_mem_valueField {a : ℕ} {μ : L.Functional} {x : L.Ambient} (hμ : μ ∈ L.forms)
    (hx : x ∈ L.kisinLoc) : valueAt a μ x ∈ valueField a := by
  -- Some `ρ = φ ^ a (τ ^ jumpBound r) ≠ 0` has `ρ x = ∑ (φ ^ a t l) (φ ^ a v l)` with
  -- `v l ∈ L.kisinLoc`. A coordinate `f` with `f ρ ≠ 0` turns this into a relation over `k.S`, to
  -- be solved for `valueAt a μ x` in the field `valueField a`.
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ nonZeroDivisors Ainf, r • (φ ^ a)⁻¹ • x ∈ L.ainfLattice :=
    smul_mem_fracSpan (φ ^ a)⁻¹ (kisinLocAinf_le_fracSpan (mem_kisinLocAinf_of_mem_kisinLoc hx))
  obtain ⟨n, t, v, hv⟩ : ∃ (n : ℕ) (t : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ l : Fin n, t l • (v l).val = tau ^ L.jumpBound • r • (φ ^ a)⁻¹ • x :=
    mem_span_set'.1 (span_kisinLoc.ge (mem_saturateBy_of_mem (tau_pow_smul_mem_kisinAinf hrx)))
  let ρ : Ainf := φ ^ a • (tau ^ L.jumpBound * r)
  have hρx : ρ • x = ∑ l : Fin n, (φ ^ a • t l) • φ ^ a • (v l).val := by
    simpa [ρ, smul_sum, frobGroup_smul_smul, smul_smul] using
      congrArg (fun y : L.Ambient ↦ φ ^ a • y) hv.symm
  obtain ⟨f, hf⟩ : ∃ f : Ainf →ₗ[k.S] k.S, f ρ ≠ 0 := by
    have hρ_ne : ρ ≠ 0 := by simp [ρ, smul_eq_zero_iff_eq, nonZeroDivisors.ne_zero hr]
    exact (not_forall.1 (mt k.adicBasis.eq_zero_of_coord hρ_ne)).elim fun j hj ↦ ⟨_, hj⟩
  have h_rel : f ρ • x = ∑ l : Fin n, f (φ ^ a • t l) • φ ^ a • (v l).val := by
    -- the relation `-ρ x + ∑ (φ ^ a t l) (φ ^ a v l) = 0`, indexed by `Option (Fin n)`
    let w : Option (Fin n) → L.Ambient := fun l ↦ l.elim x fun l ↦ φ ^ a • (v l).val
    let b : Option (Fin n) → Ainf := fun l ↦ l.elim (-ρ) fun l ↦ φ ^ a • t l
    have hw : ∀ l : Option (Fin n), w l ∈ L.kisinLoc :=
      Option.forall.2 ⟨hx, fun l ↦ phi_pow_smul_mem_kisinLoc (v l).prop⟩
    have h_zero : ∑ l, b l • w l = 0 := by simpa [b, w, neg_add_eq_zero] using hρx
    simpa [b, w, neg_add_eq_zero] using sum_map_smul_eq_zero_of_mem_kisinLoc f hw h_zero
  have h_val : valueAt a μ x =
      (phiInvToBdR a (f ρ))⁻¹ * ∑ l : Fin n, phiInvToBdR a (f (φ ^ a • t l)) * μ (v l) := by
    have h_phi (y : L.Ambient) : valueAt a μ (φ ^ a • y) = μ y := by simp [valueAt]
    rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hf)]
    simpa [smul_eq_val_smul, h_phi] using congrArg (valueAt a μ) h_rel
  have h_field (l : Fin n) : μ (v l) ∈ valueField a := by
    obtain ⟨-, h_values⟩ := (v l).prop
    exact valueField_zero_le (h_values μ hμ)
  rw [h_val]
  exact mul_mem (inv_mem (phiInvToBdR_mem_valueField _))
    (sum_mem fun l _ ↦ mul_mem (phiInvToBdR_mem_valueField _) (h_field l))

/-- The tensor product maps onto the localized A_inf-span by multiplication. -/
def _root_.New.Lift.KummerChart.JumpLattice.tensorToKisinLocAinf :
    TensorProduct k.S Ainf L.kisinLoc →ₗ[k.S] L.kisinLocAinf :=
  ((LinearEquiv.ofEq _ _ L.span_kisinLoc).toLinearMap ∘ₗ
    tensorToSpan Ainf L.kisinLoc).restrictScalars k.S

lemma _root_.New.Lift.KummerChart.JumpLattice.tensorToKisinLocAinf_surjective : Function.Surjective L.tensorToKisinLocAinf :=
  (LinearEquiv.ofEq _ _ L.span_kisinLoc).surjective.comp (surjective_tensorToSpan _ _)

/-- Applying `coord₀` to the A_inf-factor of a tensor preserves the relations in the localized span. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.ker_tensorToKisinLocAinf_le :
    LinearMap.ker L.tensorToKisinLocAinf ≤
      LinearMap.ker (TensorProduct.lift (LinearMap.lsmul k.S L.kisinLoc ∘ₗ k.coord₀)) := by
  rintro s hs
  obtain ⟨n, a, v, rfl⟩ := s.exists_sum_tmul_eq
  have h_rel : ∑ j : Fin n, a j • (v j).val = 0 := by
    simpa [tensorToKisinLocAinf, Subtype.ext_iff] using hs
  simpa [Subtype.ext_iff] using
    sum_map_smul_eq_zero_of_mem_kisinLoc k.coord₀ (fun j ↦ (v j).prop) h_rel

/-- The map `a ⊗ x ↦ coord₀ a • x` descends through multiplication onto the localized A_inf-span. -/
def _root_.New.Lift.KummerChart.JumpLattice.coordRetract : L.kisinLocAinf →ₗ[k.S] L.kisinLoc :=
  (LinearMap.ker L.tensorToKisinLocAinf).liftQ
      (TensorProduct.lift (LinearMap.lsmul k.S L.kisinLoc ∘ₗ k.coord₀))
      L.ker_tensorToKisinLocAinf_le ∘ₗ
    (L.tensorToKisinLocAinf.quotKerEquivOfSurjective L.tensorToKisinLocAinf_surjective).symm.toLinearMap

/-- The coordinate retraction sends `a • x` to `coord₀ a • x`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.coordRetract_smul (a : Ainf) {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hax : a • x ∈ L.kisinLocAinf) : (coordRetract ⟨a • x, hax⟩).val = k.coord₀ a • x := by
  have h_tmul : L.tensorToKisinLocAinf (a ⊗ₜ ⟨x, hx⟩) = ⟨a • x, hax⟩ := by
    simp [tensorToKisinLocAinf, Subtype.ext_iff]
  simp [coordRetract, ← h_tmul]

/-- Let v_i be finitely many elements of `L.kisinLoc` and a_i elements of A_inf, and let
y = ∑ a_i v_i in the A_inf-span `L.kisinLocAinf`. Then the retraction `coordRetract` sends y to
∑ λ₀(a_i) v_i, where λ₀ = `k.coord₀`: A_inf → S is the coordinate that is the identity on S. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.coordRetract_sum {ι : Type*} [Fintype ι] {a : ι → Ainf} {v : ι → L.Ambient}
    (hv : ∀ i : ι, v i ∈ L.kisinLoc) {y : L.kisinLocAinf} (hy : ∑ i : ι, a i • v i = y.val) :
    (coordRetract y).val = ∑ i : ι, k.coord₀ (a i) • v i := by
  have h_mem (i : ι) : a i • v i ∈ L.kisinLocAinf :=
    smul_mem _ (a i) (mem_kisinLocAinf_of_mem_kisinLoc (hv i))
  obtain rfl : y = ∑ i : ι, ⟨a i • v i, h_mem i⟩ := Subtype.ext (by simp [← hy])
  simp [coordRetract_smul _ (hv _)]

/-- The retraction `coordRetract` from the A_inf-span `L.kisinLocAinf` to `L.kisinLoc` is the
identity on `L.kisinLoc`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.coordRetract_of_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hx_span : x ∈ L.kisinLocAinf) : (coordRetract ⟨x, hx_span⟩).val = x := by
  simpa using coordRetract_smul 1 hx (smul_mem _ 1 hx_span)

open New.Lift.KummerChart.JumpLattice.Hom in
/-- The retractions `coordRetract` commute with a map F: L → L′ of lattice data: if the scalar
extension `F.wittMap` of F to W(C^♭) sends y to y′, then it sends the retraction of y to the
retraction of y′. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.Hom.wittMap_coordRetract {L' : JumpLattice O} (F : L.Hom L') (y : L.kisinLocAinf)
    (y' : L'.kisinLocAinf) (hyy' : F.wittMap y = y') :
    F.wittMap (coordRetract y) = coordRetract y' := by
  -- Both sides are computed on an expansion of `y` in elements of `L.kisinLoc` and on its image.
  obtain ⟨n, a, v, hy⟩ : ∃ (n : ℕ) (a : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ i : Fin n, a i • (v i).val = y.val := mem_span_set'.1 (span_kisinLoc.ge y.prop)
  have hy' : ∑ i : Fin n, a i • F.wittMap (v i) = y' := by simp [← hyy', ← hy]
  simp [coordRetract_sum (fun i ↦ (v i).prop) hy,
    coordRetract_sum (fun i ↦ F.wittMap_mem_kisinLoc (v i).prop) hy']

/-! ### The gap rule and depth -/

/-- The gap rule. Let `i` be a letter, let `j = i.stepBack a` be the letter with `j ^ p ^ a = i`,
and let `c : ℕ → ℤ → ℤ`. Let `x` have orders `c` at `i`: it lies in `L.kisinLocAinf` and in the part
at `i`, and for every `b` and every jump `v` at `i.stepBack b` the forms of type `v` there send
`φ^{-b} x` into `hodgeFil (c b v) = t^(c b v)B_dR⁺`. A form of type `u` at `j` is an `A_inf`-linear
map `μ` to `B_dR` that is `Γ'`-equivariant on `1 ⊗ L` and maps the projection of `1 ⊗ L` to `j` into
`hodgeFil (-u)`. If `W` contains `hodgeFil (c a v)` for every jump `v ≤ u` at `j`, then
`valueAt a μ x = μ (φ^{-a} x)` lies in `W` for each such form `μ`. -/
lemma _root_.New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {u : ℤ}
    {μ : L.Functional} {x : L.Ambient} (W : Submodule BdRPlus BdR)
    (hx : x ∈ L.withOrders i c) (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (h_le : ∀ v ∈ L.jumpSet (i.stepBack a), v ≤ u → hodgeFil (c a v) ≤ W) :
    L.valueAt a μ x ∈ W := by
  by_contra h_not
  -- Then `μ` has every type `v ≤ u`: a jump on the way down would put the value in `W`.
  have h_type : ∀ v ≤ u, μ ∈ L.formsOfType (i.stepBack a) v :=
    Int.leInductionDown hμ fun v hv hμv ↦ formsOfType_subset_pred_of_notMem (fun h_jump ↦
      h_not (h_le v h_jump hv (valueAt_mem_hodgeFil_of_mem_withOrders hx h_jump hμv))) hμv
  -- So the value on a multiple `r • x ∈ L.ainfLattice` lies in every step of the filtration,
  -- hence is 0.
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ nonZeroDivisors Ainf, r • x ∈ L.ainfLattice :=
    kisinLocAinf_le_fracSpan (withOrders_le_kisinLocAinf hx)
  have h_all (m : ℤ) : valueAt a μ (r • x) ∈ hodgeFil m :=
    hodgeFil_anti (by lia : m ≤ -(u ⊓ -m)) (valueAt_mem_hodgeFil_of_mem_ainfLattice
      (h_type _ inf_le_left) hrx (smul_mem _ r (withOrders_le_letterPart hx)))
  obtain ⟨y, hy⟩ : ∃ y : BdRPlus, algebraMap BdRPlus BdR y = valueAt a μ (r • x) := by
    simpa using mem_hodgeFil.1 (h_all 0)
  obtain rfl : y = 0 := Adic.eq_zero_of_forall_pow_dvd fun n ↦
    algebraMap_mem_hodgeFil_iff_xi_pow_dvd.1 (by simpa only [← hy] using h_all n)
  -- Since `r ≠ 0`, the value on `x` is 0 as well, and `0 ∈ W`.
  have h_zero : L.valueAt a μ x = 0 := by simpa [nonZeroDivisors.ne_zero hr] using hy.symm
  simp [h_zero] at h_not

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma _root_.New.Lift.KummerChart.JumpLattice.zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end

end
end Lift
end GoodTwists

end ExponentLattices

end
