module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf
public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineRings

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace PadicHodge.Period.Amax
end PadicHodge.Period.Amax
namespace PadicHodge.Period.BPlus
end PadicHodge.Period.BPlus
namespace PadicHodge.Period.BdRPlus
end PadicHodge.Period.BdRPlus

@[expose] public section

noncomputable section

/-!
## Structure of A: reduction modulo p and divisibility by powers of p

* `PadicHodge.Period.Amax.exists_reduction_mod_p`: modulo `p` the ring A is the polynomial ring over
  `A_inf / (p, ξ)`.
* `PadicHodge.Period.Amax.mem_span_pow_of_p_pow_dvd`: divisibility by `p ^ m` in A, of an element of
  `A_inf`, means membership in `(p, ξ) ^ m`.
-/

namespace PadicHodge.Period.Amax
open NumberFields.Period

open algebraMap Ideal Quotient Polynomial Set

variable {p : ℕ} [ThePrime p] {f : Ainf[X]}

/-- Let A (`Amax`) be the p-adic completion of A_inf[X]/(pX − ξ), and write `X` also for the image
of the variable in A, so that p·X = ξ. There is a ring homomorphism from A to (A_inf/(p, ξ))[X] with
kernel pA that sends P(X) to the reduction of P for every polynomial P over A_inf; so
A/p = (A_inf/(p, ξ))[X]. -/
lemma exists_reduction_mod_p :
    ∃ F : Amax →+* (Ainf ⧸ span {(p : Ainf), xi})[X],
      (∀ P : Ainf[X], F (aeval xiDivP P) = P.map (mk (span {↑p, xi}))) ∧
      ∀ y : Amax, ↑p ∣ y ↔ F y = 0 := by
  let R : Type := (Ainf ⧸ span {(p : Ainf), xi})[X]
  -- `p` and `ξ` vanish in `A_inf / (p, ξ)`, hence in `R`
  have h_zero {c : Ainf} (hc : c ∈ span {(p : Ainf), xi}) : algebraMap Ainf R c = 0 := by
    rw [Polynomial.algebraMap_apply, Quotient.algebraMap_eq, eq_zero_iff_mem.mpr hc, map_zero]
  have h_p_zero : (p : R) = 0 := by
    rw [← map_natCast (algebraMap Ainf R) p, h_zero (subset_span (by simp))]
  have h_xi : algebraMap Ainf R xi = p * .X := by
    rw [h_zero (subset_span (by simp)), h_p_zero, zero_mul]
  -- `R` is killed by `p`, so it is `p`-adically complete, and the universal property of `A` applies
  have h_complete : IsAdicComplete (span {(p : R)}) R := by
    rw [h_p_zero, Set.singleton_zero, span_zero]
    infer_instance
  obtain ⟨F, hF_alg, hF_X⟩ :
      ∃ F : Amax →+* R, (∀ c : Ainf, F c = algebraMap Ainf R c) ∧ F xiDivP = .X :=
    exists_lift (algebraMap Ainf R) .X h_xi
  have hF (P : Ainf[X]) : F (aeval xiDivP P) = P.map (mk (span {↑p, xi})) := by
    simp [R, hF_alg, hF_X, aeval_def, eval₂, sum, Polynomial.map]
  refine ⟨F, hF, fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, h_p_zero, zero_mul]
  -- write `y = P(X) + p c`; if `F y = 0` then the reduction of `P` vanishes
  obtain ⟨P, c, hc⟩ : ∃ (P : Ainf[X]) (c : Amax), y - aeval xiDivP P = p ^ 1 * c :=
    exists_p_pow_dvd_sub_aeval y 1
  obtain rfl : y = aeval xiDivP P + p * c := by linear_combination hc
  have h_map_zero : P.map (mk (span {↑p, xi})) = 0 := by
    rwa [map_add, map_mul, map_natCast, h_p_zero, zero_mul, add_zero, hF] at hy
  -- so every coefficient of `P` lies in `(p, ξ)`
  have hP_map : P ∈ (span {(p : Ainf), xi}).map C :=
    mem_map_C_iff.mpr fun i ↦ eq_zero_iff_mem.mp (by rw [← coeff_map, h_map_zero, coeff_zero])
  have hP_mem : P ∈ span {↑p, C xi} := by rwa [map_span, image_pair, map_natCast] at hP_map
  obtain ⟨a, b, rfl⟩ : ∃ a b : Ainf[X], a * p + b * C xi = P := mem_span_pair.mp hP_mem
  -- and `ξ = p X` is divisible by `p` in `Amax`
  refine ⟨aeval xiDivP a + aeval xiDivP b * xiDivP + c, ?_⟩
  rw [map_add, map_mul, map_mul, map_natCast, aeval_C]
  linear_combination -aeval xiDivP b * p_mul_X (p := p)

/-- Let `f` be a monic polynomial over `A_inf` and `X = ξ / p` (`xiDivP`). If `p ^ m` divides
`f(X) y` in the period ring A, then it divides `y`. -/
lemma p_pow_dvd_of_dvd_aeval_mul (hf_monic : f.Monic) (y : Amax) (m : ℕ)
    (h_dvd : (p : Amax) ^ m ∣ aeval xiDivP f * y) : (p : Amax) ^ m ∣ y := by
  -- it suffices to treat one factor `p`, which is a non-zero-divisor
  suffices h_one : ∀ z : Amax, (p : Amax) ∣ aeval xiDivP f * z → (p : Amax) ∣ z from
    pow_dvd_of_map (mul_left_comm _ _) p_mem_nonZeroDivisors h_one h_dvd
  -- modulo `p` we are in a polynomial ring, where the monic image of `f` is regular
  obtain ⟨F, hF, h_ker⟩ := exists_reduction_mod_p (p := p)
  simp [hF, h_ker, (hf_monic.map _).isRegular]

/-- Let `Amax` be the period ring A, the p-adic completion of A_inf[X]/(pX − ξ), and let `ν ∈ A_inf`
with `ξ` in the ideal `(p, ν)`, that is, `ν ∣ ξ - p b` for some `b ∈ A_inf`. For every `n` and every
`y` in A there are `a ∈ A_inf` and `z` in A with `p ^ n y = a + ν ^ n z`. -/
lemma exists_p_pow_mul_eq_add {ν : Ainf} (h_xi : ∃ b : Ainf, ν ∣ xi - p * b) (n : ℕ) (y : Amax) :
    ∃ (a : Ainf) (z : Amax), p ^ n * y = a + ν ^ n * z := by
  -- With `ξ - p b = ν g` we have `p (X - b) = ν g`. Divide by `X - b` with remainder in `Ainf`,
  -- so that each factor `p` yields a factor `ν`, up to an element of `Ainf`.
  obtain ⟨b, g, hξ⟩ := h_xi
  -- Every `z` is `c + (X - b) w` with `c` in `Ainf`. By `mem_range_of_approx` it suffices to show
  -- this modulo `p`, given that `shiftDiff` is onto for the source `Ainf × Amax`.
  have h_surj : Fact (shiftDiff (Ainf × Amax) (p : Ainf)).Surjective := ⟨fun u ↦ by
    obtain ⟨a, ha⟩ := (Fact.out : (shiftDiff Ainf (p : Ainf)).Surjective) fun j ↦ (u j).fst
    obtain ⟨z, hz⟩ := (Fact.out : (shiftDiff Amax (p : Ainf)).Surjective) fun j ↦ (u j).snd
    exact ⟨fun j ↦ (a j, z j), funext fun j ↦ Prod.ext (congrFun ha j) (congrFun hz j)⟩⟩
  let f : Ainf × Amax →+ Amax := (algebraMap Ainf Amax).toAddMonoidHom.coprod
    (.mulLeft (xiDivP - b))
  have h_div (z : Amax) : ∃ c : Ainf × Amax, f c = z := by
    refine mem_range_of_approx f (map_natCast_smul _ Ainf ℤ p) id (fun x ↦ ?_) z
    -- modulo `p` an element is a polynomial in `X`: divide that by `X - b`
    obtain ⟨P, y, hP⟩ := exists_p_pow_dvd_sub_aeval x 1
    -- `P = P(b) + (X - b) (P /ₘ (X - b))`, evaluated at `X`
    have h_divmod :
        aeval xiDivP P = ((P.eval b : Ainf) : Amax) + (xiDivP - b) * aeval xiDivP
          (P /ₘ (.X - C b)) := by
      simpa [modByMonic_X_sub_C_eq_C_eval] using
        congrArg (aeval xiDivP) (P.modByMonic_add_div (.X - C b)).symm
    have hx : x = aeval xiDivP P + p * y := by linear_combination hP
    refine ⟨(P.eval b, aeval xiDivP (P /ₘ (.X - C b))), y, ?_⟩
    simp [hx, h_divmod, f]
  have h_pX : (p : Amax) * (xiDivP - b) = ν * g := by
    simpa [mul_sub] using congrArg (algebraMap Ainf Amax) hξ
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, z, hy⟩ := ih
    obtain ⟨⟨c, w⟩, rfl⟩ := h_div z
    -- multiply `a + ν ^ n (c + (X - b) w)` by `p` and use `h_pX`
    refine ⟨p * (a + ν ^ n * c), g * w, ?_⟩
    have h_f : f (c, w) = (c : Amax) + (xiDivP - b) * w := rfl
    calc (p : Amax) ^ (n + 1) * y = p * (p ^ n * y) := by ring
      _ = p * (a + ν ^ n * c) + ν ^ n * (p * (xiDivP - b)) * w := by
        rw [hy, h_f]
        ring
      _ = ((p * (a + ν ^ n * c) : Ainf) : Amax) + ν ^ (n + 1) * (g * w) := by
        rw [h_pX]
        push_cast
        ring

/-- If the image in the period ring A of an element `a` of `A_inf` is divisible by `p ^ m`, then `a`
lies in the ideal `(p, ξ) ^ m` of `A_inf`. -/
lemma mem_span_pow_of_p_pow_dvd {a : Ainf} {m : ℕ} (h_dvd : (p : Amax) ^ m ∣ a) :
    a ∈ span {↑p, xi} ^ m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    -- `θ a` is divisible by `p ^ (m + 1)`, so `a = ξ w + p ^ (m + 1) c`
    obtain ⟨c, hc⟩ :
        ∃ c : Ainf, thetaAmax (a : Amax) = thetaAmax ((p : Amax) ^ (m + 1)) * theta c :=
      theta_surjective.exists.mp (map_dvd thetaAmax h_dvd)
    have h_theta : theta (a - p ^ (m + 1) * c) = 0 := by aesop
    obtain ⟨w, hw⟩ : xi ∣ a - p ^ (m + 1) * c := theta_eq_zero_iff_xi_dvd.mp h_theta
    obtain rfl : a = xi * w + p * (p ^ m * c) := by linear_combination hw
    -- as `ξ = p X` and `p` is regular, `p ^ m` divides `X w`, hence `w`
    have h_Xw : (p : Amax) ^ m ∣ xiDivP * w := by
      simpa [pow_succ', mul_assoc, dvd_add_left,
        dvd_cancel_left_mem_nonZeroDivisors p_mem_nonZeroDivisors, -isUnit_map_iff] using h_dvd
    have hw_mem : w ∈ span {↑p, xi} ^ m :=
      ih (p_pow_dvd_of_dvd_aeval_mul monic_X w m (by rwa [aeval_X]))
    have hc_mem : p ^ m * c ∈ span {↑p, xi} ^ m := ih (by simp)
    rw [pow_succ']
    exact add_mem (mul_mem_mul (subset_span (by simp)) hw_mem)
      (mul_mem_mul (subset_span (by simp)) hc_mem)

end PadicHodge.Period.Amax

/-!
## The kernel of θ on B⁺ and B_dR⁺; B_dR⁺ is a discrete valuation ring

* `PadicHodge.Period.thetaBPlus_eq_zero_iff`, `PadicHodge.Period.thetaBdR_eq_zero_iff`: on `B⁺` and on
  `B_dR⁺` the kernel of `θ` is generated by `ξ`.
* `PadicHodge.Period.BdRPlus.isUnit_iff`: the units of `B_dR⁺` are the `x` with `θ x ≠ 0`.
* `PadicHodge.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, which is a discrete valuation ring;
  `A`, `B⁺` and `B` are domains.
-/

section BdRPlus

namespace PadicHodge.Period
open NumberFields.Period

open algebraMap Adic Ideal Polynomial IsLocalization.Away IsScalarTower Algebra Amax Function BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

/-- The natural map from the period ring `Amax` (Colmez's `A_max`, the p-adic completion of
`A_inf[X]/(pX − ξ)`) to `B⁺ = Amax[1/p]` is injective, since `p` is not a zero divisor in `Amax`. -/
lemma injective_Amax_BPlus : Injective ((↑) : Amax → BPlus) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr p_mem_nonZeroDivisors)

/-! ### The ring `B⁺` -/

/-- For every `y` in `B⁺ = A[1/p]` there is a power `p ^ m` such that `p ^ m * y` is the image of
an element `b` of the period ring `A`. -/
lemma BPlus.exists_p_pow_mul_eq_amax : ∃ (m : ℕ) (b : Amax), p ^ m * y = (b : BPlus) := by
  obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Amax),
      y * algebraMap Amax BPlus (p : Amax) ^ m = algebraMap Amax BPlus b :=
    surj (p : Amax) y
  refine ⟨m, b, ?_⟩
  rw [mul_comm, ← map_natCast (algebraMap Amax BPlus) p]
  exact hb

/-- `τ = [ε^(1/p)] - 1` divides `ξ - p`: each of the `p` terms `[ε^(1/p)] ^ i` of `ξ` is congruent
to `1` modulo `τ`. -/
lemma tau_dvd_xi_sub_p : tau ∣ xi - p := by
  have h_sum : xi - p = ∑ i ∈ Finset.range p, (WittVector.teichmuller p epsRoot ^ i - 1) := by
    simp [xi]
  rw [h_sum, tau]
  exact Finset.dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one _ i

/-- `τ` divides `ξ - p * b` for some `b` in `A_inf` (namely `b = 1`): `ξ` lies in the ideal
`(p, τ)`. -/
lemma exists_tau_dvd_xi_sub_p_mul : ∃ b : Ainf, tau ∣ xi - p * b :=
  ⟨1, by simpa using tau_dvd_xi_sub_p⟩

/-! ### `A_inf ∩ y B⁺ = y A_inf`: reduction modulo `(y, p ^ n)` extends to `Amax` -/

omit [ThePrime p] in
/-- A commutative ring in which a power of `p` vanishes is `p`-adically complete. -/
lemma isAdicComplete_of_p_pow_eq_zero {Q : Type*} [CommRing Q] {n : ℕ}
    (h_zero : (p : Q) ^ n = 0) : IsAdicComplete (span {(p : Q)}) Q := by
  -- From `n` on, the powers of the ideal `(p)` are zero.
  have h_bot (k : ℕ) (h_le : n ≤ k) : (span {(p : Q)} ^ k • ⊤ : Submodule Q Q) = ⊥ := by
    simp [span_singleton_pow, pow_eq_zero_of_le h_le h_zero]
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ⟨f n, fun k ↦ ?_⟩ }
  · have hx_n : x ≡ 0 [SMOD (span {(p : Q)} ^ n • ⊤ : Submodule Q Q)] := hx n
    rwa [h_bot n le_rfl, SModEq.bot] at hx_n
  · rcases le_total k n with h_le | h_le
    · exact hf h_le
    · have h_eq : f n ≡ f k [SMOD (span {(p : Q)} ^ n • ⊤ : Submodule Q Q)] := hf h_le
      rw [h_bot n le_rfl, SModEq.bot] at h_eq
      rw [h_bot k h_le, SModEq.bot]
      exact h_eq.symm

/-- Let `ξ ≡ p b` modulo `y` in `A_inf`. Then for every `n` the reduction of `A_inf` modulo the
ideal `(y, p ^ n)` extends to a ring homomorphism on the period ring `Amax`. -/
lemma Amax.exists_lift_quotient {y b : Ainf} (hb : y ∣ xi - p * b) (n : ℕ) :
    ∃ F : Amax →+* Ainf ⧸ span {y, (p : Ainf) ^ n},
      ∀ c : Ainf, F (algebraMap Ainf Amax c) = Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) c := by
  have hy_mem : y ∈ span {y, (p : Ainf) ^ n} := subset_span (Set.mem_insert y _)
  have hp_mem : (p : Ainf) ^ n ∈ span {y, (p : Ainf) ^ n} :=
    subset_span (Set.mem_insert_of_mem y (Set.mem_singleton _))
  -- The quotient is `p`-adically complete, as `p ^ n` vanishes in it.
  have h_pow : (p : Ainf ⧸ span {y, (p : Ainf) ^ n}) ^ n = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
  have h_complete : IsAdicComplete (span {(p : Ainf ⧸ span {y, (p : Ainf) ^ n})})
      (Ainf ⧸ span {y, (p : Ainf) ^ n}) :=
    isAdicComplete_of_p_pow_eq_zero h_pow
  -- In the quotient `ξ = p b`.
  have h_xi : Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) xi =
      p * Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) b := by
    have h_zero : Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) (xi - p * b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_of_dvd _ hb hy_mem)
    rwa [map_sub, map_mul, map_natCast, sub_eq_zero] at h_zero
  obtain ⟨F, hF, -⟩ := Amax.exists_lift (Ideal.Quotient.mk _) _ h_xi
  exact ⟨F, hF⟩

/-- Powers of a prime `q` of `A_inf` that does not divide `y` cancel: if `y` divides `q ^ k * a`,
then `y` divides `a`. -/
lemma dvd_of_dvd_prime_pow_mul {q y a : Ainf} {k : ℕ} (hq : Prime q) (hy : ¬q ∣ y)
    (h_dvd : y ∣ q ^ k * a) : y ∣ a := by
  induction k with
  | zero => simpa using h_dvd
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h_dvd
    exact ih ((hq.left_dvd_or_dvd_right_of_dvd_mul h_dvd).resolve_left hy)

/-- `A_inf ∩ y B⁺ = y A_inf`. Let `y` in `A_inf` not be divisible by `p`, and let `ξ` lie in the
ideal `(p, y)`, that is, `y ∣ ξ - p b` for some `b`. If `a` is in `A_inf` and `y` divides `a` in
`B⁺ = Amax[1/p]`, then `y` divides `a` in `A_inf`. -/
lemma dvd_of_algebraMap_BPlus_dvd {y a : Ainf} (hy_p : ¬(p : Ainf) ∣ y)
    (hy_xi : ∃ b : Ainf, y ∣ xi - p * b)
    (h_dvd : algebraMap Ainf BPlus y ∣ algebraMap Ainf BPlus a) : y ∣ a := by
  -- Clear the denominator: `p ^ k * a = y * w` in the period ring `Amax`.
  obtain ⟨v, hv⟩ := h_dvd
  obtain ⟨k, w, hw⟩ : ∃ (k : ℕ) (w : Amax), (p : BPlus) ^ k * v = algebraMap Amax BPlus w :=
    BPlus.exists_p_pow_mul_eq_amax
  have h_bplus : algebraMap Amax BPlus (algebraMap Ainf Amax ((p : Ainf) ^ k * a)) =
      algebraMap Amax BPlus (algebraMap Ainf Amax y * w) := by
    rw [map_mul (algebraMap Amax BPlus), ← hw, ← IsScalarTower.algebraMap_apply Ainf Amax BPlus,
      ← IsScalarTower.algebraMap_apply Ainf Amax BPlus, map_mul, hv, map_pow, map_natCast]
    ring
  have h_amax : algebraMap Ainf Amax ((p : Ainf) ^ k * a) = algebraMap Ainf Amax y * w :=
    injective_Amax_BPlus h_bplus
  -- Reduce through `Amax` modulo `(y, p ^ n)`: there `y` vanishes, hence so does `p ^ k * a`.
  obtain ⟨b, hb⟩ := hy_xi
  have h_mem (n : ℕ) : (p : Ainf) ^ k * a ∈ span {y, (p : Ainf) ^ n} := by
    obtain ⟨F, hF⟩ := Amax.exists_lift_quotient hb n
    have hy_zero : Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (Set.mem_insert y _))
    have h_zero : Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) ((p : Ainf) ^ k * a) = 0 := by
      rw [← hF, h_amax, map_mul, hF, hy_zero, zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h_zero
  -- So `p ^ k * a` is approximated by multiples of `y` to every order in `p`; the ideal `y A_inf`
  -- is `p`-adically closed (`dvd_of_forall_exists_sub_mem_span_pow`), and `p ^ k` cancels.
  have h_approx (m : ℕ) :
      ∃ x : Ainf, (p : Ainf) ^ k * a - y * x ∈ span {(p : Ainf), (p : Ainf)} ^ m := by
    obtain ⟨u, u', huu'⟩ : ∃ u u' : Ainf, u * y + u' * (p : Ainf) ^ m = (p : Ainf) ^ k * a :=
      mem_span_pair.mp (h_mem m)
    have h_eq : (p : Ainf) ^ k * a - y * u = (p : Ainf) ^ m * u' := by
      rw [← huu']
      ring
    refine ⟨u, ?_⟩
    rw [Set.pair_eq_singleton, span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨u', h_eq⟩
  have h_dvd_pow : y ∣ (p : Ainf) ^ k * a :=
    dvd_of_forall_exists_sub_mem_span_pow Ainf.prime_p.not_isUnit Ainf.prime_p.not_isUnit hy_p
      h_approx
  exact dvd_of_dvd_prime_pow_mul Ainf.prime_p hy_p h_dvd_pow

end PadicHodge.Period

end BdRPlus

end
