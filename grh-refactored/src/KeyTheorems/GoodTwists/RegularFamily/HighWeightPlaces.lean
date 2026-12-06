module

public import KeyTheorems.GoodTwists.LiftRepresentations.MainSummandWeights
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_p`, each `g` gives a complex embedding `GoodTwists.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `CyclotomicTower.Parameters.ζ`.

For a set of high-weight places, the results use its sparseness and the fact
that each of its members has class `-1` modulo `q₀`.
-/

section BPlaceSpacing

open Fact Int ZMod IsCyclotomicExtension Parameters IsAlgClosed

variable {P : Parameters} {stage p : ℕ} [hp : Fact p.Prime]

/-- The field `P.E stage` lies in the cyclotomic field of conductor `P.q₁ stage * P.d`.
A p-adic Galois element fixing those roots of unity fixes the image of every embedding
of `P.E stage`. Formerly `New.Selmer.fixes_emb_of_fixes_rootsOfUnity`. -/
lemma fixes_emb_of_fixes_rootsOfUnity {e : (P.E stage) →+* PadicAlgCl p} {g : Gp p}
    (h_roots : ∀ ζ : PadicAlgCl p, ζ ^ (P.q₁ stage * P.d) = 1 → g ζ = ζ) (x : (P.E stage)) :
    g (e x) = e x := by
  -- `e` extends to an embedding `ψ` of the cyclotomic field, which a root of unity generates
  let _ : Algebra (P.E stage) (cycloField (P.q₁ stage * P.d)) := toCycloField.toAlgebra
  obtain ⟨ψ, hψ⟩ : ∃ ψ : cycloField (P.q₁ stage * P.d) →ₐ[ℚ] PadicAlgCl p,
      ψ.domRestrict (P.E stage) = e.toRatAlgHom :=
    surjective_domRestrict_of_isAlgebraic (E := cycloField (P.q₁ stage * P.d)) e.toRatAlgHom
  have h_zeta : g (ψ (zeta (P.q₁ stage * P.d) ℚ _)) = ψ (zeta (P.q₁ stage * P.d) ℚ _) :=
    h_roots _ (by rw [← map_pow, zeta_pow, map_one])
  have h_fix : (g.restrictScalars ℚ : PadicAlgCl p →ₐ[ℚ] PadicAlgCl p).comp ψ = ψ :=
    ((zeta_spec (P.q₁ stage * P.d) ℚ _).powerBasis ℚ).algHom_ext h_zeta
  have hx : ψ (algebraMap (P.E stage) (cycloField (P.q₁ stage * P.d)) x) = e x := DFunLike.congr_fun hψ x
  rw [← hx]
  exact DFunLike.congr_fun h_fix _

/-- A complex embedding `σ` sends `√-d` to `cmSign σ` times the chosen square root of `-d`.
Formerly `New.Selmer.map_sqrtNegDInE_eq_cmSign_mul`. -/
lemma map_sqrtNegDInE_eq_cmSign_mul (σ : (P.E stage) →+* ℂ) :
    σ (P.sqrtNegDInE stage) = cmSign σ * QuadField.sqrtNegD P.d := by
  -- `σ` or its conjugate is chosen by the CM type at its place, and conjugation negates `√-d`
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ <;> rw [← hσ] <;> simp [cmSign, ← RCLike.star_def]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)` and `ζ = P.ζ stage` a root of unity. For an infinite place
`w` of `E`, `Φ w` is the embedding at `w` that belongs to the CM type, the one that sends `√-d` to
the chosen complex root. For a complex embedding `σ` with place `w`, `Φ w` sends `ζ` to
`σ ζ ^ cmSign σ`. Formerly `New.Selmer.map_zeta_eq_zpow_cmSign`. -/
lemma map_zeta_eq_zpow_cmSign (σ : (P.E stage) →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) (P.ζ stage) = σ (P.ζ stage) ^ (cmSign σ).val := by
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- `σ` is the embedding chosen by the CM type at its place: sign `1`
    rw [← hσ]
    simp [cmSign]
  · -- `σ` is its conjugate: sign `-1`, and conjugation inverts `P.ζ`
    rw [← hσ]
    simp [cmSign, ← RCLike.star_def, ← map_star_complex]

variable [PadicIso p]

/-- Let `ζ = P.ζ stage` be the root of unity of order `q₁`
in `E`, `e : E → ℚ̄_p`, and `g`, `g'` in `Gp p = Gal(ℚ̄_p/ℚ_p)`, with complex embeddings
`σ = complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` for the fixed `ι : ℂ ≃ ℚ̄_p`.
Suppose `g' * g⁻¹` raises `e ζ ^ p ^ a` to the power `p ^ n`. Let `y` be the ratio of the places of
`σ` and `σ'` in the group `P.Φ stage ≃ (ℤ/q₁)ˣ` of infinite places of `E`. For `m ∣ q₁` prime
to `p ^ a`, the reduction `P.placeClass hm y` of `y` modulo `m` is
`cmSign σ * cmSign σ' * p ^ n`. Formerly `New.Selmer.placeClass_eq_cmSign_mul_pow`. -/
lemma placeClass_eq_cmSign_mul_pow (e : (P.E stage) →+* PadicAlgCl p) (g g' : Gp p) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e (P.ζ stage) ^ p ^ a) = (e (P.ζ stage) ^ p ^ a) ^ p ^ n)
    {y : P.Φ stage} (m : ℕ) (hm : m ∣ P.q₁ stage) (h_coprime : (p ^ a).Coprime m)
    (hy : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') * y =
      NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) :
    (P.placeClass hm y).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * p ^ n := by
  -- A place sends `P.ζ` to the value of its embedding or to the inverse, according to `cmSign`, and
  -- `y` acts on `P.ζ` as the power `k`, its class mod `q₁`. Comparing the two places on `P.ζ`
  -- gives an equation between powers of the primitive root `z`, hence a congruence of exponents.
  set z : PadicAlgCl p := e (P.ζ stage)
  set k : ℕ := (P.placeMulEquiv stage y : ZMod (P.q₁ stage)).val
  have z_prim : IsPrimitiveRoot z (P.q₁ stage) :=
    isPrimitiveRoot_zeta.map_of_injective e.injective
  have h_places :
      complexEmbeddingOf e g (P.ζ stage) ^ (cmSign (complexEmbeddingOf e g)).val =
        (complexEmbeddingOf e g' (P.ζ stage) ^ (cmSign (complexEmbeddingOf e g')).val) ^
          k := by
    rw [← map_zeta_eq_zpow_cmSign, ← map_zeta_eq_zpow_cmSign, ← hy, phi_mul, galOfPlace_zeta,
      map_pow]
  generalize cmSign (complexEmbeddingOf e g) = s,
    cmSign (complexEmbeddingOf e g') = s' at h_places ⊢
  -- carry the equation over to `PadicAlgCl p` by `ιℓ`, then apply `g'`
  have h_padic : (g' * g⁻¹) z ^ s.val = (z ^ s'.val) ^ k := by
    simpa [complexEmbeddingOf] using congrArg (fun w : ℂ ↦ g' (ιℓ w)) h_places
  -- raise to the power `p ^ a`, where `h_act` applies
  have h_pow : z ^ ((p : ℤ) ^ n * s * p ^ a) = z ^ ((s' : ℤ) * k * p ^ a) :=
    calc
      z ^ ((p : ℤ) ^ n * s * p ^ a) = ((z ^ p ^ a) ^ p ^ n) ^ s.val := by
        simp only [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_rotate ((p : ℤ) ^ a)]
      _ = ((g' * g⁻¹) z ^ s.val) ^ p ^ a := by
        rw [← h_act, map_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
      _ = z ^ ((s' : ℤ) * k * p ^ a) := by
        simp only [h_padic, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  have h_dvd : (P.q₁ stage : ℤ) ∣ (p ^ n * s - s' * k) * p ^ a := by
    have z_ne : z ≠ 0 := z_prim.ne_zero (NeZero.ne _)
    rw [← z_prim.zpow_eq_one_iff_dvd, sub_mul, zpow_sub₀ z_ne, h_pow,
      div_self (zpow_ne_zero _ z_ne)]
  -- modulo `m` the factor `p ^ a` cancels
  have h_dvd_sub : (m : ℤ) ∣ p ^ n * s - s' * k :=
    h_coprime.symm.cast.dvd_of_dvd_mul_right (mod_cast hm.natCast.trans h_dvd)
  have h_mod : ((s' : ℤ) * k : ZMod m) = p ^ n * (s : ℤ) :=
    mod_cast (intCast_eq_intCast_iff_dvd_sub (s' * k) (p ^ n * s) m).2 h_dvd_sub
  -- multiply by the sign `s'`, whose square is `1`
  calc
    (P.placeClass hm y).val = (s' : ℤ) * ((s' : ℤ) * k) := by
      simp [k, placeClass, unitsMap, ← mul_assoc, ← Int.cast_mul]
    _ = (s * s' : ℤ) * p ^ n := by simp [h_mod, mul_comm, mul_left_comm, mul_assoc]

/-- Spacing in a sparse set of infinite places of `E`. Let `e : E → ℚ̄_p` for a prime
`p ≤ cutoff`, and let `0 < i < n < l₀ stage`, where `l₀ stage` is the least power of `3` above
`27 * stage`. Let
`g' * g⁻¹` and `g' * g₁⁻¹` in `Gp p` raise `e ζ ^ p ^ a` to the powers `p ^ n` and `p ^ i`, where
`ζ = P.ζ stage` generates `E` over `K = ℚ(√-d)`. Each `γ` in `Gp p = Gal(ℚ̄_p/ℚ_p)` gives the complex
embedding `complexEmbeddingOf e γ = ι⁻¹ ∘ γ⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_p`. If the embeddings
given by `g` and `g'` lie over the sparse set, then the one given by `g₁` does not.
Formerly `New.Selmer.notMem_bPlaces_of_short_arc`. -/
lemma notMem_bPlaces_of_short_arc {places : Finset (P.Φ stage)} {cutoff : ℕ}
    (h_sparse : P.IsSparse stage cutoff places)
    {e : (P.E stage) →+* PadicAlgCl p} {g g' g₁ : Gp p} {a i n : ℕ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ places)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ places)
    (h_act : (g' * g⁻¹) (e (P.ζ stage) ^ p ^ a) = (e (P.ζ stage) ^ p ^ a) ^ p ^ n)
    (h_act₁ : (g' * g₁⁻¹) (e (P.ζ stage) ^ p ^ a) = (e (P.ζ stage) ^ p ^ a) ^ p ^ i)
    (hℓ_le : p ≤ cutoff) (hi_pos : 0 < i) (hi_lt : i < n) (hn_lt : n < l₀ stage) :
    NumberField.InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ places := by
  -- By `placeClass_eq_cmSign_mul_pow`, the ratios of the places of `g₁` and `g` to that of `g'` are
  -- `± p ^ i` and `± p ^ n` modulo the part of `q₁` prime to `p`, which the sparseness of
  -- `places` excludes.
  intro h_mem₁
  have h_coprime : (p ^ a).Coprime (ordCompl[p] (P.q₁ stage)) :=
    (Nat.coprime_ordCompl hp.out (NeZero.ne (P.q₁ stage))).pow_left a
  let place (γ : Gp p) : P.Φ stage := NumberField.InfinitePlace.mk (complexEmbeddingOf e γ)
  have h_ratio₁ : (P.placeClass (Nat.ordCompl_dvd (P.q₁ stage) p) (place g₁ / place g')).val =
      (cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g') : ℤ) * p ^ i :=
    placeClass_eq_cmSign_mul_pow e g₁ g' a i h_act₁ _ _ h_coprime
      (mul_div_cancel (place g') (place g₁))
  have h_ratio : (P.placeClass (Nat.ordCompl_dvd (P.q₁ stage) p) (place g / place g')).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * p ^ n :=
    placeClass_eq_cmSign_mul_pow e g g' a n h_act _ _ h_coprime
      (mul_div_cancel (place g') (place g))
  exact h_sparse p hp.out hℓ_le i n hi_pos hi_lt hn_lt
    ⟨place g', h_mem', place g₁, h_mem₁, place g, h_mem,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g'),
      cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g'), h_ratio₁, h_ratio⟩

/-- Suppose `p` divides the conductor and the infinite places of
`complexEmbeddingOf e g` and `complexEmbeddingOf e g'` lie in a set whose members all have
class `-1` modulo `q₀`. Then the two embeddings have the same `cmSign`.
Formerly `New.Selmer.cmSign_eq_of_mem_bPlaces`. -/
lemma cmSign_eq_of_mem_bPlaces {places : Finset (P.Φ stage)}
    (h_class : ∀ τ ∈ places, P.placeClass (P.q₀.dvd_mul_right (towerDeg stage)) τ = -1)
    {e : (P.E stage) →+* PadicAlgCl p} {g g' : Gp p}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ places)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ places)
    (hℓ_cond : p ∣ (P.q₁ stage * P.d)) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  -- Suppose the signs are opposite, and split by whether `p` divides `q₁` or `p = d`.
  by_contra h_ne
  have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
    units_ne_iff_eq_neg.1 h_ne
  by_cases hℓ_q₁ : p ∣ (P.q₁ stage)
  · -- `p ∣ q₁`: `g * g'⁻¹` sends `x = (1 + √-d) / 2` to `1 - x`, so both have the same norm;
    -- it is `< 1` as `p` divides `x * (1 - x)`, against `x + (1 - x) = 1`.
    set x : PadicAlgCl p := e (P.betaKInE stage)
    have sqrt_sum : complexEmbeddingOf e g (P.sqrtNegDInE stage) +
        complexEmbeddingOf e g' (P.sqrtNegDInE stage) = 0 := by
      rw [map_sqrtNegDInE_eq_cmSign_mul, map_sqrtNegDInE_eq_cmSign_mul, h_neg]
      simp
    -- apply `g ∘ ιℓ` to `sqrt_sum`
    have x_conj : (g * g'⁻¹) x = 1 - x := by
      have h_padic : 2 * x - 1 + (2 * (g * g'⁻¹) x - 1) = 0 := by
        simpa [sqrtNegDInE, map_ofNat, complexEmbeddingOf] using
          congrArg (fun w : ℂ ↦ g (ιℓ w)) sqrt_sum
      linear_combination h_padic / 2
    -- the Galois group acts on `PadicAlgCl p` by isometries
    have norm_eq : ‖1 - x‖ = ‖x‖ := by simpa [← x_conj] using dist_smul (g * g'⁻¹) x 0
    have x_mul : x * (1 - x) = ((P.d + 1) / 4 : ℕ) := by
      simpa [map_ofNat] using congrArg
        (fun w : NumberField.RingOfIntegers (P.E stage) ↦ e w)
          (P.betaKInE_mul_one_sub stage)
    have norm_mul_lt : ‖x‖ * ‖x‖ < 1 :=
      calc
        ‖x‖ * ‖x‖ = ‖(((P.d + 1) / 4 : ℕ) : PadicAlgCl p)‖ := by rw [← x_mul, norm_mul, norm_eq]
        _ < 1 := by
          rw [← map_natCast (algebraMap ℚ_[p] _), PadicAlgCl.norm_extends]
          exact Padic.norm_natCast_lt_one_iff.2 (P.dvd_d_add_one_div_four_of_dvd_q₁ out hℓ_q₁)
    have one_le : 1 ≤ ‖x‖ := by simpa [norm_eq] using dist_triangle_max 1 (1 - x) 0
    exact (one_le_mul_of_one_le_of_one_le one_le one_le).not_gt norm_mul_lt
  · -- `p = d`: `g' * g⁻¹` acts on `P.ζ` as some power `d ^ n`, so the ratio of the two places is
    -- both `-d ^ n` and `1` modulo `q₀` (b-places have class `-1`); but no power of `d` is `-1`.
    have ℓ_eq : p = P.d :=
      (Nat.prime_dvd_prime_iff_eq out out).1 ((hp.out.dvd_mul.1 hℓ_cond).resolve_left hℓ_q₁)
    have hζ_pow : (e (P.ζ stage) ^ p ^ 0) ^ (P.q₁ stage) = 1 := by
      simp [← map_pow, isPrimitiveRoot_zeta.pow_eq_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        (g' * g⁻¹) (e (P.ζ stage) ^ p ^ 0) = (e (P.ζ stage) ^ p ^ 0) ^ p ^ n :=
      exists_apply_eq_pow hℓ_q₁ hζ_pow (g' * g⁻¹)
    let τ : P.Φ stage := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
    let τ' : P.Φ stage := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
    have hq₀_dvd : P.q₀ ∣ P.q₁ stage := P.q₀.dvd_mul_right (towerDeg stage)
    have h_ratio : (P.placeClass hq₀_dvd (τ / τ')).val =
        (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * p ^ n :=
      placeClass_eq_cmSign_mul_pow e g g' 0 n hn P.q₀ hq₀_dvd (by simp) (mul_div_cancel τ' τ)
    have h_one : (1 : ZMod P.q₀) = -P.d ^ n := by
      simpa [τ, τ', h_class, h_mem, h_mem', h_neg, ℓ_eq] using h_ratio
    exact P.d_pow_ne_neg_one n (by rw [h_one, neg_neg])

end BPlaceSpacing

end GoodTwists.Selmer
