module

public import New.GoodTwists.LocalLoss.Basic

/-!
# Weights of main summands and spacing of the b-places
-/

@[expose] public section

noncomputable section

namespace New.Selmer

section MainSummandWeights

variable {E : Type*} [Field E] [PlaceEmbedding E]

/-- Each jump is low or lies in the high window at the specified lift index. -/
def mainSummandFitsWeight (t m gap : ℕ) (weight : ℕ → NumberField.InfinitePlace E → ℕ)
    (J : (E →+* ℂ) → Multiset ℤ) (j : ℕ) : Prop :=
  ∀ σ : E →+* ℂ, ∀ u ∈ J σ,
    gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * m * gap ∨
    |cmSign σ * u + weight j (NumberField.InfinitePlace.mk σ)| ≤ t

/-- The conditions on the jumps `J σ` at each embedding `σ` of a main summand of rank `r`
with a character string of length `t`. Each jump is low or close to the signed lift weight.
The small jumps at one embedding and the negative jumps over each infinite place have separate
count bounds. -/
structure IsMainSummandWeights (maxRank maxString liftCount bottomRank halfGap : ℕ)
    (weight : ℕ → NumberField.InfinitePlace E → ℕ) (r t : ℕ)
    (J : (E →+* ℂ) → Multiset ℤ) where
  /-- The rank is positive and at most the ambient rank. -/
  rank_mem : r ∈ Set.Icc 1 maxRank
  /-- The length of the string is at most the longest permitted length. -/
  t_le : t ≤ maxString
  /-- For some `j ≤ liftCount`, each jump at `σ` is low, between `Δ / 4` and `2 liftCount Δ` in
  absolute value with `Δ = 2 halfGap`, or within `maxString` of `-cmSign σ * weight j`. -/
  exists_weightIndex : ∃ j ≤ liftCount, mainSummandFitsWeight maxString liftCount (2 * halfGap) weight J j
  /-- The count of jumps of absolute value at most `2 halfGap²` times `bottomRank` is at most
  `r * liftCount` at each embedding. -/
  card_small_le (σ : E →+* ℂ) :
    (J σ).countP (·.natAbs ≤ 2 * halfGap ^ 2) * bottomRank ≤ r * liftCount
  /-- At most `r` jumps at `σ` and `σ̄` together are negative. -/
  card_neg_le (σ : E →+* ℂ) : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

end MainSummandWeights

/-- An integer within `t` of the signed weight `-cmSign σ * w` has absolute value greater
than every `B` with `B + t < w`. -/
lemma lt_natAbs_of_abs_add_liftWeight_le {E : Type*} [Field E] [PlaceEmbedding E]
    {B t w : ℕ} {σ : E →+* ℂ} {u : ℤ} (hB : B + t < w)
    (h_near : |cmSign σ * u + w| ≤ t) : B < u.natAbs := by
  rw [abs_le] at h_near
  obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
    simp only [hσ, Units.val_neg, Units.val_one] at h_near <;> omega

open NumberField in
/-- The sign `cmSign` of a complex embedding (`1` on the CM type, `-1` off it) changes under complex
conjugation. -/
@[simp]
lemma cmSign_star {E : Type*} [Field E] [PlaceEmbedding E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    cmSign (star σ) = -cmSign σ := by
  have hσ : star σ ≠ σ := Variety.conjugate_ne_self σ
  grind [cmSign, neg_neg, Φ_mk_eq_or_star_eq, InfinitePlace.mk_eq_iff]

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

section BPlaceSpacing

open Fact Int ZMod IsCyclotomicExtension Parameters IsAlgClosed

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- The field `D.E` of the data `D` lies in the cyclotomic field of order
`D.cyclotomicConductor = q₁ d`. So an element `g` of `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` that fixes every `ζ` in
`ℚ̄_ℓ` with `ζ ^ D.cyclotomicConductor = 1` has `g (e x) = e x` for every embedding `e : D.E → ℚ̄_ℓ`
and every `x`. -/
lemma fixes_emb_of_fixes_rootsOfUnity {e : D.E →+* PadicAlgCl ℓ} {g : Gp ℓ}
    (h_roots : ∀ ζ : PadicAlgCl ℓ, ζ ^ D.cyclotomicConductor = 1 → g ζ = ζ) (x : D.E) :
    g (e x) = e x := by
  -- `e` extends to an embedding `ψ` of the cyclotomic field, which a root of unity generates
  let _ : Algebra (P.E D.towerExp) (cycloField (P.q₁ D.towerExp * P.d)) := toCycloField.toAlgebra
  obtain ⟨ψ, hψ⟩ : ∃ ψ : cycloField D.cyclotomicConductor →ₐ[ℚ] PadicAlgCl ℓ,
      ψ.domRestrict D.E = e.toRatAlgHom :=
    surjective_domRestrict_of_isAlgebraic (E := cycloField D.cyclotomicConductor) e.toRatAlgHom
  have h_zeta : g (ψ (zeta D.cyclotomicConductor ℚ _)) = ψ (zeta D.cyclotomicConductor ℚ _) :=
    h_roots _ (by rw [← map_pow, zeta_pow, map_one])
  have h_fix : (g.restrictScalars ℚ : PadicAlgCl ℓ →ₐ[ℚ] PadicAlgCl ℓ).comp ψ = ψ :=
    ((zeta_spec D.cyclotomicConductor ℚ _).powerBasis ℚ).algHom_ext h_zeta
  have hx : ψ (algebraMap D.E (cycloField D.cyclotomicConductor) x) = e x := DFunLike.congr_fun hψ x
  rw [← hx]
  exact DFunLike.congr_fun h_fix _

/-- A complex embedding `σ` sends `√-d` to `cmSign σ` times the chosen square root of `-d`. -/
lemma map_sqrtNegDInE_eq_cmSign_mul (σ : D.E →+* ℂ) :
    σ (P.sqrtNegDInE D.towerExp) = cmSign σ * QuadField.sqrtNegD P.d := by
  -- `σ` or its conjugate is chosen by the CM type at its place, and conjugation negates `√-d`
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ <;> rw [← hσ] <;> simp [cmSign, ← RCLike.star_def]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)` and `ζ = P.ζ D.towerExp` a root of unity. For an infinite place
`w` of `E`, `Φ w` is the embedding at `w` that belongs to the CM type, the one that sends `√-d` to
the chosen complex root. For a complex embedding `σ` with place `w`, `Φ w` sends `ζ` to
`σ ζ ^ cmSign σ`. -/
lemma map_zeta_eq_zpow_cmSign (σ : D.E →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) (P.ζ D.towerExp) = σ (P.ζ D.towerExp) ^ (cmSign σ).val := by
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- `σ` is the embedding chosen by the CM type at its place: sign `1`
    rw [← hσ]
    simp [cmSign]
  · -- `σ` is its conjugate: sign `-1`, and conjugation inverts `P.ζ`
    rw [← hσ]
    simp [cmSign, ← RCLike.star_def, ← map_star_complex]

variable [PadicIso ℓ]

/-- Let `P` be the parameters of the data `D`, `ζ = P.ζ D.towerExp` the root of unity of order `q₁`
in `E`, `e : E → ℚ̄_ℓ`, and `g`, `g'` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, with complex embeddings
`σ = complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` for the fixed `ι : ℂ ≃ ℚ̄_ℓ`.
Suppose `g' * g⁻¹` raises `e ζ ^ ℓ ^ a` to the power `ℓ ^ n`. Let `y` be the ratio of the places of
`σ` and `σ'` in the group `P.Φ D.towerExp ≃ (ℤ/q₁)ˣ` of infinite places of `E`. For `m ∣ q₁` prime
to `ℓ ^ a`, the reduction `P.placeClass hm y` of `y` modulo `m` is
`cmSign σ * cmSign σ' * ℓ ^ n`. -/
lemma placeClass_eq_cmSign_mul_pow (e : D.E →+* PadicAlgCl ℓ) (g g' : Gp ℓ) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    {y : P.Φ D.towerExp} (m : ℕ) (hm : m ∣ P.q₁ D.towerExp) (h_coprime : (ℓ ^ a).Coprime m)
    (hy : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') * y =
      NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) :
    (P.placeClass hm y).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n := by
  -- A place sends `P.ζ` to the value of its embedding or to the inverse, according to `cmSign`, and
  -- `y` acts on `P.ζ` as the power `k`, its class mod `q₁`. Comparing the two places on `P.ζ`
  -- gives an equation between powers of the primitive root `z`, hence a congruence of exponents.
  set z : PadicAlgCl ℓ := e (P.ζ D.towerExp)
  set k : ℕ := (P.placeMulEquiv D.towerExp y : ZMod (P.q₁ D.towerExp)).val
  have z_prim : IsPrimitiveRoot z (P.q₁ D.towerExp) :=
    isPrimitiveRoot_zeta.map_of_injective e.injective
  have h_places :
      complexEmbeddingOf e g (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g)).val =
        (complexEmbeddingOf e g' (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g')).val) ^
          k := by
    rw [← map_zeta_eq_zpow_cmSign, ← map_zeta_eq_zpow_cmSign, ← hy, phi_mul, galOfPlace_zeta,
      map_pow]
  generalize cmSign (complexEmbeddingOf e g) = s,
    cmSign (complexEmbeddingOf e g') = s' at h_places ⊢
  -- carry the equation over to `PadicAlgCl ℓ` by `ιℓ`, then apply `g'`
  have h_padic : (g' * g⁻¹) z ^ s.val = (z ^ s'.val) ^ k := by
    simpa [complexEmbeddingOf] using congrArg (fun w : ℂ ↦ g' (ιℓ w)) h_places
  -- raise to the power `ℓ ^ a`, where `h_act` applies
  have h_pow : z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = z ^ ((s' : ℤ) * k * ℓ ^ a) :=
    calc
      z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = ((z ^ ℓ ^ a) ^ ℓ ^ n) ^ s.val := by
        simp only [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_rotate ((ℓ : ℤ) ^ a)]
      _ = ((g' * g⁻¹) z ^ s.val) ^ ℓ ^ a := by
        rw [← h_act, map_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
      _ = z ^ ((s' : ℤ) * k * ℓ ^ a) := by
        simp only [h_padic, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  have h_dvd : (P.q₁ D.towerExp : ℤ) ∣ (ℓ ^ n * s - s' * k) * ℓ ^ a := by
    have z_ne : z ≠ 0 := z_prim.ne_zero (NeZero.ne _)
    rw [← z_prim.zpow_eq_one_iff_dvd, sub_mul, zpow_sub₀ z_ne, h_pow,
      div_self (zpow_ne_zero _ z_ne)]
  -- modulo `m` the factor `ℓ ^ a` cancels
  have h_dvd_sub : (m : ℤ) ∣ ℓ ^ n * s - s' * k :=
    h_coprime.symm.cast.dvd_of_dvd_mul_right (mod_cast hm.natCast.trans h_dvd)
  have h_mod : ((s' : ℤ) * k : ZMod m) = ℓ ^ n * (s : ℤ) :=
    mod_cast (intCast_eq_intCast_iff_dvd_sub (s' * k) (ℓ ^ n * s) m).2 h_dvd_sub
  -- multiply by the sign `s'`, whose square is `1`
  calc
    (P.placeClass hm y).val = (s' : ℤ) * ((s' : ℤ) * k) := by
      simp [k, placeClass, unitsMap, ← mul_assoc, ← Int.cast_mul]
    _ = (s * s' : ℤ) * ℓ ^ n := by simp [h_mod, mul_comm, mul_left_comm, mul_assoc]

/-- Spacing of the b-places `D.bPlaces`, the sparse set of infinite places of `E` of weight `b` in
the data `D`. Let `e : E → ℚ̄_ℓ` for a prime `ℓ ≤ D.k * D.t = (D.r + 1 - D.m) * (5 * D.r)`, and let
`0 < i < n < l₀ s`, where `s = D.towerExp` and `l₀ s` is the least power of `3` above `27 s`. Let
`g' * g⁻¹` and `g' * g₁⁻¹` in `Gp ℓ` raise `e ζ ^ ℓ ^ a` to the powers `ℓ ^ n` and `ℓ ^ i`, where
`ζ = P.ζ s` generates `E` over `K = ℚ(√-d)`. Each `γ` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` gives the complex
embedding `complexEmbeddingOf e γ = ι⁻¹ ∘ γ⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`. If the embeddings
given by `g` and `g'` lie over b-places, then the one given by `g₁` does not. -/
lemma notMem_bPlaces_of_short_arc {e : D.E →+* PadicAlgCl ℓ} {g g' g₁ : Gp ℓ} {a i n : ℕ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    (h_act₁ : (g' * g₁⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ i)
    (hℓ_le : ℓ ≤ D.k * D.t) (hi_pos : 0 < i) (hi_lt : i < n) (hn_lt : n < l₀ D.towerExp) :
    NumberField.InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `placeClass_eq_cmSign_mul_pow`, the ratios of the places of `g₁` and `g` to that of `g'` are
  -- `± ℓ ^ i` and `± ℓ ^ n` modulo the part of `q₁` prime to `ℓ`, which the sparseness of
  -- `D.bPlaces` excludes.
  intro h_mem₁
  have h_coprime : (ℓ ^ a).Coprime (ordCompl[ℓ] D.q₁) :=
    (Nat.coprime_ordCompl hp.out (NeZero.ne D.q₁)).pow_left a
  let place (γ : Gp ℓ) : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e γ)
  have h_ratio₁ : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g₁ / place g')).val =
      (cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ i :=
    placeClass_eq_cmSign_mul_pow e g₁ g' a i h_act₁ _ _ h_coprime
      (mul_div_cancel (place g') (place g₁))
  have h_ratio : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g / place g')).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
    placeClass_eq_cmSign_mul_pow e g g' a n h_act _ _ h_coprime
      (mul_div_cancel (place g') (place g))
  exact D.sparse ℓ hp.out hℓ_le i n hi_pos hi_lt hn_lt
    ⟨place g', h_mem', place g₁, h_mem₁, place g, h_mem,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g'),
      cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g'), h_ratio₁, h_ratio⟩

/-- Let the prime `ℓ` divide `D.cyclotomicConductor = q₁ d`, let `e : E → ℚ̄_ℓ`, and let `g`, `g'`
be in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. Suppose the complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `ι⁻¹ ∘ g'⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`, both
lie over b-places: members of the set `D.bPlaces` of infinite places of `E` of weight `b`, all of
class `-1` modulo `q₀`. Then both or neither belong to the CM type, so their signs `cmSign`
agree. -/
lemma cmSign_eq_of_mem_bPlaces {e : D.E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (hℓ_cond : ℓ ∣ D.cyclotomicConductor) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  -- Suppose the signs are opposite, and split by whether `ℓ` divides `q₁` or `ℓ = d`.
  by_contra h_ne
  have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
    units_ne_iff_eq_neg.1 h_ne
  by_cases hℓ_q₁ : ℓ ∣ D.q₁
  · -- `ℓ ∣ q₁`: `g * g'⁻¹` sends `x = (1 + √-d) / 2` to `1 - x`, so both have the same norm;
    -- it is `< 1` as `ℓ` divides `x * (1 - x)`, against `x + (1 - x) = 1`.
    set x : PadicAlgCl ℓ := e (P.betaKInE D.towerExp)
    have sqrt_sum : complexEmbeddingOf e g (P.sqrtNegDInE D.towerExp) +
        complexEmbeddingOf e g' (P.sqrtNegDInE D.towerExp) = 0 := by
      rw [map_sqrtNegDInE_eq_cmSign_mul, map_sqrtNegDInE_eq_cmSign_mul, h_neg]
      simp
    -- apply `g ∘ ιℓ` to `sqrt_sum`
    have x_conj : (g * g'⁻¹) x = 1 - x := by
      have h_padic : 2 * x - 1 + (2 * (g * g'⁻¹) x - 1) = 0 := by
        simpa [sqrtNegDInE, map_ofNat, complexEmbeddingOf] using
          congrArg (fun w : ℂ ↦ g (ιℓ w)) sqrt_sum
      linear_combination h_padic / 2
    -- the Galois group acts on `PadicAlgCl ℓ` by isometries
    have norm_eq : ‖1 - x‖ = ‖x‖ := by simpa [← x_conj] using dist_smul (g * g'⁻¹) x 0
    have x_mul : x * (1 - x) = ((P.d + 1) / 4 : ℕ) := by
      simpa [map_ofNat] using congrArg
        (fun w : NumberField.RingOfIntegers (P.E D.towerExp) ↦ e w)
          (P.betaKInE_mul_one_sub D.towerExp)
    have norm_mul_lt : ‖x‖ * ‖x‖ < 1 :=
      calc
        ‖x‖ * ‖x‖ = ‖(((P.d + 1) / 4 : ℕ) : PadicAlgCl ℓ)‖ := by rw [← x_mul, norm_mul, norm_eq]
        _ < 1 := by
          rw [← map_natCast (algebraMap ℚ_[ℓ] _), PadicAlgCl.norm_extends]
          exact Padic.norm_natCast_lt_one_iff.2 (P.dvd_d_add_one_div_four_of_dvd_q₁ out hℓ_q₁)
    have one_le : 1 ≤ ‖x‖ := by simpa [norm_eq] using dist_triangle_max 1 (1 - x) 0
    exact (one_le_mul_of_one_le_of_one_le one_le one_le).not_gt norm_mul_lt
  · -- `ℓ = d`: `g' * g⁻¹` acts on `P.ζ` as some power `d ^ n`, so the ratio of the two places is
    -- both `-d ^ n` and `1` modulo `q₀` (b-places have class `-1`); but no power of `d` is `-1`.
    have ℓ_eq : ℓ = P.d :=
      (Nat.prime_dvd_prime_iff_eq out out).1 ((hp.out.dvd_mul.1 hℓ_cond).resolve_left hℓ_q₁)
    have hζ_pow : (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ D.q₁ = 1 := by
      simp [← map_pow, isPrimitiveRoot_zeta.pow_eq_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ 0) = (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ ℓ ^ n :=
      exists_apply_eq_pow hℓ_q₁ hζ_pow (g' * g⁻¹)
    let τ : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
    let τ' : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
    have hq₀_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
    have h_ratio : (P.placeClass hq₀_dvd (τ / τ')).val =
        (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
      placeClass_eq_cmSign_mul_pow e g g' 0 n hn P.q₀ hq₀_dvd (by simp) (mul_div_cancel τ' τ)
    have h_one : (1 : ZMod P.q₀) = -P.d ^ n := by
      simpa [τ, τ', D.placeClass_of_mem_bPlaces, h_mem, h_mem', h_neg, ℓ_eq] using h_ratio
    exact P.d_pow_ne_neg_one n (by rw [h_one, neg_neg])

end BPlaceSpacing

end New.Selmer

end
