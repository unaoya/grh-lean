module

public import New.NumberTheory.Fields.FrobeniusCycles
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.PrimeDecomposition
public import New.NumberTheory.Size.PrimeLossBounds
public import New.Setting.CyclotomicPlaceOrder
public import New.Setting.ScaleAndTowerBounds

/-!
# Marked sets of finite places and exceptional primes

A choice of p-adic embedding sends each infinite place to a prime above p.
A marked set is disjoint from its conjugate and consists of primes induced by
a-places, for an exceptional prime below the cutoff. A full mark meets each
conjugate pair of primes induced by an a-place.
-/

@[expose] public section

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- The prime of `E` above `p` induced by the embedding `ι ∘ σ` of `E` into `ℂ_p`, where the
infinite place `σ` is read as the embedding of `E` into `ℂ` that the CM type selects. -/
def inducedPlace (σ : D.Φ) : FinPlace D.E := placeOfEmb (ιₚ.comp (Φ σ))

open scoped Classical in
/-- A marked set of primes of `E` at `ι`: `Λ` is disjoint from its complex conjugate, and each prime
of `Λ` is induced by an a-place. Moreover `p` is exceptional and below `x₁`. -/
structure IsMarked where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- Each marked prime belongs to the image of the a-places. -/
  subset_inducedPlaces : Λ ⊆ D.aPlaces.image (inducedPlace (p := p))
  /-- `p` is below `x₁`. -/
  lt_x₁ : p < D.x₁

/-- A full mark: a marked set that contains, for each a-place `τ`, the prime induced by `τ` or its
conjugate. -/
structure IsFullMark extends D.IsMarked Λ where
  /-- For each a-place, `Λ` contains its induced prime or the conjugate of that prime. -/
  mem_or_star_mem : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ

open scoped Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := {σ : D.Φ | inducedPlace σ ∈ Λ}

open scoped Classical in
/-- The places inducing the conjugate of a prime of `Λ`: the infinite places of `E` whose induced
prime above `p` is conjugate to a prime of `Λ`. -/
abbrev placesInducingConj : Finset D.Φ := {σ : D.Φ | star (inducedPlace σ) ∈ Λ}

open scoped Classical in
/-- The number `A_𝔩`: the integer `D.a` times the number of a-places (places of class `1` modulo
`q₀`) that induce the prime `𝔩` at `ι`. -/
def heckeScalingExponent (l : FinPlace D.E) : ℕ := D.a * #{τ ∈ D.aPlaces | inducedPlace τ = l}

/-- The numbers `A_𝔩` for `𝔩 ∈ Λ` add up to `a` times the number of a-places whose induced prime
lies in `Λ`. -/
lemma sum_heckeScalingExponent : ∑ l ∈ Λ,
  heckeScalingExponent l = D.a * #(D.aPlaces ∩ placesInducing Λ) := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  -- The `convert` only matches the decidability instances of the two filters.
  convert congrArg (D.a * ·) (sum_card_fiberwise_eq_card_filter D.aPlaces Λ inducedPlace) using 4

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open Finset Parameters Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

/-- An exceptional prime is inert in `K`: its Legendre symbol `(p/d)` is `-1`. -/
lemma IsExceptional.chiK_eq_neg_one {p : ℕ} (h : D.IsExceptional p) : chiK P.d p = -1 := h.1

/-- For an exceptional prime `p` the order `o₀` of `-p` modulo `q₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} (h : D.IsExceptional p) : Odd (D.o₀ p) := by
  grind [IsExceptional]

/-- If `2 ^ s` divides a product of two natural numbers, where `2 * e < s`, and `2 ^ (e + 1)` does
not divide the first factor, then `2 ^ (e + 1)` divides the second. -/
lemma two_pow_dvd_right_of_dvd_mul {e s q o : ℕ} (hs : 2 * e < s) (h_dvd : 2 ^ s ∣ q * o)
    (hq : ¬2 ^ (e + 1) ∣ q) : 2 ^ (e + 1) ∣ o := by
  -- Compare `2`-adic valuations: that of `q` is at most `e`, that of `q * o` at least `s`.
  simp only [padicValNat_dvd_iff, mul_eq_zero, not_or, not_le] at h_dvd hq ⊢
  grind [padicValNat.mul]

/-- Let `p` be an exceptional prime: inert in `K = ℚ(√-d)`, not congruent to `±1` modulo the number
`m` of lifts, and such that the order `o₀` of `-p` modulo `q₀` is odd and at most `ceilLogLifts p`,
the least `r` with `m ≤ p ^ r`. Then the power of two `m` divides the order of `D.placeOfInt (-p)`,
the class of `-p` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of infinite places of `E = K(ζ_{q₁})`. -/
lemma IsExceptional.m_dvd_orderOf (h : D.IsExceptional p) : D.m ∣ orderOf (D.placeOfInt (-p)) := by
  -- With `o` the order of `-p`, lifting the exponent gives `2 ^ s ∣ (-p ± 1) * o`. Here `m` is a
  -- power of `2`, `2 ^ s = m ^ 22` and `m` does not divide `p ± 1`, so `m` divides `o`.
  obtain ⟨hm, hs⟩ := D.binaryPowerIndex_spec
  generalize rankPowerIndex 2 D.m = e at hm hs
  obtain ⟨(h_inert : chiK P.d p = -1), (h_not_pm_one : ¬D.IsPlusMinusOneModLifts p), -⟩ := h
  set o : ℕ := orderOf (D.placeOfInt (-p))
  have h_not_dvd : ¬p ∣ P.q₁ 0 := by grind [not_dvd_q₁_mul_d_of_inert h_inert (s := 0)]
  have h_pow : ((-p : ℤ) : ZMod (2 ^ (D.towerExp + 1))) ^ o = 1 := by
    rw [← placeClass_placeOfInt (h_dvd := two_pow_dvd_q₁)
        (isCoprime_q₀_of_not_dvd h_not_dvd).neg_left,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  obtain ⟨h_sub, h_add⟩ : ¬2 ^ (e + 1) ∣ p - 1 ∧ ¬2 ^ (e + 1) ∣ p + 1 := by
    simpa [IsPlusMinusOneModLifts, hm] using h_not_pm_one
  have hp_one : 1 ≤ p := hq.out.one_le
  rw [hm]
  rcases two_pow_dvd_or_of_pow_eq_one (orderOf_pos _) h_pow with h_dvd | h_dvd <;>
    rw [hm, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at *
  · rw [show ((-p : ℤ) - 1).natAbs = p + 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul (by lia) h_dvd h_add
  · rw [show ((-p : ℤ) + 1).natAbs = p - 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul (by lia) h_dvd h_sub

/-- For an exceptional prime `p`, every prime `w` of `E` above `p` has norm `p ^ o`, where `o` is
the order of the place named by `-p`. -/
lemma IsExceptional.q_eq_pow_orderOf (h : D.IsExceptional p) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    w.q = p ^ orderOf (D.placeOfInt (-p)) := by
  rw [q_eq_pow_lcm_of_inert hw h.chiK_eq_neg_one,
    Nat.lcm_eq_left (D.m_even.two_dvd.trans h.m_dvd_orderOf)]

/-- For an exceptional prime `p`, no prime `w` of `E` above `p` is equal to its complex
conjugate. -/
lemma IsExceptional.star_ne (h : D.IsExceptional p) {w : FinPlace D.E} (hw : ↑p ∈ w.asIdeal) :
    star w ≠ w := by
  -- The places that send `w` to its conjugate are the odd powers of `-p`. The order of `-p` is
  -- even, so the identity is not one of them.
  intro h_eq
  -- The action on primes is a bare `SMul`, so `one_smul` does not apply.
  have h_one : (1 : D.Φ) • w = w := (smul_eq_self_iff_of_inert hw h.chiK_eq_neg_one).2 ⟨0, by simp⟩
  obtain ⟨i, hi_eq, hi_odd⟩ : ∃ i : ℕ, 1 = D.placeOfInt (-p) ^ i ∧ Odd i :=
    (smul_eq_star_iff_of_inert hw h.chiK_eq_neg_one).1 (h_one.trans h_eq.symm)
  exact hi_odd.not_two_dvd_nat
    ((D.m_even.two_dvd.trans h.m_dvd_orderOf).trans (orderOf_dvd_of_pow_eq_one hi_eq.symm))

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := by
  have hN : D.x₁ ≤ D.N := D.le_of_hasLogBound
  have hg (i : Fin 2) : D.x₁ ≤ D.levelPrime i := D.le_of_hasLogBound
  have h_ne : p ≠ D.levelPrime 0 ∧ p ≠ D.levelPrime 1 ∧ p ≠ D.N := by grind [h.1]
  grind [M, hq.out, levelPrime_prime, N_prime, Nat.Prime.dvd_mul, Nat.prime_dvd_prime_iff_eq]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

/-- The prime induced by an infinite place lies above `p`. -/
lemma p_mem_inducedPlace (σ : D.Φ) : ↑p ∈ (D.inducedPlace σ).asIdeal := natCast_mem_placeOfEmb _

/-- Multiplying `σ` by `τ` pulls the induced prime back along `τ` in `Gal(E/K)`, that is, moves it
by `τ⁻¹`. The action `•` of infinite places on primes is this pullback. -/
lemma inducedPlace_mul (σ τ : D.Φ) : D.inducedPlace (σ * τ) = τ • inducedPlace σ := by
  ext
  simp [inducedPlace, phi_mul]

/-- For p inert in K and e odd, the prime induced by (−p^e)σ is the conjugate of the prime
induced by σ. -/
lemma inducedPlace_neg_pow_mul_of_odd (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : D.Φ) :
    D.inducedPlace (D.placeOfInt (-p ^ e) * σ) = star (inducedPlace σ) := by
  rw [mul_comm, inducedPlace_mul]
  exact (smul_eq_star_iff_of_inert (D.p_mem_inducedPlace σ) h_inert).2
    ⟨e, by rw [placeOfInt_pow, he.neg_pow], he⟩

/-- The primes induced by a-places, listed in order of the cyclotomic labels
of the inducing a-places. A prime can occur more than once. -/
def orderedInducedPrimes : List (FinPlace D.E) :=
  letI := D.cyclotomicPlaceOrder
  (D.aPlaces.sort).map (inducedPlace (p := p))

/-- `inducedPlace τ` belongs to `orderedInducedPrimes` whenever `τ ∈ aPlaces`. -/
lemma inducedPlace_mem_orderedInducedPrimes {τ : D.Φ} (hτ : τ ∈ D.aPlaces) :
    inducedPlace τ ∈ D.orderedInducedPrimes (p := p) := by
  unfold orderedInducedPrimes
  exact List.mem_map.mpr ⟨τ, (Finset.mem_sort _).2 hτ, rfl⟩

open scoped Classical in
/-- For each conjugate pair, retain the prime that occurs first in the list of a-places. -/
def fullMark : Finset (FinPlace D.E) :=
  let places := D.orderedInducedPrimes (p := p)
  {l ∈ D.aPlaces.image inducedPlace | places.idxOf l < places.idxOf (star l)}

/-- For an exceptional prime `p < D.x₁`, `D.fullMark` is disjoint from its conjugate and covers
the conjugate pairs induced by the a-places. -/
lemma fullMark_spec (hp_lt : p < D.x₁) (h_exceptional : D.IsExceptional p) :
    D.IsFullMark (D.fullMark (p := p)) := by
  classical
  let places := D.orderedInducedPrimes (p := p)
  have mem_mark (l : FinPlace D.E) : l ∈ D.fullMark (p := p) ↔
      l ∈ D.aPlaces.image inducedPlace ∧ places.idxOf l < places.idxOf (star l) :=
    Finset.mem_filter
  refine ⟨?_, fun τ hτ ↦ ?_⟩
  · exact
      { star_notMem := fun l hl hs ↦ by
          have h := (mem_mark _).1 hs
          exact (not_lt_of_gt ((mem_mark _).1 hl).2) (by simpa only [star_star] using h.2)
        isExceptional := h_exceptional
        subset_inducedPlaces := fun {l} hl ↦ ((mem_mark l).1 hl).1
        lt_x₁ := hp_lt }
  -- As `o₀` is odd, `-p ^ o₀ * τ` is an a-place that induces the conjugate prime.
  have h_aPlace : D.placeOfInt (-p ^ D.o₀ p) * τ ∈ D.aPlaces :=
    (D.placeOfInt_mul_mem_aPlaces_iff h_exceptional.odd_o₀ τ hτ).2 dvd_rfl
  have h_conj : inducedPlace (D.placeOfInt (-p ^ D.o₀ p) * τ) = star (inducedPlace τ) :=
    D.inducedPlace_neg_pow_mul_of_odd h_exceptional.chiK_eq_neg_one h_exceptional.odd_o₀ τ
  have h_star : star (inducedPlace τ) ≠ inducedPlace τ :=
    h_exceptional.star_ne (D.p_mem_inducedPlace τ)
  have h_ne : places.idxOf (inducedPlace τ) ≠ places.idxOf (star (inducedPlace τ)) :=
    fun he ↦ h_star ((List.idxOf_inj (D.inducedPlace_mem_orderedInducedPrimes hτ)).1 he).symm
  rcases lt_or_gt_of_ne h_ne with hlt | hgt
  · exact Or.inl ((mem_mark _).2 ⟨Finset.mem_image_of_mem _ hτ, hlt⟩)
  · exact Or.inr ((mem_mark _).2 ⟨Finset.mem_image.2 ⟨_, h_aPlace, h_conj⟩,
      by simpa only [star_star] using hgt⟩)


variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Let `p` be a prime with `(p/d) = -1`. Two places induce the same prime or conjugate primes
exactly when they differ by a power of `D.placeOfInt (-p)`, the place of the class of `-p` modulo
`q₁`. -/
lemma inducedPlace_eq_or_star_iff (h_inert : chiK P.d p = -1) (σ τ : D.Φ) :
    D.inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔
      ∃ i : ℕ, σ = D.placeOfInt (-p) ^ i * τ := by
  -- Even powers of `-p` fix a prime above `p` (`smul_eq_self_iff_of_inert`), odd powers conjugate
  -- it.
  have h_div : inducedPlace σ = (σ / τ) • inducedPlace τ := by
    rw [← inducedPlace_mul, mul_div_cancel]
  rw [h_div, smul_eq_self_iff_of_inert (D.p_mem_inducedPlace τ) h_inert,
    smul_eq_star_iff_of_inert (D.p_mem_inducedPlace τ) h_inert]
  grind [Nat.even_or_odd, div_eq_iff_eq_mul]

omit hq [PadicPlace p] in
/-- For an exceptional prime, the order of `-p` modulo `q₀` is at most the least
`r` with `m ≤ p ^ r`. -/
lemma IsExceptional.o₀_le_ceilLogLifts (h : D.IsExceptional p) : D.o₀ p ≤ D.ceilLogLifts p := by
  grind [IsExceptional]

/-! ### Properties of marked sets -/

/-- A marked prime lies below an a-place. -/
lemma IsMarked.inducingAPlace_spec (h : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ∃ τ ∈ D.aPlaces, inducedPlace τ = l := by
  classical
  exact Finset.mem_image.mp (h.subset_inducedPlaces hl)

/-- A marked prime is below `x₁` and does not split in the quadratic field. -/
lemma IsMarked.isSmallNonsplit (h : D.IsMarked Λ) : D.IsSmallNonsplit p :=
  ⟨h.lt_x₁, by simp [h.isExceptional.chiK_eq_neg_one]⟩

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun l hl ↦ by
    obtain ⟨τ, -, hτ⟩ := h.inducingAPlace_spec hl
    exact ⟨τ, mem_univ _, hτ⟩

/-- For a marked set `Λ`, the prime `p` divides neither `D.M` nor `D.M * D.N`, and differs
from `N`. -/
lemma IsMarked.not_dvd_M_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  h.isSmallNonsplit.not_dvd_M_mul_N

/-- If `Λ` is a marked set above `p`, multiplying a place by the place named by `-p` conjugates the
induced prime, because `p` is inert in `K`. -/
lemma IsMarked.inducedPlace_placeOfInt_neg_mul (h : D.IsMarked Λ) (σ : D.Φ) :
    inducedPlace (D.placeOfInt (-p) * σ) = star (inducedPlace σ) := by
  simpa using D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one odd_one σ

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose conjugate induced prime lies in `Λ` onto the places whose induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducing_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducing Λ ↔ σ ∈ placesInducingConj Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose induced prime lies in `Λ` onto the places whose conjugate induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducingConj_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducingConj Λ ↔ σ ∈ placesInducing Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- Let `Λ` be a marked set of primes of `E`: in particular each prime of `Λ` is induced by an
a-place, and `p` is exceptional, so it is inert in `K` and `-p` has odd order modulo `q₀`. If
`inducedPlace σ` or its conjugate lies in `Λ`, then `σ` is not a b-place. -/
lemma IsMarked.notMem_bPlaces (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) : σ ∉ D.bPlaces := by
  intro h_bPlace
  -- An a-place induces the prime of `σ` or its conjugate, so it lies on the orbit of `σ` under
  -- `-p`.
  obtain ⟨τ, h_aPlace, h_ind⟩ : ∃ τ ∈ D.aPlaces,
      inducedPlace τ = inducedPlace σ ∨ inducedPlace τ = star (inducedPlace σ) := by
    rcases hσ with hl | hl
    · obtain ⟨τ, hτ, h_ind⟩ := h.inducingAPlace_spec hl
      exact ⟨τ, hτ, .inl h_ind⟩
    · obtain ⟨τ, hτ, h_ind⟩ := h.inducingAPlace_spec hl
      exact ⟨τ, hτ, .inr h_ind⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, τ = D.placeOfInt (-p) ^ i * σ :=
    (inducedPlace_eq_or_star_iff h.isExceptional.chiK_eq_neg_one τ σ).1 h_ind
  -- Modulo `q₀` an a-place has class `1` and a b-place has class `-1`, so `(-p) ^ i ≡ -1`.
  set c : (ZMod P.q₀)ˣ := P.placeClass (P.q₀.dvd_mul_right _) (D.placeOfInt (-p))
  have h_neg : -c ^ i = 1 := by
    simpa [aPlaces, placeClass_of_mem_bPlaces, h_bPlace, c] using h_aPlace
  -- Raising this to the odd order `o₀` of `-p` gives `1 ≡ -1` modulo `q₀`.
  have h_order : c ^ D.o₀ p = 1 := by rw [o₀, pow_orderOf_eq_one]
  have h_eq : (1 : (ZMod P.q₀)ˣ) = -1 :=
    calc (1 : (ZMod P.q₀)ˣ) = (-c ^ i) ^ D.o₀ p := by rw [h_neg, one_pow]
      _ = -(c ^ D.o₀ p) ^ i := by rw [h.isExceptional.odd_o₀.neg_pow, pow_right_comm]
      _ = -1 := by rw [h_order, one_pow]
  exact P.d_pow_ne_neg_one 0 (by simpa using congrArg Units.val h_eq)

/-- At a place whose induced prime, or its conjugate, lies in a marked set, the weight is `a / x₁`,
because such a place is not a b-place. -/
lemma IsMarked.cast_weight_eq (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) :
    (D.weight σ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right (h.notMem_bPlaces σ hσ)]

open scoped Classical in
/-- Let `l` be a prime of a set `Λ` that is marked: it is disjoint from its conjugate, its primes
are induced by a-places, and `p < x₁` is exceptional. For any function `G`, the sum of
`G (D.liftWeight j τ)` over the places `τ` that induce `l` equals the sum over the places that
induce the conjugate of `l`. Here `D.liftWeight j τ = D.weight τ + (j + 1/2) D.gap` is the weight at
`τ` of the character of the `j`-th lift in the chain. -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  -- Multiplication by the place named by `-p` carries the places inducing `l` onto those inducing
  -- its conjugate.
  refine sum_equiv (.mulLeft (D.placeOfInt (-p)))
    (fun τ ↦ by simp [h.inducedPlace_placeOfInt_neg_mul]) fun τ hτ ↦ ?_
  have h_mem : inducedPlace τ ∈ Λ := by rwa [(mem_filter.1 hτ).2]
  -- Both `τ` and `-p τ` have the weight `a / x₁`.
  have h_weight : (D.weight τ : ℝ) = D.weight (D.placeOfInt (-p) * τ) := by
    simp [h.cast_weight_eq, h.inducedPlace_placeOfInt_neg_mul, h_mem]
  simp [liftWeight_eq, Nat.cast_injective h_weight]

open scoped Classical in
/-- Let the set `Λ` of primes of `E` be marked: it is disjoint from its conjugate, its primes are
induced by a-places, and `p < x₁` is exceptional. Let `w_j(τ) = D.liftWeight j τ` be the weight at
`τ` of the character of the `j`-th lift. For any function `G` of a weight and a prime, the sum of
`G (w_j(τ), 𝔩)` over the places `τ` whose induced prime `𝔩` lies in `Λ` (`placesInducing Λ`) equals
the sum of `G (w_j(τ), 𝔩̄)` over the places `τ` for which the conjugate `𝔩̄` of the induced prime
lies in `Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ ∈ placesInducing Λ, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ ∈ placesInducingConj Λ, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  -- Group each sum by the prime of `Λ` that occurs, and use the balance at that prime.
  have h_group (f : D.Φ → FinPlace D.E) :
      ∑ τ : D.Φ with f τ ∈ Λ, G (D.liftWeight j τ) (f τ) =
        ∑ l ∈ Λ, ∑ τ : D.Φ with f τ = l, G (D.liftWeight j τ) l := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [h_group, h_group fun τ ↦ star (inducedPlace τ)]
  refine sum_congr rfl fun l hl ↦ ?_
  simp [h.sum_inducedPlace_eq_sum_star hl j fun c ↦ G c l,
    star_eq_iff_star_eq (r := inducedPlace _), eq_comm (a := star l)]

open scoped Classical in
/-- The balance `IsMarked.sum_placesInducing_eq_sum_placesInducingConj` as one sum over all infinite
places `τ`: with `𝔩 = inducedPlace τ`, add `G (D.liftWeight j τ) 𝔩` if `𝔩 ∈ Λ` and subtract
`G (D.liftWeight j τ) (star 𝔩)` if `star 𝔩 ∈ Λ`. The total is zero. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj j G]

/-- A prime of a marked set lies above `p`. -/
lemma IsMarked.natCast_mem_asIdeal (h : D.IsMarked Λ) (hl : l ∈ Λ) : ↑p ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.inducingAPlace_spec hl
  exact D.p_mem_inducedPlace τ

/-- For a marked set `Λ` (`D.IsMarked Λ`) and `l ∈ Λ`, `p` is a uniformiser at `l`: its `l`-adic
valuation is `exp (-1)`. The reason is that the prime `p` of a marked set divides neither `q₁` nor
`d`. -/
lemma IsMarked.valuation_natCast_eq_exp_neg_one (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    l.valuation D.E p = WithZero.exp (-1) := by
  -- `l` lies above `p`, which is inert in `K` and so does not divide `q₁ * d`: it is unramified.
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers D.E) D.E), l.valuation_of_algebraMap]
  exact intValuation_natCast_eq_exp_neg_one (h.natCast_mem_asIdeal hl)
    (not_dvd_q₁_mul_d_of_inert h.isExceptional.chiK_eq_neg_one)

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  fun h_eq : star l = l ↦ h.star_notMem l hl (by rwa [h_eq])

end MarkedPrimes

section PlaceOrbit

open ZMod Nat Parameters

/-- Let `p` be inert in the imaginary quadratic field of discriminant datum `P.d`
(`chiK P.d p = -1`), let `o₀` be odd, let `τ` be an a-place and let `N` be the order of the `o₀`-th
power of the place named by `-p`. Then some injective family `t` of places, indexed modulo `N`, goes
from each member to the next by multiplication with the place named by `-p ^ o₀` and consists of
exactly the a-places that induce the same prime as `τ` or its conjugate prime. -/
noncomputable def aPlaceOrbit {P : Parameters} (D : Data P) (p : ℕ) (τ : D.Φ)
    (i : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p))) : D.Φ :=
  (D.placeOfInt (-p) ^ D.o₀ p) ^ i.val * τ

/-- The orbit `aPlaceOrbit p τ` is injective and enumerates the a-places over the conjugate pair. -/
theorem aPlaceOrbit_spec {P : Parameters} {p : ℕ} (D : Data P) [Fact p.Prime]
    [PadicPlace p]
    (h_inert : chiK P.d p = -1) (ho₀_odd : Odd (D.o₀ p)) {τ : D.Φ} (hτ : τ ∈ D.aPlaces)
    [NeZero (orderOf (D.placeOfInt (-p) ^ D.o₀ p))] :
    let t := D.aPlaceOrbit p τ
    t.Injective ∧
      (∀ i : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p)),
        t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ)) := by
  set o : ℕ := D.o₀ p
  let c : D.Φ := D.placeOfInt (-p) ^ o
  change
    let t := fun i : ZMod (orderOf c) ↦ c ^ i.val * τ
    t.Injective ∧
      (∀ i : ZMod (orderOf c),
        t (i + 1) = D.placeOfInt (-p ^ o) * t i) ∧
      ∀ σ : D.Φ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ))
  dsimp only
  refine ⟨fun _ _ ↦ ?_, fun i ↦ ?_, fun σ ↦ ?_⟩
  · simp [c, pow_inj_mod, ← natCast_eq_natCast_iff']
  · simp [← ho₀_odd.neg_pow, ← placeOfInt_pow, c, _root_.pow_succ', val_add, val_one_eq_one_mod,
      mul_assoc]
  · -- The places inducing `inducedPlace τ` or its conjugate are the `placeOfInt (-p) ^ i * τ`, and
    -- such a place is an a-place exactly if `o ∣ i`.
    have h_aPlace_iff (i : ℕ) : D.placeOfInt (-p) ^ i * τ ∈ D.aPlaces ↔ o ∣ i := by
      simp_all [o, aPlaces, o₀, orderOf_dvd_iff_pow_eq_one]
    have h_range : σ ∈ Set.range (fun i : ZMod (orderOf c) ↦ c ^ i.val * τ) ↔
        ∃ k : ℕ, D.placeOfInt (-p) ^ (o * k) * τ = σ := by
      simp [natCast_zmod_surjective.exists, c, pow_mul]
    rw [h_range, inducedPlace_eq_or_star_iff h_inert]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(h_aPlace_iff _).2 (dvd_mul_right o k), o * k, rfl⟩
    · rintro ⟨h_mem, i, rfl⟩
      obtain ⟨k, rfl⟩ := (h_aPlace_iff i).1 h_mem
      exact ⟨k, rfl⟩

end PlaceOrbit

section Ring

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

open scoped Classical in
/-- The embedding at the infinite place `σ`, composed with conjugation if `σ` does not induce the
prime `l`. -/
noncomputable def embeddingToward (l : FinPlace D.E) (σ : D.Φ) : D.E →+* ℂ :=
  if inducedPlace σ = l then Φ σ else (Φ σ).comp conj

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` induces `l`. -/
lemma placeOfEmb_embeddingToward {σ : D.Φ} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    placeOfEmb (ιₚ.comp (embeddingToward l σ)) = l := by
  rw [embeddingToward]
  split_ifs with h
  · exact h
  · rw [← comp_assoc, placeOfEmb_comp_star]
    exact star_eq_iff_star_eq.1 (hσ.resolve_left h).symm

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` maps the valuation ring of `l`
into `embValRing`. -/
lemma embeddingToward_mem_embValRing {σ : D.Φ} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    {x : D.E} (hx : x ∈ l.valuationSubringAtPrime D.E) : embeddingToward l σ x ∈ embValRing := by
  rw [l.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← placeOfEmb_embeddingToward hσ] at hx
  exact (isEquiv_placeOfEmb (ιₚ.comp (embeddingToward l σ))).le_one_iff_le_one.2 hx

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. -/
noncomputable def letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    l.valuationSubringAtPrime D.E →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

lemma coe_letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (x : l.valuationSubringAtPrime D.E) : (letterEmbedding σ hσ x : ℂ) = embeddingToward l σ x :=
  rfl

lemma not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

/-- Let `D` be data for the parameters `P`, let `p` be inert in the imaginary quadratic field, let
`l` be a split finite place of `D.E` and let `e` be odd. The infinite places form a group `(ℤ/q₁)ˣ`,
in which an integer prime to `q₁` names its class; let `σ'` be the product of `σ` and the place
named by `-p ^ e`, and let the primes induced by both through `ιₚ : ℂ → ℂ_p` be `l` or its
conjugate. For every `x` in the valuation ring of `l`, the image of `x` under `letterEmbedding σ'`
is congruent modulo `p` to the `p ^ e`-th power of its image under `letterEmbedding σ`. -/
lemma dvd_letterEmbedding_sub_pow {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : D.Φ} (h_next : σ' = D.placeOfInt (-p ^ e) * σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime D.E) :
    (p : embValRing) ∣ letterEmbedding σ' hσ' x - letterEmbedding σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. It is enough to compare the two ring maps on the integers of `E`. There
  -- the automorphism `g` named by `-p ^ e` satisfies `g a ≡ (star a) ^ p ^ e`.
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 D.E →+* l.valuationSubringAtPrime D.E := algebraMap _ _
  let ψ : 𝓞 D.E →+* embValRing ⧸ Ideal.span {(p : embValRing)} :=
    (red.comp (letterEmbedding σ hσ)).comp j
  let g : 𝓞 D.E →+* 𝓞 D.E := galOfPlaceInt (P.placeOfInt D.towerExp (-p ^ e))
  have h_frob (a : 𝓞 D.E) : ψ (g a) = ψ (star a) ^ p ^ e := by
    have h_dvd : ψ p ∣ ψ (star a ^ p ^ e - g (star (star a))) :=
      map_dvd ψ (natCast_dvd_pow_sub_galOfPlaceInt_star h_inert he (star a))
    have hp_zero : ψ p = 0 := (map_natCast ψ p).trans (CharP.cast_eq_zero _ p)
    rwa [hp_zero, zero_dvd_iff, map_sub, map_pow, star_star, sub_eq_zero, eq_comm] at h_dvd
  -- Exactly one of `σ` and `σ'` induces `l`, so exactly one embedding is conjugated.
  have h_shift (a : 𝓞 D.E) :
      letterEmbedding σ' hσ' (j (star a)) = letterEmbedding σ hσ (j (g a)) := by
    have hl_ne : star l ≠ l := hl
    have h_conj : inducedPlace σ' = star (inducedPlace σ) := by
      rw [h_next, D.inducedPlace_neg_pow_mul_of_odd h_inert he]
    have h_emb : Φ σ (g a : D.E) = Φ σ' a := by
      rw [h_next, mul_comm _ σ, phi_mul]
      rfl
    ext
    rw [coe_letterEmbedding, coe_letterEmbedding, embeddingToward, embeddingToward, h_conj]
    obtain h | h := hσ
    · rw [h, ite_eq_right hl_ne, ite_eq_left rfl]
      change Φ σ' (star (star (a : D.E))) = Φ σ (g a : D.E)
      rw [star_star, h_emb]
    · rw [h, star_star, ite_eq_left rfl, ite_eq_right hl_ne]
      change Φ σ' (star (a : D.E)) = Φ σ (star (g a : D.E))
      rw [map_star_complex, map_star_complex, h_emb]
  have h_hom : red.comp (letterEmbedding σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (letterEmbedding σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    obtain ⟨b, rfl⟩ : ∃ b : 𝓞 D.E, star b = a := star_involutive.surjective a
    change red (letterEmbedding σ' hσ' (j (star b))) = ψ (star b) ^ p ^ e
    rw [h_shift, ← h_frob b]
    rfl
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

omit [PadicPlace p] in
/-- Let `p` be exceptional: inert in the imaginary quadratic field, not `±1` modulo the number `D.m`
of lifts, and with `D.o₀ p` odd and at most `D.ceilLogLifts p`. Then the residue field of a prime
`l` of `D.E` above `p` has `p ^ o` elements, where `o = orderOf (D.placeOfInt (-p))` is the order of
the infinite place named by `-p`. -/
lemma IsExceptional.card_residueField (h_served : D.IsExceptional p)
    (hpl : (p : 𝓞 D.E) ∈ l.asIdeal) :
    Nat.card (IsLocalRing.ResidueField (l.valuationSubringAtPrime D.E)) =
      p ^ orderOf (D.placeOfInt (-p)) := by
  have h_even : 2 ∣ orderOf (D.placeOfInt (-p)) := D.m_even.two_dvd.trans h_served.m_dvd_orderOf
  calc Nat.card (IsLocalRing.ResidueField (l.valuationSubringAtPrime D.E))
      = l.q := (Nat.card_congr (equivQuotMaximalIdeal l.asIdeal _).toEquiv).symm
    _ = p ^ (orderOf (D.placeOfInt (-p))).lcm 2 :=
      q_eq_pow_lcm_of_inert hpl h_served.chiK_eq_neg_one
    _ = p ^ orderOf (D.placeOfInt (-p)) := by rw [Nat.lcm_eq_left h_even]

/-- Square of the positive real root embedded in the complex numbers. -/
lemma complexSqrtPrime_sq (p : ℕ) : ((Real.sqrt p : ℂ) ^ 2) = p := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p : ℝ))

/-- The integral square root used in the Frobenius cycle. -/
noncomputable def integralSqrtPrime (p : ℕ) [Fact p.Prime] [PadicPlace p] : embValRing :=
  ⟨(Real.sqrt p : ℂ), by
    have h := natCast_mem embValRing p
    rw [← complexSqrtPrime_sq p] at h
    simpa [pow_le_one_iff] using h⟩

end Ring

section MarkedPrimeBounds

open Fact Finset Real Parameters

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

/-- Let `p` be coprime to the level `ϑ.normQ` of the tame character. A prime of a marked set `Λ` above
`p` contains none of this level, the element `D.piMBar` of norm `D.M`, its conjugate `D.piM`
and the prime `D.N`: it contains `p`, which is prime to `ϑ.normQ` and to `D.M * D.N`. -/
lemma IsMarked.notMem_asIdeal (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ↑ϑ.normQ ∉ l.asIdeal ∧
    D.piM ∉ l.asIdeal ∧
    algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar ∉
      l.asIdeal ∧
    ↑D.N ∉ l.asIdeal := by
  obtain ⟨-, -, hp_notDvd⟩ : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := hΛ.not_dvd_M_mul_N
  have h_level : ↑ϑ.normQ ∉ l.asIdeal := l.isPrime.notMem_of_isCoprime_of_mem hQ.cast
    (hΛ.natCast_mem_asIdeal hl)
  -- In the prime `l` above `p` the product `D.M * D.N = D.piM * star D.piM * D.N` is not contained.
  have h_MN : ↑(D.M * D.N) ∉ l.asIdeal := by rwa [l.natCast_mem_iff_dvd (hΛ.natCast_mem_asIdeal hl)]
  rw [Nat.cast_mul, ← piM_mul_star, l.isPrime.mul_mem_iff_mem_or_mem,
    l.isPrime.mul_mem_iff_mem_or_mem, not_or, not_or] at h_MN
  obtain ⟨⟨h_piM, h_piMBar⟩, h_N⟩ := h_MN
  refine ⟨h_level, h_piM, ?_, h_N⟩
  simpa using h_piMBar

/-- Half the Frobenius order for a marked prime. -/
noncomputable def markedHalfDegree (p : ℕ) : ℕ := orderOf (D.placeOfInt (-p)) / 2

/-- A marked prime has norm `p ^ (2 h)` with `2 h ≤ f`, for `f = D.f` the number of infinite places
of `D.E`: the exponent is the order of `D.placeOfInt (-p)`, which is even. -/
lemma IsMarked.markedHalfDegree_spec (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    l.q = (p ^ D.markedHalfDegree p) ^ 2 ∧ 2 * D.markedHalfDegree p ≤ D.f := by
  obtain ⟨h, h_order⟩ : 2 ∣ orderOf (D.placeOfInt (-p)) :=
    D.m_even.two_dvd.trans hΛ.isExceptional.m_dvd_orderOf
  have hh : D.markedHalfDegree p = h := by simp [markedHalfDegree, h_order]
  rw [hh]
  refine ⟨?_, h_order.ge.trans orderOf_le_card_univ⟩
  simp [q_eq_pow_lcm_of_inert (hΛ.natCast_mem_asIdeal hl) hΛ.isExceptional.1, h_order, pow_mul']

/-- Let `Λ` be a marked set of primes of `E` above the exceptional non-split prime `p < x₁`: it is
disjoint from its conjugate and each of its primes is induced by an a-place. Let
`A_l = heckeScalingExponent l`, which is `a` times the number of a-places that induce `l`,
`j_p = collisionExponent p = ⌈2 m f a / p⌉`, `m` the number of lifts and `f` the number of infinite
places of `E`. Then `m` times the sum over `l ∈ Λ` of `12 A_l / (m p) + j_p / (m ^ 2 f)`, the
colength exponent per dimension of the scaled Hecke operator at `l`, is at most `loss p`, which is
`f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.mul_sum_heckeScalingExponent_le_loss (hΛ : D.IsMarked Λ) :
    D.m * ∑ l ∈ Λ, (12 * D.heckeScalingExponent l / (D.m * p) +
      1 / (D.m ^ 2 * D.f) * D.collisionExponent p : ℝ) ≤ D.loss p := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  -- Each a-place induces one prime, so the `A_l` add up to at most `a f`.
  have h_sum : ∑ l ∈ Λ, heckeScalingExponent l ≤ D.a * D.f :=
    (sum_heckeScalingExponent Λ).trans_le (Nat.mul_le_mul_left _ (card_le_univ _))
  have h_exponent : (D.collisionExponent p : ℝ) ≤ 2 * D.m * D.f * D.a / p + 1 := by
    rw [collisionExponent]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  have h_size : (14 * D.f * D.a + p / D.m : ℝ) ≤ D.f * D.logB ^ 2 * D.a := by
    -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
    have hp_size : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
    exact D.le_of_hasLogBound
  calc D.m * ∑ l ∈ Λ, (12 * D.heckeScalingExponent l / (D.m * p) +
          1 / (D.m ^ 2 * D.f) * D.collisionExponent p : ℝ)
      = D.m * (12 * (∑ l ∈ Λ, heckeScalingExponent l : ℕ) / (D.m * p) +
          #Λ * (1 / (D.m ^ 2 * D.f) * D.collisionExponent p)) := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum]
    _ ≤ D.m * (12 * (D.a * D.f : ℕ) / (D.m * p) +
          D.f * (1 / (D.m ^ 2 * D.f) * (2 * D.m * D.f * D.a / p + 1))) := by
        gcongr
        exact hΛ.card_le
    _ = (14 * D.f * D.a + p / D.m) / p := by
        push_cast
        field
    _ ≤ D.f * D.logB ^ 2 * D.a / p := div_le_div_of_nonneg_right h_size hp_pos.le
    _ ≤ D.loss p := (mul_div_assoc _ _ _).trans_le (D.le_loss p)

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` odd such that `τ` and
its product with the place `D.placeOfInt (-p ^ e)` are a-places that induce no prime of `Λ`. Then
`collisionSum`, the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  -- In a collision `(τ, e)` the a-place `τ` induces no prime of `Λ`, so it induces the conjugate of
  -- one. As `e` is odd, the partner `-p ^ e τ` then induces a prime of `Λ`: there is no collision.
  have h_none (τ : D.Φ) (e : ℕ) : ¬D.IsCollision p (placesInducing Λ) τ e := by
    intro hc
    obtain ⟨-, h_odd, -⟩ := hc.ne_and_odd_and_dvd
    obtain ⟨-, hτ, h_partner⟩ := hc
    obtain ⟨h_aPlace, h_notMem⟩ : τ ∈ D.aPlaces ∧ τ ∉ placesInducing Λ := mem_sdiff.1 hτ
    have h_conj : τ ∈ placesInducingConj Λ := by
      simpa using (h.mem_or_star_mem τ h_aPlace).resolve_left (by simpa using h_notMem)
    exact notMem_sdiff_of_mem_right
      ((h.toIsMarked.neg_pow_mul_mem_placesInducing_iff h_odd τ).2 h_conj) h_partner
  simp [collisionSum, h_none]

end MarkedPrimeBounds

section Ring

open ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

open scoped Classical in
/-- Let `Λ` be a marked set for `p`, let `l ∈ Λ`, and let `o₀ = D.o₀ p`, the order modulo `q₀` of
the place named by the integer `-p`. Let `o₀ N` be the order of this place itself, and let `t i`,
for `i` modulo `N`, be infinite places that induce `l` or its conjugate, with `t (i + 1)` the place
named by `-p ^ o₀` times `t i`. Then the maps `New.Data.letterEmbedding (t i)` from the valuation
ring of `l` to the ring `embValRing` of `p`-integral complex numbers form a Frobenius cycle for the
prime `p` and the exponent `o₀`: each is congruent modulo `p` to the `p ^ o₀`-th power of the one
before, and a letter `i` is flagged as even (`isEven`) exactly if `t i` induces `l`, so parities
alternate. -/
noncomputable def IsMarked.markedFrobeniusCycle {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    {N : ℕ} (h_order : orderOf (D.placeOfInt (-p)) = D.o₀ p * N) {t : ZMod N → D.Φ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i)
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing where
  p := p
  frobExp := D.o₀ p
  embedding i := letterEmbedding (t i) (ht_ind i)
  isEven i := decide (inducedPlace (t i) = l)
  sqrtPrime := integralSqrtPrime p
  prime := Fact.out
  five_le_P := (show 5 ≤ p by
    have := P.thirteen_le_of_chiK_ne_one Fact.out hΛ.isSmallNonsplit.2
    lia).trans (Nat.le_self_pow hΛ.isExceptional.2.2.1.pos.ne' p)
  sqrtPrime_sq := Subtype.ext (complexSqrtPrime_sq p)
  frobenius_congr i := dvd_letterEmbedding_sub_pow hΛ.isExceptional.1 (hΛ.isSplit hl)
    hΛ.isExceptional.2.2.1 (ht_succ i) _ _
  isEven_succ i := by
    rw [ht_succ, D.inducedPlace_neg_pow_mul_of_odd hΛ.isExceptional.1 hΛ.isExceptional.2.2.1]
    obtain h | h := ht_ind i <;> simp [h, hΛ.isSplit hl]
  card_residueField := by
    rw [hΛ.isExceptional.card_residueField (hΛ.natCast_mem_asIdeal hl), h_order, pow_mul]

open scoped Classical in
/-- Values of the marked cycle fields. -/
theorem IsMarked.markedFrobeniusCycle_spec {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    {N : ℕ} (h_order : orderOf (D.placeOfInt (-p)) = D.o₀ p * N) {t : ZMod N → D.Φ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i)
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    let T := hΛ.markedFrobeniusCycle hl h_order ht_succ ht_ind
    T.p = p ∧
    T.frobExp = D.o₀ p ∧
    (∀ i : ZMod N, T.isEven i = decide (inducedPlace (t i) = l)) ∧
    ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Ring

end New.Data

end
