module

public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import KeyTheorems.HeckeColength.Setting.FrobeniusCycles
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import New.NumberTheory.Twists.TameCharacters
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.Setting.Data.CyclotomicPlaceOrder
public import New.Setting.Sizes.ScaleAndTowerBounds

/-!
# Marked sets of finite places and exceptional primes

A choice of p-adic embedding sends each infinite place to a prime above p.
A marked set is disjoint from its conjugate and consists of primes induced by
a-places, for an exceptional prime below the cutoff. A full mark meets each
conjugate pair of primes induced by an a-place.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open HeckeColength

noncomputable section

namespace Finset

variable {A B : Type*} [LinearOrder A] [DecidableEq B]

section

variable [Star B]

/-- In each conjugate pair, take the image that occurs first after sorting the source.
Repeated images are compared by their first occurrence. Formerly the selection
in `New.Data.fullMark`. -/
def firstConjugateImage (source : Finset A) (induce : A → B) : Finset B :=
  let images := source.sort.map induce
  {w ∈ source.image induce | images.idxOf w < images.idxOf (star w)}

lemma firstConjugateImage_subset (source : Finset A) (induce : A → B) :
    source.firstConjugateImage induce ⊆ source.image induce :=
  filter_subset _ _

end

variable [InvolutiveStar B]

/-- The selected images contain no conjugate pair. -/
lemma star_notMem_firstConjugateImage {source : Finset A} {induce : A → B}
    {w : B} (hw : w ∈ source.firstConjugateImage induce) :
    star w ∉ source.firstConjugateImage induce := by
  intro h_star
  rw [firstConjugateImage, mem_filter] at hw h_star
  exact (not_lt_of_gt hw.2) (by simpa only [star_star] using h_star.2)

/-- If a source element's image has a distinct conjugate in the image, one of the
two is selected. -/
lemma mem_or_star_mem_firstConjugateImage
    {source : Finset A} {induce : A → B} {v : A} (hv : v ∈ source)
    (h_star_mem : star (induce v) ∈ source.image induce) (h_ne : star (induce v) ≠ induce v) :
    induce v ∈ source.firstConjugateImage induce ∨ star (induce v) ∈ source.firstConjugateImage induce := by
  let images := source.sort.map induce
  have h_mem : induce v ∈ images := List.mem_map.mpr ⟨v, (mem_sort _).2 hv, rfl⟩
  have h_index : images.idxOf (induce v) ≠ images.idxOf (star (induce v)) :=
    fun he ↦ h_ne ((List.idxOf_inj h_mem).1 he).symm
  rcases lt_or_gt_of_ne h_index with hlt | hgt
  · exact Or.inl (mem_filter.2 ⟨mem_image_of_mem _ hv, hlt⟩)
  · exact Or.inr (mem_filter.2 ⟨h_star_mem, by simpa only [star_star] using hgt⟩)

open Real in
/-- Combining scaled summands and a common ceiling term. The cardinality bound controls
the accumulated rounding error. Formerly `New.Data.IsMarked.markedColengthLoss_le`. -/
lemma mul_sum_scaled_add_natCeil_le {I : Type*} (Λ : Finset I) (ν : I → ℕ)
    {m f a p : ℕ} (hm_pos : (0 : ℝ) < m) (hf_pos : (0 : ℝ) < f) (hp_pos : (0 : ℝ) < p)
    (h_sum : ∑ l ∈ Λ, ν l ≤ a * f) (h_card : #Λ ≤ f) :
    (m : ℝ) * ∑ l ∈ Λ, (12 * (ν l : ℝ) / (m * p) +
      (1 : ℝ) / (m ^ 2 * f) * (⌈(m * (2 * f * a / p) : ℝ)⌉₊ : ℝ)) ≤
      (14 * f * a + (p : ℝ) / m) / p := by
  have h_exponent : (⌈(m * (2 * f * a / p) : ℝ)⌉₊ : ℝ) ≤ 2 * m * f * a / p + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  calc (m : ℝ) * ∑ l ∈ Λ, (12 * (ν l : ℝ) / (m * p) +
          (1 : ℝ) / (m ^ 2 * f) * (⌈(m * (2 * f * a / p) : ℝ)⌉₊ : ℝ))
      = (m : ℝ) * (12 * (∑ l ∈ Λ, ν l : ℕ) / (m * p) +
          #Λ * ((1 : ℝ) / (m ^ 2 * f) * (⌈(m * (2 * f * a / p) : ℝ)⌉₊ : ℝ))) := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum]
    _ ≤ (m : ℝ) * (12 * (a * f : ℕ) / (m * p) +
          f * (1 / (m ^ 2 * f) * (2 * m * f * a / p + 1))) := by
        gcongr
    _ = (14 * f * a + (p : ℝ) / m) / p := by
        push_cast
        field

open Real in
/-- The marked colength bound for a set covered by the image of source rows.
The fiber sizes supply the scaled counts and the image bounds the ceiling loss.
Formerly `New.Data.IsMarked.markedColengthLoss_le` supplied both counts separately. -/
lemma mul_sum_scaled_fiber_add_natCeil_le {A B : Type*} [DecidableEq B]
    (source : Finset A) (induce : A → B) (Λ : Finset B)
    {m f a p : ℕ} (hm_pos : (0 : ℝ) < m) (hf_pos : (0 : ℝ) < f) (hp_pos : (0 : ℝ) < p)
    (h_source : #source ≤ f) (h_subset : Λ ⊆ source.image induce) :
    (m : ℝ) * ∑ l ∈ Λ, (12 * (↑(a * #{v ∈ source | induce v = l}) : ℝ) / (m * p) +
      (1 : ℝ) / (m ^ 2 * f) * (⌈(m * (2 * f * a / p) : ℝ)⌉₊ : ℝ)) ≤
      (14 * f * a + (p : ℝ) / m) / p := by
  refine mul_sum_scaled_add_natCeil_le Λ (fun l ↦ a * #{v ∈ source | induce v = l})
    hm_pos hf_pos hp_pos ?_ ?_
  · rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
    exact Nat.mul_le_mul_left a ((card_filter_le _ _).trans h_source)
  · exact (card_le_card h_subset).trans (card_image_le.trans h_source)

end Finset

namespace NumberFields

open Nat NumberField

/-- If `2 ^ s` divides a product of two natural numbers, where `2 * e < s`, and `2 ^ (e + 1)` does
not divide the first factor, then `2 ^ (e + 1)` divides the second. -/
lemma two_pow_dvd_right_of_dvd_mul {e s q o : ℕ} (hs : 2 * e < s) (h_dvd : 2 ^ s ∣ q * o)
    (hq : ¬2 ^ (e + 1) ∣ q) : 2 ^ (e + 1) ∣ o := by
  -- Compare `2`-adic valuations: that of `q` is at most `e`, that of `q * o` at least `s`.
  simp only [padicValNat_dvd_iff, mul_eq_zero, not_or, not_le] at h_dvd hq ⊢
  grind [padicValNat.mul]

/-- A prime smaller than all three level primes divides neither the product
of the first two nor the full level. Formerly `New.Data.IsSmallNonsplit.not_dvd_M_mul_N`
used the standard cutoff to compare the primes. -/
lemma prime_not_dvd_level_product_of_lt
    {p N : ℕ} [Fact p.Prime] {prime : Fin 2 → ℕ}
    (h_prime : ∀ i, (prime i).Prime) (hN : N.Prime)
    (h_lt : ∀ i, p < prime i) (h_lt_N : p < N) :
    ¬p ∣ prime 0 * prime 1 ∧ p ≠ N ∧ ¬p ∣ prime 0 * prime 1 * N := by
  have h_avoid (i : Fin 2) : ¬p ∣ prime i :=
    fun h ↦ (h_lt i).ne ((Nat.prime_dvd_prime_iff_eq Fact.out (h_prime i)).1 h)
  have h_principal : ¬p ∣ prime 0 * prime 1 :=
    fun h ↦ (Fact.out : p.Prime).dvd_mul.1 h |>.elim (h_avoid 0) (h_avoid 1)
  refine ⟨h_principal, h_lt_N.ne, fun h ↦ ?_⟩
  exact h_lt_N.ne ((Nat.prime_dvd_prime_iff_eq Fact.out hN).1
    (((Fact.out : p.Prime).dvd_mul.1 h).resolve_left h_principal))

/-- If `p < cutoff` and all three level primes are at least `cutoff`, then
`p ∤ prime 0 * prime 1`, `p ≠ N`, and `p ∤ prime 0 * prime 1 * N`. -/
lemma prime_not_dvd_level_product_of_lt_cutoff
    {p N : ℕ} [Fact p.Prime] {prime : Fin 2 → ℕ} {cutoff : ℝ}
    (h_prime : ∀ i, (prime i).Prime) (hN : N.Prime)
    (h_below : (p : ℝ) < cutoff) (h_level : ∀ i, cutoff ≤ prime i) (h_level_N : cutoff ≤ N) :
    ¬p ∣ prime 0 * prime 1 ∧ p ≠ N ∧ ¬p ∣ prime 0 * prime 1 * N :=
  prime_not_dvd_level_product_of_lt h_prime hN
    (fun i ↦ by exact_mod_cast h_below.trans_le (h_level i))
    (by exact_mod_cast h_below.trans_le h_level_N)

/-- A finite place above `p` avoids a coprime auxiliary level and all factors
of a principal level prime to `p`. This is the component form of
`New.Data.IsMarked.notMem_asIdeal`. -/
lemma notMem_levelFactors_of_prime_above
    {E : Type*} [Field E] [NumberField E] {l : FinPlace E}
    {p M N Q : ℕ} [Fact p.Prime] {u v : 𝓞 E}
    (hp : (p : 𝓞 E) ∈ l.asIdeal) (hQ : p.Coprime Q)
    (h_multiply : u * v = (M : 𝓞 E)) (h_level : ¬p ∣ M * N) :
    (Q : 𝓞 E) ∉ l.asIdeal ∧ u ∉ l.asIdeal ∧ v ∉ l.asIdeal ∧ (N : 𝓞 E) ∉ l.asIdeal := by
  have h_aux : (Q : 𝓞 E) ∉ l.asIdeal := l.isPrime.notMem_of_isCoprime_of_mem hQ.cast hp
  have h_product : ((M * N : ℕ) : 𝓞 E) ∉ l.asIdeal := by
    rwa [l.natCast_mem_iff_dvd hp]
  rw [Nat.cast_mul, ← h_multiply, l.isPrime.mul_mem_iff_mem_or_mem,
    l.isPrime.mul_mem_iff_mem_or_mem, not_or, not_or] at h_product
  exact ⟨h_aux, h_product.1.1, h_product.1.2, h_product.2⟩

end NumberFields

namespace CyclotomicTower.Parameters

open IsLocalization AtPrime NumberField

/-- Multiplication by the tower class of an odd power of `-p` conjugates the
induced finite place at an inert prime. This is the component form of
`New.Data.inducedPlace_neg_pow_mul_of_odd`. -/
lemma inducedPlace_neg_pow_mul_of_odd {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : P.Φ s) :
    inducedPlace (P.placeOfInt s (-p ^ e) * σ) = star (inducedPlace σ) := by
  rw [mul_comm, inducedPlace_mul]
  exact (smul_eq_star_iff_of_inert (p_mem_inducedPlace σ) h_inert).2
    ⟨e, by rw [placeOfInt_pow, he.neg_pow], he⟩

open scoped Classical in
/-- At an inert prime, a set meeting each induced conjugate pair rules out collisions.
The unmarked member of a pair has a marked partner at every admissible exponent.
This is the component form of `New.Data.IsFullMark.collisionSum_placesInducing_eq_zero`. -/
lemma collisionSum_eq_zero_of_inert_and_conjugate_cover
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (a : ℝ) (A : Finset (P.Φ s)) (Λ : Finset (FinPlace (P.E s)))
    (h_inert : chiK P.d p = -1)
    (h_cover : ∀ τ ∈ A, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ) :
    ThetaFunction.collisionSum P.d p a A
      {τ : P.Φ s | inducedPlace τ ∈ Λ} (fun e ↦ P.placeOfInt s (-p ^ e)) = 0 := by
  have h_ne : p ≠ P.d := by
    rintro rfl
    simp [chiK_self] at h_inert
  have h_none (τ : P.Φ s) (e : ℕ) :
      ¬ThetaFunction.IsCollision P.d p A {σ : P.Φ s | inducedPlace σ ∈ Λ}
        (fun k ↦ P.placeOfInt s (-p ^ k)) τ e := by
    rintro ⟨he, hτ, h_partner⟩
    have h_odd : Odd e :=
      ((mem_partnerExponents.mp (mem_positivePartnerExponents.mp he).2).resolve_left h_ne).2
    obtain ⟨hτ_mem, hτ_unmarked⟩ := Finset.mem_sdiff.mp hτ
    have hτ_notMem : inducedPlace τ ∉ Λ := by
      simpa using hτ_unmarked
    have h_conj := (h_cover τ hτ_mem).resolve_left hτ_notMem
    have h_partner_unmarked : inducedPlace (P.placeOfInt s (-p ^ e) * τ) ∉ Λ := by
      simpa using (Finset.mem_sdiff.mp h_partner).2
    exact h_partner_unmarked (by rwa [inducedPlace_neg_pow_mul_of_odd h_inert h_odd])
  simp [ThetaFunction.collisionSum, h_none]

/-- If an inert prime avoids both signs modulo `2 ^ (e + 1)`, this power of two
divides the order of the tower class of `-p` once the tower is deep enough.
This is the component form of `New.Data.IsExceptional.m_dvd_orderOf`. -/
lemma two_pow_dvd_orderOf_placeOfInt_neg_of_inert {P : Parameters} {s p e : ℕ} [Fact p.Prime]
    (h_inert : chiK P.d p = -1) (h_depth : 2 * e < s)
    (h_sub : ¬2 ^ (e + 1) ∣ p - 1) (h_add : ¬2 ^ (e + 1) ∣ p + 1) :
    2 ^ (e + 1) ∣ orderOf (P.placeOfInt s (-p)) := by
  set o : ℕ := orderOf (P.placeOfInt s (-p))
  have h_not_dvd : ¬p ∣ P.q₁ 0 := by grind [not_dvd_q₁_mul_d_of_inert h_inert (s := 0)]
  have h_pow : ((-p : ℤ) : ZMod (2 ^ (s + 1))) ^ o = 1 := by
    rw [← placeClass_placeOfInt (h_dvd := two_pow_dvd_q₁)
        (isCoprime_q₀_of_not_dvd h_not_dvd).neg_left,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hp_one : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases two_pow_dvd_or_of_pow_eq_one (orderOf_pos _) h_pow with h_dvd | h_dvd <;>
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h_dvd
  · rw [show ((-p : ℤ) - 1).natAbs = p + 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul h_depth h_dvd h_add
  · rw [show ((-p : ℤ) + 1).natAbs = p - 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul h_depth h_dvd h_sub

/-- When the tower class of `-p` has even order at an inert prime, complex
conjugation fixes no place above `p`. Formerly `New.Data.IsExceptional.star_ne`. -/
lemma star_ne_of_inert_of_even_order {P : Parameters} {s p : ℕ} [Fact p.Prime]
    {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1)
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p))) :
    star w ≠ w := by
  -- In this action the identity is the zeroth power, whereas the conjugate is reached
  -- by odd powers. Even order excludes an odd power representing the identity.
  intro h_eq
  have h_one : (1 : P.Φ s) • w = w := (smul_eq_self_iff_of_inert hw h_inert).2 ⟨0, by simp⟩
  obtain ⟨i, hi_eq, hi_odd⟩ : ∃ i : ℕ, 1 = P.placeOfInt s (-p) ^ i ∧ Odd i :=
    (smul_eq_star_iff_of_inert hw h_inert).1 (h_one.trans h_eq.symm)
  exact hi_odd.not_two_dvd_nat (h_even.trans (orderOf_dvd_of_pow_eq_one hi_eq.symm))

/-- The rational prime is a uniformiser at every place above it when it is inert
in the quadratic base of the tower.
Formerly `New.Data.IsMarked.valuation_natCast_eq_exp_neg_one` used this for a marked place. -/
lemma valuation_natCast_eq_exp_neg_one_of_inert
    {P : Parameters} {s p : ℕ} [Fact p.Prime] {w : FinPlace (P.E s)}
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    w.valuation (P.E s) p = WithZero.exp (-1) := by
  rw [← map_natCast (algebraMap (𝓞 (P.E s)) (P.E s)), w.valuation_of_algebraMap]
  exact intValuation_natCast_eq_exp_neg_one hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)

open scoped Classical in
/-- Every finite place induced by an infinite place lies above the coefficient prime.
Formerly `New.Data.IsMarked.natCast_mem_asIdeal` obtained a preimage from the marked set. -/
lemma natCast_mem_asIdeal_of_mem_image_inducedPlace
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {source : Finset (P.Φ s)} {w : FinPlace (P.E s)}
    (hw : w ∈ source.image (inducedPlace (p := p))) : (p : 𝓞 (P.E s)) ∈ w.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hw
  exact p_mem_inducedPlace τ

open scoped Classical in
/-- At a place induced by an infinite place of the tower, an inert coefficient
prime is a uniformiser. Formerly `New.Data.IsMarked.valuation_natCast_eq_exp_neg_one`
used the image inclusion of the standard marked set. -/
lemma valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {source : Finset (P.Φ s)} {w : FinPlace (P.E s)}
    (hw : w ∈ source.image (inducedPlace (p := p))) (h_inert : chiK P.d p = -1) :
    w.valuation (P.E s) p = WithZero.exp (-1) :=
  valuation_natCast_eq_exp_neg_one_of_inert (natCast_mem_asIdeal_of_mem_image_inducedPlace hw) h_inert

open scoped Classical in
/-- A finite place induced at a coefficient prime smaller than the level primes
avoids the principal level factors and an auxiliary level coprime to that prime.
Formerly `New.Data.IsMarked.notMem_asIdeal` used the standard cutoff and marked set. -/
lemma notMem_levelFactors_of_mem_image_of_lt
    {P : Parameters} {s p N Q : ℕ} [Fact p.Prime] [PadicPlace p]
    {source : Finset (P.Φ s)} {w : FinPlace (P.E s)} {u v : 𝓞 (P.E s)} {prime : Fin 2 → ℕ}
    (hw : w ∈ source.image (inducedPlace (p := p))) (hQ : p.Coprime Q)
    (h_product : u * v = (prime 0 * prime 1 : ℕ))
    (h_prime : ∀ i, (prime i).Prime) (hN : N.Prime)
    (h_lt : ∀ i, p < prime i) (h_lt_N : p < N) :
    (Q : 𝓞 (P.E s)) ∉ w.asIdeal ∧ u ∉ w.asIdeal ∧ v ∉ w.asIdeal ∧ (N : 𝓞 (P.E s)) ∉ w.asIdeal :=
  NumberFields.notMem_levelFactors_of_prime_above
    (natCast_mem_asIdeal_of_mem_image_inducedPlace hw) hQ h_product
    (NumberFields.prime_not_dvd_level_product_of_lt h_prime hN h_lt h_lt_N).2.2

/-- The cardinality of the residue field of the valuation subring at an inert
prime with even tower order. Formerly `New.Data.IsExceptional.card_residueField`. -/
lemma card_valuationResidueField_of_inert_of_even_order {P : Parameters} {s p : ℕ} [Fact p.Prime]
    {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1)
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p))) :
    Nat.card (IsLocalRing.ResidueField (w.valuationSubringAtPrime (P.E s))) =
      p ^ orderOf (P.placeOfInt s (-p)) := by
  calc Nat.card (IsLocalRing.ResidueField (w.valuationSubringAtPrime (P.E s)))
      = w.q := (Nat.card_congr (equivQuotMaximalIdeal w.asIdeal _).toEquiv).symm
    _ = p ^ (orderOf (P.placeOfInt s (-p))).lcm 2 := q_eq_pow_lcm_of_inert hw h_inert
    _ = p ^ orderOf (P.placeOfInt s (-p)) := by rw [Nat.lcm_eq_left h_even]

/-- For an inert prime with even tower order `2h`, the norm of a place above it
is the square of `p ^ h` and the order is bounded by the number of infinite places. -/
lemma q_eq_sq_pow_half_order_of_inert {P : Parameters} {s p : ℕ} [Fact p.Prime]
    {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1)
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p))) :
    let h := orderOf (P.placeOfInt s (-p)) / 2
    w.q = (p ^ h) ^ 2 ∧ 2 * h ≤ Core.numInfPlaces (P.E s) := by
  obtain ⟨h, h_order⟩ := h_even
  have h_half : orderOf (P.placeOfInt s (-p)) / 2 = h := by simp [h_order]
  rw [h_half]
  refine ⟨?_, h_order.ge.trans orderOf_le_card_univ⟩
  simp [q_eq_pow_lcm_of_inert hw h_inert, h_order, pow_mul']

/-- If an inert prime has odd order in the comparison class group, an infinite
place in class one cannot induce the same prime as a place in class minus one or
its conjugate. This contains the orbit argument from `New.Data.IsMarked.notMem_bPlaces`. -/
lemma placeClass_ne_neg_one_of_inducedPlace_eq_or_star {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (classOf : P.Φ s →* (ZMod P.q₀)ˣ)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    {τ σ : P.Φ s} (hτ : classOf τ = 1)
    (h_ind : inducedPlace τ = inducedPlace σ ∨ inducedPlace τ = star (inducedPlace σ)) :
    classOf σ ≠ -1 := by
  intro hσ
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, τ = P.placeOfInt s (-p) ^ i * σ :=
    (inducedPlace_eq_or_star_iff h_inert τ σ).1 h_ind
  set c := classOf (P.placeOfInt s (-p))
  have h_neg : -c ^ i = 1 := by simpa [hσ, c] using hτ
  have h_eq : (1 : (ZMod P.q₀)ˣ) = -1 :=
    calc (1 : (ZMod P.q₀)ˣ) = (-c ^ i) ^ orderOf c := by rw [h_neg, one_pow]
      _ = -(c ^ orderOf c) ^ i := by rw [h_odd.neg_pow, pow_right_comm]
      _ = -1 := by rw [pow_orderOf_eq_one, one_pow]
  exact P.d_pow_ne_neg_one 0 (by simpa using congrArg Units.val h_eq)

open Finset in
open scoped Classical in
/-- Multiplication by the tower class of `-p` exchanges the two sets of inducing
places. If each marked prime is induced by a place of class one, the orbit
argument excludes class minus one on both sets, so the weights agree under this
bijection. Formerly `New.Data.IsMarked.sum_placesInducing_eq_sum_placesInducingConj`. -/
lemma sum_weighted_inducedPlace_eq_sum_star_of_inert {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (classOf : P.Φ s →* (ZMod P.q₀)ˣ)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (S : Finset (FinPlace (P.E s)))
    (h_inducing : ∀ w ∈ S, ∃ τ : P.Φ s, classOf τ = 1 ∧ inducedPlace τ = w)
    {A B : Type*} [AddCommMonoid B] (weight : P.Φ s → A)
    (h_weight : ∀ τ σ, classOf τ ≠ -1 → classOf σ ≠ -1 → weight τ = weight σ)
    (G : A → FinPlace (P.E s) → B) :
    ∑ τ : P.Φ s with inducedPlace τ ∈ S, G (weight τ) (inducedPlace τ) =
      ∑ τ : P.Φ s with star (inducedPlace τ) ∈ S, G (weight τ) (star (inducedPlace τ)) := by
  have h_class (σ : P.Φ s) (hσ : inducedPlace σ ∈ S ∨ star (inducedPlace σ) ∈ S) :
      classOf σ ≠ -1 := by
    obtain ⟨τ, hτ, h_ind⟩ : ∃ τ, classOf τ = 1 ∧
        (inducedPlace τ = inducedPlace σ ∨ inducedPlace τ = star (inducedPlace σ)) := by
      rcases hσ with hσ | hσ
      · obtain ⟨τ, hτ, h_ind⟩ := h_inducing _ hσ
        exact ⟨τ, hτ, .inl h_ind⟩
      · obtain ⟨τ, hτ, h_ind⟩ := h_inducing _ hσ
        exact ⟨τ, hτ, .inr h_ind⟩
    exact placeClass_ne_neg_one_of_inducedPlace_eq_or_star classOf h_inert h_odd hτ h_ind
  have h_conj (τ : P.Φ s) :
      inducedPlace (P.placeOfInt s (-p) * τ) = star (inducedPlace τ) := by
    simpa using inducedPlace_neg_pow_mul_of_odd h_inert odd_one τ
  refine sum_equiv (.mulLeft (P.placeOfInt s (-p))) (fun τ ↦ by simp [h_conj]) fun τ hτ ↦ ?_
  have h_mem : inducedPlace τ ∈ S := (mem_filter.1 hτ).2
  have h_weights : weight τ = weight (P.placeOfInt s (-p) * τ) :=
    h_weight _ _ (h_class _ (.inl h_mem)) (h_class _ (.inr (by
      simpa only [h_conj, star_star] using h_mem)))
  change G (weight τ) (inducedPlace τ) =
    G (weight (P.placeOfInt s (-p) * τ)) (star (inducedPlace (P.placeOfInt s (-p) * τ)))
  rw [h_conj, star_star, h_weights]

open Finset in
open scoped Classical in
/-- Weighted sums over a set of induced places and its conjugate agree at an inert
prime when the preimages have class one and the weights are constant outside a
set of class minus one. Formerly `New.Data.IsMarked.sum_liftWeight_inducing_eq_sum_star`
used the standard classes and lift weights. -/
lemma sum_weighted_inducedPlace_eq_sum_star_of_inert_of_subset_image
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (source : Finset (P.Φ s)) (h_class : ∀ τ ∈ source, classOf τ = 1)
    {S : Finset (FinPlace (P.E s))} (h_subset : S ⊆ source.image (inducedPlace (p := p)))
    {A B : Type*} [AddCommMonoid B] (weight : P.Φ s → A) (offWeight : A)
    (exceptional : Finset (P.Φ s)) (h_exceptional : ∀ τ ∈ exceptional, classOf τ = -1)
    (h_weight : ∀ τ ∉ exceptional, weight τ = offWeight)
    (G : A → FinPlace (P.E s) → B) :
    ∑ τ : P.Φ s with inducedPlace τ ∈ S, G (weight τ) (inducedPlace τ) =
      ∑ τ : P.Φ s with star (inducedPlace τ) ∈ S, G (weight τ) (star (inducedPlace τ)) := by
  refine sum_weighted_inducedPlace_eq_sum_star_of_inert classOf h_inert h_odd S ?_ weight ?_ G
  · intro w hw
    obtain ⟨τ, hτ, h_ind⟩ := Finset.mem_image.mp (h_subset hw)
    exact ⟨τ, h_class τ hτ, h_ind⟩
  · intro τ σ hτ hσ
    exact (h_weight τ (fun hm ↦ hτ (h_exceptional τ hm))).trans
      (h_weight σ (fun hm ↦ hσ (h_exceptional σ hm))).symm

open ZMod Nat in
/-- Enumerate the translates of an infinite place by powers of `step`.
Formerly `New.Data.aPlaceOrbit` supplied the standard step. -/
def cyclicPlaceOrbit {P : Parameters} {s : ℕ} (step start : P.Φ s)
    (i : ZMod (orderOf step)) : P.Φ s :=
  step ^ i.val * start

open ZMod Nat in
/-- In the conjugate pair over an inert prime, the places of class one are
exactly the orbit by the power of the prime class that has class one. The
index runs modulo the order of this step. This is the component form of
`New.Data.aPlaceOrbit_spec`. -/
lemma cyclicPlaceOrbit_eq_class_one_fiber {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (classOf : P.Φ s →* (ZMod P.q₀)ˣ)
    (h_inert : chiK P.d p = -1)
    (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    {τ : P.Φ s} (hτ : classOf τ = 1) :
    let o := orderOf (classOf (P.placeOfInt s (-p)))
    let t := cyclicPlaceOrbit (P.placeOfInt s (-p) ^ o) τ
    t.Injective ∧
      (∀ i, t (i + 1) = P.placeOfInt s (-p ^ o) * t i) ∧
      ∀ σ : P.Φ s,
        σ ∈ Set.range t ↔
          classOf σ = 1 ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ)) := by
  set o : ℕ := orderOf (classOf (P.placeOfInt s (-p)))
  let step : P.Φ s := P.placeOfInt s (-p) ^ o
  let : NeZero (orderOf step) := ⟨(orderOf_pos step).ne'⟩
  change
    let t := fun i : ZMod (orderOf step) ↦ step ^ i.val * τ
    t.Injective ∧
      (∀ i, t (i + 1) = P.placeOfInt s (-p ^ o) * t i) ∧
      ∀ σ : P.Φ s,
        σ ∈ Set.range t ↔
          classOf σ = 1 ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ))
  dsimp only
  refine ⟨fun _ _ ↦ ?_, fun i ↦ ?_, fun σ ↦ ?_⟩
  · simp [step, pow_inj_mod, ← natCast_eq_natCast_iff']
  · simp [← h_odd.neg_pow, ← placeOfInt_pow, step, _root_.pow_succ', val_add, val_one_eq_one_mod,
      mul_assoc]
  · have h_class (i : ℕ) : classOf (P.placeOfInt s (-p) ^ i * τ) = 1 ↔ o ∣ i := by
      simp [o, hτ, orderOf_dvd_iff_pow_eq_one]
    have h_range : σ ∈ Set.range (fun i : ZMod (orderOf step) ↦ step ^ i.val * τ) ↔
        ∃ k : ℕ, P.placeOfInt s (-p) ^ (o * k) * τ = σ := by
      simp [natCast_zmod_surjective.exists, step, pow_mul]
    rw [h_range, inducedPlace_eq_or_star_iff h_inert]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(h_class _).2 (dvd_mul_right o k), o * k, rfl⟩
    · rintro ⟨h_mem, i, rfl⟩
      obtain ⟨k, rfl⟩ := (h_class i).1 h_mem
      exact ⟨k, rfl⟩

open Finset in
open scoped Classical in
/-- At an inert prime with even tower order, the images of the class-one places
come in distinct conjugate pairs if the corresponding class order is odd.
The first conjugate image then meets each of those pairs. Formerly `New.Data.fullMark_spec` established
coverage for the standard class map. -/
lemma mem_or_star_mem_firstConjugateImage_of_class_one
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] [LinearOrder (P.Φ s)]
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (source : Finset (P.Φ s))
    (h_source : ∀ τ, τ ∈ source ↔ classOf τ = 1)
    (h_inert : chiK P.d p = -1)
    (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p))) :
    ∀ τ ∈ source,
      inducedPlace τ ∈ source.firstConjugateImage (inducedPlace (p := p)) ∨
        star (inducedPlace τ) ∈ source.firstConjugateImage (inducedPlace (p := p)) := by
  intro τ hτ
  let o := orderOf (classOf (P.placeOfInt s (-p)))
  have h_step : classOf (P.placeOfInt s (-p ^ o)) = 1 := by
    rw [← h_odd.neg_pow, ← placeOfInt_pow, map_pow, pow_orderOf_eq_one]
  have h_mem : P.placeOfInt s (-p ^ o) * τ ∈ source :=
    (h_source _).2 (by rw [map_mul, h_step, (h_source τ).1 hτ, mul_one])
  exact mem_or_star_mem_firstConjugateImage hτ
    (mem_image.2 ⟨_, h_mem, inducedPlace_neg_pow_mul_of_odd h_inert h_odd τ⟩)
    (star_ne_of_inert_of_even_order (p_mem_inducedPlace τ) h_inert h_even)

end CyclotomicTower.Parameters

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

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
lemma IsExceptional.odd_o₀ {p : ℕ} (h : D.IsExceptional p) : Odd (D.o₀ p) :=
  h.2.2.1

/-- At an exceptional prime, the number of lifts divides the order of the
tower class of `-p`. -/
lemma IsExceptional.m_dvd_orderOf (h : D.IsExceptional p) : D.m ∣ orderOf (D.placeOfInt (-p)) := by
  obtain ⟨hm, hs⟩ := D.binaryPowerIndex_spec
  generalize rankPowerIndex 2 D.m = e at hm hs
  obtain ⟨h_inert, h_not_pm_one, -⟩ := h
  obtain ⟨h_sub, h_add⟩ : ¬2 ^ (e + 1) ∣ p - 1 ∧ ¬2 ^ (e + 1) ∣ p + 1 := by
    simpa [IsPlusMinusOneModLifts, hm] using h_not_pm_one
  rw [hm]
  exact CyclotomicTower.Parameters.two_pow_dvd_orderOf_placeOfInt_neg_of_inert
    h_inert (by omega) h_sub h_add

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  NumberFields.prime_not_dvd_level_product_of_lt_cutoff D.levelPrime_prime D.N_prime
    h.1 (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

open scoped Classical in
/-- For each conjugate pair, retain the prime induced by the first a-place
in the order of the cyclotomic labels. -/
def fullMark : Finset (FinPlace D.E) :=
  letI := D.cyclotomicPlaceOrder
  D.aPlaces.firstConjugateImage (inducedPlace (p := p))

/-- For an exceptional prime `p < D.x₁`, `D.fullMark` is disjoint from its conjugate and covers
the conjugate pairs induced by the a-places. -/
lemma fullMark_spec (hp_lt : p < D.x₁) (h_exceptional : D.IsExceptional p) :
    D.IsFullMark (D.fullMark (p := p)) := by
  classical
  let := D.cyclotomicPlaceOrder
  refine ⟨⟨(fun _ hl ↦ star_notMem_firstConjugateImage hl), h_exceptional,
    firstConjugateImage_subset _ _, hp_lt⟩, ?_⟩
  exact CyclotomicTower.Parameters.mem_or_star_mem_firstConjugateImage_of_class_one
    (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.aPlaces
    (fun _ ↦ by simp [aPlaces]) h_exceptional.chiK_eq_neg_one h_exceptional.odd_o₀
    (D.m_even.two_dvd.trans h_exceptional.m_dvd_orderOf)

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

omit hq [PadicPlace p] in
/-- For an exceptional prime, the order of `-p` modulo `q₀` is at most the least
`r` with `m ≤ p ^ r`. -/
lemma IsExceptional.o₀_le_ceilLogLifts (h : D.IsExceptional p) : D.o₀ p ≤ D.ceilLogLifts p :=
  h.2.2.2

/-! ### Properties of marked sets -/

/-- A marked prime is below `x₁` and does not split in the quadratic field. -/
lemma IsMarked.isSmallNonsplit (h : D.IsMarked Λ) : D.IsSmallNonsplit p :=
  ⟨h.lt_x₁, by simp [h.isExceptional.chiK_eq_neg_one]⟩

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f := by
  classical
  exact (card_le_card h.subset_inducedPlaces).trans (card_image_le.trans (card_le_univ _))

/-- For a marked set `Λ`, the prime `p` divides neither `D.M` nor `D.M * D.N`, and differs
from `N`. -/
lemma IsMarked.not_dvd_M_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  NumberFields.prime_not_dvd_level_product_of_lt_cutoff D.levelPrime_prime D.N_prime
    h.lt_x₁ (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound

open scoped Classical in
/-- Apply the conjugate sum to any subset of a standard marked set. -/
private lemma IsMarked.sum_liftWeight_inducing_eq_sum_star (h : D.IsMarked Λ)
    {S : Finset (FinPlace D.E)} (hS : S ⊆ Λ) (j : ℕ) (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ ∈ S, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ : D.Φ with star (inducedPlace τ) ∈ S, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  refine CyclotomicTower.Parameters.sum_weighted_inducedPlace_eq_sum_star_of_inert_of_subset_image
    (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)))
    h.isExceptional.chiK_eq_neg_one h.isExceptional.odd_o₀
    D.aPlaces (fun τ hτ ↦ by simpa [aPlaces] using hτ) (hS.trans h.subset_inducedPlaces)
    (D.liftWeight j) (D.offWeight + j * D.gap + D.halfGap) D.bPlaces
    (fun τ hτ ↦ D.placeClass_of_mem_bPlaces τ hτ) ?_ G
  intro τ hτ
  rw [D.liftWeight_eq, D.weight_eq_ite, ite_eq_right hτ]

open scoped Classical in
/-- The lifted weights contribute equal sums over the infinite places inducing
a marked prime and over those inducing its conjugate. -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  simpa [star_eq_iff_star_eq (r := inducedPlace _), eq_comm (a := star l)] using
    h.sum_liftWeight_inducing_eq_sum_star (singleton_subset_iff.2 hl) j (fun n _ ↦ G n)

open scoped Classical in
/-- The contributions at the marked primes cancel those at their conjugates
when summed over all infinite places. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_liftWeight_inducing_eq_sum_star Subset.rfl j G]

/-- A prime of a marked set lies above `p`. -/
lemma IsMarked.natCast_mem_asIdeal (h : D.IsMarked Λ) (hl : l ∈ Λ) : ↑p ∈ l.asIdeal :=
  CyclotomicTower.Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace (h.subset_inducedPlaces hl)

/-- For a marked set `Λ` (`D.IsMarked Λ`) and `l ∈ Λ`, `p` is a uniformiser at `l`: its `l`-adic
valuation is `exp (-1)`. The reason is that the prime `p` of a marked set divides neither `q₁` nor
`d`. -/
lemma IsMarked.valuation_natCast_eq_exp_neg_one (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    l.valuation D.E p = WithZero.exp (-1) :=
  CyclotomicTower.Parameters.valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image
    (h.subset_inducedPlaces hl) h.isExceptional.chiK_eq_neg_one

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  fun h_eq : star l = l ↦ h.star_notMem l hl (by rwa [h_eq])

end MarkedPrimes

end New.Data

namespace CyclotomicTower.Parameters

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace (P.E s)}

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. This is the component form of
`New.Data.letterEmbedding`. -/
noncomputable def integralEmbeddingToward (σ : P.Φ s) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    l.valuationSubringAtPrime (P.E s) →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

lemma coe_integralEmbeddingToward (σ : P.Φ s) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (x : l.valuationSubringAtPrime (P.E s)) : (integralEmbeddingToward σ hσ x : ℂ) = embeddingToward l σ x :=
  rfl

lemma _root_.New.Data.not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

/-- At a split place over an inert prime, the integral embeddings associated to
consecutive infinite places in the odd Frobenius step agree modulo `p` after
raising the earlier embedding to `p ^ e`. Formerly `New.Data.dvd_letterEmbedding_sub_pow`. -/
lemma dvd_integralEmbeddingToward_sub_pow (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : P.Φ s} (h_next : σ' = P.placeOfInt s (-p ^ e) * σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime (P.E s)) :
    (p : embValRing) ∣ integralEmbeddingToward σ' hσ' x - integralEmbeddingToward σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. It is enough to compare the two ring maps on the integers of `E`. There
  -- the automorphism `g` named by `-p ^ e` satisfies `g a ≡ (star a) ^ p ^ e`.
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p New.Data.not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 (P.E s) →+* l.valuationSubringAtPrime (P.E s) := algebraMap _ _
  let ψ : 𝓞 (P.E s) →+* embValRing ⧸ Ideal.span {(p : embValRing)} :=
    (red.comp (integralEmbeddingToward σ hσ)).comp j
  let g : 𝓞 (P.E s) →+* 𝓞 (P.E s) := galOfPlaceInt (P.placeOfInt s (-p ^ e))
  have h_frob (a : 𝓞 (P.E s)) : ψ (g a) = ψ (star a) ^ p ^ e := by
    have h_dvd : ψ p ∣ ψ (star a ^ p ^ e - g (star (star a))) :=
      map_dvd ψ (natCast_dvd_pow_sub_galOfPlaceInt_star h_inert he (star a))
    have hp_zero : ψ p = 0 := (map_natCast ψ p).trans (CharP.cast_eq_zero _ p)
    rwa [hp_zero, zero_dvd_iff, map_sub, map_pow, star_star, sub_eq_zero, eq_comm] at h_dvd
  -- Exactly one of `σ` and `σ'` induces `l`, so exactly one embedding is conjugated.
  have h_shift (a : 𝓞 (P.E s)) :
      integralEmbeddingToward σ' hσ' (j (star a)) = integralEmbeddingToward σ hσ (j (g a)) := by
    have hl_ne : star l ≠ l := hl
    have h_conj : inducedPlace σ' = star (inducedPlace σ) := by
      rw [h_next, CyclotomicTower.Parameters.inducedPlace_neg_pow_mul_of_odd h_inert he]
    have h_emb : Φ σ (g a : P.E s) = Φ σ' a := by
      rw [h_next, mul_comm _ σ, phi_mul]
      rfl
    ext
    rw [coe_integralEmbeddingToward, coe_integralEmbeddingToward, embeddingToward, embeddingToward, h_conj]
    obtain h | h := hσ
    · rw [h, ite_eq_right hl_ne, ite_eq_left rfl]
      change Φ σ' (star (star (a : P.E s))) = Φ σ (g a : P.E s)
      rw [star_star, h_emb]
    · rw [h, star_star, ite_eq_left rfl, ite_eq_right hl_ne]
      change Φ σ' (star (a : P.E s)) = Φ σ (star (g a : P.E s))
      rw [map_star_complex, map_star_complex, h_emb]
  have h_hom : red.comp (integralEmbeddingToward σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (integralEmbeddingToward σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    obtain ⟨b, rfl⟩ : ∃ b : 𝓞 (P.E s), star b = a := star_involutive.surjective a
    change red (integralEmbeddingToward σ' hσ' (j (star b))) = ψ (star b) ^ p ^ e
    rw [h_shift, ← h_frob b]
    rfl
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

end CyclotomicTower.Parameters

namespace New.Data

section Ring

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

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

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}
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
  simpa using CyclotomicTower.Parameters.notMem_levelFactors_of_mem_image_of_lt
    (N := D.N) (prime := D.levelPrime) (hΛ.subset_inducedPlaces hl)
    hQ D.piM_mul_star D.levelPrime_prime D.N_prime
    (fun i ↦ by exact_mod_cast hΛ.lt_x₁.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.levelPrime i))
    (by exact_mod_cast hΛ.lt_x₁.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.N))

/-- Half the Frobenius order for a marked prime. -/
noncomputable def markedHalfDegree (p : ℕ) : ℕ := orderOf (D.placeOfInt (-p)) / 2

/-- A marked prime has norm `p ^ (2 h)` with `2 h ≤ f`, for `f = D.f` the number of infinite places
of `D.E`: the exponent is the order of `D.placeOfInt (-p)`, which is even. -/
lemma IsMarked.markedHalfDegree_spec (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    l.q = (p ^ D.markedHalfDegree p) ^ 2 ∧ 2 * D.markedHalfDegree p ≤ D.f := by
  exact CyclotomicTower.Parameters.q_eq_sq_pow_half_order_of_inert
    (CyclotomicTower.Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace (hΛ.subset_inducedPlaces hl))
    hΛ.isExceptional.chiK_eq_neg_one
    (D.m_even.two_dvd.trans hΛ.isExceptional.m_dvd_orderOf)

/-- The colength exponent per dimension of the marked Hecke product across all `m` lifts. -/
def markedColengthLoss (Λ : Finset (FinPlace D.E)) : ℝ :=
  D.m * ∑ l ∈ Λ, (12 * D.heckeScalingExponent l / (D.m * p) +
    1 / (D.m ^ 2 * D.f) * D.collisionExponent p : ℝ)

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` odd such that `τ` and
its product with the place `D.placeOfInt (-p ^ e)` are a-places that induce no prime of `Λ`. Then
`collisionSum`, the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  exact CyclotomicTower.Parameters.collisionSum_eq_zero_of_inert_and_conjugate_cover
    D.a D.aPlaces Λ h.toIsMarked.isExceptional.1 h.mem_or_star_mem

end MarkedPrimeBounds

end New.Data

namespace CyclotomicTower.Parameters

open ComplexConjugate NumberField

open scoped Classical in
/-- The integral embeddings along an odd step at an inert prime form a
Frobenius cycle. The step gives the congruence and interchanges the two
conjugate places. The tower order gives the cardinality of the residue field.
This is the component form of `New.Data.IsMarked.markedFrobeniusCycle`. -/
noncomputable def frobeniusCycleOfPlaceOrbit {P : Parameters} {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace (P.E s)}
    (h_inert : chiK P.d p = -1) (h_mem : (p : 𝓞 (P.E s)) ∈ l.asIdeal) (h_split : l.IsSplit)
    {e N : ℕ} (h_odd : Odd e) (h_even : 2 ∣ orderOf (P.placeOfInt s (-p)))
    (h_order : orderOf (P.placeOfInt s (-p)) = e * N) {t : ZMod N → P.Φ s}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = P.placeOfInt s (-p ^ e) * t i)
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    FrobeniusCycle N (l.valuationSubringAtPrime (P.E s)) embValRing where
  p := p
  frobExp := e
  embedding i := integralEmbeddingToward (t i) (ht_ind i)
  isEven i := decide (inducedPlace (t i) = l)
  sqrtPrime := New.Data.integralSqrtPrime p
  prime := Fact.out
  five_le_P := (P.five_le_of_chiK_ne_one Fact.out (by rw [h_inert]; decide)).trans
    (Nat.le_self_pow h_odd.pos.ne' p)
  sqrtPrime_sq := Subtype.ext (New.Data.complexSqrtPrime_sq p)
  frobenius_congr i := dvd_integralEmbeddingToward_sub_pow
    h_inert h_split h_odd (ht_succ i) _ _
  isEven_succ i := by
    rw [ht_succ, inducedPlace_neg_pow_mul_of_odd h_inert h_odd]
    obtain h | h := ht_ind i <;> simp [h, h_split]
  card_residueField := by
    rw [card_valuationResidueField_of_inert_of_even_order h_mem h_inert h_even, h_order, pow_mul]

end CyclotomicTower.Parameters

namespace New.Data

/-! ## Standard data -/

open Fact Finset Real Parameters

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-- Bounding the marked colength uses the total scaled row count and the ceiling in the
collision exponent. -/
lemma IsMarked.markedColengthLoss_le (hΛ : D.IsMarked Λ) :
    D.markedColengthLoss Λ ≤ (14 * D.f * D.a + p / D.m) / p := by
  classical
  exact Finset.mul_sum_scaled_fiber_add_natCeil_le D.aPlaces (inducedPlace (p := p)) Λ
    (m := D.m) (f := D.f) (a := D.a) (p := p)
    (HasLogBound.pos D) (HasLogBound.pos D) (by exact_mod_cast hp.1.pos)
    (Finset.card_le_univ _) hΛ.subset_inducedPlaces

end New.Data

end
