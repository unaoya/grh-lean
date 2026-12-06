module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings
public import NumberTheory.NumberFields.General.Algebra.FrobeniusCycles

/-!
# Marked prime sets, conjugate orbits and Frobenius cycles

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField CyclotomicTower MatrixAlgebra NumberFields ThetaFunction

@[expose] public section


open HeckeColength

noncomputable section

namespace AdmissibleData
end AdmissibleData

namespace Finset

/-- The elements of `source` whose images under `induce` belong to `target`. -/
abbrev filterPreimage {A B : Type*} [DecidableEq B] (source : Finset A)
    (induce : A → B) (target : Finset B) : Finset A :=
  source.filter (fun a ↦ induce a ∈ target)

variable {A B : Type*} [LinearOrder A] [DecidableEq B]

section

variable [Star B]

/-- In each conjugate pair, take the image that occurs first after sorting the source.
Repeated images are compared by their first occurrence. -/
def firstConjugateImage (source : Finset A) (induce : A → B) : Finset B :=
  let images := source.sort.map induce
  {w ∈ source.image induce | images.idxOf w < images.idxOf (star w)}

lemma firstConjugateImage_subset (source : Finset A) (induce : A → B) :
    source.firstConjugateImage induce ⊆ source.image induce :=
  filter_subset _ _

end

variable [InvolutiveStar B]

/-- The selected images contain no conjugate pair. -/
private lemma star_notMem_firstConjugateImage {source : Finset A} {induce : A → B}
    {w : B} (hw : w ∈ source.firstConjugateImage induce) :
    star w ∉ source.firstConjugateImage induce := by
  intro h_star
  rw [firstConjugateImage, mem_filter] at hw h_star
  exact (not_lt_of_gt hw.2) (by simpa only [star_star] using h_star.2)

/-- If a source element's image has a distinct conjugate in the image, one of the
two is selected. -/
private lemma mem_or_star_mem_firstConjugateImage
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

/-- The scaled size of the fiber over `l` is `a * #{τ ∈ source | induce τ = l}`. -/
def scaledFiberCard {A B : Type*} [DecidableEq B] (source : Finset A)
    (induce : A → B) (a : ℕ) (l : B) : ℕ :=
  a * #{τ ∈ source | induce τ = l}

/-- Evaluating the scaled fiber size at `l` gives `a * #{τ ∈ source | induce τ = l}`. -/
lemma scaledFiberCard_apply {A B : Type*} [DecidableEq B] (source : Finset A)
    (induce : A → B) (a : ℕ) (l : B) :
    source.scaledFiberCard induce a l = a * #{τ ∈ source | induce τ = l} :=
  rfl

/-- The sum of the scaled fiber sizes over `marks` is
`a * #{τ ∈ source | induce τ ∈ marks}`. -/
lemma sum_scaledFiberCard {A B : Type*} [DecidableEq B] (source : Finset A)
    (induce : A → B) (a : ℕ) (marks : Finset B) :
    ∑ l ∈ marks, source.scaledFiberCard induce a l = a * #{τ ∈ source | induce τ ∈ marks} := by
  simp only [scaledFiberCard_apply, ← mul_sum, sum_card_fiberwise_eq_card_filter]

/-- The marked colength loss across `m` lifts is `m ∑ₗ (12 νₗ / (m p) + collision / (m² f))`,
where `νₗ` is the scaled a-place count at each mark. -/
def markedColengthLoss {I : Type*} (marks : Finset I) (scaledAPlaceCount : I → ℕ)
    (m f p collision : ℕ) : ℝ :=
  m * ∑ l ∈ marks, (12 * scaledAPlaceCount l / (m * p) + 1 / (m ^ 2 * f) * collision : ℝ)

/-- With scaled fiber counts, the marked colength loss is
`m * (12 * (a * #{τ ∈ source | induce τ ∈ marks}) / (m * p) +
  #marks * (1 / (m ^ 2 * f) * collision))`.
In `Analysis.three_mul_card_mul_inverse_powers_le`, the factor `12 = 3 * 2 * 2` comes
from the local Hecke colength factor `3`, two inverse-power terms bounded by `1 / (m * p)`,
and a Frobenius cycle with twice as many indices as its even part. -/
lemma markedColengthLoss_scaledFiberCard_eq {A B : Type*} [DecidableEq B]
    (source : Finset A) (induce : A → B) (marks : Finset B) (a m f p collision : ℕ) :
    marks.markedColengthLoss (source.scaledFiberCard induce a) m f p collision =
      (m : ℝ) * (12 * (a * #{τ ∈ source | induce τ ∈ marks} : ℕ) / (m * p) +
        #marks * ((1 : ℝ) / (m ^ 2 * f) * collision)) := by
  unfold markedColengthLoss
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum, sum_scaledFiberCard]

end Finset

namespace NumberFields

/-- The set `marks ⊆ source.image induce` is conjugate-disjoint if
`∀ l ∈ marks, star l ∉ marks`. -/
structure IsConjugateDisjointImage {A B : Type*} [Star B] [DecidableEq B]
    (marks : Finset B) (source : Finset A) (induce : A → B) : Prop where
  /-- The conjugate of each `l ∈ marks` lies outside `marks`. -/
  star_notMem : ∀ l ∈ marks, star l ∉ marks
  /-- Each marked element lies in `source.image induce`. -/
  subset_image : marks ⊆ source.image induce

/-- A conjugate-disjoint image covers the source if
`∀ τ ∈ source, induce τ ∈ marks ∨ star (induce τ) ∈ marks`. -/
structure IsConjugateCoveringImage {A B : Type*} [Star B] [DecidableEq B]
    (marks : Finset B) (source : Finset A) (induce : A → B) : Prop
    extends IsConjugateDisjointImage marks source induce where
  /-- For every `τ ∈ source`, either `induce τ ∈ marks` or `star (induce τ) ∈ marks`. -/
  mem_or_star_mem : ∀ τ ∈ source, induce τ ∈ marks ∨ star (induce τ) ∈ marks

/-- The half-order of the class `g` is `orderOf g / 2`. -/
def halfOrderOf {G : Type*} [Monoid G] (g : G) : ℕ := orderOf g / 2

/-- When the order of `g` is even, `2 * halfOrderOf g = orderOf g`. -/
private lemma two_mul_halfOrderOf {G : Type*} [Monoid G] (g : G) (h_even : 2 ∣ orderOf g) :
    2 * halfOrderOf g = orderOf g :=
  Nat.mul_div_cancel' h_even

/-- If `l ∈ marks` and `star l ∉ marks`, then `star l ≠ l` and `l` is split. -/
lemma FinPlace.isSplit_of_mem_of_star_notMem {E : Type*} [Field E] [NumberField E]
    [NumberField.IsCMField E]
    {marks : Finset (FinPlace E)} {l : FinPlace E} (hl : l ∈ marks) (hstar : star l ∉ marks) :
    l.IsSplit :=
  fun heq ↦ hstar (heq.symm ▸ hl)

open Nat NumberField

/-- If `2 ^ s` divides a product of two natural numbers, where `2 * e < s`, and `2 ^ (e + 1)` does
not divide the first factor, then `2 ^ (e + 1)` divides the second. -/
private lemma two_pow_dvd_right_of_dvd_mul {e s q o : ℕ} (hs : 2 * e < s) (h_dvd : 2 ^ s ∣ q * o)
    (hq : ¬2 ^ (e + 1) ∣ q) : 2 ^ (e + 1) ∣ o := by
  -- Compare `2`-adic valuations: that of `q` is at most `e`, that of `q * o` at least `s`.
  simp only [padicValNat_dvd_iff, mul_eq_zero, not_or, not_le] at h_dvd hq ⊢
  grind [padicValNat.mul]

/-- A prime smaller than all three level primes divides neither the product
of the first two nor the full level. -/
private lemma prime_not_dvd_level_product_of_lt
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
of a principal level prime to `p`. -/
private lemma notMem_levelFactors_of_prime_above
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

namespace CyclotomicTower
namespace Parameters

open IsLocalization AtPrime NumberField

open scoped Classical in
/-- At an inert prime, a set meeting each induced conjugate pair rules out collisions.
The unmarked member of a pair has a marked partner at every admissible exponent. -/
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
divides the order of the tower class of `-p` once the tower is deep enough. -/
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
conjugation fixes no place above `p`. -/
private lemma star_ne_of_inert_of_even_order {P : Parameters} {s p : ℕ} [Fact p.Prime]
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
in the quadratic base of the tower. -/
private lemma valuation_natCast_eq_exp_neg_one_of_inert
    {P : Parameters} {s p : ℕ} [Fact p.Prime] {w : FinPlace (P.E s)}
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    w.valuation (P.E s) p = WithZero.exp (-1) := by
  rw [← map_natCast (algebraMap (𝓞 (P.E s)) (P.E s)), w.valuation_of_algebraMap]
  exact intValuation_natCast_eq_exp_neg_one hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)

open scoped Classical in
/-- Every finite place induced by an infinite place lies above the coefficient prime. -/
lemma natCast_mem_asIdeal_of_mem_image_inducedPlace
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {source : Finset (P.Φ s)} {w : FinPlace (P.E s)}
    (hw : w ∈ source.image (inducedPlace (p := p))) : (p : 𝓞 (P.E s)) ∈ w.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hw
  exact p_mem_inducedPlace τ

open scoped Classical in
/-- At a place induced by an infinite place of the tower, an inert coefficient
prime is a uniformiser. -/
lemma valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {source : Finset (P.Φ s)} {w : FinPlace (P.E s)}
    (hw : w ∈ source.image (inducedPlace (p := p))) (h_inert : chiK P.d p = -1) :
    w.valuation (P.E s) p = WithZero.exp (-1) :=
  valuation_natCast_eq_exp_neg_one_of_inert (natCast_mem_asIdeal_of_mem_image_inducedPlace hw) h_inert

open scoped Classical in
/-- A finite place induced at a coefficient prime smaller than the level primes
avoids the principal level factors and an auxiliary level coprime to that prime. -/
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
prime with even tower order. -/
private lemma card_valuationResidueField_of_inert_of_even_order {P : Parameters} {s p : ℕ} [Fact p.Prime]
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
    let h := halfOrderOf (P.placeOfInt s (-p))
    w.q = (p ^ h) ^ 2 ∧ 2 * h ≤ Core.numInfPlaces (P.E s) := by
  dsimp only
  have h_order := two_mul_halfOrderOf (P.placeOfInt s (-p)) h_even
  refine ⟨?_, h_order.le.trans orderOf_le_card_univ⟩
  rw [q_eq_pow_lcm_of_inert hw h_inert, Nat.lcm_eq_left h_even, ← h_order, pow_mul']

/-- If an inert prime has odd order in the comparison class group, an infinite
place in class one cannot induce the same prime as a place in class minus one or
its conjugate. -/
private lemma placeClass_ne_neg_one_of_inducedPlace_eq_or_star {P : Parameters} {s p : ℕ}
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
bijection. -/
private lemma sum_weighted_inducedPlace_eq_sum_star_of_inert {P : Parameters} {s p : ℕ}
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
set of class minus one. -/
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
/-- Enumerate the translates of an infinite place by powers of `step`. -/
def cyclicPlaceOrbit {P : Parameters} {s : ℕ} (step start : P.Φ s)
    (i : ZMod (orderOf step)) : P.Φ s :=
  step ^ i.val * start

open ZMod Nat in
/-- In the conjugate pair over an inert prime, the places of class one are
exactly the orbit by the power of the prime class that has class one. The
index runs modulo the order of this step. -/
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
/-- At an inert prime with odd class order and even tower order, the set
`source.firstConjugateImage (inducedPlace (p := p))` is a conjugate-disjoint cover
of the class-one places. -/
lemma isConjugateCoveringImage_firstConjugateImage_of_class_one
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] [LinearOrder (P.Φ s)]
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (source : Finset (P.Φ s))
    (h_source : ∀ τ, τ ∈ source ↔ classOf τ = 1)
    (h_inert : chiK P.d p = -1)
    (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p))) :
    IsConjugateCoveringImage (source.firstConjugateImage (inducedPlace (p := p))) source
      (inducedPlace (p := p)) := by
  refine ⟨⟨fun _ hl ↦ star_notMem_firstConjugateImage hl, firstConjugateImage_subset _ _⟩, ?_⟩
  intro τ hτ
  let o := orderOf (classOf (P.placeOfInt s (-p)))
  have h_step : classOf (P.placeOfInt s (-p ^ o)) = 1 := by
    rw [← h_odd.neg_pow, ← placeOfInt_pow, map_pow, pow_orderOf_eq_one]
  have h_mem : P.placeOfInt s (-p ^ o) * τ ∈ source :=
    (h_source _).2 (by rw [map_mul, h_step, (h_source τ).1 hτ, mul_one])
  exact mem_or_star_mem_firstConjugateImage hτ
    (mem_image.2 ⟨_, h_mem, inducedPlace_neg_pow_mul_of_odd h_inert h_odd τ⟩)
    (star_ne_of_inert_of_even_order (p_mem_inducedPlace τ) h_inert h_even)

end Parameters
end CyclotomicTower

namespace CyclotomicTower
namespace Parameters

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace (P.E s)}

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. -/
noncomputable def integralEmbeddingToward (σ : P.Φ s) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    l.valuationSubringAtPrime (P.E s) →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

lemma coe_integralEmbeddingToward (σ : P.Φ s) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (x : l.valuationSubringAtPrime (P.E s)) : (integralEmbeddingToward σ hσ x : ℂ) = embeddingToward l σ x :=
  rfl

lemma _root_.AdmissibleData.not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

/-- At a split place over an inert prime, the integral embeddings associated to
consecutive infinite places in the odd Frobenius step agree modulo `p` after
raising the earlier embedding to `p ^ e`. -/
private lemma dvd_integralEmbeddingToward_sub_pow (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : P.Φ s} (h_next : σ' = P.placeOfInt s (-p ^ e) * σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime (P.E s)) :
    (p : embValRing) ∣ integralEmbeddingToward σ' hσ' x - integralEmbeddingToward σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. It is enough to compare the two ring maps on the integers of `E`. There
  -- the automorphism `g` named by `-p ^ e` satisfies `g a ≡ (star a) ^ p ^ e`.
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p AdmissibleData.not_isUnit_natCast_embValRing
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

end Parameters
end CyclotomicTower

namespace ThetaFunction
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

section Ring

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

/-- Square of the positive real root embedded in the complex numbers. -/
private lemma _root_.AdmissibleData.complexSqrtPrime_sq (p : ℕ) : ((Real.sqrt p : ℂ) ^ 2) = p := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p : ℝ))

/-- The integral square root used in the Frobenius cycle. -/
noncomputable def _root_.AdmissibleData.integralSqrtPrime (p : ℕ) [Fact p.Prime] [PadicPlace p] : embValRing :=
  ⟨(Real.sqrt p : ℂ), by
    have h := natCast_mem embValRing p
    rw [← complexSqrtPrime_sq p] at h
    simpa [pow_le_one_iff] using h⟩

end Ring

end
end ThetaFunction

namespace CyclotomicTower
namespace Parameters

open ComplexConjugate NumberField

open scoped Classical in
/-- The integral embeddings along an odd step at an inert prime form a
Frobenius cycle. The step gives the congruence and interchanges the two
conjugate places. The tower order gives the cardinality of the residue field. -/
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
  sqrtPrime := AdmissibleData.integralSqrtPrime p
  prime := Fact.out
  five_le_P := (P.five_le_of_chiK_ne_one Fact.out (by rw [h_inert]; decide)).trans
    (Nat.le_self_pow h_odd.pos.ne' p)
  sqrtPrime_sq := by exact Subtype.ext (AdmissibleData.complexSqrtPrime_sq p)
  frobenius_congr i := by
    exact dvd_integralEmbeddingToward_sub_pow h_inert h_split h_odd (ht_succ i) _ _
  isEven_succ i := by
    rw [ht_succ, inducedPlace_neg_pow_mul_of_odd h_inert h_odd]
    obtain h | h := ht_ind i <;> simp [h, h_split]
  card_residueField := by
    rw [card_valuationResidueField_of_inert_of_even_order h_mem h_inert h_even, h_order, pow_mul]

end Parameters
end CyclotomicTower

end
