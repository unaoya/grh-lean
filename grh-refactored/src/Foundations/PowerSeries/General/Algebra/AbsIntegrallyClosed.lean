module

public import Foundations.LinearAlgebra.Base

/-!
# Absolutely integrally closed rings and their stability properties; Frobenius powers

* `FormalSeries.Variety.frobPow`: the ring endomorphism `x ↦ x ^ p ^ f`, for a prime `p` with `p = 0` in
  the ring.
* `FormalSeries.Variety.IsAbsIntegrallyClosed`: every monic polynomial of positive degree has a root (the
  ring need not be a domain).
* The property passes to subrings that are integrally closed in the ring
  (`FormalSeries.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`), to quotients
  (`FormalSeries.Variety.IsAbsIntegrallyClosed.of_surjective`) and to localisations
  (`FormalSeries.Variety.IsAbsIntegrallyClosed.of_isLocalization`). For a field it means algebraically
  closed: algebraically closed fields have it by an instance, and
  `FormalSeries.Variety.IsAbsIntegrallyClosed.isAlgClosed` gives the converse.
* `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`,
  `FormalSeries.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`: for `f : A →+* B` from an
  absolutely integrally closed ring into a domain, roots in `B` of monic polynomials over `A` lift
  to roots in `A`, so integral elements lie in the image.
-/

open MatrixAlgebra

@[expose] public section

namespace FormalSeries.Variety

variable {R : Type*} [Ring R]

/-- For a ring `R` and a map f: A → R, any a, b in R have an idempotent e of A with a ∣ f(e)b and
b ∣ (1 − f(e))a: on one part of the partition given by f(e), a divides b, and on the other part b
divides a. -/
def IsComparableRing {A : Type*} [Mul A] (f : A → R) : Prop :=
  ∀ a b : R, ∃ e : A, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a

end FormalSeries.Variety

open Polynomial IsLocalization

namespace FormalSeries.Variety

/-- The ring endomorphism `x ↦ x ^ p ^ f` of a commutative ring `B` in which the prime `p` is
zero. -/
@[simps! -fullyApplied]
def frobPow {p : ℕ} {B : Type*} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0) (f : ℕ) :
    B →+* B :=
  -- The map is additive because the mixed terms of the binomial expansion are multiples of `p`.
  RingHom.mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, h])

/-- In exponential characteristic `p`, the two constructions of the iterated Frobenius agree. -/
theorem frobPow_eq_iterateFrobenius {p : ℕ} {B : Type*} [Fact p.Prime] [CommRing B] [ExpChar B p]
    (h : (p : B) = 0) (f : ℕ) : frobPow h f = iterateFrobenius B p f := by
  exact RingHom.ext fun _ ↦ rfl

/-- `A` is absolutely integrally closed: every monic polynomial over `A` of positive degree has a
root in `A`. -/
class IsAbsIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  /-- Every monic polynomial over `A` of positive degree has a root in `A`. -/
  exists_root (P : A[X]) : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- An algebraically closed field is absolutely integrally closed. -/
instance [IsAlgClosed K] : IsAbsIntegrallyClosed K where
  exists_root P _ h_deg := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 h_deg).ne'

namespace IsAbsIntegrallyClosed

/-- A field that is absolutely integrally closed is algebraically closed. -/
lemma isAlgClosed (hK : IsAbsIntegrallyClosed K) : IsAlgClosed K :=
  .of_exists_root K fun P hP h_irr ↦ hK.exists_root P hP h_irr.natDegree_pos

/-- If `A` is absolutely integrally closed and `f : B →+* A` is a ring map, then every monic
polynomial over `B` of positive degree has a root in `A` along `f`. -/
lemma exists_eval₂_eq_zero [hA : IsAbsIntegrallyClosed A] (f : B →+* A) {P : B[X]} (hP : Monic P)
    (h_deg : 0 < P.natDegree) : ∃ x : A, P.eval₂ f x = 0 := by
  nontriviality A
  simpa [eval_map] using hA.exists_root (P.map f) (hP.map f) (by rwa [hP.natDegree_map f])

variable (A) in
/-- If `A` is absolutely integrally closed and `B` is integrally closed in the `B`-algebra `A`
(in particular `B → A` is injective), then `B` is absolutely integrally closed. -/
lemma of_isIntegrallyClosedIn [hA : IsAbsIntegrallyClosed A] [Algebra B A]
    [h_closed : IsIntegrallyClosedIn B A] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  obtain ⟨h_inj, h_range⟩ := isIntegrallyClosedIn_iff.1 h_closed
  obtain ⟨x, hx⟩ := hA.exists_eval₂_eq_zero (algebraMap B A) hP h_deg
  -- The root `x` is integral over `B`, so it comes from `B`; and `B → A` is injective.
  obtain ⟨b, rfl⟩ : ∃ b : B, algebraMap B A b = x := h_range ⟨P, hP, hx⟩
  exact ⟨b, h_inj (by simpa using hx)⟩

/-- Let `A` be absolutely integrally closed and `f : A →+* B` a ring map. A monic polynomial over
`B` of positive degree whose coefficients lie in the image of `f` has a root in `B`. -/
lemma exists_root_of_coeffs_subset_range [hA : IsAbsIntegrallyClosed A] {f : A →+* B} {P : B[X]}
    (h_coeffs : (P.coeffs : Set B) ⊆ Set.range f) (hP : P.Monic) (h_deg : 0 < P.natDegree) :
    ∃ x : B, P.IsRoot x := by
  -- `P` is the image of a monic `Q` of the same degree, and `f` maps a root of `Q` to one of `P`.
  obtain ⟨Q, rfl, hQ_deg, hQ⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range P).2 h_coeffs) hP
  obtain ⟨x, hx⟩ := hA.exists_root Q hQ (by lia)
  exact ⟨f x, hx.map⟩

/-- The monic polynomial whose roots solve the specified power equation. -/
noncomputable def powerRootPolynomial (n : ℕ) (a : A) : A[X] := X ^ n - C a

/-- Roots of the power polynomial are exactly solutions of the power equation. -/
lemma powerRootPolynomial_spec (n : ℕ) (a x : A) :
    (powerRootPolynomial n a).IsRoot x ↔ x ^ n = a := by
  simp [Polynomial.IsRoot, powerRootPolynomial, sub_eq_zero]

/-- In an absolutely integrally closed ring, every element has an `n`-th root for `n ≠ 0`.
For a supplied root, `powerRootPolynomial_spec` relates the power equation to the mapped
polynomial. -/
lemma exists_pow_eq [hA : IsAbsIntegrallyClosed A] (n : ℕ) [hn : NeZero n] (a : A) :
    ∃ x : A, x ^ n = a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha, NeZero.ne n]⟩
  by_cases hn_one : n = 1
  · exact ⟨a, by simp [hn_one]⟩
  nontriviality A
  obtain ⟨x, hx⟩ := hA.exists_root (powerRootPolynomial n a)
    (monic_X_pow_sub_C a hn.ne) (by simpa [powerRootPolynomial] using hn.pos)
  exact ⟨x, (powerRootPolynomial_spec n a x).1 hx⟩

/-- In a nonzero absolutely integrally closed ring `A`, for `n > 1` and any `c`, `b` in `A`, the
equation `x ^ n - c * x = b` has a solution `x` in `A`. -/
lemma exists_pow_sub_mul_eq [hA : IsAbsIntegrallyClosed A] [Nontrivial A] (n : ℕ)
    [hn : Fact (1 < n)] (c b : A) : ∃ x : A, x ^ n - c * x = b := by
  -- The solutions are the roots of a monic polynomial of degree `n > 1`.
  let P : A[X] := X ^ n - (C c * X + C b)
  have hP : P.IsMonicOfDegree n :=
    (isMonicOfDegree_X_pow A n).sub (natDegree_linear_le.trans_lt hn.out)
  have h_deg : 0 < P.natDegree := (zero_lt_one.trans hn.out).trans_eq hP.natDegree_eq.symm
  simpa [P, ← sub_sub, sub_eq_zero] using hA.exists_root P hP.monic h_deg

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a surjective ring map, then `B` is
absolutely integrally closed. -/
lemma of_surjective [hA : IsAbsIntegrallyClosed A] {f : A →+* B} (hf : Function.Surjective f) :
    IsAbsIntegrallyClosed B :=
  ⟨fun _ ↦ hA.exists_root_of_coeffs_subset_range fun b _ ↦ hf b⟩

/-- A localization `B` of an absolutely integrally closed ring `A` at a submonoid is absolutely
integrally closed. -/
lemma of_isLocalization [hA : IsAbsIntegrallyClosed A] (S : Submonoid A) [Algebra A B]
    [IsLocalization S B] : IsAbsIntegrallyClosed B := by
  -- Scaling the roots of `P` by a common denominator `d` of its coefficients gives a monic
  -- polynomial with coefficients from `A`; it has a root `x`, and `x / d` is a root of `P`.
  refine ⟨fun P hP h_deg ↦ ?_⟩
  let d : B := algebraMap A B (commonDenom S P.support P.coeff)
  have hd : IsUnit d := map_units B _
  have h_mem : P.scaleRoots d ∈ lifts (algebraMap A B) :=
    scaleRoots_commonDenom_mem_lifts S P ⟨1, by simp [hP.leadingCoeff]⟩
  obtain ⟨x, hx⟩ : ∃ x : B, (P.scaleRoots d).IsRoot x := hA.exists_root_of_coeffs_subset_range
    ((lifts_iff_coeffs_subset_range _).1 h_mem) ((monic_scaleRoots_iff d).2 hP) (by simpa)
  obtain ⟨y, rfl⟩ : d ∣ x := hd.dvd
  have h_eval : d ^ P.natDegree * P.eval y = 0 := by rwa [← scaleRoots_eval_mul]
  exact ⟨y, (hd.pow _).mul_right_eq_zero.1 h_eval⟩

/-! ### Maps to a domain -/

/-- A complete ordered factorization contains a root over every root in the target domain. -/
lemma exists_matchingRootIndex {d : ℕ} (roots : Fin d → A) {f : A →+* B} [IsDomain B]
    {P : A[X]} {x : B} (hP : P = ∏ i, (X - C (roots i))) (hx : P.eval₂ f x = 0) :
    ∃ i, f (roots i) = x := by
  have h_zero : ∏ i, (x - f (roots i)) = 0 := by
    simpa [hP, eval₂_finsetProd] using hx
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h_zero
  exact ⟨i, (sub_eq_zero.1 hi).symm⟩

open scoped Classical in
/-- Take the first supplied factor whose root maps to the desired value. -/
noncomputable def firstMatchingRoot {d : ℕ} (roots : Fin d → A) (f : A →+* B) (x : B)
    (h : ∃ i, f (roots i) = x) : A :=
  roots (Fin.find (fun i ↦ f (roots i) = x) h)

open scoped Classical in
/-- The selected factor is a root and maps to the specified value. -/
lemma firstMatchingRoot_spec {d : ℕ} (roots : Fin d → A) (f : A →+* B) (x : B)
    (h : ∃ i, f (roots i) = x) {P : A[X]} (hP : P = ∏ i, (X - C (roots i))) :
    P.IsRoot (firstMatchingRoot roots f x h) ∧ f (firstMatchingRoot roots f x h) = x := by
  let i := Fin.find (fun i ↦ f (roots i) = x) h
  refine ⟨?_, Fin.find_spec h⟩
  change P.eval (roots i) = 0
  rw [hP, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- A monic polynomial over an absolutely integrally closed ring has a list of linear factors. -/
lemma exists_orderedMonicFactors [hA : IsAbsIntegrallyClosed A] {P : A[X]} (hP : P.Monic) :
    ∃ (d : ℕ) (roots : Fin d → A), P = ∏ i, (X - C (roots i)) := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨0, Fin.elim0, Subsingleton.elim _ _⟩
  · induction h_deg : P.natDegree generalizing P with
    | zero =>
      refine ⟨0, Fin.elim0, ?_⟩
      rw [Fin.prod_univ_zero]
      exact hP.natDegree_eq_zero.1 h_deg
    | succ d ih =>
      obtain ⟨a, ha⟩ := hA.exists_root P hP (by lia)
      obtain ⟨Q, hPQ⟩ : X - C a ∣ P := dvd_iff_isRoot.2 ha
      have hQ : Q.Monic := (monic_X_sub_C a).of_mul_monic_left (hPQ ▸ hP)
      rw [hPQ, (monic_X_sub_C a).natDegree_mul hQ, natDegree_X_sub_C] at h_deg
      obtain ⟨e, roots, h_eq⟩ := ih hQ (by omega)
      refine ⟨e + 1, Fin.cons a roots, ?_⟩
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hPQ, ← h_eq]

/-- Let `A` be absolutely integrally closed, `f : A →+* B` a ring map to a domain, and `P` a monic
polynomial over `A`. Every root `x` in `B` of the image of `P` is `f a` for some root `a` of `P`
in `A`.
A supplied ordered factorization yields a matching root through `firstMatchingRoot`. -/
lemma exists_root_map_eq [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    {P : A[X]} (hP : Monic P) (hx : P.eval₂ f x = 0) : ∃ a : A, P.IsRoot a ∧ f a = x := by
  obtain ⟨_, roots, h_factors⟩ := exists_orderedMonicFactors hP
  let h := exists_matchingRootIndex roots h_factors hx
  exact ⟨firstMatchingRoot roots f x h, firstMatchingRoot_spec roots f x h h_factors⟩

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a ring map to a domain, then every
element of `B` that is integral along `f` lies in the image of `f`. -/
lemma mem_range_of_isIntegralElem [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    (hx : f.IsIntegralElem x) : x ∈ f.range := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨_, roots, h_factors⟩ := exists_orderedMonicFactors hP
  let h := exists_matchingRootIndex roots h_factors hPx
  exact ⟨firstMatchingRoot roots f x h, (firstMatchingRoot_spec roots f x h h_factors).2⟩

end IsAbsIntegrallyClosed

end FormalSeries.Variety

namespace FormalSeries.Variety

variable (A : Type*) [CommRing A]

/-- A is an absolutely integrally closed local domain: a local domain in which every monic
polynomial of positive degree has a root. -/
class IsAbsIntegrallyClosedLocal extends IsDomain A, IsLocalRing A, IsAbsIntegrallyClosed A

end FormalSeries.Variety
