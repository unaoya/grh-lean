module

public import Representations.FiniteGL.Shintani.LabelCharacters

/-! # Primitive and allowed labels for finite general linear groups

## Relation to the literature

Source: new. Definitions of the labels that this proof uses (primitive and allowed polynomials,
good tuples).
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

namespace FiniteGL

open Polynomial Finset Nat

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r : ℕ}

/-- The polynomial `c` is a primitive polynomial: an irreducible label of degree `r` over `k` with a
root of order `|k| ^ r - 1`, that is, a root that generates the units of the field with `|k| ^ r`
elements. -/
def IsPrimitivePolynomial (r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ Irreducible c ∧
    ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (Nat.card k ^ r - 1)

/-- If there is a primitive polynomial of degree `r` over `k`, then `|k| ^ r ≥ 2`. -/
lemma IsPrimitivePolynomial.two_le_card_pow (hc : IsPrimitivePolynomial r c) :
    2 ≤ Nat.card k ^ r := by
  obtain ⟨⟨-, -, h_deg, h_coeff⟩, h_irr, ξ, h_root, -⟩ := hc
  obtain ⟨-, h_two_le⟩ := root_pow_card_pow_pred_eq_one h_irr h_coeff h_root
  rwa [h_deg] at h_two_le

/-- Let `k` be a finite field and `c : k[X]` a primitive polynomial of degree `r`: a monic
irreducible polynomial of degree `r` with `c(0) ≠ 0` that has a root of order `|k| ^ r - 1` in the
algebraic closure of `k`. If `M ^ 2` divides `|k| - 1` and `a` is an `M`-th root of unity of `k`,
then `c.scaleRoots a`, whose roots are those of `c` multiplied by `a`, is again a primitive
polynomial of degree `r`. -/
lemma IsPrimitivePolynomial.scaleRoots {c : k[X]} (a : kˣ) {r M : ℕ} (ha : (a : k) ^ M = 1)
    (hM : M ^ 2 ∣ Nat.card k - 1) (hc : IsPrimitivePolynomial r c) :
    IsPrimitivePolynomial r (c.scaleRoots a) := by
  have h_two_le : 2 ≤ Nat.card k ^ r := hc.two_le_card_pow
  obtain ⟨h_label, h_irr, ξ, h_root, h_prim⟩ := hc
  set b : AlgebraicClosure k := algebraMap k (AlgebraicClosure k) a with hb
  refine ⟨h_label.scaleRoots a, h_irr.map (scaleRootsEquiv a),
    b * ξ, scaleRoots_aeval_eq_zero h_root, ?_⟩
  -- It remains to see that the root `a ξ` has the order `|k| ^ r - 1` of `ξ`.
  rw [h_prim.eq_orderOf, IsPrimitiveRoot.iff_orderOf]
  refine (Commute.all _ ξ).orderOf_mul_eq_right_of_forall_prime_mul_dvd
    (h_prim.isOfFinOrder (Nat.sub_ne_zero_of_lt h_two_le)) fun p _ hp ↦ ?_
  -- A prime `p` dividing `ord a` has `p * ord a ∣ (ord a) ^ 2 ∣ M ^ 2 ∣ |k| - 1 ∣ ord ξ`.
  calc p * orderOf b ∣ orderOf b ^ 2 := by simpa [sq] using mul_dvd_mul_right hp (orderOf b)
    _ ∣ M ^ 2 := pow_dvd_pow_of_dvd (orderOf_dvd_of_pow_eq_one (by simp [hb, ← map_pow, ha])) 2
    _ ∣ Nat.card k - 1 := hM
    _ ∣ Nat.card k ^ r - 1 := Nat.sub_one_dvd_pow_sub_one _ _
    _ = orderOf ξ := h_prim.eq_orderOf

/-- With `q = |k|`, the product of the roots of a primitive polynomial of degree `r` is
`ξ ^ (1 + q + ⋯ + q ^ (r - 1))` for each root `ξ`. -/
lemma IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots (hc : IsPrimitivePolynomial r c)
    {ξ : AlgebraicClosure k} (hξ : c.aeval ξ = 0) :
    ξ ^ ∑ i ∈ range r, Nat.card k ^ i = (c.aroots (AlgebraicClosure k)).prod := by
  -- The roots of `c` are the conjugates `ξ ^ q ^ i` for `i < r`.
  obtain ⟨⟨-, -, h_deg, -⟩, h_irr, -⟩ := hc
  rw [aroots_eq_frobenius_orbit h_irr hξ, h_deg, ← prod_pow_eq_pow_sum, prod_eq_multiset_prod,
    range_val]

/-- The norm of a generator is a generator: the product of the roots of a primitive polynomial has
order `|k| - 1`. -/
lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) := by
  -- With `q = |k|`, the product is `ξ ^ e` for a root `ξ` of order `q ^ r - 1` and the
  -- geometric sum `e`, and `e * (q - 1) = q ^ r - 1`.
  obtain ⟨-, -, ξ, hξ, h_prim⟩ := id hc
  rw [← hc.pow_geom_sum_eq_prod_aroots hξ]
  exact h_prim.pow (Nat.sub_pos_of_lt hc.two_le_card_pow)
    (geom_sum_mul_of_one_le Nat.card_pos r).symm

/-- The polynomial `c` is an allowed polynomial: a label of degree `r` over `k` that has no root `x`
in `k` with `x ^ M = 1`. -/
def IsAllowedPolynomial (M r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ ∀ x : k, x ^ M = 1 → ¬c.IsRoot x

omit [Finite k] in
lemma IsAllowedPolynomial.isLabel {M : ℕ} (hc : IsAllowedPolynomial M r c) : IsLabel r c := hc.1

omit [Finite k] in
/-- An allowed polynomial does not vanish at an `M`-th root of unity of `k`. -/
lemma IsAllowedPolynomial.not_isRoot {M : ℕ} (hc : IsAllowedPolynomial M r c) {x : k}
    (hx : x ^ M = 1) :
    ¬c.IsRoot x := hc.2 x hx

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → Type*} [∀ w, Field (k w)]
  [∀ w, Finite (k w)]

open scoped Classical in
/-- The good tuples of labels of degree `r`, one label over each field `k w`: every label is
allowed (no root of it in its base field is an `M`-th root of unity), and at least one is
primitive. -/
noncomputable def goodTuples (M r : ℕ) : Finset (∀ w : ι, (k w)[X]) :=
  {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
    (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧ ∃ w : ι, IsPrimitivePolynomial r (c w)}

/-- A tuple `(c_w)` of polynomials over finite fields `k w` is good for `M` and `r` exactly when
every `c_w` is allowed and some `c_w` is primitive. -/
lemma mem_goodTuples {M r : ℕ} {c : ∀ w : ι, (k w)[X]} :
    c ∈ goodTuples M r ↔ (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧
      ∃ w : ι, IsPrimitivePolynomial r (c w) := by
  classical
  refine mem_filter.trans <| and_iff_right_of_imp fun ⟨h_allowed, _⟩ ↦
    Fintype.mem_piFinset.2 fun w ↦ ?_
  obtain ⟨h_monic, -, h_deg, -⟩ := (h_allowed w).isLabel
  simp [monicsOfDegree, h_monic, h_deg]

end

end FiniteGL
