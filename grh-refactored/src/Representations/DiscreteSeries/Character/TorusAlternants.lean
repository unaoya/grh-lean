module

public import Representations.DiscreteSeries.HarishChandra.Parameters
public import Representations.DiscreteSeries.HighestWeightCoefficients.MaximalCompactMinors

/-!
# Torus alternants and dominant weights

Laurent alternants encode the Weyl denominator. Their leading monomials identify the
dominant weights that occur in antisymmetric torus functions.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields

namespace DiscreteSeries.HCParam
end DiscreteSeries.HCParam
namespace DiscreteSeries.Orbital
end DiscreteSeries.Orbital
namespace DiscreteSeries.Variety
end DiscreteSeries.Variety

@[expose] public section

noncomputable section

namespace DiscreteSeries.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`DiscreteSeries.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`DiscreteSeries.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open Matrix Finset Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

/-- For a tuple `x` of unit complex numbers, the algebra homomorphism from Laurent polynomials to
`ℂ` sending the monomial of exponent `γ` to `∏ x_a ^ γ_a`. -/
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ :=
  lift ℂ ℂ (n → ℤ)
    { toFun (γ : Multiplicative (n → ℤ)) := ∏ a : n, (x a : ℂ) ^ γ.toAdd a
      map_one' := by simp
      map_mul' := by simp [zpow_add₀, prod_mul_distrib] }

omit [DecidableEq n] in
/-- The value of a Laurent polynomial `P` at `x` is the sum over the exponents `γ` of the
coefficient at `γ` times the monomial `∏ x_a ^ γ_a`. -/
lemma torusEval_eq_sum (x : n → Circle) (P : ℂ[n → ℤ]) :
    torusEval x P = P.coeff.sum fun (γ : n → ℤ) (c : ℂ) ↦ c * ∏ a : n, (x a : ℂ) ^ γ a := by
  simp [torusEval, lift_apply']

/-- The finite set of pairs of indices `(a, b)` with `ε a = 1` and `ε b = -1`. -/
def oppositePairs (ε : n → ℤˣ) : Finset (n × n) :=
  univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

omit [DecidableEq n] in
lemma mem_oppositePairs {ε : n → ℤˣ} {p : n × n} :
    p ∈ oppositePairs ε ↔ ε p.1 = 1 ∧ ε p.2 ≠ 1 := by
  simp [oppositePairs]

/-- The Laurent polynomial `∑ sgn(w) x ^ (l ∘ w)`, summed over the permutations `w` that preserve
the signs `ε` (the Weyl group of `K`). -/
def alternant (ε : n → ℤˣ) (l : n → ℤ) : ℂ[n → ℤ] :=
  ∑ w : Perm n, if ε ∘ w = ε then AddMonoidAlgebra.single (l ∘ w) w.sign else 0

/-- The function `t` on `ℤⁿ` is antisymmetric under the Weyl group of `K`:
`t (γ ∘ w) = sgn(w) t γ` for the permutations `w` preserving the signs `ε`. -/
def IsWeylAntisymm (ε : n → ℤˣ) (t : (n → ℤ) → ℂ) : Prop :=
  ∀ w : Perm n, ε ∘ w = ε → ∀ γ : n → ℤ, t (γ ∘ w) = w.sign * t γ

/-- The monoid of pairs `(a, P)`, where `P` is a Laurent polynomial with coefficient `1` at `x ^ a`,
all exponents `γ` of `P` are nonnegative, and every `γ` other than `a` has a lower level:
`l ⬝ᵥ γ < l ⬝ᵥ a`. -/
def leadingMonomials (l : n → ℤ) : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) where
  carrier :=
    {p : Multiplicative (n → ℤ) × ℂ[n → ℤ] |
      p.2.coeff p.1.toAdd = 1 ∧
      ∀ γ : n → ℤ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ l ⬝ᵥ γ < l ⬝ᵥ p.1.toAdd)}
  mul_mem' {a b} := by
    -- An exponent of the product is a sum of exponents of the factors. Levels add, so the sum of
    -- the two top exponents arises in one way only and every other sum has a lower level.
    have h_supp (γ : n → ℤ) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y : n → ℤ, a.2.coeff y ≠ 0 ∧ ∃ z : n → ℤ, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    simp
    grind [UniqueAdd, add_nonneg, coeff_mul_add_of_uniqueAdd, dotProduct_add,
      dotProduct_add l a.1.toAdd b.1.toAdd]
  one_mem' := by simp [← Finsupp.mem_support_iff]

omit [DecidableEq n] in
lemma mem_leadingMonomials_iff (l : n → ℤ) {a : n → ℤ} {P : ℂ[n → ℤ]} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials l ↔
      P.coeff a = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = a ∨ l ⬝ᵥ γ < l ⬝ᵥ a) :=
  Iff.rfl

/-- If `l b < l a`, then `x_a` is the monomial of highest level `l ⬝ᵥ γ` of the binomial
`x_a - x_b`. -/
lemma single_sub_single_mem_leadingMonomials (l : n → ℤ) {a b : n} (h_lt : l b < l a) :
    (Multiplicative.ofAdd (Pi.single a 1),
      (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1 : ℂ[n → ℤ])) ∈ leadingMonomials l := by
  have h_level : l ⬝ᵥ Pi.single b 1 < l ⬝ᵥ Pi.single a 1 := by simpa using h_lt
  refine (mem_leadingMonomials_iff l).2
    ⟨by simp [ne_of_apply_ne (l ⬝ᵥ ·) h_level.ne], fun γ hγ ↦ ?_⟩
  obtain rfl | rfl : γ = Pi.single a 1 ∨ γ = Pi.single b 1 := by
    contrapose! hγ
    simp [hγ.1.symm, hγ.2.symm]
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inl rfl⟩
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inr h_level⟩

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

open DiscreteSeries.HCParam in
/-- The Laurent polynomial `∏ (x_a - x_b)` over the pairs `(a, b)` with `r (ε a) (ε b)` and
`l b < l a`. It is a partial Weyl denominator (Vandermonde product) for the order given by `l`. -/
def _root_.DiscreteSeries.HCParam.rootProd : ℂ[n → ℤ] :=
  ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

open DiscreteSeries.HCParam in
/-- The number of `b` with `r (ε a) (ε b)` and `l b < l a`. As a function of `a`, it is the exponent
of the product of the first terms `x_a` of the factors of `DiscreteSeries.HCParam.rootProd l r`. -/
def _root_.DiscreteSeries.HCParam.lowerCount (a : n) : ℤ := (#{b : n | r (ε a) (ε b) ∧ l b < l a} : ℤ)

open DiscreteSeries.HCParam in
omit [DecidableEq n] in
lemma _root_.DiscreteSeries.HCParam.lowerCount_nonneg (a : n) : 0 ≤ l.lowerCount r a :=
  Nat.cast_nonneg _

open DiscreteSeries.HCParam in
omit [DecidableEq n] in
lemma _root_.DiscreteSeries.HCParam.lowerCount_le_card (a : n) : l.lowerCount r a ≤ Fintype.card n :=
  Nat.cast_le.2 (card_le_univ _)

/-! ### Top monomials, alternants and class functions -/

/-- Let the level `o` keep the strict order of `l`. Then `l.rootProd r`, the product of
`x_a - x_b` over `r (ε a) (ε b)` and `l b < l a`, is a polynomial whose only monomial of highest
level `o ⬝ᵥ γ` has exponent `l.lowerCount r` (the number of such `b`) and coefficient `1`. -/
lemma rootProd_mem_leadingMonomials (o : n → ℤ) (h_order : ∀ a b : n, l b < l a → o b < o a) :
    (Multiplicative.ofAdd (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := by
  -- `l.rootProd r` is a product of binomials `x_a - x_b` with `o b < o a`, each with top monomial
  -- `x_a`. The exponents of the `x_a` add up to `l.lowerCount r`, and `leadingMonomials o` is
  -- closed under products.
  have h_exponent : l.lowerCount r =
      ∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a, (Pi.single a 1 : n → ℤ) := by
    simp [pi_eq_sum_univ' (l.lowerCount r), lowerCount]
  rw [h_exponent, rootProd]
  simp_rw [ofAdd_sum, prod_mk_prod]
  refine prod_mem fun a _ ↦ prod_mem fun b hb ↦ ?_
  obtain ⟨-, -, h_lt⟩ := mem_filter.1 hb
  exact single_sub_single_mem_leadingMonomials o (h_order a b h_lt)

/-- The value at `x` of `l.rootProd r` is the product of `x a - x b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`. -/
lemma torusEval_rootProd (x : n → Circle) :
    torusEval x (l.rootProd r) =
      ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a, (x a - x b : ℂ) := by
  simp [torusEval, rootProd, Pi.single_apply]

/-- The product `l.rootProd r` of binomials `x_a - x_b` with `l b < l a` does not vanish at a point
of the torus with distinct coordinates. -/
lemma torusEval_rootProd_ne_zero {x : n → Circle} (hx : Injective x) :
    torusEval x (l.rootProd r) ≠ 0 := by
  -- The value is a product of differences `x a - x b` with `l b < l a`, so `a ≠ b`.
  rw [torusEval_rootProd]
  exact prod_ne_zero_iff.2 fun a _ ↦ prod_ne_zero_iff.2 fun b hb ↦
    sub_ne_zero.2 (Circle.coe_injective.ne (hx.ne (by grind)))

/-- The coefficient of `x ^ γ` in the alternant of `ν` is the sum of the signs of the permutations
`w` that preserve `ε` and satisfy `ν ∘ w = γ`. -/
lemma alternant_apply (γ : n → ℤ) :
    (alternant ε ν).coeff γ = ∑ w : Perm n, if ε ∘ w = ε ∧ ν ∘ w = γ then (w.sign : ℂ) else 0 := by
  simp [alternant, ite_and, Finsupp.single_apply, sum_ite]

/-- At a point `x` of the torus, the alternant of `ν` is the determinant of the matrix with
`(a, b)` entry `x a ^ ν b` if `ε a = ε b` and `0` otherwise. -/
lemma torusEval_alternant (x : n → Circle) :
    torusEval x (alternant ε ν) =
      det (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0) := by
  calc torusEval x (alternant ε ν)
    _ = ∑ w : Perm n, if ε ∘ w = ε then (w.sign : ℂ) * ∏ a : n, (x a : ℂ) ^ ν (w a) else 0 := by
      simp [alternant, torusEval, apply_ite (lift ℂ ℂ (n → ℤ) _)]
    _ = ∑ w : Perm n, (w.sign : ℂ) * ∏ a : n, if ε a = ε (w a) then (x a : ℂ) ^ ν (w a) else 0 := by
      simp [prod_ite_zero, funext_iff, eq_comm]
    _ = _ := by simp [← det_transpose (Matrix.of _), det_apply']

section

omit [DecidableEq n]

@[fun_prop]
lemma continuous_torusEval : Continuous fun x : n → Circle ↦ torusEval x P := by continuity

/-- A Laurent polynomial is determined by its values on the torus. -/
lemma eq_of_torusEval_eq (h_eval : ∀ x : n → Circle, torusEval x P = torusEval x Q) : P = Q := by
  -- On the unit torus the monomials are the characters `mFourier`, which are orthonormal in `L²`,
  -- hence linearly independent.
  have h_indep : LinearIndependent ℂ (mFourier (d := n)) :=
    orthonormal_mFourier.linearIndependent.of_comp _
  have h_value (R : ℂ[n → ℤ]) (t : UnitAddTorus n) :
      Finsupp.linearCombination ℂ mFourier R.coeff t = torusEval (fun a ↦ (t a).toCircle) R := by
    simp [torusEval_eq_sum, Finsupp.sum, Finsupp.linearCombination, mFourier, toCircle_zsmul]
  exact ext (h_indep (ContinuousMap.ext fun t ↦ by rw [h_value, h_value, h_eval]))

/-- Weierstrass approximation on a torus: Laurent polynomials are uniformly dense in the
continuous complex functions on (S¹)ⁿ. -/
lemma denseRange_torusEval :
    DenseRange fun P : ℂ[n → ℤ] ↦ ContinuousMap.mk fun x : n → Circle ↦ torusEval x P := by
  -- Transport the density of the span of the characters `mFourier` on `UnitAddTorus n` along
  -- the homeomorphism with `n → Circle`.
  let φ : UnitAddTorus n ≃ₜ (n → Circle) := .piCongrRight fun _ ↦ homeomorphCircle (by simp)
  let Φ : C(UnitAddTorus n, ℂ) ≃ₜ C(n → Circle, ℂ) := φ.arrowCongr (.refl ℂ)
  -- The characters `mFourier` span a dense subspace.
  refine (Φ.isDenseEmbedding.dense_image.2 fun _ ↦ span_mFourier_closure_eq_top.ge ⟨⟩).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  -- The combination of characters with coefficients `c` becomes the Laurent polynomial `⟨c⟩`.
  refine ⟨⟨c⟩, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := φ.surjective x
  have h_apply (g : C(UnitAddTorus n, ℂ)) : Φ g (φ t) = g t := by simp [Φ, Homeomorph.arrowCongr]
  rw [h_apply]
  simp [φ, homeomorphCircle_apply, torusEval_eq_sum, Finsupp.sum, mFourier, toCircle_zsmul]

/-- Permuting the coordinates of the point is the same as permuting the exponents of `P`. -/
lemma torusEval_comp_perm (x : n → Circle) :
    torusEval (x ∘ w) P = torusEval x ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩ := by
  have h_monomial (γ : n → ℤ) : ∏ a : n, (x (w a) : ℂ) ^ γ a = ∏ a : n, (x a : ℂ) ^ γ (w.symm a) :=
    Fintype.prod_equiv w _ _ (by simp)
  simp [torusEval_eq_sum, h_monomial]

/-- Permuting the variables by `w` multiplies the values of `P` on the torus by `c` exactly when
permuting the exponents by `w` multiplies the coefficients of `P` by `c`. -/
lemma torusEval_comp_eq_mul_iff {c : ℂ} :
    (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
  -- Both sides say that `P` with its exponents permuted by `w` is `c • P`: the left side by
  -- `torusEval_comp_perm` and `eq_of_torusEval_eq`, the right side coefficient by coefficient.
  let P' : ℂ[n → ℤ] := ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩
  have h_coeff (ν : n → ℤ) : P'.coeff ν = P.coeff (ν ∘ w) := rfl
  calc (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P)
    _ ↔ ∀ x : n → Circle, torusEval x P' = torusEval x (c • P) := by simp [torusEval_comp_perm, P']
    _ ↔ P' = c • P := ⟨eq_of_torusEval_eq, fun h _ ↦ by rw [h]⟩
    _ ↔ ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
      simp [← coeff_inj, Finsupp.ext_iff, h_coeff]

end

/-- Alternants are antisymmetric under the Weyl group of `K`: the coefficient of `x ^ γ` in
`alternant ε ν` is antisymmetric as a function of `γ`. -/
lemma isWeylAntisymm_alternant : IsWeylAntisymm ε (alternant ε ν).coeff := by
  -- By `torusEval_comp_eq_mul_iff` it is enough to permute `x`. This permutes the rows of the
  -- determinant in `torusEval_alternant`, which multiplies it by `w.sign`.
  intro w hw
  refine (torusEval_comp_eq_mul_iff w).1 fun x ↦ ?_
  rw [torusEval_alternant, torusEval_alternant, ← det_permute]
  congr with a b
  simp [show ε (w a) = ε a from congrFun hw a]

/-- Let `K = maxCompactU ε`, and let `diagTorusK x` be the diagonal matrix with entries `x`. If `f`
on the torus and `d` on `K` satisfy `d (y * diagTorusK x * y⁻¹) = f x` for all `y` and `x`, then `f`
is invariant under every permutation `w` of the coordinates that preserves the signs `ε`. -/
lemma apply_comp_perm_of_conj_invariant {w : Perm n} (x : n → Circle) (hw : ε ∘ w = ε)
    {d : maxCompactU ε → ℂ} {f : (n → Circle) → ℂ}
    (h_inv : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = f x) :
    f (x ∘ w) = f x := by
  -- The permutation matrix `y` of `w` lies in `maxCompactU ε` and conjugates `diagTorusK (x ∘ w)`
  -- to `diagTorusK x`.
  let g : GL n ℂ := permMatrixHom.toHomUnits w
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_form : (g : Matrix n n ℂ)ᴴ * signMatrix ε * g = signMatrix ε := by
    simp [g, ← Matrix.ext_iff, diagonal, Matrix.mul_apply, sum_ite, hw_apply]
  have h_unitary : (g : Matrix n n ℂ)ᴴ * 1 * g = 1 := by
    simp [g, ← Matrix.ext_iff, Matrix.mul_apply, sum_ite, Matrix.one_apply]
  let y : maxCompactU ε := ⟨⟨g, h_form⟩, h_unitary⟩
  have h_conj : y * diagTorusK (x ∘ w) * y⁻¹ = diagTorusK x := by
    ext
    simp [y, g, ← map_inv, diagonal, Matrix.mul_apply, sum_ite]
  rw [← h_inv y, h_conj, ← h_inv 1, one_mul, inv_one, mul_one]

/-- For injective `l`, the product `l.rootProd Ne` of `x a - x b` over `ε a ≠ ε b` and `l b < l a`
(the positive noncompact roots) is, up to a sign that does not depend on `x`, the product of
`x a - x b` over the pairs `oppositePairs ε` with `ε a = 1`, `ε b = -1`. -/
lemma torusEval_rootProd_noncompact {l : HCParam ε} (hl : l.Injective) (x : n → Circle) :
    torusEval x (l.rootProd Ne) =
      (∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then 1 else -1) *
        ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) := by
  -- A pair `(a, b)` with `ε a ≠ ε b` and `l b < l a` lies in `oppositePairs ε` or does so after a
  -- swap, and the swap changes the sign of `x a - x b`.
  let roots : Finset (n × n) := {p | ε p.1 ≠ ε p.2 ∧ l p.2 < l p.1}
  have h_opp (a b : n) : ε a ≠ ε b ↔ (ε a = 1 ↔ ε b ≠ 1) := by
    grind [units_eq_one_or (ε a), units_eq_one_or (ε b)]
  calc torusEval x (l.rootProd Ne)
    _ = ∏ p ∈ roots, (x p.1 - x p.2 : ℂ) :=
      (torusEval_rootProd l _ x).trans (prod_finset_product' roots univ _ (by simp [roots])).symm
    _ = ∏ p ∈ oppositePairs ε, (if l p.2 < l p.1 then 1 else -1) * (x p.1 - x p.2 : ℂ) := by
      refine prod_nbij' (fun p ↦ if ε p.1 = 1 then p else p.swap)
        (fun p ↦ if l p.2 < l p.1 then p else p.swap) ?_ ?_ ?_ ?_ ?_
      -- Each of the five conditions is a case split on the signs and on the order of `l a`, `l b`.
      all_goals
        rintro ⟨a, b⟩
        grind [mem_oppositePairs]
    _ = _ := prod_mul_distrib

/-- For injective `l`, the values of the product `l.rootProd Ne` over the positive noncompact roots
are invariant under the permutations `w` of the coordinates that preserve the signs `ε`. -/
lemma torusEval_rootProd_noncompact_comp {l : HCParam ε} {w : Perm n} (hl : l.Injective)
    (hw : ε ∘ w = ε) (x : n → Circle) :
    torusEval (x ∘ w) (l.rootProd Ne) = torusEval x (l.rootProd Ne) := by
  -- In the formula `torusEval_rootProd_noncompact` the signs do not depend on `x`, and `w` permutes
  -- the pairs of `oppositePairs ε`.
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_perm : ∏ p ∈ oppositePairs ε, ((x ∘ w) p.1 - (x ∘ w) p.2 : ℂ) =
      ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) :=
    prod_equiv (w.prodCongr w) (by simp [mem_oppositePairs, hw_apply]) (by simp)
  rw [torusEval_rootProd_noncompact hl, torusEval_rootProd_noncompact hl, h_perm]

/-! ### Antisymmetric functions and dominant weights -/

/-- Let `l` be injective and let `δ = l.lowerCount Eq` count, at `a`, the `b` with `ε a = ε b` and
`l b < l a`. For weights `ν` and `ν'` that are monotone in `l` on each class of `ε` (dominant), the
coefficient of the alternant of `ν + δ` at `ν' + δ` is `1` if `ν' = ν` and `0` otherwise. -/
lemma alternant_coeff_of_isKDominant {l : HCParam ε} {ν ν' : n → ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (hν' : IsKDominant ε (-l) ν') :
    (alternant ε (ν + l.lowerCount Eq)).coeff (ν' + l.lowerCount Eq) = if ν' = ν then 1 else 0 := by
  -- Both `ν + δ` and `ν' + δ` are strictly dominant, so `(ν + δ) ∘ w = ν' + δ` forces `w = 1`.
  set δ : n → ℤ := l.lowerCount Eq
  have h_strict {μ : n → ℤ} {i j : n} (hμ : IsKDominant ε (-l) μ) (hε : ε i = ε j)
      (hji : l j < l i) : (μ + δ) j < (μ + δ) i := by
    -- `δ j < δ i`: the indices below `j` are below `i`, and `j` is below `i` but not below itself.
    exact add_lt_add_of_le_of_lt (hμ i j hε (neg_lt_neg hji)) (ofNat_lt.2 (card_lt_card
      ((ssubset_iff_of_subset (by grind)).2 ⟨j, by simp [hε, hji], by simp⟩)))
  rw [alternant_apply, sum_eq_single 1 (fun w _ h_ne ↦ ite_eq_right ?_) (by simp)]
  · simp [comm]
  rintro ⟨hw, h_eq⟩
  -- Let `i` be the moved index of largest `l`, and `w j = i`; `w i` and `j` are moved too.
  obtain ⟨i, hi, h_max⟩ := w.support.exists_max_image l
    (nonempty_of_ne_empty (mt Perm.support_eq_empty_iff.1 h_ne))
  obtain ⟨j, hj⟩ := w.surjective i
  have hwi_ne : w i ≠ i := Perm.mem_support.1 hi
  have hwi : l (w i) < l i :=
    (h_max (w i) (Perm.apply_mem_support.2 hi)).lt_of_ne (hl.ne hwi_ne)
  have hji : l j < l i := (h_max j (by grind [Perm.mem_support])).lt_of_ne (hl.ne (by grind))
  apply lt_irrefl ((ν' + δ) i)
  calc (ν' + δ) i = (ν + δ) (w i) := (congrFun h_eq i).symm
    _ < (ν + δ) i := h_strict hν (congrFun hw i).symm hwi
    _ = (ν' + δ) j := by rw [← h_eq, Function.comp_apply, hj]
    _ < (ν' + δ) i := h_strict hν' (by simpa [hj] using congrFun hw j) hji

omit [Fintype n] [DecidableEq n] in
/-- Let `l` be injective. Every exponent `γ` can be sorted by a permutation `w` that preserves the
signs `ε`: the exponent `γ ∘ w` is monotone in `l` on each class of `ε`. -/
lemma exists_perm_comp_eq_and_apply_le_apply [Finite n] {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ w : Perm n, ε ∘ w = ε ∧ ∀ a b : n, ε a = ε b → l a ≤ l b → γ (w a) ≤ γ (w b) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  -- Order the indices by `l` and let `w` make `γ ∘ w` lexicographically least. An inversion
  -- could be removed by a swap, which makes `γ ∘ w` smaller.
  let : LinearOrder n := LinearOrder.lift' l hl
  obtain ⟨w, hw, h_min⟩ := exists_min_image {w : Perm n | ε ∘ w = ε} (fun w ↦ toLex (γ ∘ w))
    ⟨1, by simp⟩
  simp only [mem_filter_univ] at hw h_min
  refine ⟨w, hw, fun a b hε hab ↦ not_lt.1 fun h_lt ↦ ?_⟩
  have h_swap : ε ∘ ⇑(w * swap a b) = ε := by
    rw [Perm.coe_mul, ← comp_assoc, hw, comp_swap_eq_update]
    simp [hε]
  exact (h_min _ h_swap).not_gt (Pi.lex_desc (f := γ ∘ w) hab h_lt)

omit [DecidableEq n] in
/-- Let `l` be injective and `γ` strictly monotone in `l` on each class of `ε`. Then
`γ - l.lowerCount Eq` is still monotone in `l` on each class (dominant); here `l.lowerCount Eq a`
counts the `b` with `ε a = ε b` and `l b < l a`. -/
lemma isKDominant_sub_lowerCount {l : HCParam ε} (hl : l.Injective) {γ : n → ℤ}
    (h_strict : ∀ a b : n, ε a = ε b → l a < l b → γ a < γ b) :
    IsKDominant ε (-l) (γ - l.lowerCount Eq) := by
  classical
  intro i j hε hji
  -- The indices `b` of the class with `l j ≤ l b < l i` have distinct values `γ b` in
  -- `[γ j, γ i)`, so there are at most `γ i - γ j` of them.
  let below (a : n) : Finset n := {b | ε a = ε b ∧ l b < l a}
  replace hji : l j < l i := by simpa using hji
  have h_maps : Set.MapsTo γ ↑(below i \ below j) ↑(Ico (γ j) (γ i)) := fun _ ↦ by grind
  have h_injOn : Set.InjOn γ ↑(below i \ below j) := fun _ ↦ by grind
  have h_card : #(below i \ below j) ≤ #(Ico (γ j) (γ i)) :=
    card_le_card_of_injOn γ h_maps h_injOn
  have h_sdiff : (#(below i \ below j) : ℤ) = #(below i) - #(below j) := cast_card_sdiff (by grind)
  have h_Ico : (#(Ico (γ j) (γ i)) : ℤ) = γ i - γ j :=
    card_Ico_of_le _ _ (h_strict j i hε.symm hji).le
  change γ j - #(below j) ≤ γ i - #(below i)
  lia

/-- Let `l` be injective and let `l.lowerCount Eq a` count the `b` with `ε a = ε b` and `l b < l a`.
For every exponent `γ` there are an integer `s` and a weight `ν`, monotone in `l` on each class of
`ε` (dominant), such that `t γ = s * t (ν + l.lowerCount Eq)` for every function `t` that is
antisymmetric under the permutations preserving `ε`. -/
lemma exists_sign_isKDominant {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ (s : ℤ) (ν : n → ℤ), IsKDominant ε (-l) ν ∧
      ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq) := by
  by_cases! h_inj : ∃ i j : n, ε i = ε j ∧ γ i = γ j ∧ i ≠ j
  · -- An odd element of the Weyl group fixes `γ`, so `t γ = -t γ`.
    obtain ⟨i, j, hε, hγ, hij⟩ := h_inj
    refine ⟨0, 0, by simp [IsKDominant], fun t ht ↦ ?_⟩
    have h_neg : t γ = -t γ := by
      simpa [show γ ∘ swap i j = γ from funext (apply_swap_eq_self hγ), hij] using
        ht (swap i j) (funext (apply_swap_eq_self hε)) γ
    simpa using self_eq_neg.1 h_neg
  -- Otherwise `γ` is injective on each class of `ε`, and sorting makes it strictly monotone.
  obtain ⟨w, hw, h_mono⟩ := exists_perm_comp_eq_and_apply_le_apply hl γ
  have h_strict (a b : n) (hε : ε a = ε b) (hab : l a < l b) : (γ ∘ w) a < (γ ∘ w) b := by
    refine (h_mono a b hε hab.le).lt_of_ne fun h_eq ↦ hab.ne (congrArg l (w.injective ?_))
    exact h_inj (w a) (w b) ((congrFun hw a).trans (hε.trans (congrFun hw b).symm)) h_eq
  refine ⟨w.sign, γ ∘ w - l.lowerCount Eq, isKDominant_sub_lowerCount hl h_strict, fun t ht ↦ ?_⟩
  rw [sub_add_cancel, ht w hw]
  simp [← mul_assoc, ← cast_mul]

end LaurentAlternants

end DiscreteSeries.Orbital

end
