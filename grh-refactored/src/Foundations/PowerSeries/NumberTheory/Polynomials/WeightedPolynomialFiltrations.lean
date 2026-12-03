module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Weighted polynomial filtrations

Adic and Gauss filtrations control the coefficients of polynomial substitutions and matrix products.
-/

open FormalSeries MatrixAlgebra SchurModule

namespace FormalSeries.IsRealFiltration
end FormalSeries.IsRealFiltration

@[expose] public section

namespace FormalSeries

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  Iff.rfl

instance (w : R) : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem s t x y hx hy :=
    calc w ^ ⌈s + t⌉₊ ∣ w ^ (⌈s⌉₊ + ⌈t⌉₊) := pow_dvd_pow w (ceil_add_le s t)
      _ ∣ x • y := by simpa [pow_add] using mul_dvd_mul hx hy
  antitone s t hst x hx := (pow_dvd_pow w (ceil_mono hst)).trans hx

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by
  by_cases hx : x = 0 <;> simp_all [ceil_eq_zero.2]

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  classical grind [mem_gaussFiltration_iff, coeff_monomial, zero_mem]

lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := monomial_mem_gaussFiltration (by simpa)

open scoped Classical in
instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem s t f g hf hg α := by
    -- The coefficient at `α` is a sum of products of coefficients at `β`, `γ` with `β + γ = α`.
    rw [coeff_mul]
    refine sum_mem fun (β, γ) hβγ ↦ ?_
    obtain rfl : β + γ = α := by simpa using hβγ
    simpa [add_sub_add_comm] using mul_mem_graded (hf β) (hg γ)
  antitone s t hst f hf α := antitone (sub_le_sub_right hst _) (hf α)

/-- Substitution respects weights. Let `G` be a filtration of the `R`-algebra `A` such that the
algebra map sends `F t` into `G t`, and let `f` lie in the level `t` of the Gauss filtration for
`F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions with `χ X_i` in `G (c i)`
and `ψ X_i - χ X_i` in `G (c i + ε)` for `ε ≥ 0`. Then `ψ f` lies in `G t` and `ψ f - χ f` in
`G (t + ε)`. -/
lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {ε : ℝ} (hε : 0 ≤ ε) {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + ε))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + ε) := by
  classical
  -- Induction on `f`: degrees in the filtration add in products, so a gain of `ε` on one
  -- factor is a gain of `ε` on the product.
  induction f using induction_on'' generalizing t with
  | C x => simpa using hF (hf 0)
  | monomial_add α x f hα _ ih_f ih_monomial =>
    -- both summands lie in `gaussFiltration F c t`, since `α` is not in the support of `f`
    have h_monomial : monomial α x ∈ gaussFiltration F c t :=
      monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 hα] using hf α)
    have h_rest : f ∈ gaussFiltration F c t := (add_mem_cancel_left h_monomial).1 hf
    simpa [add_sub_add_comm, add_mem (ih_monomial h_monomial).1 (ih_f h_rest).1] using
      add_mem (ih_monomial h_monomial).2 (ih_f h_rest).2
  | mul_X p i ih =>
    have hp : p ∈ gaussFiltration F c (t - c i) := fun α ↦ by
      have h_level : t - c i - weight c α = t - weight c (α + .single i 1) := by
        simp [weight_single, sub_add_eq_sub_sub_swap]
      rw [h_level, ← coeff_mul_X α i p]
      exact hf _
    obtain ⟨hψp, h_diff⟩ : ψ p ∈ G (t - c i) ∧ ψ p - χ p ∈ G (t - c i + ε) := ih hp
    have hψX : ψ (X i) ∈ G (c i) := by simpa using add_mem (hχ i) (antitone (le_add_of_nonneg_right hε) (hψ i))
    refine ⟨by simpa using mul_mem_graded hψp hψX, ?_⟩
    rw [show ψ (p * X i) - χ (p * X i) =
      (ψ p - χ p) * χ (X i) + ψ p * (ψ (X i) - χ (X i)) by simp [sub_mul, mul_sub]]
    exact add_mem
      (by simpa only [add_right_comm (t - c i) ε (c i), sub_add_cancel] using
        mul_mem_graded h_diff (hχ i))
      (by simpa [← add_assoc] using mul_mem_graded hψp (hψ i))

end Filtration

open Fintype Function List

section MatrixBounds

variable {k n : ℕ} {R O : Type} [CommRing R] [CommRing O]

/-- Let each entry of row `b` of `M` lie in `G (x b - v)` for the filtration `G`, where `v ≥ 0` and
the `x b` add up to `0`. Then each entry of row `b` of the transposed adjugate `M.adjugateᵀ` (the
cofactor matrix) lies in `G (-x b - k * v)`. -/
lemma adjugate_transpose_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {M : Matrix (Fin k) (Fin k) R} {x : Fin k → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hx_sum : ∑ b : Fin k, x b = 0) (hM : ∀ b c : Fin k, M b c ∈ G (x b - v)) (b c : Fin k) :
    M.adjugateᵀ b c ∈ G (-x b - k * v) := by
  -- A cofactor in row `b` is a sum of products of entries of the other rows.
  let level : Fin k → ℝ := update (fun i : Fin k ↦ x i - v) b 0
  have h_entry (i j : Fin k) : M.updateRow b (Pi.single c 1) i j ∈ G (level i) := by
    obtain rfl | hi := eq_or_ne i b
    · simp only [updateRow_self, Pi.single_apply, level, Function.update_self]
      split_ifs
      exacts [one_mem_graded G, zero_mem _]
    · simpa [level, hi] using hM i j
  have h_sum : ∑ i : Fin k, level i = -x b - k * v + v := by
    simp [level, Finset.sum_update_of_mem, Finset.sum_sub_distrib, hx_sum, Finset.card_sdiff,
      cast_pred b.pos]
    ring
  rw [transpose_apply, adjugate_apply, ← det_transpose, det_apply]
  exact sum_mem fun π _ ↦ zsmul_mem
    (antitone (by linarith) (prod_mem_graded G level _ fun i _ ↦ h_entry i (π i))) _

/-- Let the entries of row `b` of `M` have level `y b` in the filtration `G`. Rows and columns of
the `n`-th symmetric power of `M` are indexed by exponent vectors of degree `n`, and row `β` has
level `∑ b, β b * y b`. -/
lemma symPowMatrix_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {M : Matrix (Fin k) (Fin k) R} {y : Fin k → ℝ} (hM : ∀ b c : Fin k, M b c ∈ G (y b))
    (β γ : Monomials (Fin k) n) : symPowMatrix n M β γ ∈ G (weight y β.val) := by
  -- Give the variable `b` the weight `-y b`. The image of each variable has Gauss level `0`, hence
  -- so has the image of each monomial.
  have h_var (c : Fin k) : ∑ b : Fin k, M b c • X b ∈ gaussFiltration G (-y) 0 := by
    refine sum_mem fun b _ ↦ ?_
    rw [X, smul_monomial, smul_eq_mul, mul_one]
    exact monomial_mem_gaussFiltration (by simpa [weight_single] using hM b c)
  have h_monomial : linSubst M (monomial γ.val 1) ∈ gaussFiltration G (-y) 0 := by
    simpa [linSubst, bind₁_monomial] using
      prod_pow_mem_graded (gaussFiltration G (-y)) 0 _ γ.val fun c _ ↦ h_var c
  change (linSubst M (monomial γ.val 1)).coeff β.val ∈ G (weight y β.val)
  simpa [weight_eq_sum] using h_monomial β.val

/-- Filtration levels add up along a product. Suppose that for `d < m` each entry `(b, c)` of `A d`
lies in `G (α (d + 1) b - α d c - u)` for the filtration `G`, and that `α 0 b ≤ u` for all `b`. Then
each entry of row `b` of `A (m - 1) * ⋯ * A 0` lies in `G (α m b - (m + 1) * u)`. -/
lemma reverse_prod_map_range_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {A : ℕ → Matrix (Fin k) (Fin k) R} {α : ℕ → Fin k → ℝ} {u : ℝ} {m : ℕ}
    (hα_zero : ∀ b : Fin k, α 0 b ≤ u)
    (hA : ∀ d < m, ∀ b c : Fin k, A d b c ∈ G (α (d + 1) b - α d c - u)) (b c : Fin k) :
    ((range m).map A).reverse.prod b c ∈ G (α m b - (m + 1) * u) := by
  induction m generalizing b with
  | zero =>
    simp only [range_zero, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [antitone (by simpa using hα_zero b) (one_mem_graded G), zero_mem _]
  | succ m ih =>
    simp only [range_succ, List.map_append, List.reverse_append, List.prod_append,
      List.map_singleton, List.reverse_singleton, List.prod_singleton, Matrix.mul_apply]
    refine sum_mem fun y _ ↦ ?_
    rw [show α (m + 1) b - ((m + 1 : ℕ) + 1) * u =
      α (m + 1) b - α m y - u + (α m y - (m + 1) * u) by grind]
    exact mul_mem_graded (hA m m.lt_succ_self b y) (ih (fun d hd ↦ hA d (lt_succ_of_lt hd)) y)

/-- A polynomial has level `t` in the Gauss filtration over the `w`-adic filtration if and only if
its coefficient at each monomial `μ` is divisible by `w ^ ⌈t - weight ω μ⌉₊`. -/
lemma mem_gaussFiltration_adicFiltration_iff {σ : Type*} {w : O} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} :
    f ∈ gaussFiltration (adicFiltration w) ω t ↔
      ∀ μ : σ →₀ ℕ, w ^ ⌈t - weight ω μ⌉₊ ∣ f.coeff μ :=
  Iff.rfl

/-- If `f` lies at level `t` of the Gauss filtration with variable weights `ω` over
`adicFiltration 0`, then every monomial `μ` with `f.coeff μ ≠ 0` has `t ≤ weight ω μ`. -/
lemma le_weight_of_mem_gaussFiltration_zero {σ : Type*} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} (hf : f ∈ gaussFiltration (adicFiltration (0 : O)) ω t) {μ : σ →₀ ℕ}
    (hμ : f.coeff μ ≠ 0) : t ≤ weight ω μ := by
  by_contra! h_lt
  exact hμ (by simpa [zero_pow (ceil_pos.2 (sub_pos.2 h_lt)).ne'] using hf μ)

end MatrixBounds

end FormalSeries

end
