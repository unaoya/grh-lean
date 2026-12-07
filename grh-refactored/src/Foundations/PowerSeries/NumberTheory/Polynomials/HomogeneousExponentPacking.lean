module

public import Foundations.PowerSeries.General.Algebra.HomogeneousMonomials
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Packing polynomials by exponent residues

Index the monomials that have the same degree in each group of variables, and
pack a family of polynomials into one polynomial by their exponent classes.
-/

open SchurModule

@[expose] public section

namespace FormalSeries

open MvPolynomial Finset Fintype Nat Finsupp

/-- The exponents of the monomials that are homogeneous of degree `n` in each of the `N` letters,
with `k` variables in each letter. -/
abbrev Exponents (N k n : ℕ) : Type := ZMod N → Monomials (Fin k) n

/-- By symmetry in the variables, the entry at any variable `x = (b, s)` has the mean `n / k` over
all exponents (`FormalSeries.Exponents`: `N`-tuples of exponents of monomials of degree `n` in `k` variables,
read at `x` by `SchurModule.exponentOf`). -/
lemma mul_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponents N k n, (exponentOf β x : ℝ) =
      Fintype.card (Monomials (Fin k) n) ^ N * n := by
  -- Swapping two rows permutes the monomials.
  have h_symm (a b : Fin k) (s : ZMod N) : ∑ β : Exponents N k n, (exponentOf β (a, s) : ℝ) =
      ∑ β : Exponents N k n, (exponentOf β (b, s) : ℝ) := by
    let swapRows : Equiv.Perm (Monomials (Fin k) n) :=
      Equiv.Perm.subtypePerm (equivCongrLeft (Equiv.swap a b)).symm fun α ↦ by
        simp only [mem_finsuppAntidiag']
        simp
    have h_swap (β : Exponents N k n) : exponentOf (swapRows ∘ β) (a, s) = exponentOf β (b, s) := by
      simp [swapRows, exponentOf]
    rw [← swapRows.bijective.comp_left.sum_comp]
    simp only [h_swap]
  calc k * ∑ β : Exponents N k n, (exponentOf β x : ℝ)
      = ∑ b : Fin k, ∑ β : Exponents N k n, (exponentOf β (b, x.2) : ℝ) := by
        simp [h_symm _ x.1]
    _ = ∑ β : Exponents N k n, (n : ℝ) := by
        simp [Finset.sum_comm (γ := Fin k), exponentOf, ← cast_sum, ← degree_eq_sum,
          Monomials.degree_eq]
    _ = Fintype.card (Monomials (Fin k) n) ^ N * n := by simp

variable {N k : ℕ} {K : Type} [NeZero N] [Field K]

/-- An exponent in the class `u` modulo `m` whose degree in each letter `s` lies in
`[m k, m k + m]`: the number `m (k - ⌊(∑ b, u (b, s)) / m⌋)` is added to the entry of `u` at the
index `(a, s)`. -/
noncomputable def residueExponent (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) :
    Fin k × ZMod N →₀ ℕ :=
  equivFunOnFinite.symm fun x : Fin k × ZMod N ↦
    u x + m * if x.1 = a then k - (∑ b : Fin k, (u (b, x.2)).val) / m else 0

/-- The exponent `FormalSeries.residueExponent a u` lies in the class `u` modulo `m`. -/
lemma residueExponent_mod (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (x : Fin k × ZMod N) :
    residueExponent a u x % m = u x := by
  rw [residueExponent, equivFunOnFinite_symm_apply_apply, Nat.add_mul_mod_self_left,
    mod_eq_of_lt (u x).is_lt]

/-- The exponent `residueExponent a u` has the entries `u (b, s) < m`, with `m (k - ⌊d / m⌋)` added
where `b = a`, for `d = ∑ b, u (b, s)`. Its degree in each letter `s` lies in `[m k, m k + m]`. -/
lemma sum_residueExponent_mem_Icc (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (s : ZMod N) :
    ∑ b : Fin k, residueExponent a u (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  set d : ℕ := ∑ b : Fin k, (u (b, s)).val with hd
  have h_sum : ∑ b : Fin k, residueExponent a u (b, s) = d + m * (k - d / m) := by
    simp [residueExponent, sum_add_distrib, hd]
  have h_le : d ≤ m * k :=
    calc d ≤ ∑ _b : Fin k, m := sum_le_sum fun b _ ↦ (u (b, s)).is_lt.le
      _ = m * k := by simp [mul_comm]
  have h_split : m * (k - d / m) + m * (d / m) = m * k := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_of_le_mul h_le)]
  have h_div : m * (d / m) + d % m = d := Nat.div_add_mod d m
  have h_mod : d % m < m := Nat.mod_lt d (u (a, s)).pos
  rw [h_sum, Set.mem_Icc]
  omega

/-- Packing of a family `F` of forms of degree `n` in each letter, one for each class `u` of
exponents modulo `m`, into the polynomial `∑ u, F u (x ^ m) * x ^ γ u`, with
`γ u = FormalSeries.residueExponent a u`. -/
noncomputable def powerPacking (a : Fin k) (n m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponents N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
  ∑ u : Fin k × ZMod N → Fin m, .mulRight K (monomial (residueExponent a u) 1) ∘ₗ
    (expand m).toLinearMap ∘ₗ polyOfCoeffs ∘ₗ .proj u

/-- Substituting `x ^ m` for the variables `x` in the form with coefficients `G` multiplies its
exponents by `m`. -/
lemma expand_polyOfCoeffs {n : ℕ} (m : ℕ) (G : Exponents N k n → K) :
    expand m (polyOfCoeffs G) = ∑ δ : Exponents N k n, monomial (m • exponentOf δ) (G δ) := by
  simp [polyOfCoeffs, expand_monomial]

lemma powerPacking_apply {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} :
    powerPacking a n m F = ∑ u : Fin k × ZMod N → Fin m,
      expand m (polyOfCoeffs (F u)) * monomial (residueExponent a u) 1 := by
  simp [powerPacking]

/-- Let `F u` be forms of degree `n` in each letter `s ∈ ℤ/N`, one for each class `u` of exponents
modulo `m`. They are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`. Here
`γ u = residueExponent a u` is `u` with multiples of `m` added at the index `(a, s)` in each letter
`s`. The terms do not interfere: the coefficient of the packed polynomial at
`m • exponentOf β + γ u` is the coefficient of `F u` at `β`. -/
lemma coeff_powerPacking {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (u : Fin k × ZMod N → Fin m) (β : Exponents N k n) :
    (powerPacking a n m F).coeff (m • exponentOf β + residueExponent a u) = F u β := by
  have h_class (v : Fin k × ZMod N → Fin m) (δ : Exponents N k n)
      (h_eq : m • exponentOf δ + residueExponent a v = m • exponentOf β + residueExponent a u) :
      v = u := by
    ext x
    simpa [Nat.mul_add_mod, residueExponent_mod] using congrArg (· x % m) h_eq
  simp only [powerPacking_apply, expand_polyOfCoeffs, Finset.sum_mul, monomial_mul_monomial,
    mul_one, coeff_sum, coeff_monomial]
  rw [Fintype.sum_eq_single u fun v hv ↦
    sum_eq_zero fun δ _ ↦ ite_eq_right fun h_eq ↦ hv (h_class v δ h_eq)]
  simp [(u (a, 0)).pos.ne']

/-- Residual exponent after removing the packed multiple. -/
noncomputable def packingRemainder {n : ℕ} (m : ℕ) (δ : Exponents N k n) (α : Fin k × ZMod N →₀ ℕ) :
    Fin k × ZMod N →₀ ℕ := α - m • exponentOf δ

end FormalSeries
