module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic
public import Foundations.LinearAlgebra.General.Groups.BesselGroups

/-!
# Conjugation of matrix polynomials

Conjugating by the Levi subgroup gives the conditions on an invariant linear form.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section


namespace SchurModule.Average

open MvPolynomial Matrix IsLocalRing Finsupp Module LinearMap Submodule Finset Nat Fintype

/-! ### Conjugation and averages -/

/-- Conjugation of the generic matrix: the `O`-algebra map that substitutes `ι(a⁻¹) * X * ι(a)` for
`X`, so `X (i, j) ↦ ∑ s t, ι (a⁻¹ i s) * ι (a t j) • X (s, t)`. It is written as the linear
substitution `FormalSeries.linSubst` by the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`, whose entry at
`((s, t), (i, j))` is that coefficient. -/
noncomputable def conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (a : GL (Fin k) W) :
    MvPolynomial (Fin k × Fin k) O →ₐ[O] MvPolynomial (Fin k × Fin k) O :=
  linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)

/-- Conjugation (`conjSubst`) by the diagonal matrix `diagGL u` with unit entries `u i` scales the
variable `X (i, j)` by `ι ((u i)⁻¹ * u j)`. -/
lemma conjSubst_diagGL_X {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Fin k → Wˣ) (v : Fin k × Fin k) :
    conjSubst ι (diagGL u) (X v) =
      ι ((u v.1)⁻¹ * u v.2 : Wˣ) • (X v : MvPolynomial (Fin k × Fin k) O) := by
  rw [conjSubst, ← map_inv diagGL, coe_diagGL, coe_diagGL]
  simp [linSubst, sum_prod_type, diagonal_apply, apply_ite ι]

/-- The form `ψ ↦ c * ψ(1)`: evaluation at the identity matrix, times `c`. -/
noncomputable def evalAtOne {k : ℕ} {O : Type} [CommRing O] (c : O) :
    Dual O (MvPolynomial (Fin k × Fin k) O) :=
  c • (aeval (vec (1 : Matrix (Fin k) (Fin k) O))).toLinearMap

/-- The form `evalAtOne c` sends `ψ` to `c` times the value of `ψ` at the identity matrix. -/
lemma evalAtOne_apply {k : ℕ} {O : Type} [CommRing O] (c : O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c ψ = c * eval (vec (1 : Matrix (Fin k) (Fin k) O)) ψ := by
  simp [evalAtOne]

/-- Let `ι : W → O` be a map of commutative rings and `a ∈ GL_k(W)`. The substitution
`conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of variables does not change
`evalAtOne c ψ = c * ψ(1)`, because conjugation fixes the identity matrix. -/
lemma evalAtOne_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O) (c : O)
    (a : GL (Fin k) W) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c (conjSubst ι a ψ) = evalAtOne c ψ := by
  have hev : (aeval (vec 1)).comp (conjSubst ι a) = aeval (vec (1 : Matrix (Fin k) (Fin k) O)) := by
    ext ⟨i, j⟩
    calc _ = ∑ s : Fin k, ι (a⁻¹.val i s) * ι (a.val s j) := by
          simp [conjSubst, linSubst, sum_prod_type, Matrix.one_apply]
      _ = ι ((a⁻¹ * a).val i j) := by simp only [Units.val_mul, Matrix.mul_apply, map_sum, map_mul]
      _ = _ := by simp [Matrix.one_apply, apply_ite ι, eq_comm]
  simpa [evalAtOne] using congrArg (c * ·) (AlgHom.congr_fun hev ψ)

/-- A product of integer powers of one element of a commutative group adds the exponents. -/
lemma prod_zpow_eq_zpow_sum {G κ : Type*} [CommGroup G] (x : G) (s : Finset κ) (e : κ → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction <;> simp [_root_.zpow_add, *]

/-- Let `ι : W → O` be a map of commutative rings, `u` a unit of `W`, and `a` the diagonal matrix
with entries `u ^ ρ i`. The substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of
variables multiplies the monomial `α` by `ι u ^ e`, where `e` is the column weight
`∑ α (i, j) • ρ j` less the row weight `∑ α (i, j) • ρ i`. -/
lemma conjSubst_diagGL_zpow_monomial {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Wˣ) (ρ : Fin k → ℤ) (α : Fin k × Fin k →₀ ℕ) :
    conjSubst ι (diagGL fun i : Fin k ↦ u ^ ρ i) (monomial α 1) =
      (Units.map (ι : W →* O) u ^ (weight (fun v : Fin k × Fin k ↦ ρ v.2) α -
        weight (fun v : Fin k × Fin k ↦ ρ v.1) α) : Oˣ).val •
          (monomial α 1 : MvPolynomial (Fin k × Fin k) O) := by
  set u' : Oˣ := Units.map (ι : W →* O) u
  set e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_factor (i j : Fin k) : ι ((u ^ ρ i)⁻¹ * u ^ ρ j : Wˣ) = (u' ^ (ρ j - ρ i) : Oˣ) := by
    simp [u', _root_.zpow_sub, mul_comm, ← map_zpow]
  have h_prod : ∏ v : Fin k × Fin k, (u' ^ (ρ v.2 - ρ v.1)) ^ α v = u' ^ e := by
    simp [e, ← zpow_natCast, ← _root_.zpow_mul, prod_zpow_eq_zpow_sum, weight_eq_sum, sub_mul,
      mul_comm (α _ : ℤ)]
  simp only [monomial_eq, C_1, one_mul, prod_fintype _ _ fun _ ↦ pow_zero _, map_prod, map_pow,
    conjSubst_diagGL_X, h_factor, smul_pow, prod_smul, ← h_prod, Units.coe_prod,
    Units.val_pow_eq_pow_val]

/-- Let `ι : W → O` be a ring map from a local ring to a domain of characteristic `0` in which
`p > 0` is not a unit. Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever
the labels `τ i` and `τ j` differ, and let the linear form `I` on polynomials in the entries of a
matrix `X` be invariant under the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` for `a` in
this group. Then `I` vanishes on the monomials `α` whose row weight `∑ α (i, j) • ρ i` and column
weight `∑ α (i, j) • ρ j` differ. -/
lemma apply_monomial_eq_zero_of_weight_ne {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] {p : ℕ} (hp_pos : 0 < p)
    (hp : ¬IsUnit (p : O)) (ρ : Fin k → ℤ) {I : Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ)
    {α : Fin k × Fin k →₀ ℕ}
    (hα : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ weight (fun v : Fin k × Fin k ↦ ρ v.2) α) :
    I (monomial α 1) = 0 := by
  -- Conjugation by `diag ((1 + p) ^ ρ i)` multiplies the monomial by `(1 + p) ^ e`, where `e` is
  -- the column weight less the row weight, and `1 + p` is not a root of unity.
  have h_unit : IsUnit (1 + p : W) := by
    simpa using (isUnit_or_isUnit_one_sub_self (-p : W)).resolve_left
      fun h ↦ hp (by simpa using h.map ι)
  let u : Oˣ := Units.map ι h_unit.unit
  have h_levi : diagGL (fun i : Fin k ↦ h_unit.unit ^ ρ i) ∈ levi W τ := fun i j hij ↦ by
    simp [ne_of_apply_ne τ hij]
  have h_order : ¬IsOfFinOrder u := fun h ↦ by
    obtain ⟨m, hm_pos, hm⟩ := h.exists_pow_eq_one
    have h_cast : (((1 + p) ^ m : ℕ) : O) = (1 : ℕ) := by simpa [u] using congrArg Units.val hm
    exact (Nat.one_lt_pow hm_pos.ne' (by lia)).ne' (Nat.cast_injective h_cast)
  let e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_ne : (u ^ e : Oˣ).val ≠ 1 := fun h ↦
    h_order (isOfFinOrder_iff_zpow_eq_one.2 ⟨e, sub_ne_zero.2 hα.symm, Units.ext h⟩)
  have h_inv : (u ^ e : Oˣ).val * I (monomial α 1) = I (monomial α 1) := by
    rw [← smul_eq_mul, ← map_smul, ← conjSubst_diagGL_zpow_monomial, hI _ h_levi]
  exact (mul_left_eq_self₀.1 h_inv).resolve_left h_ne

/-- The linear form `I` on polynomials over `O` in the entries of a `k × k` matrix `X` is an average
for the Levi subgroup `L(W) = levi W τ` of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`,
which acts by the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)`. A monomial `α` is bad if
its row weight `∑ α (i, j) • ρ i` exceeds `t`; `c` scales the evaluation at the matrix `1`, and `D`
bounds the degree. If `W` is local and `O` is a domain of characteristic `0` in which some `p > 0`
is not a unit, then by invariance `I` also vanishes on the monomials whose row weight and column
weight differ (`apply_monomial_eq_zero_of_weight_ne`). -/
structure IsAverage {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    (ρ : Fin k → ℤ) (t : ℤ) (c : O) (D : ℕ)
    (I : Dual O (MvPolynomial (Fin k × Fin k) O)) : Prop where
  /-- `I` is invariant under conjugation by `L(W)`. -/
  map_conjSubst : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ
  /-- `I` vanishes on bad monomials. -/
  map_monomial_eq_zero : ∀ α : Fin k × Fin k →₀ ℕ,
    t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → I (monomial α 1) = 0
  /-- If `ψ` has degree at most `D` and the bad monomials of all its conjugates have coefficients
  in the ideal `J`, then `I ψ ≡ c * ψ(1)` modulo `J`. -/
  sub_evalAtOne_mem : ∀ (J : Ideal O) (ψ : MvPolynomial (Fin k × Fin k) O), ψ.totalDegree ≤ D →
    (∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) →
    I ψ - evalAtOne c ψ ∈ J

end SchurModule.Average

end
