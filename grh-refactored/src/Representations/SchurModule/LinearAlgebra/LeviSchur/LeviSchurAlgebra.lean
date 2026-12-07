module

public import Representations.SchurModule.LinearAlgebra.LeviSchur.PolynomialConjugation
public import Representations.SchurModule.LinearAlgebra.LeviSchur.LocalPolynomialDensity
public import Representations.SchurModule.LinearAlgebra.LeviSchur.AdjointWeights
public import Foundations.PowerSeries.General.Algebra.SymmetricPowerMatrices

/-!
# The Schur algebra of a Levi subgroup

Polynomial evaluations on the Levi subgroup span the operators of bounded degree.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section


namespace SchurModule.Average

open MvPolynomial Matrix IsLocalRing Finsupp Module LinearMap Submodule Finset Nat Fintype

section SchurAlgebra

/-- The generic block matrix of the labelling `τ` of the indices, transposed: the entry at `(i, j)`
is the variable `X (j, i)` if `τ i = τ j` and `0` otherwise. This is the index order of
`Matrix.vec`. -/
noncomputable def leviGeneric {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  of fun i j : Fin k ↦ C (if τ i = τ j then 1 else 0) * X (j, i)

/-- The `d`-th tensor power of the generic block matrix `leviGeneric O τ`. -/
noncomputable def leviTensor {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    Matrix (Fin d → Fin k) (Fin d → Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  kroneckerPi fun _ : Fin d ↦ leviGeneric O τ

/-- The map onto the Schur algebra of degree `d`: a linear form, given by its values on the
monomials of degree `d`, is applied to the entries of `leviTensor O τ d`. -/
noncomputable def schurMap {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  (Pi.basisFun O (Monomials (Fin k × Fin k) d)).constr O fun γ : Monomials (Fin k × Fin k) d ↦
    (leviTensor O τ d).map (·.coeff γ.val)

/-- The values of the monomials of degree `d` at the point `a` of the Levi subgroup, mapped to `O`
by `ι`. The variable `X (j, i)` takes the value `a i j`, as in `Matrix.vec`. -/
noncomputable def leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) (d : ℕ) (a : levi W τ) : Monomials (Fin k × Fin k) d → O :=
  fun γ ↦ aeval (ι ∘ vec (a.val : Matrix (Fin k) (Fin k) W)) (monomial γ.val (1 : O))

/-- The coefficients of degree `d` of a polynomial, scaled by `η`: `ψ ↦ (γ ↦ coeff γ ψ * η γ)`. -/
noncomputable def scaledCoeff {k : ℕ} {O : Type} [CommRing O] (η : (Fin k × Fin k →₀ ℕ) → O)
    (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Monomials (Fin k × Fin k) d → O :=
  pi fun γ : Monomials (Fin k × Fin k) d ↦ (lcoeff O γ.val).smulRight (η γ.val)

/-- Polynomials as operators: the element `ψ♯` of the Schur algebra of degree `d` dual to the
polynomial `ψ`, a matrix that acts on `(O ^ k)^{⊗ d}`. For multi-indices `i, j : Fin d → Fin k` its
entry at `(i, j)` is `η α` times the coefficient in `ψ` of the monomial `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Only the part of degree `d` of `ψ` matters. -/
noncomputable def dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (η : (Fin k × Fin k →₀ ℕ) → O) (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  schurMap O τ d ∘ₗ scaledCoeff η d

/-- The map that sends `c` to the image of the basis tensor with indices `j` under the element
`schurMap O τ d c` of the Schur algebra. -/
noncomputable def tensorOrbit {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) : (Monomials (Fin k × Fin k) d → O) →ₗ[O] (Fin d → Fin k) → O :=
  toLin'.toLinearMap.flip (Pi.single j 1) ∘ₗ schurMap O τ d

/-- The submodule `U₊` of the `d`-th tensor power of `O ^ k` that is generated under the Schur
algebra by the basis tensors `j` whose weight `∑ l, ρ (j l)` exceeds `t`. -/
noncomputable def largeWeightSubmodule {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ)
    (ρ : Fin k → ℤ) (t : ℤ) (d : ℕ) : Submodule O ((Fin d → Fin k) → O) :=
  ⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}, range (tensorOrbit O τ j.val)

/-- `largeWeightSubmodule` is a finite sum of images of finite modules. -/
instance finite_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) :
    Module.Finite O (largeWeightSubmodule O τ ρ t d) :=
  inferInstanceAs (Module.Finite O (⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)},
    range (tensorOrbit O τ j.val) : Submodule O ((Fin d → Fin k) → O)))

lemma tensorOrbit_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) (c : Monomials (Fin k × Fin k) d → O) :
    tensorOrbit O τ j c = schurMap O τ d c *ᵥ Pi.single j 1 := rfl

/-- An element `schurMap O τ d c` of the Schur algebra maps a basis tensor `j` of weight
`∑ l, ρ (j l) > t` into `largeWeightSubmodule O τ ρ t d`, which such images generate. -/
lemma schurMap_mulVec_single_mem_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O]
    (τ : Fin k → ℕ) {d : ℕ} {ρ : Fin k → ℤ} {t : ℤ} {j : Fin d → Fin k}
    (hj : t < ∑ l : Fin d, ρ (j l)) (c : Monomials (Fin k × Fin k) d → O) :
    schurMap O τ d c *ᵥ Pi.single j 1 ∈ largeWeightSubmodule O τ ρ t d :=
  mem_iSup_of_mem ⟨j, hj⟩ ⟨c, rfl⟩

/-- The entry `(i, j)` of `leviTensor O τ d`, the `d`-th tensor power of the generic block matrix,
is the monomial `∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and zero otherwise. -/
lemma leviTensor_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) :
    leviTensor O τ d i j = monomial (∑ l : Fin d, single (j l, i l) 1)
      (∏ l : Fin d, if τ (i l) = τ (j l) then 1 else 0) := by
  simp only [leviTensor, leviGeneric, kroneckerPi, of_apply, C_mul_X_eq_monomial, monomial_sum_prod]

lemma scaledCoeff_apply {k : ℕ} {O : Type} [CommRing O] {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O)
    (ψ : MvPolynomial (Fin k × Fin k) O) (γ : Monomials (Fin k × Fin k) d) :
    scaledCoeff η d ψ γ = ψ.coeff γ.val * η γ.val := rfl

lemma dualOperator_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d ψ = schurMap O τ d (scaledCoeff η d ψ) := rfl

/-- If `α` has a nonzero coefficient in the entry `(i, j)` of the tensor power `leviTensor O τ d` of
the generic block matrix, then the weight of `α` under `w` is `∑ l, w (j l, i l)`. -/
lemma weight_eq_of_coeff_leviTensor_ne_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (i j : Fin d → Fin k) (α : Fin k × Fin k →₀ ℕ) (w : Fin k × Fin k → ℤ)
    (h_coeff : (leviTensor O τ d i j).coeff α ≠ 0) :
    weight w α = ∑ l : Fin d, w (j l, i l) := by
  obtain rfl : ∑ l : Fin d, single (j l, i l) 1 = α := by simp_all [leviTensor_apply]
  simp [weight]

lemma isHomogeneous_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) : (leviTensor O τ d i j).IsHomogeneous d := by
  simpa [leviTensor_apply] using isHomogeneous_monomial _ (by simp)

/-- Let `T = leviTensor O τ d` be the `d`-th tensor power of the generic block matrix of `τ`, a
matrix of polynomials. The linear map `schurMap O τ d` sends the basis vector at a monomial `γ` of
degree `d` to the matrix of the coefficients of `γ` in the entries of `T`. It sends the vector of
values of a linear form `l` on these monomials to `T` with `l` applied to each entry. -/
lemma schurMap_apply_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (l : Dual O (MvPolynomial (Fin k × Fin k) O)) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ l (monomial γ.val 1)) =
      (leviTensor O τ d).map l := by
  ext i j
  have h_sum : ∑ γ : Monomials (Fin k × Fin k) d,
      (leviTensor O τ d i j).coeff γ.val • monomial γ.val 1 = leviTensor O τ d i j :=
    sum_monomials_eq_of_isHomogeneous (isHomogeneous_leviTensor τ i j)
  rw [Matrix.map_apply, ← h_sum]
  simp [Matrix.sum_apply, schurMap, mul_comm]

/-- Evaluation at `ι ∘ b` goes, in the Schur algebra, to the `d`-th tensor power of the generic
block matrix `leviGeneric W τ` evaluated at `b` and mapped to `O` by `ι`. -/
lemma schurMap_aeval {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    {d : ℕ} (b : Fin k × Fin k → W) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      kroneckerPi fun _ : Fin d ↦ ((leviGeneric W τ).map (eval b)).map ι := by
  refine (schurMap_apply_monomial τ (aeval (ι ∘ b)).toLinearMap).trans ?_
  ext i j
  simp [leviTensor, leviGeneric, kroneckerPi, apply_ite ι, apply_ite (eval _)]

/-- The generic block matrix evaluated at a point `a` of the Levi subgroup is `a`. -/
lemma leviGeneric_map_eval {k : ℕ} {W : Type} [CommRing W] (τ : Fin k → ℕ) (a : levi W τ) :
    (leviGeneric W τ).map (eval (vec (a.val : Matrix (Fin k) (Fin k) W))) = a.val := by
  ext i j
  by_cases hij : τ i = τ j
  · simp [leviGeneric, hij]
  · simp [leviGeneric, hij, a.prop i j hij]

/-- The image in the Schur algebra of a point `a` of the Levi subgroup (`leviMonomialValues` lists
the values of the monomials at `a`) is the `d`-th tensor power of `ι(a)`. -/
lemma schurMap_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a) =
      kroneckerPi fun _ : Fin d ↦ (a.val : Matrix (Fin k) (Fin k) W).map ι := by
  rw [← leviGeneric_map_eval τ a]
  exact schurMap_aeval τ ι _

/-- The element `dualOperator τ η d (monomial α 1)` of the Schur algebra dual to the monomial `α`
has as entries the coefficients of `α` in the entries of the tensor power `leviTensor O τ d` of the
generic block matrix, times `η α`. -/
lemma dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    dualOperator τ η d (monomial α 1) = (leviTensor O τ d).map (η α • lcoeff O α) := by
  rw [← schurMap_apply_monomial, dualOperator_apply]
  exact congrArg _ (funext fun γ ↦ by simp +contextual [scaledCoeff_apply, eq_comm])

/-- The operator `dualOperator τ η d (monomial α 1)` dual to the monomial `α` kills the basis tensor
`Pi.single j 1` unless the weight `∑ l, ρ (j l)` of `j` equals the weight of `α`. Here the weight of
`α` is `weight (fun v ↦ ρ v.1) α`. -/
lemma dualOperator_monomial_mulVec_single_eq_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O) (ρ : Fin k → ℤ) {α : Fin k × Fin k →₀ ℕ}
    {j : Fin d → Fin k} (h_ne : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 = 0 := by
  have h_zero (i : Fin d → Fin k) : (leviTensor O τ d i j).coeff α = 0 :=
    by_contra fun h ↦ h_ne (weight_eq_of_coeff_leviTensor_ne_zero τ i j α _ h)
  ext i
  simp [dualOperator_monomial, mulVec_single, h_zero]

/-- The trace of the `d`-th tensor power of the generic block matrix is the `d`-th power of the sum
of the diagonal variables, written here as the linear form with coefficients the matrix `1`. -/
lemma trace_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ} :
    (leviTensor O τ d).trace =
      (∑ v : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) v • X v) ^ d := by
  simp [leviTensor, leviGeneric, kroneckerPi, sum_pow', Matrix.trace, Matrix.one_apply,
    sum_prod_type]

/-- The matrix `dualOperator τ η d (monomial α 1)`, indexed by multi-indices `i, j : Fin d → Fin k`,
has the entry `η α` where `α` is the monomial `∏ l, X (j l, i l)` and `τ (i l) = τ (j l)` for all
`l`, and `0` elsewhere. If `α` has degree `d`, its trace is the multinomial coefficient of `α` times
`η α` times the value of the monomial at the matrix `1`. Otherwise it is zero. -/
lemma trace_dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    (dualOperator τ η d (monomial α 1)).trace =
      if degree α = d then evalAtOne (α.multinomial * η α) (monomial α 1) else 0 := by
  have h_trace : (dualOperator τ η d (monomial α 1)).trace =
      η α * (leviTensor O τ d).trace.coeff α := by
    simp [dualOperator_monomial, Matrix.trace, Finset.mul_sum]
  have h_coeff : (leviTensor O τ d).trace.coeff α = if degree α = d then
      α.multinomial * eval (vec (1 : Matrix (Fin k) (Fin k) O)) (monomial α 1) else 0 := by
    -- This is the multinomial theorem.
    rw [trace_leviTensor, coeff_linearCombination_X_pow_of_fintype]
    simp [eval_monomial, degree_apply, Finsupp.sum]
  rw [h_trace, h_coeff, mul_ite, mul_zero, evalAtOne_apply, mul_left_comm, mul_assoc]

/-- For `a` in the Levi subgroup, the entries `a⁻¹ s j` and `a i t` vanish off the blocks, so on
their product the conditions `τ i = τ j` and `τ t = τ s` agree. -/
lemma ite_inv_mul_eq_of_mem_levi {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) (i j s t : Fin k) :
    (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) =
      if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0 := by
  have h_inv : τ s ≠ τ j → a⁻¹.val s j = 0 := inv_mem ha s j
  have h_val : τ i ≠ τ t → a.val i t = 0 := ha i t
  grind

/-- Let `a ∈ GL_k(W)` lie in the Levi subgroup `levi W τ`. Let `G = leviGeneric O τ` be the matrix
with the variable `X (j, i)` at `(i, j)` if `τ i = τ j` and `0` otherwise. The linear substitution
of the variables (`linSubst`) by the transpose of the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`
takes `G` to `ι(a) * G * ι(a⁻¹)`. -/
lemma leviGeneric_map_linSubst_transpose {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) :
    (leviGeneric O τ).map (linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)ᵀ) =
      (a.val.map ι).map C * leviGeneric O τ * (a⁻¹.val.map ι).map C := by
  ext1 i j
  calc _ = ∑ s, ∑ t, (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        by_cases hij : τ i = τ j <;> simp [leviGeneric, linSubst, sum_prod_type, hij]
    _ = ∑ s, ∑ t, (if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        simp only [ite_inv_mul_eq_of_mem_levi τ ι ha i j]
    _ = _ := by
        simp [leviGeneric, Matrix.mul_apply, Finset.mul_sum, apply_ite, ← C_mul', mul_comm,
          mul_left_comm]

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `(O ^ k)^{⊗ d}` whose entry at the
multi-indices `(i, j)` is `η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Assume `IsAdjointWeight η`: the linear
substitutions by a matrix and by its transpose are adjoint for the diagonal form with
`⟨x ^ α, x ^ α⟩ = η α`. Let `a ∈ GL_k(W)` have `a i j = 0` whenever `τ i ≠ τ j`. Then the
substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` in `ψ` conjugates `ψ♯` by
`schurMap O τ d (leviMonomialValues τ ι d a)`, which is the tensor power `ι(a)^{⊗ d}`. -/
lemma dualOperator_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} {η : (Fin k × Fin k →₀ ℕ) → O} (h_adj : IsAdjointWeight η)
    (a : levi W τ) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d (conjSubst ι a.val ψ) =
      schurMap O τ d (leviMonomialValues τ ι d a) * dualOperator τ η d ψ *
        schurMap O τ d (leviMonomialValues τ ι d a⁻¹) := by
  let P : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a)
  let P' : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a⁻¹)
  -- Both sides are linear in `ψ`, so it is enough to treat a monomial.
  suffices h_lin : dualOperator τ η d ∘ₗ conjSubst ι a.val =
      mulLeftRight O (P, P') ∘ₗ dualOperator τ η d from LinearMap.congr_fun h_lin ψ
  refine linearMap_ext fun α ↦ ext_ring ?_
  let A : Matrix (Fin k × Fin k) (Fin k × Fin k) O :=
    a.val⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val.val
  have h_factor : (leviGeneric O τ).map (linSubst Aᵀ) =
      (a.val.val.map ι).map C * leviGeneric O τ * (a.val⁻¹.val.map ι).map C :=
    leviGeneric_map_linSubst_transpose τ ι a.prop
  have h_tensor : (leviTensor O τ d).map (linSubst Aᵀ) = P.map C * leviTensor O τ d * P'.map C :=
    calc _ = kroneckerPi fun _ : Fin d ↦ (leviGeneric O τ).map (linSubst Aᵀ) :=
          (kroneckerPi_map (fun _ : Fin d ↦ leviGeneric O τ) (linSubst Aᵀ).toRingHom).symm
      _ = _ := by
          simp only [h_factor, P, P', schurMap_leviMonomialValues, leviTensor, ← kroneckerPi_map,
            ← kroneckerPi_mul, InvMemClass.coe_inv]
  -- Adjointness moves the substitution, transposed, onto the entries of `leviTensor`.
  calc dualOperator τ η d (conjSubst ι a.val (monomial α 1))
      = (leviTensor O τ d).map ((η α • lcoeff O α) ∘ₗ (linSubst Aᵀ).toLinearMap) := by
        rw [← schurMap_apply_monomial, dualOperator_apply]
        congr 1
        ext γ
        rw [scaledCoeff_apply, conjSubst]
        exact h_adj A γ α
    _ = P * dualOperator τ η d (monomial α 1) * P' := by
        rw [dualOperator_monomial, ← map_C_mul_mul_C, ← h_tensor, Matrix.map_map,
          LinearMap.coe_comp, AlgHom.coe_toLinearMap]

/-- The product of two points of the Levi subgroup goes to the product of their images in the
Schur algebra of degree `d`, which are the tensor powers of their images under `ι`. -/
lemma schurMap_leviMonomialValues_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a a' : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d (a * a')) =
      schurMap O τ d (leviMonomialValues τ ι d a) *
        schurMap O τ d (leviMonomialValues τ ι d a') := by
  simp [schurMap_leviMonomialValues, ← kroneckerPi_mul]

/-- The images of `a⁻¹` and `a` in the Schur algebra of degree `d` are inverse matrices. -/
lemma schurMap_leviMonomialValues_inv_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a⁻¹) * schurMap O τ d (leviMonomialValues τ ι d a) =
      1 := by
  simp [← schurMap_leviMonomialValues_mul, schurMap_leviMonomialValues τ ι 1]

/-- The determinant of the generic block matrix is homogeneous of degree `k`. -/
lemma isHomogeneous_det_leviGeneric {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) :
    (leviGeneric O τ).det.IsHomogeneous k := by
  rw [det_apply']
  refine .sum _ _ _ fun π _ ↦ .C_mul ?_ _
  simpa using IsHomogeneous.prod univ (fun i : Fin k ↦ leviGeneric O τ (π i) i) 1
    fun i _ ↦ isHomogeneous_C_mul_X _ (i, π i)

/-- The points of the Levi subgroup `levi W τ` span the Schur algebra of degree `d`, if the residue
field of `W` is finite with at least `d + k` elements. A submodule `V` is `⊤` as soon as it contains
every `c` with the same `schurMap O τ d` image as some `leviMonomialValues τ ι d a`. -/
lemma eq_top_of_schurMap_eq_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (V : Submodule O (Monomials (Fin k × Fin k) d → O))
    (hV : ∀ {c : Monomials (Fin k × Fin k) d → O} (a : levi W τ),
      schurMap O τ d c = schurMap O τ d (leviMonomialValues τ ι d a) → c ∈ V) :
    V = ⊤ := by
  -- The block part of a matrix lies in the Levi subgroup if its determinant is a unit.
  have h_unit_one :
      IsUnit (eval (vec (1 : Matrix (Fin k) (Fin k) W)) (leviGeneric W τ).det) := by
    simp [RingHom.map_det, show (leviGeneric W τ).map (eval (vec 1)) = 1 from
      leviGeneric_map_eval τ 1]
  refine eq_top_of_eval_monomial ι d (isHomogeneous_det_leviGeneric τ) hW h_unit_one
    fun b hb ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hb
  let g : GL (Fin k) W := GeneralLinearGroup.mk'' ((leviGeneric W τ).map (eval b)) hb
  have hg_levi : g ∈ levi W τ := by
    intro i j hij
    simp [g, leviGeneric, hij]
  have h_point : schurMap O τ d (fun γ ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      schurMap O τ d (leviMonomialValues τ ι d ⟨g, hg_levi⟩) :=
    (schurMap_aeval τ ι b).trans (schurMap_leviMonomialValues τ ι ⟨g, hg_levi⟩).symm
  simpa [eval_monomial, aeval_monomial] using hV ⟨g, hg_levi⟩ h_point

/-- Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`; the
matrix `schurMap O τ d (leviMonomialValues τ ι d a)` is the tensor power `ι(a)^{⊗ d}`. Let
`U₊ = largeWeightSubmodule O τ ρ t d ⊆ (O ^ k)^{⊗ d}` be generated, under the Schur algebra of this
group, by the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W` is finite with
at least `d + k` elements, the images of these tensors under the `ι(a)^{⊗ d}` already span `U₊`: it
lies in every submodule `N` that contains them. -/
lemma largeWeightSubmodule_le_of_forall_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W]
    [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ}
    (hW : d + k ≤ Nat.card (ResidueField W)) {ρ : Fin k → ℤ} {t : ℤ}
    {N : Submodule O ((Fin d → Fin k) → O)}
    (hN : ∀ (a : levi W τ) (j : Fin d → Fin k), t < ∑ l : Fin d, ρ (j l) →
      schurMap O τ d (leviMonomialValues τ ι d a) *ᵥ Pi.single j 1 ∈ N) :
    largeWeightSubmodule O τ ρ t d ≤ N := by
  refine iSup_le fun ⟨j, hj⟩ ↦ range_le_iff_comap.2 ?_
  refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW (N.comap (tensorOrbit O τ j))
    fun {c} a hc ↦ ?_
  simpa only [mem_comap, tensorOrbit_apply, hc] using hN a j hj

/-- The matrices `schurMap O τ d c`, for vectors `c` indexed by the monomials of degree `d` in the
entries of a `k × k` matrix, form the Schur algebra of the Levi subgroup whose blocks are the fibres
of `τ`. The submodule `largeWeightSubmodule O τ ρ t d` of `(O ^ k)^{⊗ d}` is spanned by the images
under these matrices of the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W`
is finite with at least `d + k` elements, each of these matrices keeps the submodule. -/
lemma schurMap_mem_largeWeightSubmodule {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      (schurMap O τ d c).toLin' v ∈ largeWeightSubmodule O τ ρ t d := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  -- The vectors `c` whose image in the Schur algebra preserves `U` form a submodule.
  let S : Submodule O (Monomials (Fin k × Fin k) d → O) :=
    (U.compatibleMaps U).comap (toLin'.toLinearMap ∘ₗ schurMap O τ d)
  -- By density twice, it is enough to multiply two points of the Levi subgroup.
  have h_top : S = ⊤ := by
    refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW S fun {c'} a hc' ↦ ?_
    change U ≤ U.comap (schurMap O τ d c').toLin'
    rw [hc']
    refine largeWeightSubmodule_le_of_forall_leviMonomialValues τ ι hW fun a' j hj ↦ ?_
    rw [mem_comap, toLin'_apply, mulVec_mulVec, ← schurMap_leviMonomialValues_mul]
    exact schurMap_mulVec_single_mem_largeWeightSubmodule τ hj (leviMonomialValues τ ι d (a * a'))
  exact h_top.ge (mem_top (x := c))

/-- The action of the Schur algebra on `U₊ = largeWeightSubmodule O τ ρ t d`, the submodule of the
`d`-th tensor power of `O ^ k` that it generates from the basis tensors `j` of weight
`∑ l, ρ (j l) > t`. The vector `c` acts by the restriction of the matrix `schurMap O τ d c`; the
ring map `ι` and the bound `hW` serve only to show that this matrix keeps `U₊`. -/
noncomputable def largeWeightRep {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] End O (largeWeightSubmodule O τ ρ t d) where
  toFun c := (schurMap O τ d c).toLin'.restrict (schurMap_mem_largeWeightSubmodule τ ι hW ρ t c)
  map_add' := by simp [LinearMap.ext_iff, restrict_apply]
  map_smul' := by simp [LinearMap.ext_iff, restrict_apply]

lemma coe_largeWeightRep_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) (v : largeWeightSubmodule O τ ρ t d) :
    (largeWeightRep τ ι hW ρ t c v : (Fin d → Fin k) → O) = schurMap O τ d c *ᵥ v.val :=
  rfl

end SchurAlgebra

end SchurModule.Average

end
