module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Integral Weyl coefficients of monomials

## Main definitions and results

For the lift of a character of `U(1)`, `ThetaLift.Rows.integralWeylCoefficients X e α`
takes the integral coefficients of the monomial with exponent `α` placed in
column zero and rows `e`. These coefficients give a scalar multiple of the
monomial as a Fock polynomial and are fixed by the stabilizer of those rows.

## Notions from other files

`nablaBasis` consists of products of minors.
`toPoly` applies the Weyl Gram matrix to the coefficient vector before taking the
linear combination in that basis.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

noncomputable section

section MonomialCoefficientVector

open Nat Matrix Fintype MvPolynomial Finset Function NumberField

/-- For each `τ` in `Φ` take variables in rows `n τ` and columns `ℕ`, and the partition with `κ τ h`
columns of height `h < rankAt n τ = card (n τ)`. The space `nablaFamily ℂ n κ` of polynomials that
are semi-invariant of this weight under the Borel subgroup acting on columns has the basis
`nablaBasis` of products of minors, one minor for each column. The map `toPoly` sends `ξ` to
`∑ i, (G ξ) i • nablaBasis i` with `G` the Gram matrix `weylGram`. If the monomial with exponent `δ`
is semi-invariant, then `toPoly` sends the vector of its coefficients in the basis polynomials to
the monomial times `hookNumber κ (rankAt n) / δ!`. -/
private lemma ThetaLift.toPoly_coeff_nablaBasis {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} (hδ : monomial δ (1 : ℂ) ∈ nablaFamily ℂ n κ) :
    toPoly n κ (Int.cast ∘ (·.coeff δ) ∘ nablaBasis ℤ n κ) =
      ((hookNumber κ (rankAt n) : ℂ) / δ.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) • monomial δ (1 : ℂ) := by
  classical
  obtain ⟨ξ, hξ⟩ : ∃ ξ : WeylIndexFamily n κ → ℂ, toPoly n κ ξ = monomial δ 1 := range_toPoly.ge hδ
  rw [← hξ, ← map_smul]
  congr 1
  ext i
  -- pair `toPoly ξ` with `nablaBasis i`
  have pairing : fockPairing ℂ (toPoly n κ ξ) (nablaBasis ℂ n κ i) =
      hookNumber κ (rankAt n) * ξ i := fockPairing_toPoly_nablaBasis ξ i
  rw [hξ, fockPairing_monomial, ← map_nablaBasis (algebraMap ℤ ℂ), coeff_map] at pairing
  simpa [field, Finsupp.prod, prod_eq_zero_iff, factorial_ne_zero, mul_comm] using pairing

/-- Let `R` be a field of characteristic zero and `g τ` square matrices over `R`, one for each
`τ`. Suppose the substitution `y ↦ gᵀ y` of the rows of variables (`rowSubst`) fixes the monomial
with exponent `δ`. Then the Schur matrix `schur κ g` for the weight `κ` fixes the vector whose
entry at `i` is the coefficient of that monomial in the basis polynomial `nablaBasis R n κ i`, a
product of minors. -/
private lemma ThetaLift.schur_mulVec_coeff_nablaBasis
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} {R : Type} [Field R] [CharZero R]
    {g : (τ : Φ) → Matrix (n τ) (n τ) R}
    (hg : rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (monomial δ 1) = monomial δ (1 : R)) :
    schur κ g *ᵥ ((·.coeff δ) ∘ nablaBasis R n κ) = (·.coeff δ) ∘ nablaBasis R n κ := by
  classical
  ext i
  have pairing : fockPairing R (monomial δ 1) (rowSubst g (nablaBasis R n κ i)) =
      fockPairing R (monomial δ 1) (nablaBasis R n κ i) := by
    simpa only [hg, transpose_transpose] using
      (fockPairing_rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (monomial δ 1) _).symm
  -- expand the substitution by the Schur matrix and cancel the factorials
  rw [fockPairing_monomial, fockPairing_monomial, ← sum_schur_smul_nablaBasis (by simp)] at pairing
  simpa [coeff_sum, mulVec, dotProduct, factorial_ne_zero] using pairing

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- The exponent obtained from `α` by sending `(τ, i, ())` to the variable in row `e i`,
column zero, at `τ`. -/
noncomputable def ThetaLift.Rows.embedExponentInFirstColumn {Φ n : Type} {r : ℕ} (e : Fin r ↪ n)
    (α : Φ × Fin r × Unit →₀ ℕ) : (Σ _ : Φ, n) × ℕ →₀ ℕ :=
  (α.mapDomain (Prod.map id (Prod.map e id))).mapDomain fun c ↦ (⟨c.1, c.2.1⟩, 0)

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- Moving an exponent to the rows `e` and column zero preserves the product of its factors,
with each factor read at its new index. -/
private lemma ThetaLift.Rows.prod_embedExponentInFirstColumn
    {Φ n : Type} {M : Type*} [CommMonoid M] {r : ℕ}
    (e : Fin r ↪ n) (α : Φ × Fin r × Unit →₀ ℕ)
    (f : (Σ _ : Φ, n) × ℕ → ℕ → M) :
    (ThetaLift.Rows.embedExponentInFirstColumn e α).prod f =
      α.prod fun c k ↦ f (⟨c.1, e c.2.1⟩, 0) k := by
  let ι (c : Φ × n × Unit) : (Σ _ : Φ, n) × ℕ := (⟨c.1, c.2.1⟩, 0)
  have hι : Injective ι := fun c c' h ↦ by simpa [ι, Prod.ext_iff] using h
  exact (Finsupp.prod_mapDomain_index_inj hι).trans <|
    Finsupp.prod_mapDomain_index_inj (injective_id.prodMap (e.injective.prodMap injective_id))

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- At index `i`, take the coefficient of `δ = embedExponentInFirstColumn e α` in the
integral basis polynomial `nablaBasis ℤ … i`. -/
noncomputable def ThetaLift.Rows.integralWeylCoefficients {E n : Type} [Field E] [CMType E]
    [Fintype n] (X : LValueData E n) {r : ℕ} (e : Fin r ↪ n)
    (α : InfinitePlace E × Fin r × Unit →₀ ℕ) :
    WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℤ :=
  (·.coeff (ThetaLift.Rows.embedExponentInFirstColumn e α)) ∘
    nablaBasis ℤ (fun _ ↦ n) (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- The Fock polynomial of the conjugated coefficient vector equals the monomial
in rows `e` times `(∏ τ, (X.rowLength τ)!) / (∏_a (α a)!)`. -/
lemma ThetaLift.Rows.fockPoly_star_integralWeylCoefficients {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) {r : ℕ} (e : Fin r ↪ n)
    {α : InfinitePlace E × Fin r × Unit →₀ ℕ} (hα : ∀ τ : InfinitePlace E, ∑ i : Fin r, α (τ, i, ()) = X.rowLength τ) :
    X.descentPair.fockPoly (star ((↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α)) =
      ((∏ τ : InfinitePlace E, (X.rowLength τ)!) / α.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) •
        renameRowsCols e id (monomial α 1) := by
  let ι (c : InfinitePlace E × n × Unit) : (Σ _ : InfinitePlace E, n) × ℕ := (⟨c.1, c.2.1⟩, 0)
  have hι : Injective ι := fun c c' h ↦ by simpa [ι, Prod.ext_iff] using h
  dsimp only [ThetaLift.Rows.integralWeylCoefficients]
  let δ := ThetaLift.Rows.embedExponentInFirstColumn e α
  have prod_δ {M : Type} [CommMonoid M] (f : (Σ _ : InfinitePlace E, n) × ℕ → ℕ → M) :
      δ.prod f = α.prod fun c k ↦ f (⟨c.1, e c.2.1⟩, 0) k :=
    ThetaLift.Rows.prod_embedExponentInFirstColumn e α f
  let κ : InfinitePlace E → ℕ → ℕ := mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus
  -- the variables lie in column `0` and the degree at `τ` is `X.rowLength τ`, so the monomial is
  -- semi-invariant
  have mem : monomial δ (1 : ℂ) ∈ nablaFamily ℂ (fun _ ↦ n) κ := by
    refine mem_nabla.2 fun S _ _ b y ↦ ?_
    have weight_eq : (diagramWeight (rankAt fun _ ↦ n) κ).prod
        (fun p k ↦ b (p.1, p.2, p.2) ^ k) = α.prod fun c k ↦ b (c.1, 0, 0) ^ k := by
      -- `pow_add` applies before the exponents are simplified
      simp [κ, diagramWeight, X.one_lt_card, mixedWeight, ← hα,
        ← Finsupp.prod_finsetSum_index, prod_prod_type, ← prod_pow_eq_pow_sum, Pi.single_apply,
        ↓ pow_add]
    rw [weight_eq, aeval_monomial, aeval_monomial, prod_δ, prod_δ]
    simp [borelMul, mul_pow, mul_comm]
  have star_eq (v : WeylIndex n κ → ℤ) : star (Int.cast ∘ v) = (Int.cast ∘ v : _ → ℂ) := by
    ext; simp
  -- `fockPoly` is determined by `toPoly` through the injective renaming `ι`
  apply rename_injective ι hι
  rw [← X.toPoly_eq_rename_fockPoly, star_eq, toPoly_coeff_nablaBasis mem, prod_δ, map_smul,
    rename_monomial, rename_monomial]
  simp [κ, δ, ThetaLift.Rows.embedExponentInFirstColumn, ι, X.hookNumber_eq_prod_factorial]

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- A matrix that fixes the columns at `e` acts trivially on the corresponding
integral Weyl coefficient vector. -/
lemma ThetaLift.Rows.weylRep_mulVec_integralWeylCoefficients_eq_of_fixedColumns {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) {r : ℕ} (e : Fin r ↪ n)
    {α : InfinitePlace E × Fin r × Unit →₀ ℕ}
    {R : Type} [Field R] [CharZero R] {g : InfinitePlace E → GL n R}
    (hg : ∀ (τ : InfinitePlace E) (a : Fin r) (b : n),
      (g τ).val b (e a) = if b = e a then 1 else 0) :
    weylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
      X.descentPair.detExp g *ᵥ ((↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α) =
        (↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α := by
  dsimp only [ThetaLift.Rows.integralWeylCoefficients]
  let δ := ThetaLift.Rows.embedExponentInFirstColumn e α
  have prod_δ {M : Type} [CommMonoid M] (f : (Σ _ : InfinitePlace E, n) × ℕ → ℕ → M) :
      δ.prod f = α.prod fun c k ↦ f (⟨c.1, e c.2.1⟩, 0) k :=
    ThetaLift.Rows.prod_embedExponentInFirstColumn e α f
  let κ : InfinitePlace E → ℕ → ℕ := mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus
  -- the transpose of `g` fixes the monomial, and `X.descentPair.detExp` vanishes
  have fixed : rowSubst (fun τ ↦ (g τ).val.transpose) (monomial δ 1) = monomial δ (1 : R) := by
    simp [monomial_eq, prod_δ, rowSubst, hg]
  have cast_eq : (Int.cast ∘ (·.coeff δ) ∘ nablaBasis ℤ (fun _ ↦ n) κ : WeylIndex n κ → R) =
      (·.coeff δ) ∘ nablaBasis R (fun _ ↦ n) κ :=
    funext fun i ↦ by simp only [comp_def, ← map_nablaBasis (Int.castRingHom R), coeff_map,
      eq_intCast]
  have h_fixed := schur_mulVec_coeff_nablaBasis (κ := κ) fixed
  rw [← cast_eq] at h_fixed
  simpa [weylRep, κ] using h_fixed

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows in
/-- The integral Weyl coefficients give the Fock monomial and are fixed by matrices
whose columns at `e` agree with the identity. -/
lemma ThetaLift.Rows.integralWeylCoefficients_spec {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) {r : ℕ} (e : Fin r ↪ n)
    {α : InfinitePlace E × Fin r × Unit →₀ ℕ} (hα : ∀ τ : InfinitePlace E, ∑ i : Fin r, α (τ, i, ()) = X.rowLength τ) :
    X.descentPair.fockPoly (star ((↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α)) =
      ((∏ τ : InfinitePlace E, (X.rowLength τ)!) / α.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) •
        renameRowsCols e id (monomial α 1) ∧
      ∀ {R : Type} [Field R] [CharZero R] {g : InfinitePlace E → GL n R},
        (∀ (τ : InfinitePlace E) (a : Fin r) (b : n),
          (g τ).val b (e a) = if b = e a then 1 else 0) →
        weylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp g *ᵥ ((↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α) =
            (↑) ∘ ThetaLift.Rows.integralWeylCoefficients X e α :=
  ⟨ThetaLift.Rows.fockPoly_star_integralWeylCoefficients X e hα,
    fun hg ↦ ThetaLift.Rows.weylRep_mulVec_integralWeylCoefficients_eq_of_fixedColumns X e hg⟩

end MonomialCoefficientVector

end
