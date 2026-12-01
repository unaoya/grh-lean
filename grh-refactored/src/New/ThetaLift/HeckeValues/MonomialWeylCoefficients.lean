module

public import New.ThetaLift.HeckeValues.CharacterLiftCore
public import Lib.Weil.CompactLift.DefiniteThetaLift
public import New.ThetaLift.Norms.VectorKernel
public import New.YoungDiagram.RegularParameters.KernelsRegularParameters
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.ThetaFunction.Vacuum.ShortVectors
public import New.NumberTheory.Fields.SplitLevel.UpperBoundSplitLevel
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Weil.DualPair.WeilAction
public import New.NumberTheory.Fields.ChosenPlaces.UpperBoundChosenPlaces
public import New.NumberTheory.Fields.ChosenIdeles
public import New.YoungDiagram.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.UpperBoundSpaces
public import New.AutomorphicForm.Forms
public import New.ThetaLift.RowLiftData
public import Lib.Weil.Seesaw
public import New.ThetaLift.AuxiliaryPair
public import New.ThetaFunction.Vacuum.IntegralVacuumCore
public import New.YoungDiagram.LabelsAndIndexTypesCore
public import New.ThetaLift.LiftLawsModuloNCore
public import New.NumberTheory.Fields.SplitLevel.SplitLevelFacts
public import New.YoungDiagram.LiftRankIndices
public import New.AutomorphicForm.Levels.UpperBoundLevels
public import New.AutomorphicForm.SourceForms
public import New.AutomorphicForm.RamifiedSourceForms.ScalarFinAtPlace
public import New.ThetaLift.ColumnLiftData
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.FoundationLevels
public import New.NumberTheory.Fields.ChosenPlaces.LiftChainChosenPlaces
public import New.Setting.LiftChainSizes
public import New.NumberTheory.Fields.SplitLevel.LiftChainSplitLevel
public import New.ThetaLift.LiftChainsCore
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import New.NumberTheory.Fields.FieldSizes.FoundationFieldSizes
public import New.Setting.Fields.SizesCore
public import New.NumberTheory.Fields.LevelAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.FoundationChosenPlaces
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.FoundationSplitLevel
public import New.YoungDiagram.Weights
public import New.YoungDiagram.Parameters

/-!
# Integral Weyl coefficients of monomials

Construct the integral vectors for the lift of a character of U(1) whose Fock polynomial
is a scalar multiple of a given monomial, and prove invariance under the row stabiliser.
-/

@[expose] public section

noncomputable section

section MonomialCoefficientVector

open Nat Matrix Fintype MvPolynomial New Finset Function

/-- For each `τ` in `Φ` take variables in rows `n τ` and columns `ℕ`, and the partition with `κ τ h`
columns of height `h < rankAt n τ = card (n τ)`. The space `nablaFamily ℂ n κ` of polynomials that
are semi-invariant of this weight under the Borel subgroup acting on columns has the basis
`nablaBasis` of products of minors, one minor for each column. The map `toPoly` sends `ξ` to
`∑ i, (G ξ) i • nablaBasis i` with `G` the Gram matrix `weylGram`. If the monomial with exponent `δ`
is semi-invariant, then `toPoly` sends the vector of its coefficients in the basis polynomials to
the monomial times `hookNumber κ (rankAt n) / δ!`. -/
lemma New.toPoly_coeff_nablaBasis {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} (hδ : monomial δ (1 : ℂ) ∈ nablaFamily ℂ n κ) :
    toPoly n κ (Int.cast ∘ (·.coeff δ) ∘ nablaBasis ℤ n κ) =
      ((hookNumber κ (rankAt n) : ℂ) / δ.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) • monomial δ (1 : ℂ) := by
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
lemma New.schur_mulVec_coeff_nablaBasis {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} {R : Type} [Field R] [CharZero R]
    {g : (τ : Φ) → Matrix (n τ) (n τ) R}
    (hg : rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (monomial δ 1) = monomial δ (1 : R)) :
    schur κ g *ᵥ ((·.coeff δ) ∘ nablaBasis R n κ) = (·.coeff δ) ∘ nablaBasis R n κ := by
  ext i
  have pairing : fockPairing R (monomial δ 1) (rowSubst g (nablaBasis R n κ i)) =
      fockPairing R (monomial δ 1) (nablaBasis R n κ i) := by
    simpa only [hg, transpose_transpose] using
      (fockPairing_rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (monomial δ 1) _).symm
  -- expand the substitution by the Schur matrix and cancel the factorials
  rw [fockPairing_monomial, fockPairing_monomial, ← sum_schur_smul_nablaBasis (by simp)] at pairing
  simpa [coeff_sum, mulVec, dotProduct, factorial_ne_zero] using pairing

/-- Let `X` be lift data from `U(1)` to a definite unitary group with index set `n`. They give a
natural number `X.rowLength τ` for each infinite place `τ`, and the weight of the lift at `τ` is the
partition with one row of that length. Let `α` be the exponent of a monomial in `r` rows, placed in
`n` by `e`, of degree `X.rowLength τ` at each `τ`. Then there is an integer vector `v` such that
`fockPoly` of its complex conjugate is `∏_τ (X.rowLength τ)! / α!` times that monomial in the rows
`e`. Over every field of characteristic zero, `weylRep` fixes `v` under every family `g` whose
columns `e` are those of the identity. -/
noncomputable def New.Rows.weylColumnExponent {Φ n : Type} {r : ℕ} (e : Fin r ↪ n)
    (α : Φ × Fin r × Unit →₀ ℕ) : (Σ _ : Φ, n) × ℕ →₀ ℕ :=
  (α.mapDomain (Prod.map id (Prod.map e id))).mapDomain fun c ↦ (⟨c.1, c.2.1⟩, 0)

/-- The coefficients of the column monomial in the integral Weyl basis. -/

noncomputable def New.Rows.integralWeylCoefficients {P : Parameters}
    {D : Data P} {n : Type}
    [Fintype n] [DecidableEq n] (X : LValueData D.E n) {r : ℕ} (e : Fin r ↪ n)
    (α : D.Φ × Fin r × Unit →₀ ℕ) :
    WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℤ :=
  (·.coeff (New.Rows.weylColumnExponent e α)) ∘
    nablaBasis ℤ (fun _ ↦ n) (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)

/-- The integral Weyl coefficients represent the prescribed monomial in the indicated rows. -/
lemma New.Rows.integralWeylCoefficients_spec {P : Parameters}
    {D : Data P} {n : Type}
    [Fintype n] [DecidableEq n] (X : LValueData D.E n) {r : ℕ} (e : Fin r ↪ n)
    {α : D.Φ × Fin r × Unit →₀ ℕ} (hα : ∀ τ : D.Φ, ∑ i : Fin r, α (τ, i, ()) = X.rowLength τ) :
    let v := New.Rows.integralWeylCoefficients X e α
    -- (a) the polynomial of `v` is a multiple of the monomial, moved to the rows `e`
    X.descentPair.fockPoly (star ((↑) ∘ v)) =
        ((∏ τ : D.Φ, (X.rowLength τ)!) / α.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) •
          renameRowsCols e id (monomial α 1) ∧
      -- (b) `v` is fixed by every `g` whose columns `e` are those of `1`
      ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL n R},
        (∀ (τ : D.Φ) (a : Fin r) (b : n), (g τ).val b (e a) = if b = e a then 1 else 0) →
        weylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp g *ᵥ ((↑) ∘ v) = (↑) ∘ v := by
  -- Let `δ` be the exponent of the monomial moved to the rows `e` and column `0`; the vector
  -- lists the coefficients of `δ` in the basis polynomials `nablaBasis`.
  let ι (c : D.Φ × n × Unit) : (Σ _ : D.Φ, n) × ℕ := (⟨c.1, c.2.1⟩, 0)
  have hι : Injective ι := fun c c' h ↦ by simpa [ι, Prod.ext_iff] using h
  let δ : (Σ _ : D.Φ, n) × ℕ →₀ ℕ := (α.mapDomain (Prod.map id (Prod.map e id))).mapDomain ι
  have prod_δ {M : Type} [CommMonoid M] (f : (Σ _ : D.Φ, n) × ℕ → ℕ → M) :
      δ.prod f = α.prod fun c k ↦ f (⟨c.1, e c.2.1⟩, 0) k :=
    (Finsupp.prod_mapDomain_index_inj hι).trans <|
      Finsupp.prod_mapDomain_index_inj (injective_id.prodMap (e.injective.prodMap injective_id))
  let κ : D.Φ → ℕ → ℕ := mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus
  change X.descentPair.fockPoly (star ((↑) ∘ ((·.coeff δ) ∘ nablaBasis ℤ (fun _ ↦ n) κ))) =
        ((∏ τ : D.Φ, (X.rowLength τ)!) / α.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) •
          renameRowsCols e id (monomial α 1) ∧
      ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL n R},
        (∀ (τ : D.Φ) (a : Fin r) (b : n), (g τ).val b (e a) = if b = e a then 1 else 0) →
        weylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp g *ᵥ ((↑) ∘ ((·.coeff δ) ∘ nablaBasis ℤ (fun _ ↦ n) κ)) = (↑) ∘ ((·.coeff δ) ∘ nablaBasis ℤ (fun _ ↦ n) κ)
  refine ⟨?_, fun {R _ _ g} hg ↦ ?_⟩
  · -- the variables lie in column `0` and the degree at `τ` is `X.rowLength τ`, so the monomial is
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
    simp [κ, δ, X.hookNumber_eq_prod_factorial]
  · -- the transpose of `g` fixes the monomial, and `X.descentPair.detExp` vanishes
    have fixed : rowSubst (fun τ ↦ (g τ).val.transpose) (monomial δ 1) = monomial δ (1 : R) := by
      simp [monomial_eq, prod_δ, rowSubst, hg]
    have cast_eq : (Int.cast ∘ (·.coeff δ) ∘ nablaBasis ℤ (fun _ ↦ n) κ : WeylIndex n κ → R) =
        (·.coeff δ) ∘ nablaBasis R (fun _ ↦ n) κ :=
      funext fun i ↦ by simp only [comp_def, ← map_nablaBasis (Int.castRingHom R), coeff_map,
        eq_intCast]
    simpa [cast_eq, weylRep] using schur_mulVec_coeff_nablaBasis (κ := κ) fixed

end MonomialCoefficientVector

end
