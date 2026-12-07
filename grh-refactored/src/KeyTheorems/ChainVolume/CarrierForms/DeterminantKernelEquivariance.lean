module

public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.ThetaLift.Kernels.StandardKernelTranslation
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# The determinant expansion and equivariance of its theta kernel

Expanding the product of the stacked determinants gives its Weyl coordinates. Under a rational
change of the two definite points, the kernel of a coordinate transforms by the corresponding
action on the Weyl vector.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil ThetaLift

@[expose] public section

open ChainVolume

open Exchange

open Rows ThetaLift.Rows

open _root_.Exchange (positiveColumnEquiv constantRowUnitColumn)

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar firstFactorCharExp)

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

section LineLeftSide

open Matrix MvPolynomial Rows Finset

/-- If the first-column polynomial has the given Weyl coordinates, replacing each of
the first columns by its unique positive letter gives a sum of products with the renamed coefficients. -/
lemma Exchange.renameRowsCols_eq_sum_letterPoly_of_toPoly
    {Φ N L r : Type} {n : Type*} [Fintype Φ] [DecidableEq Φ] [Fintype N] [DecidableEq N] [Fintype r]
    {p : ℕ} (s : r → ℤˣ) (number : r → ℕ) (pick : Fin p → r)
    (h_number : ∀ (q : Fin p) a, s a = 1 ∧ number a = q ↔ a = pick q)
    (κ : Φ → ℕ → ℕ) (F : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ)
    (ζ : WeylIndexFamily (fun _ : Φ ↦ N) κ → MvPolynomial (Φ × N × L) ℂ)
    (h_poly : toPoly (fun _ : Φ ↦ N) κ ζ = inFirstCols F)
    (f : r → n) (g : L → n) :
    renameRowsCols id (f ∘ pick ⊕ᵥ g) F =
      ∑ l : WeylIndexFamily (fun _ : Φ ↦ N) κ,
        renameRowsCols id f (letterPoly s number 1 κ (Pi.single l 1)) *
          renameRowsCols id g (ζ l) := by
  classical
  have h_rename : renameRowsCols (id : N → N) (f ∘ pick ⊕ᵥ g) =
      (aevalTower (renameRowsCols id g) fun x : ((_ : Φ) × N) × ℕ ↦
          renameRowsCols id f (fockLetters s number 1 (.X x))).comp
        (inFirstCols (Φ := Φ) (p := p)) := by
    ext1 ⟨τ, a, q | q⟩
    · simp [inFirstCols, fockLetters, h_number, Finset.sum_filter]
      rw [Finset.sum_eq_single (pick q)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · simp [inFirstCols]
  rw [h_rename]
  simp [← h_poly, toPoly, letterPoly, dotProduct, mulVec, nablaBasis,
    tableauPoly, minor, smul_eq_C_mul, AlgHom.map_det, Matrix.map, Fintype.linearCombination_apply,
    sum_mul, mul_right_comm _ (rename _ _)]
  exact sum_comm

/-- Expand the target-parameter stacked determinant product into the letter
polynomials of the positive columns with their Weyl coordinates. -/
lemma Exchange.renameRowsCols_stackedDetProd_eq_sum_of_targetParameter
    {E N R : Type} {L : Type*} [Field E] [CMType E] [Fintype N] [DecidableEq N] [Fintype R]
    {m j k t halfGap : ℕ} (weight : NumberField.InfinitePlace E → ℕ)
    (rows : NumberField.InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ N ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < Fintype.card N)
    (s : R → ℤˣ) (number : R → ℕ) (pick : Fin (positiveRankAt k j) → R)
    (h_number : ∀ (q : Fin (positiveRankAt k j)) a, s a = 1 ∧ number a = q ↔ a = pick q)
    (f : R → L) (g : AddedIndex m j → L) :
    let p := positiveRankAt k j
    let cols (τ : NumberField.InfinitePlace E) (h : ℕ) :=
      (SchurModule.positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
        ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j) h)
    let M := Exchange.constantRows m j p cols rows Y
    renameRowsCols id (f ∘ pick ⊕ᵥ g) (stackedDetProd order M) =
      ∑ l : WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ N) cols,
        renameRowsCols id f (letterPoly s number 1 cols (Pi.single l 1)) *
          renameRowsCols id g (Exchange.stackedDetProdCoords cols order M l) := by
  intro p cols M
  exact Exchange.renameRowsCols_eq_sum_letterPoly_of_toPoly s number pick h_number cols _ _
    (Exchange.toPoly_stackedDetProdCoords_of_targetParameter weight rows Y order hk hj ht h_step h_rank) f g

end LineLeftSide

namespace Exchange

open Matrix Sum
open NumberField (InfinitePlace)

/-- Changing the basis matrix in the definite block changes the constant rows
by the transpose of the same block matrix. The unit rows lie in the identity
blocks. -/
lemma constantRows_mul_transpose_eq_mul_fromBlocks_at
    {E : Type} [Field E] [CMType E] {m j r extra : ℕ}
    (κ : InfinitePlace E → ℕ → ℕ)
    (rows : InfinitePlace E → Fin extra → Fin (2 * m) → Exchange.FlatIndex m)
    (Y B : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) E)
    (A : Matrix (Exchange.CarrierIndex m) (Exchange.CarrierIndex m) E) :
    Exchange.constantRows m j r κ rows (Y * Bᵀ) =
      fun τ k ↦ Exchange.constantRows m j r κ rows Y τ k *
        (fromBlocks 1 0 0 ((fromBlocks 1 0 0 (fromBlocks B 0 0 A)).map (Φ τ)))ᵀ := by
  ext τ k x z
  -- Write the entry of the product on the right as a sum.
  refine .trans ?_ Matrix.mul_apply.symm
  obtain k | k := k
  · -- A row that is a standard basis vector, in a block where the matrix is the identity.
    obtain z | z | z | z := z
    all_goals simp [Exchange.constantRows_inl_apply, constantRowUnitColumn, one_apply]
    all_goals split <;> simp [eq_comm]
  · -- A row of τ(Y), supported on the block of B.
    obtain z | z | z | z := z <;> simp [Exchange.constantRows_inr, mul_apply]

end Exchange

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open Matrix MvPolynomial Fintype Finset Rows ComplexConjugate Complex RingHom
open NumberField (InfinitePlace)

/-- A rational change of the definite points acts on the kernel coordinates
by the Weyl representation. The determinant powers of the stacked product
cancel the character powers at every infinite place. -/
lemma modKernelBilin_stackedDetProdCoords_change_basis
    {E a L N : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype L] [DecidableEq L]
    [Fintype N] [DecidableEq N] {p : ℕ}
    {ι : InfinitePlace E → Type} [∀ τ, Fintype (ι τ)]
    (κ : InfinitePlace E → ℕ → ℕ) (e : a ⊕ N ≃ Fin p ⊕ L)
    (M M' : ∀ τ, ι τ → Matrix a (Fin p ⊕ L) ℂ)
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_char : χ.HasWeight (fun τ ↦ -(Fintype.card (ι τ) : ℤ)) ψ)
    {𝔪 : Modulus E} (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Γ : U (stdSpace E L).J) (γ : U (stdSpace E N).J)
    (g : Gf E L) (h : Gf E N) (c : ℂ) (H : ℤ)
    (h_rows : M' = fun τ k ↦ M τ k *
      (fromBlocks 1 0 0 ((Γ : Matrix L L E).map (Φ τ)))ᵀ) :
    (stdSpace E N).weightRep κ 0 γ⁻¹
      (star (c • modKernelBilin (stdSpace E L) (stdSpace E N) χ χ 𝔪
        (1, (stdSpace E L).embFin Γ * g) (1, (stdSpace E N).embFin γ * h) Ψ ∘
        (H • Exchange.stackedDetProdCoords κ e M'))) =
      star (c • modKernelBilin (stdSpace E L) (stdSpace E N) χ χ 𝔪 (1, g) (1, h) Ψ ∘
        (H • Exchange.stackedDetProdCoords κ e M)) := by
  let A (τ : InfinitePlace E) : Matrix N N ℂ :=
    (↑γ⁻¹ : Matrix N N E).map (Φ τ)
  let B (τ : InfinitePlace E) : Matrix L L ℂ :=
    (Γ : Matrix L L E).map (Φ τ)
  let B' (τ : InfinitePlace E) : Matrix (Fin p ⊕ L) (Fin p ⊕ L) ℂ :=
    fromBlocks 1 0 0 (B τ)
  have h_subst : twoSidedSubst A B' (stackedDetProd e M') =
      (∏ τ : InfinitePlace E, ((A τ).det * (B' τ).det) ^ Fintype.card (ι τ)) •
        stackedDetProd e M := by
    rw [h_rows]
    exact twoSidedSubst_stackedDetProd e M A B'
  let θ' := modKernelBilin (stdSpace E L) (stdSpace E N) χ χ 𝔪
    (1, (stdSpace E L).embFin Γ * g) (1, (stdSpace E N).embFin γ * h) Ψ
  let θ := modKernelBilin (stdSpace E L) (stdSpace E N) χ χ 𝔪 (1, g) (1, h) Ψ
  have h_kernel (l : WeylIndex N κ) :
      θ' (∑ k, schur κ A l k • Exchange.stackedDetProdCoords κ e M' k) =
        θ (Exchange.stackedDetProdCoords κ e M l) := by
    refine (modKernelStdSpace_embFin_mul h_char h_char 𝔪 Ψ _ Γ γ g h).trans ?_
    simp only [Exchange.stackedDetProdCoords]
    rw [twoSidedSubst_firstColsCoord A B h_subst]
    simp [θ, A, B, B', ← modKernelBilin_apply, ← map_det, mul_pow,
      -card_sum, ← mapMatrix_apply, prod_mul_distrib]
    field [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
  have h_rep (v : WeylIndex N κ → ℂ) :
      (stdSpace E N).weightRep κ 0 γ⁻¹ (star v) = star (schur κ A *ᵥ v) := by
    have h_conj (τ : InfinitePlace E) : ((starRingEnd ℂ).comp (Φ τ)).comp (starRingEnd E) = Φ τ :=
      RingHom.ext fun x ↦ by simp [starRingEnd_apply (R := E)]
    have hA : A = fun τ ↦ (GeneralLinearGroup.map (Φ τ) (↑γ⁻¹ : GL N E)).val := rfl
    have h_star : conj ∘ star v = v := star_star v
    refine star_injective ((map_weightRep conj γ⁻¹ (star v)).trans ?_)
    simp [weylRep, h_conj, hA, h_star]
  have h_coords : schur κ A *ᵥ (θ' ∘ Exchange.stackedDetProdCoords κ e M') =
      θ ∘ Exchange.stackedDetProdCoords κ e M := by
    ext l
    simpa [mulVec, dotProduct] using h_kernel l
  have h_smul (θ₀ : MvPolynomial (InfinitePlace E × N × L) ℂ →ₗ[ℂ] ℂ)
      (rows : ∀ τ, ι τ → Matrix a (Fin p ⊕ L) ℂ) :
      θ₀ ∘ (H • Exchange.stackedDetProdCoords κ e rows) =
        H • θ₀ ∘ Exchange.stackedDetProdCoords κ e rows := by
    ext l
    simp only [Function.comp_apply, Pi.smul_apply, map_zsmul]
  rw [h_rep, h_smul, h_smul, mulVec_smul, mulVec_smul, h_coords]

end ThetaLift.Rows

end
