module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairings
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.Weil.DualPair.FlipScalarBounds
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# A p-adic denominator for block branching pairings

Block equivariance relates the pairing at a finite point and at its translate by the flip scalar.
The factors clearing the character of the added line give a denominator for the pairing.
-/

open Matrix MatrixAlgebra NumberField NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


namespace AutomorphicForm

/-- The finite branching point obtained by adjoining the `m`-th power of the
rank-one flip scalar for the given modulus. -/
noncomputable def branchingFlipPoint {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (𝔪 : Modulus E) (σ : n ⊕ Unit ≃ n') (m : ℕ) (g : Gf E n) : Gf E n' :=
  U.block σ (g, 𝔪.flipScalar Unit ^ m)

/-- The product over infinite places that clears the character of the extra line of a
branching pairing. The flip is applied `m` times, and `d` and `a` clear the modulus
factor and the chosen Weil scalar. -/
noncomputable def branchingPairingDenominator {E n : Type} [Field E] [CMType E] [Fintype n]
    (n' : Type) [Fintype n'] (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (d a m : ℕ) : ℕ :=
  ∏ τ, (d * a) ^ (m * (branchingLineExponent (n' := n') κ e l τ).natAbs)

end AutomorphicForm

namespace AutomorphicForm.IsBranchingPairing

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
  {hσ : (s ⊕ᵥ r) ∘ σ.symm = t} {κ κ' : InfinitePlace E → ℕ → ℕ}
  {e e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
  {B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ} {C : GInf E t → ℂ}

/-- For a (p\)-integral pair of Weyl vectors at `g` and the block point using the Weil flip scalar,
the product of the denominators of the line character clears the branching pairing. -/
lemma norm_mul_flipScalar_pairing_le_one (hB : IsBranchingPairing hσ e e' l l' B C)
    (𝔪 : Modulus E) {p q d a : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : p.Coprime q) (h_modulus : (↑(q * d) : RingOfIntegers E) ∈ 𝔪.ideal)
    (hα : (a : 𝔸f E) * (WeilData.α (E := E)).val ∈ Ô E)
    (hα_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E) (m : ℕ)
    {g : Gf E n} {v' : WeylIndex n κ' → ℂ} {v : WeylIndex n' κ → ℂ}
    (hv' : weylGauge κ' e' g v' ≤ 1)
    (hv : weylGauge κ e (branchingFlipPoint 𝔪 σ m g) v ≤ 1) :
    ‖ιₚ ((branchingPairingDenominator n' κ e l d a m : ℕ) *
      (v' ⬝ᵥ B.map (↑) *ᵥ v))‖ ≤ 1 := by
  let L := branchingLineExponent (n' := n') κ e l
  let N (τ : InfinitePlace E) : ℕ := (d * a) ^ (m * (L τ).natAbs)
  let f (τ : InfinitePlace E) : 𝔸f E →+* ℂ_[p] := adeleExtension (weightEmbedding ιₚ τ)
  let u' : Gf E Unit := (𝔪.flipScalar Unit ^ m)⁻¹
  let χ (τ : InfinitePlace E) : ℂ_[p]ˣ := (u'.val.map (f τ)).det ^ L τ
  let w' : WeylIndex n κ' → ℂ_[p] := weylRep κ' e' (fun τ ↦ g⁻¹.val.map (f τ)) *ᵥ ιₚ ∘ v'
  let w : WeylIndex n' κ → ℂ_[p] :=
    weylRep κ e (fun τ ↦ (U.block σ (g⁻¹, u')).val.map (f τ)) *ᵥ ιₚ ∘ v
  have hw' : ∀ i, ‖w' i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg one_pos.le).1 hv'
  have hw : ∀ i, ‖w i‖ ≤ 1 := by
    simpa [w, u', branchingFlipPoint, weylGauge, ← map_inv, pi_norm_le_iff_of_nonneg] using hv
  have h_int : ‖w' ⬝ᵥ B.map (↑) *ᵥ w‖ ≤ 1 :=
    NormedField.valuation.integer.sum_mem fun i _ ↦
      mul_mem (hw' i) (sum_mem fun k _ ↦ mul_mem (by simp) (hw k))
  have h_char : w' ⬝ᵥ B.map (↑) *ᵥ w = (∏ τ, χ τ : ℂ_[p]ˣ) * ιₚ (v' ⬝ᵥ B.map (↑) *ᵥ v) :=
    (hB.equivariant_spec.1 _ _ f g⁻¹ u' _ _).trans (by simp [χ, L, dotProduct, mulVec])
  change ‖ιₚ ((∏ τ, N τ : ℕ) * (v' ⬝ᵥ B.map (↑) *ᵥ v))‖ ≤ 1
  calc
    _ = (∏ τ, ‖N τ * (χ τ)⁻¹.val‖) * ‖w' ⬝ᵥ B.map (↑) *ᵥ w‖ := by
      rw [h_char, ← norm_prod, ← norm_mul, ← mul_assoc, Units.coe_prod, ← Finset.prod_mul_distrib]
      simp
    _ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦
        𝔪.norm_mul_det_flipScalar_zpow_le_one ιₚ hp h_modulus hα hα_inv m τ (L τ))).trans h_int

end AutomorphicForm.IsBranchingPairing

end
