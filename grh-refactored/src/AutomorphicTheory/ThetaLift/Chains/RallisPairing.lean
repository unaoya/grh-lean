module

public import AutomorphicTheory.ThetaLift.Chains.RallisOperators
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import AutomorphicTheory.ThetaLift.DescentPair.BlockMass
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Rallis pairing of a weighted chain

## Relation to the literature

Source: undetermined. The triangle pairing multiplies the first-arrow Rallis
operators, and rescaling the pairing to the last level cancels the group orders.
-/

open Finset LinearMap Module NumberFields SchurModule Weil

@[expose] public section


open Exchange

namespace MatrixAlgebra.Exchange.IsTriangle

variable {I V U : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [AddCommGroup U] [Module ℂ U]
  {m : ℕ} {w : I → ℕ → ℕ} [∀ t n, NeZero (w t n)]
  {B : Type*} [CommMonoid B] {M : (I → ℂ) → B → Prop} {L : ℕ → ℕ → B} {A : B}
  {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
  {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
  {j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0}

/-- A common denominator in the first-arrow Rallis formulas contributes its
inverse to the power of the length of the chain. The Rallis operators multiply
in row order. -/
lemma exists_inner_weightedChain_eq_rallisProduct
    (h_tri : IsTriangle m w a d j) (h_moduli : HasSquareModuli m w M L A a d)
    (s : U →ₗ[ℂ] V) (r : I → ℂ) (S : I → ℕ → End ℂ U) {C : ℕ → I → ℂ} (hC : ∀ i, M (C i) 1)
    (hS : ∀ i < m, ∀ (t : I) (x : V) (y : U),
      w t 0 * inner ℂ (a t i 0 (j i x)) (a t i 0 (j i (s y))) =
        C i t * inner ℂ x (s (((r t)⁻¹ • S t i) y))) :
    ∃ κ : I → ℂ,
      M κ (∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, A * L i k) ∧
      ∀ (t : I) (x : V) (y : U),
        inner ℂ (weightedChain w a t 0 m (j 0 x)) (weightedChain w a t 0 m (j 0 (s y))) =
          κ t * ((w t 0 : ℂ) * w t 1 ^ m / w t m) / (r t) ^ m *
            inner ℂ x (s (ThetaLift.rallisProduct m (S t) y)) := by
  obtain ⟨κ, hκ, h_inner⟩ := exists_inner_weightedChain_eq h_tri h_moduli
    (fun t i ↦ (r t)⁻¹ • S t i) hC hS m 0 (zero_add m)
  refine ⟨κ, hκ, fun t x y ↦ ?_⟩
  have h_prod : ((List.range' 0 m).map fun i ↦ (r t)⁻¹ • S t i).prod =
      (r t)⁻¹ ^ m • ThetaLift.rallisProduct m (S t) := by
    simpa [ThetaLift.rallisProduct, Function.comp_def, ← List.range_eq_range'] using
      (List.smul_prod ((List.range m).map (S t)) (r t)⁻¹).symm
  have h_map : s (((List.range' 0 m).map fun i ↦ (r t)⁻¹ • S t i).prod y) =
      (r t)⁻¹ ^ m • s (ThetaLift.rallisProduct m (S t) y) := by
    rw [h_prod, LinearMap.smul_apply, map_smul]
  rw [div_eq_mul_inv _ (r t ^ m), mul_assoc _ (r t ^ m)⁻¹, ← inv_pow,
    ← inner_smul_right, ← h_map]
  exact h_inner t x y

end MatrixAlgebra.Exchange.IsTriangle

namespace ThetaLift

/-- The fixed part of the change in Gram coefficient at the last level. The
last Weyl basis contributes its cardinality, and each lift contributes the
factor of the chosen places of the descent pair. -/
noncomputable def chainGramIndexConstant {E r v Φ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype v] [DecidableEq v] [Fintype Φ] [DecidableEq Φ]
    (n : Type) [Fintype n] [DecidableEq n] (columns : Φ → ℕ → ℕ)
    (index : ℂ) (O : DescentPair E r v) (m : ℕ) : ℂ :=
  Fintype.card (WeylIndex n columns) * index * O.chosenFactor ^ m

/-- Change the weighted-chain Gram coefficient to the last level by multiplying
the fixed part by the prescribed power of the cardinality of the residue ring. -/
noncomputable def chainGramIndexFactor {E : Type} [Field E] [CMType E]
    (fixed : ℂ) (𝔪 : Modulus E) (k : ℤ) : ℂ :=
  fixed * Nat.card 𝔪.ResidueRing ^ k

/-- The Gram coefficient after taking the weighted chain to the last level. -/
noncomputable def chainGramCoefficient {E : Type} [Field E] [CMType E]
    (κ fixed : ℂ) (𝔪 : Modulus E) (k : ℤ) : ℂ :=
  κ * chainGramIndexFactor fixed 𝔪 k

/-- Each pair of stages contributes a critical-value exponent and an adjoint
exponent, both the square of the block rank. The final level index contributes
twice its exponent to the squared norm. -/
def chainModulusExponent (m blockRank : ℕ) (levelExponent : ℤ) : ℤ :=
  m.choose 2 * ((blockRank : ℤ) ^ 2 + (blockRank : ℤ) ^ 2) + levelExponent * 2

/-- The level index and the weighted-chain Gram factor carry reciprocal group
order ratios. Changing levels cancels the ratios, and splitting the normalized
Gram factor keeps the fixed and twist factors visible. -/
lemma levelIndex_mul_weightedChainGramFactor (m : ℕ)
    {index coeff gram r a b κ fixed q : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h_index : index = coeff * gram ^ m * b / a)
    (h_gram : gram / r = fixed * q) :
    index * (κ * (a / b) / r ^ m) = κ * (coeff * fixed ^ m) * q ^ m := by
  have h_cancel : (b / a) * (a / b) = 1 := by field_simp
  calc
    _ = κ * coeff * ((gram / r) ^ m * ((b / a) * (a / b))) := by
      rw [h_index, div_pow]
      ring
    _ = _ := by
      rw [h_cancel, mul_one, h_gram, mul_pow]
      ac_rfl

end ThetaLift
