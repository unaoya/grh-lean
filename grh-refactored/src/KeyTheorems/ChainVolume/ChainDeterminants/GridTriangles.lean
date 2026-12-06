module

public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleData
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleModuli
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridLevelFactors
public import KeyTheorems.Exchange.Squares
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers

/-!
# The triangle of grid lifts

The first-column adjoint fixes the descents along a row. The exchange identities
give the square laws, and the first-column Rallis formula supplies injectivity.
For the lower grid, the square coefficients have the indicated critical-value ratios.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Fintype MatrixAlgebra NumberFields
  SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Weil

open ThetaLift

open ThetaLift.Exchange

open Exchange

open Rows

open Exchange ThetaLift.Exchange

noncomputable section

namespace DiscreteSeries

open Fintype

/-- `card I + 1 + t ≤ 2 * halfGap` when the base rank is at most one block and
the block with its extra line fits in the half-gap. -/
private lemma card_add_block_le_two_mul_halfGap {I : Type} [Fintype I] {r t halfGap : ℕ}
    (number : I ≃ Fin r) (h_rank : r ≤ t) (h_gap : t + 1 ≤ halfGap) :
    card I + 1 + t ≤ 2 * halfGap := by
  rw [Fintype.card_congr number, Fintype.card_fin]
  omega

/-- If the rank of the base and one added block fit in the weight gap, the rank in column `j`
fits in `j` times the gap. The additional `1` allows for the line in the second triangle. -/
private lemma card_gridTriangle_le_mul_gap {I : Type} [Fintype I] {t gap j : ℕ}
    (z : Bool) (hj : 1 ≤ j) (h_gap : card I + 1 + t ≤ gap) :
    card (GridNodeIndex I t z 0 j) ≤ j * gap := by
  have h_base : card I + z.toNat ≤ j * (card I + 1) := by
    calc
      _ ≤ card I + 1 := Nat.add_le_add_left z.toNat_le _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (card I + 1) hj
  rw [card_gridNodeIndex, zero_mul, add_zero]
  calc
    _ ≤ j * (card I + 1) + j * t :=
      Nat.add_le_add h_base (Nat.mul_le_mul_left j (Nat.sub_le t z.toNat))
    _ = j * (card I + 1 + t) := (Nat.mul_add ..).symm
    _ ≤ j * gap := Nat.mul_le_mul_left j h_gap

/-- The two middle corners have equal rank. The top column has two additional
blocks relative to the bottom column. -/
private lemma gridSquare_middle_rank {I : Type} [Fintype I] (t : ℕ) (z : Bool) (n : ℕ) :
    let low := GridNodeIndex I t z 0 n
    let middle := GridNodeIndex I t z 0 (n + 1)
    let high := GridNodeIndex I t z 0 (n + 1 + 1)
    card high = card low + 2 * (t - z.toNat) ∧ Even (card (middle ⊕ middle)) := by
  dsimp only
  constructor
  · simp only [card_gridNodeIndex, Nat.add_mul, one_mul]
    omega
  · rw [card_sum]
    exact ⟨_, rfl⟩

/-- The two middle corners of a grid square satisfy the negative-sign
and weight bounds required by the square identity. The bounds use the
rank of the base, the block length and the weight gap. -/
private lemma gridSquare_middle_bounds {I : Type} [Fintype I]
    {r k t gap : ℕ} (number : I ≃ Fin r) (z : Bool) (i n : ℕ)
    (h_rank : r + 6 ≤ t) (h_gap : card I + 1 + t ≤ gap) :
    let J := GridNodeIndex I t z 0 (n + 1)
    let signs := Sum.elim (gridSignsAt number k t i z 0 (n + 1))
      (gridSignsAt number k t (i + 1) z 0 (n + 1))
    (2 * negCount signs + 2 ≤ card (J ⊕ J)) ∧
      (card (J ⊕ J) : ℤ) ≤ 2 * (↑((n + 1) * gap) : ℤ) + 2 * negCount signs := by
  dsimp only
  rw [negCount_sumElim, card_sum]
  have h_neg := negCount_gridSignsAt_add_lt number k t h_rank z i n
  have h_weight := card_gridTriangle_le_mul_gap (I := I) (t := t) (j := n + 1) z (Nat.succ_pos n) h_gap
  exact ⟨by omega, by omega⟩

/-- The two diagonals of a grid square have the same rank and number of
negative signs. Thus the middle-corner bounds apply also to the outer
corners. -/
private lemma gridSquare_outer_bounds {I : Type} [Fintype I]
    {r k t gap : ℕ} (number : I ≃ Fin r) (z : Bool) (i n : ℕ)
    (h_rank : r + 6 ≤ t) (h_gap : card I + 1 + t ≤ gap) :
    let lower := GridNodeIndex I t z 0 n
    let upper := GridNodeIndex I t z 0 (n + 1 + 1)
    let middle := GridNodeIndex I t z 0 (n + 1)
    let outerSigns := Sum.elim (gridSignsAt number k t (i + 1) z 0 n)
      (gridSignsAt number k t i z 0 (n + 1 + 1))
    let middleSigns := Sum.elim (gridSignsAt number k t i z 0 (n + 1))
      (gridSignsAt number k t (i + 1) z 0 (n + 1))
    card (lower ⊕ upper) = 2 * card middle ∧
      negCount outerSigns = negCount middleSigns ∧
      (2 * negCount outerSigns + 2 ≤ card (lower ⊕ upper)) ∧
      (card (lower ⊕ upper) : ℤ) ≤ 2 * (↑((n + 1) * gap) : ℤ) + 2 * negCount outerSigns := by
  intro lower upper middle outerSigns middleSigns
  have h_cards : card (lower ⊕ upper) = 2 * card middle := by
    rw [card_sum]
    exact card_gridNodeIndex_add_card_gridNodeIndex (I := I) t z n
  have h_signs : negCount outerSigns = negCount middleSigns := by
    dsimp only [outerSigns, middleSigns]
    rw [negCount_sumElim, negCount_sumElim, add_comm]
    exact (negCount_gridSignsAt_add number k t z i n).symm
  obtain ⟨h_lower, h_upper⟩ := gridSquare_middle_bounds number z i n h_rank h_gap
  refine ⟨h_cards, h_signs, ?_, ?_⟩
  · rw [h_cards, h_signs]
    simpa only [card_sum, ← two_mul] using h_lower
  · rw [h_cards, h_signs]
    simpa only [card_sum, ← two_mul] using h_upper

end DiscreteSeries

namespace MatrixAlgebra.Exchange

open ComplexInnerProductSpace

/-- Transport a common source subspace to each row. The first adjoint pairing
identifies the inverse image of the lift-descent composite with a Gram vector.
Closure of those vectors and triviality of their kernel give the two base
conditions in the triangle. -/
private lemma isTriangle_of_transported_firstAdjoints
    {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
    {m : ℕ} {w : I → ℕ → ℕ} {S : Submodule ℂ V}
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    (row : ∀ i : ℕ, V ≃ₗᵢ[ℂ] F i 0)
    (h_square : ∀ i n, i + (n + 1) < m → ∃ β : I → ℂ, SquareCommutes w a d i n β)
    (h_first : ∀ i < m, ∀ t : I, ∀ (y : V) (x : F i 1),
      ⟪x, a t i 0 (row i y)⟫ = ⟪d t i 0 x, row (i + 1) y⟫)
    (h_base : ∀ i < m, ∀ t : I, ∀ (y : S) (v : V),
      (∀ x : V, ⟪v, x⟫ = ⟪a t i 0 (row i y), a t i 0 (row i x)⟫) →
      v ∈ S ∧ (v = 0 → y = 0)) :
    IsTriangle m w a d (fun i ↦ (row i).toLinearIsometry.comp S.subtypeₗᵢ) := by
  have h_return (i : ℕ) (hi : i < m) (t : I) (y : S) :
      let v := (row (i + 1)).symm (d t i 0 (a t i 0 (row i y)))
      v ∈ S ∧ (v = 0 → y = 0) := by
    intro v
    apply h_base i hi t y
    intro x
    rw [← (row (i + 1)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact (h_first i hi t x (a t i 0 (row i y))).symm
  refine ⟨h_square, fun i hi t y x ↦ h_first i hi t y x, fun i hi t y ↦ ?_, fun i hi t y hy ↦ ?_⟩
  · exact ⟨⟨_, (h_return i hi t y).1⟩, (row (i + 1)).apply_symm_apply _⟩
  · apply (h_return i hi t y).2
    change (row (i + 1)).symm (d t i 0 (a t i 0 (row i y))) = 0
    rw [show d t i 0 (a t i 0 (row i y)) = 0 from hy, map_zero]

open ComplexConjugate in
/-- Assemble a triangle from the pairings at its first edges and squares.
When moduli are specified, the same square coefficients give the commutation
law and the adjoint pairings give the second square law. -/
private lemma isTriangle_and_hasSquareModuli_of_inner
    {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)] {B : Type*} [CommMonoid B]
    {m : ℕ} {w : I → ℕ → ℕ} {S : Submodule ℂ V}
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    (row : ∀ i : ℕ, V ≃ₗᵢ[ℂ] F i 0)
    (h_first : ∀ i < m, ∀ t : I, ∀ (y : V) (x : F i 1),
      ⟪x, a t i 0 (row i y)⟫ = ⟪d t i 0 x, row (i + 1) y⟫)
    (h_base : ∀ i < m, ∀ t : I, ∀ (y : S) (v : V),
      (∀ x : V, ⟪v, x⟫ = ⟪a t i 0 (row i y), a t i 0 (row i x)⟫) →
      v ∈ S ∧ (v = 0 → y = 0))
    {hasModuli : Prop} {M : (I → ℂ) → B → Prop} {L : ℕ → ℕ → B} {A : B}
    (h_one : M 1 1)
    (h_mul : ∀ {c c' f f'}, M c f → M c' f' → M (c * c') (f * f'))
    (h_square : ∀ i n, i + (n + 1) < m → ∃ β : I → ℂ,
      (∀ t y x, w t n * ⟪x, a t (i + 1) n (d t i n y)⟫ =
        conj (β t)⁻¹ * w t (n + 2) * ⟪x, d t i (n + 1) (a t i (n + 1) y)⟫) ∧
      (hasModuli → M β (L (i + 1) (i + 1 + n + 1))))
    (adj : I → ∀ i n : ℕ, F i (n + 1 + 1) → F i (n + 1))
    (h_adj : ∀ i n, i + (n + 1) < m → ∀ t x y,
      ⟪a t i (n + 1) y, x⟫ = ⟪y, adj t i n x⟫)
    (h_adjoint : hasModuli → ∀ i n, i + (n + 1) < m → ∃ κ : I → ℂ, M κ A ∧
      ∀ t x y, ⟪d t i n (adj t i n x), y⟫ = κ t * ⟪d t i (n + 1) x, a t (i + 1) n y⟫) :
    IsTriangle m w a d (fun i ↦ (row i).toLinearIsometry.comp S.subtypeₗᵢ) ∧
      (hasModuli → HasSquareModuli m w M L A a d) := by
  have h_comm (i n : ℕ) (hi : i + (n + 1) < m) :
      ∃ β : I → ℂ, SquareCommutes w a d i n β ∧ (hasModuli → M β (L (i + 1) (i + 1 + n + 1))) := by
    obtain ⟨β, h_inner, h_modulus⟩ := h_square i n hi
    refine ⟨β, fun t y ↦ ext_inner_left ℂ fun x ↦ ?_, h_modulus⟩
    rw [inner_smul_right, inner_smul_right, div_eq_inv_mul, ← map_inv₀]
    exact h_inner t y x
  refine ⟨isTriangle_of_transported_firstAdjoints row
    (fun i n hi ↦ (h_comm i n hi).imp fun _ ↦ And.left) h_first h_base,
    fun h ↦ ⟨h_one, @h_mul, fun i n hi ↦ (h_comm i n hi).imp fun _ hβ ↦ ⟨hβ.2 h, hβ.1⟩, ?_⟩⟩
  intro i n hi
  obtain ⟨κ, hκ, h_pairing⟩ := h_adjoint h i n hi
  exact ⟨κ, hκ, fun t x ↦ ⟨adj t i n x, h_adj i n hi t x, h_pairing t x⟩⟩

/-- Transfer the pairing around a commuting square to the opposite diagonal.
The descent and ascent are paired after translation on the lower row, which
the lower lift intertwines up to the scalar `η`. -/
private lemma inner_descent_eq_of_reversed_square
    {A B C T : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    {L₀ : C →ₗ[ℂ] T} {L₁ : A →ₗ[ℂ] B} {D₀ : C →ₗ[ℂ] A} {D₁ : T →ₗ[ℂ] B}
    {A₀ : A →ₗ[ℂ] C} {A₁ : B →ₗ[ℂ] T} {R₀ : A → A} {R₁ : B → B}
    {c₀ γ η c₁ : ℂ} {x : T} {x' : C}
    (h_adj : ∀ v, ⟪L₀ v, x⟫ = ⟪v, x'⟫)
    (h_descent : ∀ u, ⟪D₀ x', u⟫ = c₀ * ⟪x', A₀ (R₀ u)⟫)
    (h_ascent : ∀ v, ⟪x, A₁ (R₁ v)⟫ = c₁ * ⟪D₁ x, v⟫)
    (h_comm : ∀ u, ⟪x, L₀ (A₀ u)⟫ = γ * ⟪x, A₁ (L₁ u)⟫)
    (h_shift : ∀ u, L₁ (R₀ u) = η • R₁ (L₁ u)) (y : A) :
    ⟪D₀ x', y⟫ = (c₀ * γ * η * c₁) * ⟪D₁ x, L₁ y⟫ := by
  calc
    ⟪D₀ x', y⟫ = c₀ * ⟪x', A₀ (R₀ y)⟫ := h_descent y
    _ = c₀ * ⟪x, L₀ (A₀ (R₀ y))⟫ := by
      rw [← inner_conj_symm x', ← h_adj, inner_conj_symm]
    _ = c₀ * (γ * ⟪x, A₁ (L₁ (R₀ y))⟫) := by rw [h_comm]
    _ = _ := by rw [h_shift, map_smul, inner_smul_right, h_ascent]; simp only [mul_assoc]

end MatrixAlgebra.Exchange

namespace ClassField

/-- Taking reciprocals reverses the modulus exponent when the other factor is one. -/
private lemma HasAbsUpToNormPower.inv_of_one
    {I : Type} {q : I → ℕ} {c : I → ℂ} {k : ℤ}
    (h : HasAbsUpToNormPower q c 1 k) : HasAbsUpToNormPower q c⁻¹ 1 (-k) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C⁻¹, fun i ↦ ?_⟩
  simp [hC, _root_.zpow_neg]
  rw [mul_comm]

/-- The exponents of the reversed square and of the two adjacent pairs
combine into the square of the increment in rank. -/
private lemma HasAbsUpToNormPower.mul_reversedSquare
    {E : Type} [Field E] [CMType E] {M m : ℕ}
    {c₀ γ η c₁ : MFoldTwist E M m → ℂ} (r t : ℤ) :
    let q : MFoldTwist E M m → ℕ := fun ϑ ↦ ϑ.normQ
    HasAbsUpToNormPower q c₀ 1 (-(r * (r + t))) →
    HasAbsUpToNormPower q γ 1 (-(t * (t + r * 2))) →
    (∀ i, ‖η i‖ = 1) →
    HasAbsUpToNormPower q c₁ 1 ((r + t) * (r + 2 * t)) →
    HasAbsUpToNormPower q (c₀ * γ * η * c₁) 1 (t ^ 2) := by
  intro q h₀ hγ hη h₁
  have hη' : HasAbsUpToNormPower q η 1 0 := ⟨1, by simp [hη]⟩
  have h_exp : -(r * (r + t)) + -(t * (t + r * 2)) + 0 + (r + t) * (r + 2 * t) = t ^ 2 := by
    ring
  simpa only [mul_one, h_exp] using ClassField.HasAbsUpToNormPower.mul_twistNorm
    (ClassField.HasAbsUpToNormPower.mul_twistNorm (ClassField.HasAbsUpToNormPower.mul_twistNorm h₀ hγ) hη') h₁

open Fintype in
/-- The reciprocal of a power of the residue-ring cardinality gives the
negative of that exponent in the norm of the twist modulus. -/
private lemma HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one
    {E T : Type} [Field E] [CMType E] (M : T → Modulus E) (q : T → ℕ) (a : ℕ)
    (h_card : ∀ i, card (M i).ResidueRing = a * q i) {c : T → ℂ} {k : ℕ}
    (h_norm : ∀ i, ‖c i‖ ^ 2 * card (M i).ResidueRing ^ k = 1) :
    HasAbsUpToNormPower q c 1 (-(k : ℤ)) := by
  refine HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow M q a h_card 1 (-(k : ℤ)) fun i ↦ ?_
  rw [one_mul, _root_.zpow_neg, _root_.zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (h_norm i)

open Fintype in
/-- The Fourier coefficient of the reversed square contributes the negative
of the matrix Gauss exponent. An exchange coefficient with constant squared
norm changes only the constant in the norm formula. -/
private lemma HasAbsUpToNormPower.squareLawFourierFactor_mul_div
    {E N T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] {level m : ℕ}
    (M : MFoldTwist E level m → Modulus E)
    (χ : ∀ ϑ, MulChar (M ϑ).ResidueRing ℂ)
    (h_primitive : ∀ ϑ, IsPrimitiveMulChar (χ ϑ))
    {a : ℕ} (h_card : ∀ ϑ, card (M ϑ).ResidueRing = a * ϑ.normQ)
    {c : MFoldTwist E level m → ℂ} {C : ℝ} (κ : ℂ) (h_norm : ∀ ϑ, ‖c ϑ‖ ^ 2 = C) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ)
      ((fun ϑ ↦ squareLawFourierFactor N T (M ϑ).primAddChar (χ ϑ)) * fun ϑ ↦ κ / c ϑ)
      1 (-((card T * (card T + card N * 2) : ℕ) : ℤ)) := by
  have h_gauss := HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one M _ _ h_card
    (fun ϑ ↦ (SquareLaw.squareLawFourierFactor_spec N T
      (M ϑ).isPrimitive_primAddChar (h_primitive ϑ)).1)
  have h_exchange : HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ κ / c ϑ) 1 0 :=
    ⟨‖κ‖ ^ 2 / C, by simp [h_norm, div_pow]⟩
  simpa only [mul_one, add_zero] using HasAbsUpToNormPower.mul_twistNorm h_gauss h_exchange

/-- The squared norm of a square coefficient determines its stage quotient ratio and twist-norm exponent. -/
private lemma CriticalPair.hasAbsUpToNormPower_of_quotient
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ} {level m i n : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (liftCharacter : ℕ → AutChar E)
    (h_char : p.character = liftCharacter (i + n) / liftCharacter i) (h_z : p.z = pointUpper)
    (M : MFoldTwist E level m → Modulus E)
    (h_places : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (h_allowed : allowed.Finite) (h_disjoint : ∀ ϑ : MFoldTwist E level m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {β : MFoldTwist E level m → ℂ}
    (h_norm : ∀ ϑ, ‖β ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) β
      (ThetaLift.quotientRatio liftCharacter allowed pointUpper i (i + n))
      ((pointUpper : ℤ) ^ 2) := by
  rw [funext (ThetaLift.quotientRatio_add_eq_lValueNormRatioProd liftCharacter p h_char h_z)]
  simpa only [h_z] using
    p.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd n M h_places h_allowed h_disjoint h_norm

end ClassField

namespace Representation

/-- An intertwiner with a scalar factor at two group elements has the same factor
when the inverse actions are moved to opposite sides. -/
private lemma map_inv_apply_eq_smul_of_apply_map
    {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
    {g : G} {h : H} {L : V →ₗ[ℂ] W} {c : ℂ}
    (h_apply : ∀ x, σ h (L x) = c • L (ρ g x)) (y : V) :
    L (ρ g⁻¹ y) = c • σ h⁻¹ (L y) := by
  apply (σ.apply_bijective h).injective
  rw [h_apply, map_smul, Representation.self_inv_apply, Representation.self_inv_apply]

end Representation

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace Exchange
open ThetaLift.Exchange
open ThetaLift.Exchange

/-- `iteratedNextDatum Ψ 0 = Ψ` and `iteratedNextDatum Ψ (n + 1) = nextDatum (iteratedNextDatum Ψ n)`
extend a datum by one block in each index at every step. -/
private def iteratedNextDatum {R S B : Type} [CommRing R] [DecidableEq R] [Fintype R]
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (Ψ : Matrix (S ⊕ B) S R → ℂ) :
    ∀ n : ℕ, Matrix (BlockIndex S B (n + 1)) (BlockIndex S B n) R → ℂ :=
  Nat.rec Ψ fun _ ↦ nextDatum

end Exchange

namespace ThetaLift.Exchange

/-- `modLiftAdjoint S T a P Ψ e e' x = conjForm (modTransposedLift … (conjForm x))`
transposes the theta lift on the conjugate types `star e'` and `star e`. -/
private def modLiftAdjoint {E N N' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s')
    (a : ∀ (K : Type) [Fintype K], AutChar E) {M : Modulus E}
    (P : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ)
    (Ψ : Matrix N' N M.ResidueRing → ℂ) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (x : T.Form e') : S.Form e :=
  conjForm (star_star e).symm
    (modTransposedLift S T a P Ψ (star e') (star e) (conjForm rfl x))

/-- Along an edge, `⟪Θ y, x⟫ = ⟪y, conjForm (Θᵗ (conjForm x))⟫`, where `Θᵗ` is the
transposed lift between the conjugate types. -/
private lemma IsEdgeFamily.inner_modLift_adjoint
    {E N N' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ}
    {a : I → ∀ (K : Type) [Fintype K], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {d : Bool} {P : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h : IsEdgeFamily a k k' d P) (S : Space E N s) (T : Space E N' s')
    {M : Modulus E} (Ψ : Matrix N' N M.ResidueRing → ℂ) (i : I)
    (x : T.Form (k' d)) (y : S.Form (k d)) :
    inner ℂ (modLift S T (a i) P Ψ (k d) (k' d) y) x =
      inner ℂ y (modLiftAdjoint S T (a i) P Ψ (k d) (k' d) x) := by
  have h_edge := h.isPairEdge
  exact (h_edge.isArrow_lift S T Ψ i).inner_formLift_adjoint
    (h_edge.isArrow_swap_star S T Ψ i) rfl (star_star (k d)).symm x y

/-- An edge and its opposite admit adjoint finite data, with one real
convolver for the whole family. The original finite data may vary with the
modulus and the parameter. -/
private theorem IsEdgeFamily.exists_adjoint_finiteDatum
    {E N N' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ}
    {l : NumberField.InfinitePlace E → N → ℤ}
    {a : I → ∀ (K : Type) [Fintype K], AutChar E}
    {k' : Bool → GInf E s' → ℂ}
    {Φ Φ' : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h_edge : IsEdgeFamily a (kernelPair l s) k' false Φ)
    (h_neg : IsEdgeFamily (fun t : I ↦ oppositeChar (a t)) (kernelPair l (-s)) k' true Φ')
    (S : Space E N s) (T : Space E N' s') (M : I → Modulus E)
    (Ψ : ∀ t, Matrix N' N (M t).ResidueRing → ℂ) :
    ∃ Ψ' : ∀ t, Matrix N' N (M t).ResidueRing → ℂ,
      ∀ (t : I) (y : S.Form (typeKernel l s)) (x : T.Form (k' false)),
        inner ℂ x (modLift S T (a t) Φ (Ψ t) (typeKernel l s) (k' false) y) =
          inner ℂ (modTransposedLift S.neg T (oppositeChar (a t)) Φ' (Ψ' t)
            (k' false) (typeKernel l (-s)) x) (ThetaLift.formNegEquiv S l y) := by
  obtain ⟨α, hα⟩ := h_neg.exists_lift_eq_realConv (Φ.map (starRingEnd ℂ))
  exact ⟨fun t ↦ adjointThetaDatum S T (k' true) α (Ψ t),
    fun t ↦ h_edge.inner_modLift_eq_inner_modTransposedLift S T h_neg hα t (Ψ t)⟩

/-- The two weighted inner products satisfy `left t = (conj (β t))⁻¹ * right t`,
with `‖β t‖ ^ 2 = C' * lValueProd (M t).places (ν t) gap` for a common real constant `C'`.
The four edge families give the square law. The far edge uses `nextDatum` of the near datum. -/
private theorem exists_inner_modTransposedLift_eq_of_isEdgeFamily
    {E a n b I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN : n → ℤˣ} {sAB : a ⊕ b → ℤˣ} {sNB : n ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E n sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E (n ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {M : I → Modulus E} {ν : I → AutChar E} {χ : ∀ i, MulChar (M i).ResidueRing ℂ}
    {α liftCharacter : I → ∀ (m : Type) [Fintype m], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × n × a) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × (a ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × n) ℂ}
    (h_leftTop : IsEdgeFamily α kAB kNB true Φ₁)
    (h_liftTop : IsEdgeFamily liftCharacter kN kNB false P₁)
    (h_liftBottom : IsEdgeFamily liftCharacter kA kAB false P₀)
    (h_leftBottom : IsEdgeFamily α kA kN true Φ₀)
    (h_signs : negCount (sN ⊕ᵥ sAB) = negCount sNB + negCount sA) (gap : ℕ)
    (h_rank : card (n ⊕ b) = card a + 2 * gap)
    (h_few_neg : 2 * negCount (sN ⊕ᵥ sAB) + 2 ≤ card (n ⊕ (a ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (n ⊕ (a ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sN ⊕ᵥ sAB))
    (h_tame : ∀ i, IsTameFor (M i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n + card (a ⊕ b) → liftCharacter i p * α i q = rankTwist (ν i)⁻¹ (n ⊕ (a ⊕ b))) :
    ∃ (C' : ℝ) (β : I → ℂ),
      (∀ i, ‖β i‖ ^ 2 = C' * lValueProd (M i).places (ν i) gap) ∧
      ∀ (i : I) (Ψ : Matrix n a (M i).ResidueRing → ℂ) (y : N.Form (kN false)) (x : AB.Form (kAB false)),
        card (GL a (M i).ResidueRing) * inner ℂ x
          (modLift A AB (liftCharacter i) P₀ (pointDatum (M i).ResidueRing) (kA false) (kAB false)
            (modTransposedLift A N (α i) Φ₀ Ψ (kN false) (kA false) y)) =
        (conj (β i))⁻¹ * card (GL (n ⊕ b) (M i).ResidueRing) * inner ℂ x
          (modTransposedLift AB NB (α i) Φ₁ (nextDatum Ψ) (kNB false) (kAB false)
            (modLift N NB (liftCharacter i) P₁ (pointDatum (M i).ResidueRing) (kN false) (kNB false) y)) := by
  obtain ⟨C, κ, h_square⟩ := _root_.Exchange.one_square_identity_of_isEdgeFamily A NB N AB
    h_leftTop h_liftTop h_liftBottom h_leftBottom swapFirstTwo h_signs gap h_rank h_few_neg hμ h_tame h_chars
  choose c _ hc h_law using h_square
  refine ⟨C / ‖κ‖ ^ 2, fun i ↦ conj (c i / κ), ?_, ?_⟩
  · intro i
    rw [RCLike.norm_conj, norm_div, div_pow, hc i, div_mul_eq_mul_div]
  · intro i Ψ y x
    rw [conj_conj, inv_div, modTransposedLift_eq_sum A N (α i) Φ₀ Ψ,
      modTransposedLift_eq_sum AB NB (α i) Φ₁ (nextDatum Ψ)]
    simpa [map_sum, map_smul, inner_sum, inner_smul_right, LinearMap.comp_apply, innerₛₗ_apply_apply] using!
      (h_law i y (innerₛₗ ℂ x)).sum_eq_nextDatum Ψ

/-- For a square with reversed edges, the four edge families give the
point-data comparison. Fourier transformation then multiplies the
coefficient by the matrix Gauss factor. -/
private theorem exists_inner_modTransposedLift_fourier_eq_of_isEdgeFamily
    {E a b I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN sAB : a ⊕ b → ℤˣ} {sNB : (a ⊕ b) ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E (a ⊕ b) sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E ((a ⊕ b) ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {M : I → Modulus E} {ν : I → AutChar E} {χ : ∀ i, MulChar (M i).ResidueRing ℂ}
    {α β : I → ∀ (m : Type) [Fintype m], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × a × (a ⊕ b)) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × ((a ⊕ b) ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    (h_revTop : IsEdgeFamily α kNB kAB true Φ₁)
    (h_liftBottom : IsEdgeFamily β kA kAB false P₀)
    (h_liftTop : IsEdgeFamily β kN kNB false P₁)
    (h_revBottom : IsEdgeFamily α kN kA true Φ₀)
    (h_signs : negCount (sA ⊕ᵥ sNB) = negCount sAB + negCount sN)
    (h_few_neg : 2 * negCount (sA ⊕ᵥ sNB) + 2 ≤ card (a ⊕ ((a ⊕ b) ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (a ⊕ ((a ⊕ b) ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sA ⊕ᵥ sNB))
    (h_tame : ∀ i, IsTameFor (M i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card a + card ((a ⊕ b) ⊕ b) → β i p * α i q = rankTwist (ν i)⁻¹ (a ⊕ ((a ⊕ b) ⊕ b)))
    (h_primitive : ∀ i, IsPrimitiveMulChar (χ i)) :
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C ∧
      ∀ (Ψ : Matrix (a ⊕ b) a (M i).ResidueRing → ℂ) (y : A.Form (kA false)) (x : NB.Form (kNB false)),
        inner ℂ x (modLift N NB (β i) P₁ (pointDatum (M i).ResidueRing) (kN false) (kNB false)
          (modTransposedLift N A (α i) Φ₀ (matrixFourier (M i).primAddChar (star Ψ)) (kA false) (kN false) y)) =
        squareLawFourierFactor a b (M i).primAddChar (χ i) * (κ / c) * inner ℂ x
          (modTransposedLift NB AB (α i) Φ₁ (matrixFourier (M i).primAddChar (star (nextDatum Ψ))) (kAB false) (kNB false)
            (modLift A AB (β i) P₀ (pointDatum (M i).ResidueRing) (kA false) (kAB false) y)) := by
  obtain ⟨C, κ, h_square⟩ := _root_.Exchange.one_square_identity_of_isEdgeFamily N AB A NB
    h_revTop h_liftBottom h_liftTop h_revBottom swapFirstTwo h_signs 0 rfl h_few_neg hμ h_tame h_chars
  refine ⟨C, κ, fun i ↦ ?_⟩
  obtain ⟨c, _, hc, h_law⟩ := h_square i
  have h_empty : lValueProd (M i).places (ν i) 0 = 1 := by simp [lValueProd]
  refine ⟨c, by simpa only [h_empty, mul_one] using hc, fun Ψ y x ↦ ?_⟩
  rw [modTransposedLift_eq_sum N A (α i) Φ₀ (matrixFourier (M i).primAddChar (star Ψ)),
      modTransposedLift_eq_sum NB AB (α i) Φ₁ (matrixFourier (M i).primAddChar (star (nextDatum Ψ)))]
  simpa [map_sum, map_smul, inner_sum, inner_smul_right, LinearMap.comp_apply, innerₛₗ_apply_apply] using!
    (SquareLaw.squareLawFourierFactor_spec a b (M i).isPrimitive_primAddChar (h_primitive i)).2 Ψ
      (h_law y (innerₛₗ ℂ x))

open Space ComplexInnerProductSpace in
/-- Right translation transfers the conjugate of the first form to the given
function in the Petersson pairing. Conjugating the resulting pairing gives
the scalar for the transposed lift. -/
private lemma inner_eq_of_conj_translate_and_petersson
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    {f y : S.Form e} {u : Gf E n} {L : UnitaryGroups.G E s → ℂ} {c κ v : ℂ}
    (h_conj : ∀ g, conj (f.val g) = c * L (g * (1, u)))
    (h_trade : S.petersson (S.formRep e u⁻¹ y).val (star L) = κ * v) :
    ⟪f, y⟫ = c * conj κ * conj v := by
  let y' := S.formRep e u⁻¹ y
  calc
    ⟪f, y⟫ = ⟪S.formRep e u⁻¹ f, y'⟫ := (inner_formRep u⁻¹ f y).symm
    _ = c * S.petersson (star L) y'.val := by
      simp [inner_eq_petersson, petersson, formRep_apply, h_conj, mul_assoc, integral_const_mul,
        Prod.mk_one_one]
    _ = _ := by rw [← conj_petersson, h_trade, map_mul, mul_assoc]

open Space ComplexInnerProductSpace in
/-- Replace a conjugated function in the second Petersson argument by a scalar
multiple of a form. -/
private lemma inner_eq_inv_mul_of_conj_and_petersson
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    {x A : S.Form e} {L : UnitaryGroups.G E s → ℂ} {c v : ℂ}
    (hc : c ≠ 0) (h_conj : ∀ g, conj (L g) = c * A.val g)
    (h_trade : S.petersson x.val (star L) = v) :
    ⟪x, A⟫ = c⁻¹ * v := by
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  calc
    c * ⟪x, A⟫ = S.petersson x.val (star L) := by
      simp [inner_eq_petersson, petersson, h_conj, mul_left_comm _ c, integral_const_mul]
    _ = v := h_trade

open NumberField in
/-- Exchanging the two spaces conjugates the kernel and Fourier-transforms its
finite datum. For a level formed from a fixed family of places and the places
of a twist, the swap factor is nonzero and its squared norm has exponent
minus the product of the two ranks in the twist norm. -/
private lemma kernelSwapFactor_spec_of_twistPlaces
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t) (a b : MFoldTwist E level k → AutChar E) :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    let c (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v) (b v)
    ClassField.HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 (-((card n * card m : ℕ) : ℤ)) ∧
      (∀ v, c v ≠ 0) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (Φ : MvPolynomial (InfinitePlace E × m × n) ℂ)
        (g : UnitaryGroups.G E s) (h : UnitaryGroups.G E t),
        conj (modKernel S T (a v) (b v) (M v) Ψ Φ g h) =
          c v * modKernel T S (b v) (a v) (M v)
            (matrixFourier (M v).primAddChar (star Ψ)) (flipPoly s t (Φ.map conj)) h
            (g * (1, (M v).flipScalar n)) := by
  intro M c
  have h (v : MFoldTwist E level k) := kernelSwapFactor_spec (M v) S T (a v) (b v)
  exact ⟨ClassField.HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one M (fun v ↦ v.normQ) _
      (fun v ↦ LevelPlaces.card_levelModulus_ofFamilyAndFinset w v.Q (apart v) e) (fun v ↦ (h v).1),
    fun v hv ↦ left_ne_zero_of_mul_eq_one (h v).1 (by change ‖c v‖ ^ 2 = 0; simp [hv]),
    fun v Ψ Φ g h' ↦ (h v).2 Ψ Φ g h'⟩

open NumberField ComplexInnerProductSpace in
/-- The finite Fourier transform and right translation identify the transposed lift
along an edge with the adjoint of the transposed lift along its reverse, up to
a scalar. Its norm exponent is minus the product of the ranks. -/
private lemma exists_inner_modTransposedLift_eq_of_reversed_edges
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t)
    {a : MFoldTwist E level k → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {Φ : MvPolynomial (InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (InfinitePlace E × n × m) ℂ}
    (hΦ : IsEdgeFamily a kS kT true Φ) (hΦ' : IsEdgeFamily a kT kS true Φ') :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    ∃ c : MFoldTwist E level k → ℂ,
      HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 (-((card n * card m : ℕ) : ℤ)) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (x : T.Form (kT false)) (y : S.Form (kS false)),
        ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ =
          c v * ⟪x, modTransposedLift T S (a v) Φ'
            (matrixFourier (M v).primAddChar (star Ψ)) (kS false) (kT false)
            (S.formRep (kS false) ((M v).flipScalar n)⁻¹ y)⟫ := by
  intro M
  let turn (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v n) (a v m)
  obtain ⟨h_turn_modulus, -, h_turn⟩ :=
    kernelSwapFactor_spec_of_twistPlaces w e apart S T (fun v ↦ a v n) (fun v ↦ a v m)
  let Q := flipPoly s t (Φ.map conj)
  obtain ⟨α, hα⟩ := hΦ'.exists_lift_eq_realConv Q
  let κ := star (realConvPeterssonFactor (kS true) α)
  have hκ := hΦ'.petersson_lift_eq_mul_inner_modTransposedLift_of_realConv Q hα
  have h_constant : HasAbsUpToNormPower (fun v : MFoldTwist E level k ↦ v.normQ)
      (fun _ ↦ conj κ) 1 0 := ⟨‖conj κ‖ ^ 2, by simp⟩
  refine ⟨turn * fun _ ↦ conj κ, ?_, fun v Ψ x y ↦ ?_⟩
  · simpa only [mul_one, add_zero] using HasAbsUpToNormPower.mul_twistNorm h_turn_modulus h_constant
  let u := (M v).flipScalar n
  let Ψ' := matrixFourier (M v).primAddChar (star Ψ)
  let y' := S.formRep (kS false) u⁻¹ y
  let L : UnitaryGroups.G E s → ℂ := Space.lift (pairThetaKer T S (a v m) (a v n))
    (modDatum T S (M v) Ψ' (Fock.polyVector _ Q)) (star x.val)
  have h_conj (g : UnitaryGroups.G E s) :
      conj ((modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x).val g) =
        turn v * L (g * (1, u)) := by
    refine (congrArg conj (hΦ.modTransposedLift_apply S T v Ψ x g)).trans ?_
    simp [L, Q, u, Ψ', turn, lift_modDatum_apply, ← integral_conj]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    exact (congrArg (fun z ↦ z * conj (x.val h)) (h_turn v Ψ Φ g h)).trans (mul_assoc ..)
  have h_trade : S.petersson y'.val (star L) =
      κ * ⟪modTransposedLift T S (a v) Φ' Ψ' (kS false) (kT false) y', x⟫ :=
    hκ v T S (M v) Ψ' x y'
  simpa only [Pi.mul_apply, inner_conj_symm] using
    inner_eq_of_conj_translate_and_petersson h_conj h_trade

open NumberField ComplexInnerProductSpace in
/-- In the reverse direction, the Fourier-transformed lift after right translation
has Petersson pairing equal to a scalar times the original transposed pairing.
The norm exponent of the scalar is the product of the two ranks. -/
private lemma exists_inner_modReversedLift_eq_of_reversed_edges
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t)
    {a : MFoldTwist E level k → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {Φ : MvPolynomial (InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (InfinitePlace E × n × m) ℂ}
    (hΦ : IsEdgeFamily a kS kT true Φ) (hΦ' : IsEdgeFamily a kT kS true Φ') :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    ∃ c : MFoldTwist E level k → ℂ,
      HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 ((card n * card m : ℕ) : ℤ) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (x : T.Form (kT false)) (y : S.Form (kS false)),
        ⟪x, modTransposedLift T S (a v) Φ' (matrixFourier (M v).primAddChar (star Ψ))
          (kS false) (kT false) (S.formRep (kS false) ((M v).flipScalar n)⁻¹ y)⟫ =
          c v * ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ := by
  intro M
  let Q := flipPoly t s (Φ'.map conj)
  have hQ : flipPoly s t (MvPolynomial.map conj Q) = Φ' :=
    AdmissibleData.flipPoly_map_conj_involutive s t Φ'
  let turn (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v n) (a v m)
  obtain ⟨h_turn_modulus, h_turn_ne, h_turn⟩ :=
    kernelSwapFactor_spec_of_twistPlaces w e apart S T (fun v ↦ a v n) (fun v ↦ a v m)
  obtain ⟨α, hα⟩ := hΦ.exists_lift_eq_realConv Q
  let κ := star (realConvPeterssonFactor (kT true) α)
  have hκ := hΦ.petersson_lift_eq_mul_inner_modTransposedLift_of_realConv Q hα
  have h_inverse := HasAbsUpToNormPower.inv_of_one h_turn_modulus
  have h_constant : HasAbsUpToNormPower (fun v : MFoldTwist E level k ↦ v.normQ)
      (fun _ ↦ κ) 1 0 := ⟨‖κ‖ ^ 2, by simp⟩
  refine ⟨turn⁻¹ * fun _ ↦ κ, ?_, fun v Ψ x y ↦ ?_⟩
  · simpa only [mul_one, add_zero, neg_neg] using
      HasAbsUpToNormPower.mul_twistNorm h_inverse h_constant
  let u := (M v).flipScalar n
  let Ψ' := matrixFourier (M v).primAddChar (star Ψ)
  let A := modTransposedLift T S (a v) Φ' Ψ' (kS false) (kT false)
    (S.formRep (kS false) u⁻¹ y)
  let L : UnitaryGroups.G E t → ℂ := Space.lift (pairThetaKer S T (a v n) (a v m))
    (modDatum S T (M v) Ψ (Fock.polyVector _ Q)) (star y.val)
  have h_conj (h : UnitaryGroups.G E t) : conj (L h) = turn v * A.val h := by
    refine .trans ?_ (congrArg _ (hΦ'.modTransposedLift_formRep_inv_apply T S v Ψ' u y h).symm)
    simp [L, turn, u, Ψ', lift_modDatum_apply, ← integral_conj]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have h_kernel := h_turn v Ψ Q g h
    rw [hQ] at h_kernel
    exact (congrArg (fun z ↦ z * y.val g) h_kernel).trans (mul_assoc ..)
  have h_trade : T.petersson x.val (star L) =
      κ * ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ :=
    hκ v S T (M v) Ψ y x
  simpa only [Pi.mul_apply, Pi.inv_apply, mul_assoc, A] using
    inner_eq_inv_mul_of_conj_and_petersson (show turn v ≠ 0 from h_turn_ne v) h_conj h_trade

open NumberField in
/-- A lift intertwines the inverse central translations with the scalar of the
pair character. The scalar has norm one at any modulus. -/
private lemma IsEdgeFamily.modLift_formRep_inv_flipScalar
    {E I n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ}
    (S : Space E n s) (T : Space E m t)
    {a : I → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {P : MvPolynomial (InfinitePlace E × m × n) ℂ}
    (h : IsEdgeFamily a kS kT false P)
    (v : I) {M : Modulus E} (Ψ : Matrix m n M.ResidueRing → ℂ) :
    let L := modLift S T (a v) P Ψ (kS false) (kT false)
    let η := pairChar (s := s) (s' := t) (a v n) (a v m)
      ((1, M.flipScalar n), 1, M.flipScalar m)
    ‖(η : ℂ)‖ = 1 ∧ ∀ y : S.Form (kS false),
      L (S.formRep (kS false) (M.flipScalar n)⁻¹ y) =
        (η : ℂ) • T.formRep (kT false) (M.flipScalar m)⁻¹ (L y) := by
  intro L η
  have h_arrow := h.isArrow_lift S T Ψ v
  have h_law (y : S.Form (kS false)) :
      T.formRep (kT false) (M.flipScalar m) (L y) =
        (η : ℂ) • L (S.formRep (kS false) (M.flipScalar n) y) :=
    h_arrow.formRep_formLift_of_eq_smul (pairWeil_flipScalar (𝔪 := M) ..) y
  exact ⟨Circle.norm_coe _, Representation.map_inv_apply_eq_smul_of_apply_map h_law⟩


open ComplexInnerProductSpace in
/-- Compute adjoint commutation from the six edge conditions and the modulus of
the twisted family. The rank increment gives the exponent of the coefficient
in the twist norm. -/
private theorem exists_adjoint_comm_of_edges
    {E I a b : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN sAB : a ⊕ b → ℤˣ} {sNB : (a ⊕ b) ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E (a ⊕ b) sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E ((a ⊕ b) ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {level m : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ ϑ : MFoldTwist E level m,
      IsConjApart (Sum.elim w (Subtype.val : ↥ϑ.Q → FinPlace E)))
    {ν : MFoldTwist E level m → AutChar E}
    {χ : ∀ ϑ : MFoldTwist E level m,
      MulChar ((LevelPlaces.ofFamilyAndFinset w ϑ.Q (apart ϑ)).levelModulus e).ResidueRing ℂ}
    {α β : MFoldTwist E level m → ∀ (n : Type) [Fintype n], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × a × (a ⊕ b)) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × ((a ⊕ b) ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    {Q₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {Q₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    (h_leftBottom : IsEdgeFamily α kA kN true Q₀)
    (h_leftTop : IsEdgeFamily α kAB kNB true Q₁)
    (h_revTop : IsEdgeFamily α kNB kAB true Φ₁)
    (h_liftBottom : IsEdgeFamily β kA kAB false P₀)
    (h_liftTop : IsEdgeFamily β kN kNB false P₁)
    (h_revBottom : IsEdgeFamily α kN kA true Φ₀)
    (h_signs : negCount (sA ⊕ᵥ sNB) = negCount sAB + negCount sN)
    (h_few_neg : 2 * negCount (sA ⊕ᵥ sNB) + 2 ≤ card (a ⊕ ((a ⊕ b) ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (a ⊕ ((a ⊕ b) ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sA ⊕ᵥ sNB))
    (h_tame : ∀ i : MFoldTwist E level m,
      IsTameFor ((LevelPlaces.ofFamilyAndFinset w i.Q (apart i)).levelModulus e)
      (ν i) μ (χ i))
    (h_chars : ∀ (i : MFoldTwist E level m) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card a + card ((a ⊕ b) ⊕ b) → β i p * α i q = rankTwist (ν i)⁻¹ (a ⊕ ((a ⊕ b) ⊕ b)))
    (h_primitive : ∀ i, IsPrimitiveMulChar (χ i)) :
    let M (ϑ : MFoldTwist E level m) := (LevelPlaces.ofFamilyAndFinset w ϑ.Q (apart ϑ)).levelModulus e
    let D₀ ϑ (ψ : Matrix (a ⊕ b) a (M ϑ).ResidueRing → ℂ) :=
      modTransposedLift A N (α ϑ) Q₀ ψ (kN false) (kA false)
    let D₁ ϑ (ψ : Matrix (a ⊕ b) a (M ϑ).ResidueRing → ℂ) :=
      modTransposedLift AB NB (α ϑ) Q₁ (nextDatum ψ) (kNB false) (kAB false)
    let L₀ ϑ := modLift N NB (β ϑ) P₁ (pointDatum (M ϑ).ResidueRing) (kN false) (kNB false)
    let L₁ ϑ := modLift A AB (β ϑ) P₀ (pointDatum (M ϑ).ResidueRing) (kA false) (kAB false)
    ∃ κ : MFoldTwist E level m → ℂ,
      HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) κ 1 ((card b : ℤ) ^ 2) ∧
      ∀ ϑ ψ x x', (∀ v, ⟪L₀ ϑ v, x⟫ = ⟪v, x'⟫) → ∀ y,
        ⟪D₀ ϑ ψ x', y⟫ = κ ϑ * ⟪D₁ ϑ ψ x, L₁ ϑ y⟫ := by
  intro M D₀ D₁ L₀ L₁
  obtain ⟨c₀, h₀, h_descent⟩ := exists_inner_modTransposedLift_eq_of_reversed_edges
    w e apart A N h_leftBottom h_revBottom
  obtain ⟨c₁, h₁, h_ascent⟩ := exists_inner_modReversedLift_eq_of_reversed_edges
    w e apart AB NB h_leftTop h_revTop
  let η (ϑ : MFoldTwist E level m) :=
    (pairChar (s := sA) (s' := sAB) (β ϑ a) (β ϑ (a ⊕ b))
      ((1, (M ϑ).flipScalar a), 1, (M ϑ).flipScalar (a ⊕ b)) : ℂ)
  have h_shift (ϑ : MFoldTwist E level m) :=
    h_liftBottom.modLift_formRep_inv_flipScalar A AB ϑ (pointDatum (M ϑ).ResidueRing)
  have h_card (ϑ : MFoldTwist E level m) :=
    LevelPlaces.card_levelModulus_ofFamilyAndFinset w ϑ.Q (apart ϑ) e
  have h_square := exists_inner_modTransposedLift_fourier_eq_of_isEdgeFamily
    (E := E) (a := a) (b := b) (I := MFoldTwist E level m) (M := M) (ν := ν) (χ := χ)
    (kA := kA) (kN := kN) (kAB := kAB) (kNB := kNB) (α := α) (β := β)
    (Φ₀ := Φ₀) (Φ₁ := Φ₁) (P₀ := P₀) (P₁ := P₁) (μ := μ)
    A N AB NB h_revTop h_liftBottom h_liftTop h_revBottom h_signs h_few_neg hμ h_tame h_chars h_primitive
  choose C κ c hc_norm h_comm using h_square
  let γ : MFoldTwist E level m → ℂ :=
    (fun ϑ ↦ squareLawFourierFactor a b (M ϑ).primAddChar (χ ϑ)) * fun ϑ ↦ κ / c ϑ
  have hγ := HasAbsUpToNormPower.squareLawFourierFactor_mul_div
    M χ h_primitive h_card (N := a) (T := b) κ hc_norm
  rw [card_sum] at h₀
  simp only [card_sum] at h₁
  push_cast at h₀ h₁ hγ
  have hr : (card a : ℤ) + card b + card b = card a + 2 * card b := by ring
  rw [hr] at h₁
  have hη (ϑ : MFoldTwist E level m) : ‖η ϑ‖ = 1 := (h_shift ϑ).1
  refine ⟨c₀ * γ * η * c₁, HasAbsUpToNormPower.mul_reversedSquare (card a) (card b) h₀ hγ hη h₁,
    fun ϑ ψ x x' h_adj y ↦ ?_⟩
  exact MatrixAlgebra.Exchange.inner_descent_eq_of_reversed_square
    (L₀ := L₀ ϑ) (L₁ := L₁ ϑ) (D₀ := D₀ ϑ ψ) (D₁ := D₁ ϑ ψ) (γ := γ ϑ)
    h_adj (h_descent ϑ ψ x') (h_ascent ϑ (nextDatum ψ) x)
    (fun u ↦ h_comm ϑ ψ u x) (h_shift ϑ).2 y

end ThetaLift.Exchange

namespace ThetaLift.Exchange

open AutomorphicForm.Rows Complex ComplexConjugate ComplexInnerProductSpace Finset LinearMap Matrix Modulus
  NumberField Space WeilData

private def formIsometryOfEq
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S T : Space E N s} (h : S = T) (k : GInf E s → ℂ) :
    S.Form k ≃ₗᵢ[ℂ] T.Form k := by
  subst T
  exact LinearIsometryEquiv.refl ℂ _

private lemma inner_formIsometryOfEq
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S T : Space E N s} (h : S = T) (e : GInf E s → ℂ) (x y : S.Form e) :
    ⟪formIsometryOfEq h e x, formIsometryOfEq h e y⟫ = ⟪x, y⟫ := by
  subst T
  rfl

private lemma formIsometryOfEq_modTransposedLift
    {E N N' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ} {S T : Space E N s} (h : S = T)
    (U : Space E N' s') (a : ∀ (K : Type) [Fintype K], AutChar E)
    {M : Modulus E} (P : MvPolynomial (InfinitePlace E × N' × N) ℂ)
    (Ψ : Matrix N' N M.ResidueRing → ℂ) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (x : U.Form e') :
    formIsometryOfEq h e (modTransposedLift S U a P Ψ e' e x) =
      modTransposedLift T U a P Ψ e' e x := by
  subst T
  rfl

private lemma formNegEquiv_transport_formRep
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S : Space E N s} {T : Space E N (-s)} (h : S.neg = T)
    (l : InfinitePlace E → N → ℤ) (g : Gf E N) (x : S.Form (FormKernel.ofHC l s)) :
    let step := Eq.ndrec (motive := fun U : Space E N (-s) ↦
      S.Form (FormKernel.ofHC l s) ≃ₗᵢ[ℂ] U.Form (FormKernel.ofHC l (-s))) (ThetaLift.formNegEquiv S l) h
    step (S.formRep (FormKernel.ofHC l s) g x) = T.formRep (FormKernel.ofHC l (-s)) g (step x) := by
  subst T
  exact ThetaLift.formNegEquiv_formRep S l g x

private lemma formIsometryOfEq_transport_formNegEquiv
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S : Space E N s} {T : Space E N (-s)} (h : S.neg = T)
    (l : InfinitePlace E → N → ℤ) (x : S.Form (FormKernel.ofHC l s)) :
    let step := Eq.ndrec (motive := fun U : Space E N (-s) ↦
      S.Form (FormKernel.ofHC l s) ≃ₗᵢ[ℂ] U.Form (FormKernel.ofHC l (-s))) (ThetaLift.formNegEquiv S l) h
    formIsometryOfEq h.symm (typeKernel l (-s)) (step x) = ThetaLift.formNegEquiv S l x := by
  subst T
  rfl

section Grid

attribute [local implicit_reducible] BlockIndex kernelPair

variable {E A J : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [Nonempty J]
  {r k t m halfGap level : ℕ} (number : A ≃ Fin r) (z : Bool)
  (weight : InfinitePlace E → ℕ) (base levelChar : AutChar E)
  {ω : ∀ w : FinPlace E, MulChar (ResField w) ℂ}

local notation "Twists" => MFoldTwist E level m
local notation "Node" => GridNodeIndex A t z 0
local notation "sgn" => (fun i n ↦ gridSignsAt number k t i z 0 n)
local notation "param" => gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight
local notation "kernel" => (fun i n ↦ kernelPair (param i n) (sgn i n))
local notation "twist" => gridTriangleTwist z

variable (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
  (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg)
  (corner : Subgroup (Gf E (GridNodeIndex A t z 0 0)))
  (v : J → FinPlace E) (depth : ℕ) [NeZero depth]
  (h_apart : ∀ ϑ : MFoldTwist E level m, IsConjApart (Sum.elim v (Subtype.val : ↥((gridTriangleTwist z ϑ).Q) → FinPlace E)))
  {allowed : Set (FinPlace E)} {weightUpper : ℝ}
  (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)

local notation "FormAt" => GridTriangleForm (k := k) (t := t) (halfGap := halfGap) number z weight G
local notation "levelPlaces" => (fun ϑ : Twists ↦ gridTriangleLevelPlaces z ϑ v (h_apart ϑ))
local notation "modAt" => (fun ϑ : Twists ↦ gridTriangleModulus z ϑ v (h_apart ϑ) depth)
local notation "horizontal" => (fun ϑ : Twists ↦
  gridTriangleLift (k := k) (t := t) (halfGap := halfGap) number z weight G
    base levelChar (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (modAt ϑ))
local notation "glCard" => (fun ϑ : Twists ↦ gridTriangleGLCard (A := A) (t := t) (z := z) (modAt ϑ))
local notation "origin" => gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number z weight G corner
local notation "row" => gridTriangleRowIsometry (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite
local notation "embed" => gridTriangleEmbed (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite corner
local notation "rightPoly" => gridTriangleRightPolynomial (k := k) (t := t) (halfGap := halfGap) number z weight
local notation "rightChar" => (fun (ϑ : Twists) i (K : Type) [Fintype K] ↦
  gridLiftChar base levelChar (2 * halfGap) (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (!z) i (card K))
local notation "leftChar" => (fun (ϑ : Twists) i ↦ oppositeChar (rightChar ϑ i))
local notation "rightWeight" => (fun i n τ ↦ gridWeightAt (!z) (card (Node n)) (liftWeightAt (weight τ) halfGap (i + 1)))
local notation "leftWeight" => (fun i n τ ↦ card (Node n) - rightWeight i n τ)
local notation "quotient" => (fun (j : Set.Icc 1 m) (ϑ : Twists) ↦
  CriticalPair.character (pairs j) * MFoldTwist.toAutChar (twist ϑ) ^ Subtype.val j)
local notation "residueChar" => (fun (j : Set.Icc 1 m) (ϑ : Twists) ↦
  (Modulus.charOfTamePart (modAt ϑ) (CriticalPair.tamePart (pairs j) * MFoldTwist.tamePart (twist ϑ) ^ Subtype.val j))⁻¹)

local notation "NormLabel" => (Multiplicative ℤ × (Twists → ℝ))
local notation "isModulus" => (fun (c : Twists → ℂ) (b : NormLabel) ↦
  HasAbsUpToNormPower (fun ϑ : Twists ↦ TameChar.normQ (Twist.toTameChar (MFoldTwist.toTwist ϑ))) c (Prod.snd b) (Multiplicative.toAdd (Prod.fst b)))
local notation "liftChar" => untwistedLiftChar base levelChar (2 * halfGap)
local notation "squareLabel" => (fun i j ↦
  (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio (levelModulus := level) (m := m) liftChar allowed t i j))
local notation "adjointLabel" => (Multiplicative.ofAdd ((t : ℤ) ^ 2), (1 : Twists → ℝ))

omit [Nonempty A] in
private theorem gridTriangleRowIsometry_formRep (i : ℕ) (g : Gf E (Node 0)) (x : FormAt 0 0) :
    row i ((G 0 0).formRep (kernel 0 0 false) g x) =
      (G i 0).formRep (kernel i 0 false) g (row i x) :=
  LinearIsometryEquiv.alongNat_intertwines
    (gridTriangleRowStep (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite)
    (fun j ↦ (G j 0).formRep (kernel j 0 false))
    (fun j ↦ formNegEquiv_transport_formRep (h_opposite j).symm (param j 0)) (i := i) (g := g) (x := x)

omit [Nonempty A] in
private theorem gridTriangleRowIsometry_opposite (i : ℕ) (x : FormAt 0 0) :
    formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0)) (row (i + 1) x) =
      ThetaLift.formNegEquiv (G i 0) (param i 0) (row i x) :=
  formIsometryOfEq_transport_formNegEquiv (h_opposite i).symm (param i 0) (row i x)

private theorem exists_gridTriangle
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (Node n) + card (Node (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : Twists, (modAt ϑ).levelOfSubgroup (n := Node 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (Node 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : Twists) w, w ∉ (modAt ϑ).places →
      gridLiftTamePart ω ϑ.tamePart (!z) i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : Twists),
      IsTameFor (modAt ϑ) (quotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (residueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : Twists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      rightChar ϑ (n + i + 1) p * leftChar ϑ i q =
        rankTwist (quotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K)
    (hasModuli : Prop) (h_lower : hasModuli → z = false) (h_depth : hasModuli → depth = 1)
    (h_chosen : hasModuli → Set.range v = allowed)
    (h_allowed : hasModuli → allowed.Finite)
    (h_quotPoint : hasModuli → ∀ j, (pairs j).z = t)
    (h_quotChar : hasModuli → ∀ j i, (pairs j).character = liftChar (i + j.val) / liftChar i)
    (h_disjoint : hasModuli → ∀ ϑ : Twists, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    ∃ d : Twists → ∀ i n, FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n,
      IsTriangle (F := FormAt) (V := origin) m glCard horizontal d embed ∧
        (hasModuli → HasSquareModuli (F := FormAt) (B := NormLabel) m glCard isModulus squareLabel adjointLabel horizontal d) := by
  have node_nonempty (n : ℕ) : Nonempty (Node n) :=
    nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z 0 n
  have right_hasWeight (ϑ : Twists) (j : ℕ) (K : Type) [Fintype K] :
      (rightChar ϑ j K).HasWeight
        (fun τ ↦ gridWeightAt (!z) (card K) (liftWeightAt (weight τ) halfGap (j + 1)))
        (gridLiftTamePart ω ϑ.tamePart (!z) j) := by
    have h_weightIndex (τ : InfinitePlace E) :
        liftWeightAt (weight τ) halfGap (j + 1) =
          liftWeightAt (weight τ) halfGap 0 + (j + 1) * (2 * halfGap) := by
      simp only [liftWeightAt, shiftedWeightAt]
      ring
    simpa only [h_weightIndex] using
      gridLiftChar_hasWeight h_zero h_weight (2 * halfGap) ϑ.toTwist.toTameChar (!z) j (card K)
  let Φ (i n : ℕ) : MvPolynomial (InfinitePlace E × Node (n + 1) × Node n) ℂ :=
    jointHarmonic (leftWeight i n) (leftWeight i (n + 1)) (-param (i + 1) n) (-param i (n + 1))
      (sgn (i + 1) n) (sgn i (n + 1))
  have h_leftParams (i n : ℕ) (h_lt : i + n < m) :
      ParamsCorrespond (leftWeight i n) (leftWeight i (n + 1))
        (-param (i + 1) n) (-param i (n + 1)) (sgn (i + 1) n) (sgn i (n + 1)) := by
    intro τ
    simp only [Pi.neg_apply]
    exact DiscreteSeries.isBlockRule_neg_grid_insert_first (weight := weight τ)
      number z hk h_gap h_rank hr ht h_lt (h_insert n (by omega))
  have h_leftPair (i n : ℕ) (h_lt : i + n < m) :
      IsEdgeFamily (fun ϑ : Twists ↦ leftChar ϑ i) (kernel (i + 1) n) (kernel i (n + 1)) true
        (Φ i n) := by
    have h := isEdgeFamily_of_paramsCorrespond (fun ϑ : Twists ↦ leftChar ϑ i) true
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (by simpa only [negIf] using! h_leftParams i n h_lt)
    simpa only [Φ, sub_eq_add_neg, Pi.neg_apply, negIf] using h
  let datum (ϑ : Twists) :=
    _root_.Exchange.iteratedNextDatum (R := (modAt ϑ).ResidueRing) (S := Node 0) (B := Fin (t - z.toNat))
  let descend (ϑ : Twists) (Ψ : Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ)
      (i n : ℕ) : FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n :=
    modTransposedLift (G (i + 1) n) (G i (n + 1)) (leftChar ϑ i) (Φ i n) (datum ϑ Ψ n)
      (kernel i (n + 1) false) (kernel (i + 1) n false)
  let adjoint (ϑ : Twists) (i n : ℕ) : FormAt i (n + 1) → FormAt i n :=
    modLiftAdjoint (G i n) (G i (n + 1)) (rightChar ϑ (n + i)) (rightPoly i n)
      (pointDatum (modAt ϑ).ResidueRing) (kernel i n false) (kernel i (n + 1) false)
  have h_rightEdge (i n : ℕ) (h_lt : i + n < m) :=
    ThetaLift.isEdgeFamily_gridTriangle_right (n := n) (offset := i) number z
      h_zero h_weight (fun ϑ : Twists ↦ ϑ.toTameChar) hk h_gap h_rank hr ht (by omega) (h_insert n (by omega))
  have h_upperIndex (i n : ℕ) : n + 1 + i = n + i + 1 := by omega
  have h_lowerIndex (i n : ℕ) : n + (i + 1) = n + i + 1 := by omega
  have h_rightSquare (i n : ℕ) (hi : i + (n + 1) < m) := by
    have h_upper := h_rightEdge i (n + 1) hi
    have h_lowerEdge := h_rightEdge (i + 1) n (by omega)
    dsimp only at h_upper h_lowerEdge
    rw [h_upperIndex i n] at h_upper
    rw [h_lowerIndex i n] at h_lowerEdge
    exact And.intro h_upper h_lowerEdge
  have h_horizontalAdjoint (i n : ℕ) (h_lt : i + n < m)
      (ϑ : Twists) (x : FormAt i (n + 1)) (y : FormAt i n) :
      ⟪horizontal ϑ i n y, x⟫ = ⟪y, adjoint ϑ i n x⟫ :=
    (h_rightEdge i n h_lt).inner_modLift_adjoint (G i n) (G i (n + 1))
      (M := modAt ϑ) (pointDatum (modAt ϑ).ResidueRing) ϑ x y
  have h_base (i : ℕ) (hi : i < m) (ϑ : Twists) (y : origin) (x : FormAt 0 0)
      (hx : ∀ v' : FormAt 0 0, ⟪x, v'⟫ =
        ⟪horizontal ϑ i 0 (row i y), horizontal ϑ i 0 (row i v')⟫) :
      x ∈ origin ∧ (x = 0 → y = 0) := by
    have h_correspond : ParamsCorrespond
        (rightWeight (0 + i) 0) (rightWeight (0 + i) 1)
        (param i 0) (param i 1) (sgn i 0) (sgn i 1) := fun τ ↦
      DiscreteSeries.isBlockRule_grid_insert_last (weight := weight τ) number z hk h_gap h_rank
        hr ht m.zero_le (by omega) (.inr rfl) (h_insert 0 (by omega))
    have h_card : card A = r := by rw [Fintype.card_congr number, Fintype.card_fin]
    have h_rank' := two_mul_card_gridNodeIndex_zero_lt (I := A) t (by simpa only [h_card] using h_t) z
    have : Nonempty (levelPlaces ϑ).ChosenIndex := by
      change Nonempty J
      infer_instance
    have h_arrow := (h_rightEdge i 0 hi).isArrow_lift (G i 0) (G i 1)
      (pointDatum (modAt ϑ).ResidueRing) ϑ
    have h_unramified (w : FinPlace E) (hw : w ∉ (modAt ϑ).places) :
        gridLiftTamePart ω ϑ.tamePart (!z) (0 + i) w = 1 := by
      simpa only [zero_add] using h_rallisTame i hi ϑ w hw
    have h_rallis := ThetaLift.SiegelWeil.pointDatum_rallis_formula_on_levelSpace
      (R := G 0 0) (S := G i 0) (T := G i 1)
      (modulus := modAt ϑ)
      (a := rightChar ϑ (0 + i) (Node 0)) (b := rightChar ϑ (0 + i) (Node 1))
      (ψ := gridLiftTamePart ω ϑ.tamePart (!z) (0 + i))
      (ψ' := gridLiftTamePart ω ϑ.tamePart (!z) (0 + i))
      h_correspond.isEdge_jointHarmonic h_rank'
      (.inr ((levelPlaces ϑ).nonempty_levelModulus_places depth true))
      h_unramified h_arrow (row i)
      (gridTriangleRowIsometry_formRep (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite i)
      (h_principal ϑ) h_standard y.val y.prop
    obtain ⟨h_level, h_zeroBase⟩ := h_rallis.1 x hx
    exact ⟨h_level, fun h ↦ Subtype.ext (h_zeroBase h)⟩
  have h_firstData (i : ℕ) (hi : i < m) :
      ∃ q : ∀ ϑ : Twists, Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ,
        ∀ (ϑ : Twists) (y : FormAt 0 0) (x : FormAt i 1),
          ⟪x, horizontal ϑ i 0 (row i y)⟫ = ⟪descend ϑ (q ϑ) i 0 x, row (i + 1) y⟫ := by
    have h_edge : IsEdgeFamily (fun ϑ : Twists ↦ rightChar ϑ (0 + i))
        (kernelPair (param i 0) (sgn i 0)) (kernel i 1) false (rightPoly i 0) :=
      h_rightEdge i 0 hi
    have h_oppositeKernel : kernel (i + 1) 0 = kernelPair (param i 0) (-sgn i 0) := rfl
    have h_oppositeEdge : IsEdgeFamily (fun ϑ : Twists ↦ oppositeChar (rightChar ϑ (0 + i)))
        (kernelPair (param i 0) (-sgn i 0)) (kernel i 1) true (Φ i 0) := by
      rw [← h_oppositeKernel]
      have h_char : (fun ϑ : Twists ↦ oppositeChar (rightChar ϑ (0 + i))) =
          (fun ϑ : Twists ↦ leftChar ϑ i) := by rw [zero_add]
      rw [h_char]
      with_unfolding_all exact h_leftPair i 0 hi
    let point : ∀ ϑ : Twists, Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ :=
      fun ϑ ↦ pointDatum (modAt ϑ).ResidueRing
    obtain ⟨q, h_q⟩ := IsEdgeFamily.exists_adjoint_finiteDatum
      (E := E) (N := Node 0) (N' := Node 1) (I := Twists)
      (s := sgn i 0) (s' := sgn i 1) (l := param i 0) (k' := kernel i 1)
      (a := fun ϑ ↦ rightChar ϑ (0 + i)) (Φ := rightPoly i 0) (Φ' := Φ i 0)
      h_edge h_oppositeEdge (G i 0) (G i 1) modAt point
    refine ⟨q, fun ϑ y x ↦ ?_⟩
    let toOpposite := formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0))
    have h_descend :
        toOpposite (descend ϑ (q ϑ) i 0 x) =
          modTransposedLift (G i 0).neg (G i 1) (leftChar ϑ i) (Φ i 0) (q ϑ)
            (kernel i 1 false) (typeKernel (param i 0) (-sgn i 0)) x :=
      formIsometryOfEq_modTransposedLift (h_opposite i) (G i 1) (leftChar ϑ i)
        (Φ i 0) (q ϑ) (typeKernel (param i 0) (-sgn i 0)) (kernel i 1 false) x
    have h_row : toOpposite (row (i + 1) y) = ThetaLift.formNegEquiv (G i 0) (param i 0) (row i y) :=
      gridTriangleRowIsometry_opposite (k := k) (t := t) (halfGap := halfGap)
        number z weight G h_opposite i y
    have h_pair := inner_formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0))
      (descend ϑ (q ϑ) i 0 x) (row (i + 1) y)
    refine Eq.trans ?_ h_pair
    dsimp only [toOpposite] at h_descend h_row
    rw [h_descend, h_row]
    simpa only [gridTriangleLift, Nat.zero_add, Nat.reduceAdd, kernelPair, negIf, point] using!
      h_q ϑ (row i y) x
  choose! q h_first using h_firstData
  let d (ϑ : Twists) (i n : ℕ) := descend ϑ (q i ϑ) i n
  refine ⟨d, MatrixAlgebra.Exchange.isTriangle_and_hasSquareModuli_of_inner
    (F := FormAt) (V := FormAt 0 0) (S := origin) (m := m) (w := glCard)
    (a := horizontal) (d := d) (hasModuli := hasModuli) (M := isModulus) (L := squareLabel)
    (A := adjointLabel) row h_first h_base ⟨1, by simp⟩
    (fun hc hc' ↦ HasAbsUpToNormPower.mul_twistNorm hc hc') ?_
    (fun ϑ i n ↦ adjoint ϑ i (n + 1)) (fun i n hi ϑ ↦ h_horizontalAdjoint i (n + 1) hi ϑ) ?_⟩
  · intro i n hi
    let Ψ₀ := q i
    let dist : Set.Icc 1 m := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := pairs dist
    have h_rankGap := card_add_block_le_two_mul_halfGap (halfGap := halfGap) number (Nat.le_of_add_right_le h_t) (by omega)
    have h_bounds := gridSquare_middle_bounds (k := k) number z i n h_t h_rankGap
    obtain ⟨h_upper, h_lowerEdge⟩ := h_rightSquare i n hi
    obtain ⟨h_rankMid, h_even⟩ := gridSquare_middle_rank (I := A) t z n
    have h_tame := h_quotTame dist
    simp only [h_quotWeight] at h_tame
    have h_laws := exists_inner_modTransposedLift_eq_of_isEdgeFamily
      (E := E) (I := Twists) (a := Node n) (n := Node (n + 1)) (b := Fin (t - z.toNat))
      (M := modAt)
      (kA := kernel (i + 1) n) (kN := kernel i (n + 1))
      (kAB := kernel (i + 1) (n + 1)) (kNB := kernel i (n + 1 + 1))
      (α := fun ϑ ↦ leftChar ϑ i) (liftCharacter := fun ϑ ↦ rightChar ϑ (n + i + 1))
      (Φ₀ := Φ i n) (Φ₁ := Φ i (n + 1))
      (G (i + 1) n) (G i (n + 1)) (G (i + 1) (n + 1)) (G i (n + 1 + 1))
      (h_leftPair i (n + 1) hi) h_upper h_lowerEdge (h_leftPair i n hi.le)
      (by rw [negCount_sumElim]; exact negCount_gridSignsAt_add number k t z i n)
      (t - z.toNat) h_rankMid h_bounds.1
      (μ := fun _ ↦ (((n + 1) * (2 * halfGap) : ℕ) : ℤ)) (fun _ ↦ h_bounds.2) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact h_character i n (by omega) ϑ p q (Node (n + 1) ⊕ (Node n ⊕ Fin (t - z.toNat)))
          (h_card.trans card_sum.symm) h_even)
    obtain ⟨C, β, h_norm, h_comm⟩ := h_laws
    refine ⟨β, fun ϑ y x ↦ ?_, fun h_mod ↦ ?_⟩
    · simpa only [gridTriangleGLCard, gridTriangleLift, gridTriangleRightPolynomial, map_inv₀,
        h_upperIndex i n, h_lowerIndex i n] using! h_comm ϑ (datum ϑ (Ψ₀ ϑ) n) y x
    · have hz := h_lower h_mod
      have he := h_depth h_mod
      subst z
      subst depth
      let lowMod (ϑ : Twists) := gridTriangleModulus false ϑ v (h_apart ϑ) 1
      have h_places (ϑ : Twists) : (lowMod ϑ).places = allowed ∪ ϑ.Q := by
        rw [Weil.Rows.places_levelModulus, Set.Sum.elim_range]
        change Set.range v ∪ Set.range (Subtype.val : ↥ϑ.Q → FinPlace E) = _
        rw [h_chosen h_mod, Subtype.range_coe]
      refine ν.hasAbsUpToNormPower_of_quotient liftChar (h_quotChar h_mod dist (i + 1))
        (h_quotPoint h_mod dist) lowMod h_places (h_allowed h_mod) (h_disjoint h_mod) (C := C) ?_
      simpa only [ν, h_quotPoint h_mod dist, gridTriangleTwist, Bool.toNat_false, Nat.sub_zero] using h_norm
  · intro h_mod i n hi
    let Ψ₀ := q i
    have hz := h_lower h_mod
    have he := h_depth h_mod
    subst z
    subst depth
    let lowNode := GridNodeIndex A t false 0
    let lowParam := gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number false weight
    let lowSign (i n : ℕ) := gridSignsAt number k t i false 0 n
    let lowKernel (i n : ℕ) := kernelPair (lowParam i n) (lowSign i n)
    let lowRightChar (ϑ : Twists) (j : ℕ) (K : Type) [Fintype K] :=
      gridLiftChar base levelChar (2 * halfGap) ϑ.toTameChar true j (card K)
    let lowLeftChar (ϑ : Twists) (i : ℕ) := oppositeChar (lowRightChar ϑ i)
    let lowLeftWeight (i n : ℕ) (τ : InfinitePlace E) :=
      (card (lowNode n) : ℤ) - gridWeightAt true (card (lowNode n)) (liftWeightAt (weight τ) halfGap (i + 1))
    let lowPlaces (ϑ : Twists) := gridTriangleLevelPlaces false ϑ v (h_apart ϑ)
    let lowQuotient (j : Set.Icc 1 m) (ϑ : Twists) := (pairs j).character * ϑ.toAutChar ^ j.val
    let lowResidue (j : Set.Icc 1 m) (ϑ : Twists) :=
      (((lowPlaces ϑ).levelModulus 1).charOfTamePart ((pairs j).tamePart * ϑ.tamePart ^ j.val))⁻¹
    let revPoly (j : ℕ) : MvPolynomial (InfinitePlace E × lowNode j × lowNode (j + 1)) ℂ :=
      jointHarmonic (lowLeftWeight i (j + 1)) (lowLeftWeight i j) (-lowParam i (j + 1)) (-lowParam (i + 1) j)
        (lowSign i (j + 1)) (lowSign (i + 1) j)
    have h_reverse (j : ℕ) (hj : i + j < m) :
        IsEdgeFamily (fun ϑ : Twists ↦ lowLeftChar ϑ i) (lowKernel i (j + 1)) (lowKernel (i + 1) j) true
          (revPoly j) := by
      have h := isEdgeFamily_of_paramsCorrespond
        (n := lowNode (j + 1)) (n' := lowNode j)
        (l := lowParam i (j + 1)) (l' := lowParam (i + 1) j)
        (s := lowSign i (j + 1)) (s' := lowSign (i + 1) j)
        (γ := lowLeftWeight i (j + 1)) (γ' := lowLeftWeight i j)
        (ψ := fun ϑ : Twists ↦ (gridLiftTamePart ω ϑ.tamePart true i)⁻¹)
        (fun ϑ : Twists ↦ lowLeftChar ϑ i) true
        (fun ϑ ↦ by
          simpa only [lowLeftChar, lowLeftWeight, sub_eq_add_neg, Pi.neg_apply, Bool.not_false] using
            @ThetaLift.oppositeChar_hasWeight E _ _ _ (lowRightChar ϑ i) (lowNode (j + 1)) _ _ _
              (right_hasWeight ϑ i (lowNode (j + 1))))
        (fun ϑ ↦ by
          simpa only [lowLeftChar, lowLeftWeight, sub_eq_add_neg, Pi.neg_apply, Bool.not_false] using
            @ThetaLift.oppositeChar_hasWeight E _ _ _ (lowRightChar ϑ i) (lowNode j) _ _ _
              (right_hasWeight ϑ i (lowNode j)))
        (by simpa only [negIf] using! (h_leftParams i j hj).symm)
      simpa only [revPoly, sub_eq_add_neg, Pi.neg_apply, negIf] using h
    let dist : Set.Icc 1 m := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := pairs dist
    have h_tame := h_quotTame dist
    have h_primitive (ϑ : Twists) : IsPrimitiveMulChar (lowResidue dist ϑ) :=
      (lowPlaces ϑ).isPrimitiveMulChar_of_isTameFor (h_tame ϑ)
    simp only [h_quotWeight] at h_tame
    have h_rankGap := card_add_block_le_two_mul_halfGap (halfGap := halfGap) number (Nat.le_of_add_right_le h_t) (by omega)
    obtain ⟨h_ranks, h_signs, h_few, h_weights⟩ := gridSquare_outer_bounds (k := k) number false i n h_t h_rankGap
    obtain ⟨h_upperEdge, h_lowerEdge⟩ := h_rightSquare i n hi
    have h_even : Even (card (lowNode n ⊕ lowNode (n + 1 + 1))) := ⟨_, h_ranks.trans (two_mul _)⟩
    have h := exists_adjoint_comm_of_edges (E := E) (level := level) (m := m)
      (a := lowNode n) (b := Fin t) (χ := lowResidue dist)
      (ν := fun ϑ ↦ (lowQuotient dist ϑ)⁻¹) (μ := fun _ ↦ (((n + 1) * (2 * halfGap) : ℕ) : ℤ))
      (kA := lowKernel (i + 1) n) (kN := lowKernel i (n + 1))
      (kAB := lowKernel (i + 1) (n + 1)) (kNB := lowKernel i (n + 1 + 1))
      (α := fun ϑ ↦ lowLeftChar ϑ i) (β := fun ϑ ↦ lowRightChar ϑ (n + i + 1))
      (Φ₀ := revPoly n) (Φ₁ := revPoly (n + 1))
      (G (i + 1) n) (G i (n + 1)) (G (i + 1) (n + 1)) (G i (n + 1 + 1))
      v 1 h_apart
      (h_leftPair i n hi.le) (h_leftPair i (n + 1) hi) (h_reverse (n + 1) hi)
      h_lowerEdge h_upperEdge (h_reverse n hi.le)
      (by
        refine h_signs.trans ?_
        rw [negCount_sumElim, add_comm])
      h_few (fun _ ↦ h_weights) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact h_character i n (by omega) ϑ p q (lowNode n ⊕ lowNode (n + 1 + 1))
          (h_card.trans card_sum.symm) h_even)
      h_primitive
    obtain ⟨κ, hκ, h_adj⟩ := h
    refine ⟨κ, by simpa only [Fintype.card_fin] using! hκ, fun ϑ x y ↦ ?_⟩
    simpa only [gridTriangleLift, gridTriangleRightPolynomial, h_upperIndex i n, h_lowerIndex i n] using!
      h_adj ϑ (datum ϑ (Ψ₀ ϑ) n) x (adjoint ϑ i (n + 1) x)
        (fun v' ↦ by
          simpa only [gridTriangleLift, gridTriangleRightPolynomial, h_upperIndex i n] using!
            h_horizontalAdjoint i (n + 1) hi ϑ x v') y

/-- The grid lifts and their first-column adjoints form a triangle. The numerical
separation is the hypothesis for inserting a block at either end, and
`r + 6 ≤ t` supplies the rank inequality in the first-column Rallis formula. -/
theorem exists_isTriangle_of_grid
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (Node n) + card (Node (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : Twists, (modAt ϑ).levelOfSubgroup (n := Node 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (Node 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : Twists) w, w ∉ (modAt ϑ).places →
      gridLiftTamePart ω ϑ.tamePart (!z) i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : Twists),
      IsTameFor (modAt ϑ) (quotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (residueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : Twists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      rightChar ϑ (n + i + 1) p * leftChar ϑ i q =
        rankTwist (quotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K) :
    ∃ d : Twists → ∀ i n, FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n,
      IsTriangle (F := FormAt) (V := origin) m glCard horizontal d embed := by
  obtain ⟨d, h, -⟩ := exists_gridTriangle (number := number) (z := z) (weight := weight)
    (base := base) (levelChar := levelChar) (G := G) (h_opposite := h_opposite)
    (corner := corner) (v := v) (depth := depth) (h_apart := h_apart) (pairs := pairs)
    hk h_gap h_rank h_t hr ht h_insert h_zero h_weight
    h_principal h_standard h_rallisTame h_quotWeight h_quotTame h_character False
    False.elim False.elim False.elim False.elim False.elim False.elim False.elim
  exact ⟨d, h⟩

end Grid

section LowerGrid

variable {E A J : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [Nonempty J]
  {r k t m halfGap level : ℕ} (number : A ≃ Fin r)
  (weight : InfinitePlace E → ℕ) (base levelChar : AutChar E)
  {ω : ∀ w : FinPlace E, MulChar (ResField w) ℂ}

local notation "lowerTwists" => MFoldTwist E level m
local notation "lowerNode" => GridNodeIndex A t false 0

variable (G : ∀ i n, Space E (GridNodeIndex A t false 0 n) (gridSignsAt number k t i false 0 n))
  (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg)
  (corner : Subgroup (Gf E (GridNodeIndex A t false 0 0)))
  (v : J → FinPlace E)
  (h_apart : ∀ ϑ : MFoldTwist E level m, IsConjApart (Sum.elim v (Subtype.val : ↥ϑ.Q → FinPlace E)))
  {allowed : Set (FinPlace E)} {weightUpper : ℝ}
  (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)

local notation "lowerFormAt" => GridTriangleForm (k := k) (t := t) (halfGap := halfGap) number false weight G
local notation "lowerModulus" => (fun ϑ : lowerTwists ↦ gridTriangleModulus false ϑ v (h_apart ϑ) 1)
local notation "lowerHorizontal" => (fun ϑ : lowerTwists ↦
  gridTriangleLift (k := k) (t := t) (halfGap := halfGap) number false weight G
    base levelChar (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (lowerModulus ϑ))
local notation "lowerGlCard" => (fun ϑ : lowerTwists ↦ gridTriangleGLCard (A := A) (t := t) (z := false) (lowerModulus ϑ))
local notation "lowerOrigin" =>
  gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number false weight G corner
local notation "lowerEmbed" => gridTriangleEmbed (k := k) (t := t) (halfGap := halfGap) number false weight G h_opposite corner
local notation "lowerRightChar" => (fun (ϑ : lowerTwists) i (K : Type) [Fintype K] ↦
  gridLiftChar base levelChar (2 * halfGap) (Twist.toTameChar (MFoldTwist.toTwist ϑ)) true i (card K))
local notation "lowerLeftChar" => (fun (ϑ : lowerTwists) i ↦ oppositeChar (lowerRightChar ϑ i))
local notation "lowerQuotient" => (fun (j : Set.Icc 1 m) (ϑ : lowerTwists) ↦
  CriticalPair.character (pairs j) * MFoldTwist.toAutChar ϑ ^ Subtype.val j)
local notation "lowerResidueChar" => (fun (j : Set.Icc 1 m) (ϑ : lowerTwists) ↦
  (Modulus.charOfTamePart (lowerModulus ϑ) (CriticalPair.tamePart (pairs j) * MFoldTwist.tamePart ϑ ^ Subtype.val j))⁻¹)

local notation "lowerNormLabel" => (Multiplicative ℤ × (lowerTwists → ℝ))
local notation "lowerIsModulus" => (fun (c : lowerTwists → ℂ) (b : lowerNormLabel) ↦
  HasAbsUpToNormPower (fun ϑ : lowerTwists ↦ TameChar.normQ (Twist.toTameChar (MFoldTwist.toTwist ϑ))) c (Prod.snd b) (Multiplicative.toAdd (Prod.fst b)))
local notation "lowerLiftChar" => untwistedLiftChar base levelChar (2 * halfGap)
local notation "lowerSquareLabel" => (fun i j ↦
  (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio (levelModulus := level) (m := m) lowerLiftChar allowed t i j))
local notation "lowerAdjointLabel" => (Multiplicative.ofAdd ((t : ℤ) ^ 2), (1 : lowerTwists → ℝ))

/-- The lower grid has one descent family satisfying both the triangle laws and
the square moduli. The lowerQuotient pairs determine the commutation moduli, and
squarefree level and tameness give the modulus of the adjoint coefficient. -/
theorem exists_isTriangle_and_hasSquareModuli_of_lowerGrid
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (lowerNode n) + card (lowerNode (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : lowerTwists, (lowerModulus ϑ).levelOfSubgroup (n := lowerNode 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (lowerNode 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : lowerTwists) w, w ∉ (lowerModulus ϑ).places →
      gridLiftTamePart ω ϑ.tamePart true i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : lowerTwists),
      IsTameFor (lowerModulus ϑ) (lowerQuotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (lowerResidueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : lowerTwists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      lowerRightChar ϑ (n + i + 1) p * lowerLeftChar ϑ i q =
        rankTwist (lowerQuotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K)
    (h_chosen : Set.range v = allowed) (h_allowed : allowed.Finite)
    (h_quotPoint : ∀ j, (pairs j).z = t)
    (h_quotChar : ∀ j i, (pairs j).character = lowerLiftChar (i + j.val) / lowerLiftChar i)
    (h_disjoint : ∀ ϑ : lowerTwists, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    ∃ d : lowerTwists → ∀ i n, lowerFormAt i (n + 1) →ₗ[ℂ] lowerFormAt (i + 1) n,
      IsTriangle (F := lowerFormAt) (V := lowerOrigin) m lowerGlCard lowerHorizontal d lowerEmbed ∧
        HasSquareModuli (F := lowerFormAt) (B := lowerNormLabel) m lowerGlCard lowerIsModulus lowerSquareLabel lowerAdjointLabel lowerHorizontal d := by
  obtain ⟨d, h_triangle, h_moduli⟩ := exists_gridTriangle (number := number) (z := false) (weight := weight)
    (base := base) (levelChar := levelChar) (G := G) (h_opposite := h_opposite)
    (corner := corner) (v := v) (depth := 1) (h_apart := h_apart) (pairs := pairs)
    hk h_gap h_rank h_t hr ht h_insert h_zero h_weight
    h_principal h_standard h_rallisTame h_quotWeight h_quotTame h_character True
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ h_chosen) (fun _ ↦ h_allowed)
    (fun _ ↦ h_quotPoint) (fun _ ↦ h_quotChar) (fun _ ↦ h_disjoint)
  exact ⟨d, h_triangle, h_moduli trivial⟩

end LowerGrid

end ThetaLift.Exchange

end
