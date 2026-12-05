module

public import New.YoungDiagram.Grids.CornerCounts
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.ThetaLift.LowerRow.RowChain
public import New.LowerBound.Chain.Moduli
public import New.LowerBound.ChainDeterminants.TriangleLifts
public import AutomorphicTheory.ThetaLift.Chains.LastLevelIndex
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import KeyTheorems.Exchange.Squares

/-!
# Norms along the chain of theta lifts and injectivity of ι_ϑ

This file proves the two commutation relations in the squares of the triangle of lifts and
computes the adjoints of descents. With these, the lifts satisfy the conditions
`MatrixAlgebra.Exchange.IsTriangle`. This file then compares the chain ι_ϑ (`New.Data.lowerChainAtLevel`)
with the weighted chain of the triangle `z = false`. Here J_M is the principal level at the chosen
places `FinPlace.ofAbovePrimeDividing`, and Q is the product of the places of the twist ϑ. The weighted
chain `MatrixAlgebra.Exchange.weightedChain` is the composite of the lifts `New.Data.triangleLift`, the n-th
multiplied by N_n = `New.Data.triangleGLCard` false ϑ n, an order of GL over a residue ring.

The node `(i, n)` of a triangle is the space of the interval `[i + 1, i + n]`: it has the stem and
the blocks `i + 1, …, i + n`. The nodes `(i, 0)` are the empty intervals; they carry the space at
`(0, 0)` negated `i` times. The lift `triangleLift` goes along a right pair and adds the last block.
The descent `triangleTransposedLift` is a transposed lift along a left pair and removes the first
block; it stands for the adjoint of the map that adds this block. The transposed lift along the
reversed pair adds the first block. The flag `z = false` selects
the chain Y₀, …, Y_m, and `z = true` the second chain, which is untwisted, has blocks of length
`t - 1` and starts from Y₀ plus a line.

## Main definitions and results

* `New.Data.exists_triangleLift_triangleTransposedLift_comm`,
  `New.Data.exists_triangleTransposedLift_adjoint_comm`: the two commutation relations, with the
  moduli of their constants.
* `New.Data.exists_isTriangle`: with suitable descents these data satisfy the conditions
  `MatrixAlgebra.Exchange.IsTriangle`; for `z = false` also `MatrixAlgebra.Exchange.HasSquareModuli`, with the ratios of
  Hecke values `ThetaLift.quotientRatio` as moduli.
* `New.Data.inner_lowerChainAtLevel`: inner products of lifts are a multiple of those along the
  chain.
* `New.Data.lowerChainAtLevel_injective`: ι_ϑ is injective, because the chain is.

Notions from other files:
* `New.Data.RowIndex`, `New.Data.Y`: The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, a
  middle vector, and e*₁, …, e*_ϱ. The basis index set of Y_j: the block `RowIndex`, then j blocks
  of t indices each.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.chosenLevel`, `AutomorphicForm.blockParabolicLevel`: The level J_M consists of the
  elements of K₀ = `UnitaryGroups.stdLevel` that are 1 modulo the chosen places
  `FinPlace.ofAbovePrimeDividing`. The level J_ϑ(Y_m) consists of the elements of J_M that are block upper
  triangular modulo Q.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.
* `New.Data.HasAbsUpToSomeNormPower c f`: `‖c ϑ‖²` is `(f ϑ)²` times a constant, possibly zero, and a
  fixed integral power of the norm of Q.

## Relation to the literature

The chain of m theta lifts from U(Y_0) to the definite U(Y_m), mostly outside the range of Rallis's
formula, is injective at level J_M. On target forms its Gram form is that of a product of m Hecke
operators times a scalar whose modulus is a product of ratios of Hecke values. The norm and
injectivity of a single cuspidal theta lift, also below Weil's range, are known in the literature.
Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm
1.3), 2014; Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; He, Compositions of theta
correspondences, 2005.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open PoincareMap

local notation "triangleHarmonic(" data ", " offset ", " flip ", " stage ", " column ", " nextColumn ")" =>
  ThetaLift.jointHarmonic
    (New.Data.gridWeight data (!flip) stage (New.Data.GridIndex data flip 0 column))
    (New.Data.gridWeight data (!flip) stage (New.Data.GridIndex data flip 0 nextColumn))
    (New.Data.gridParam data flip offset 0 column)
    (New.Data.gridParam data flip offset 0 nextColumn)
    (New.Data.gridSigns data flip offset 0 column)
    (New.Data.gridSigns data flip offset 0 nextColumn)

local notation "triangleType(" data ", " offset ", " flip ", " column ")" =>
  AutomorphicForm.typeKernel (New.Data.gridParam data flip offset 0 column)
    (New.Data.gridSigns data flip offset 0 column)

namespace ThetaLift

/-- Apply the grid edge character using the cardinality of the node's index type. -/
noncomputable abbrev gridLiftCharOn {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (twist : TameChar E level)
    (vertical : Bool) (stage : ℕ) (n : Type) [Fintype n] : AutChar E :=
  gridLiftChar base levelChar gap twist vertical stage (Fintype.card n)

open WeilData in
/-- The ratio of the characters of two grid edges separated by `n + 1` stages,
with the opposite character at the earlier edge. The parity of the sum of the
ranks accounts for the rounding in the splitting-character exponent.
Formerly `New.Data.gridChar_mul_leftPairChar` supplied the standard lift data. -/
lemma gridLiftChar_mul_opposite_eq {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (i n p q r : ℕ) (h_card : p + q = r) (h_even : Even r) :
    gridLiftChar base levelChar gap ϑ vertical (n + i + 1) p *
      ((gridLiftChar base levelChar gap ϑ vertical i q)⁻¹ * upsilonU1 ^ q) =
    (((upsilonU1 ^ (-gap : ℤ) * levelChar) ^ (n + 1)) *
      (bif vertical then ϑ.toAutChar else 1) ^ (n + 1)) * upsilonU1 ^ (r / 2) := by
  have h_one : (TameChar.one : TameChar E level).toAutChar = 1 := rfl
  apply_fun Additive.ofMul
  cases vertical <;>
    simp [gridLiftChar, liftChar_eq, untwistedLiftChar_eq, h_one] <;>
    match_scalars <;> grind

open WeilData in
/-- The two edge characters with opposite orientation multiply to the rank twist
of the quotient character. The finite index types supply the three ranks.
Formerly `New.Data.gridChar_mul_leftPairChar` identified this character on the standard grid. -/
lemma gridLiftCharOn_mul_oppositeChar_eq_rankTwist
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (twist : TameChar E level)
    (vertical : Bool) (i n : ℕ) (p q r : Type) [Fintype p] [Fintype q] [Fintype r]
    (h_card : Fintype.card p + Fintype.card q = Fintype.card r) (h_even : Even (Fintype.card r)) :
    gridLiftCharOn base levelChar gap twist vertical (n + i + 1) p *
      oppositeChar (gridLiftCharOn base levelChar gap twist vertical i) q =
    rankTwist (((upsilonU1 ^ (-gap : ℤ) * levelChar) ^ (n + 1)) *
      (bif vertical then twist.toAutChar else 1) ^ (n + 1)) r :=
  gridLiftChar_mul_opposite_eq base levelChar gap twist vertical i n
    (Fintype.card p) (Fintype.card q) (Fintype.card r) h_card h_even

end ThetaLift

noncomputable section

namespace DiscreteSeries

open Fintype

/-- `card I + 1 + t ≤ 2 * halfGap` when the base rank is at most one block and
the block with its extra line fits in the half-gap. -/
lemma card_add_block_le_two_mul_halfGap {I : Type} [Fintype I] {r t halfGap : ℕ}
    (number : I ≃ Fin r) (h_rank : r ≤ t) (h_gap : t + 1 ≤ halfGap) :
    card I + 1 + t ≤ 2 * halfGap := by
  rw [Fintype.card_congr number, Fintype.card_fin]
  omega

/-- If the rank of the base and one added block fit in the weight gap, the rank in column `j`
fits in `j` times the gap. The additional `1` allows for the line in the second triangle.
Formerly `New.Data.card_gridIndex_le_quotientPair_negWeight` used the negative weight of the
standard quotient pair as this multiple. -/
lemma card_gridTriangle_le_mul_gap {I : Type} [Fintype I] {t gap j : ℕ}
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

/-- The two middle corners of a grid square satisfy the negative-sign
and weight bounds required by the square identity. The bounds use the
rank of the base, the block length and the weight gap. -/
lemma gridSquare_middle_bounds {I : Type} [Fintype I]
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
corners. Formerly `New.Data.exists_squareLaw_triangleReversedLift` transported
these bounds for the standard grid. -/
lemma gridSquare_outer_bounds {I : Type} [Fintype I]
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
lemma isTriangle_of_transported_firstAdjoints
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
law and the adjoint pairings give the second square law.
Formerly `New.Data.exists_isTriangle` supplied the standard arrows and first-column data. -/
lemma isTriangle_and_hasSquareModuli_of_inner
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

/-- `Function.Injective lift` if its squared norms agree, up to a nonzero scalar,
with those of the weighted chain on an isometrically included space. -/
lemma IsTriangle.injective_of_inner_eq_mul_weightedChain_of_isometry
    {I V W Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
    {m : ℕ} {w : I → ℕ → ℕ} [∀ (t : I) (n : ℕ), NeZero (w t n)]
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n} {j : ∀ i, W →ₗᵢ[ℂ] F i 0}
    (h_tri : IsTriangle m w a d j) {t : I} {i n : ℕ} (hi : i + n ≤ m)
    (incl : V →ₗᵢ[ℂ] W) (lift : V →ₗ[ℂ] Z) {c : ℂ} (hc : c ≠ 0)
    (h_gram : ∀ y, inner ℂ (lift y) (lift y) = c *
      inner ℂ (weightedChain w a t i n (j i (incl y))) (weightedChain w a t i n (j i (incl y)))) :
    Function.Injective lift := by
  refine (injective_iff_map_eq_zero lift).2 fun y hy ↦ ?_
  apply incl.injective
  rw [map_zero]
  refine h_tri.eq_zero_of_weightedChain_eq_zero (t := t) n i hi (incl y) ?_
  have h := h_gram y
  rw [hy, inner_zero_left] at h
  exact (inner_self_eq_zero (𝕜 := ℂ)).1 ((mul_eq_zero.1 h.symm).resolve_left hc)

/-- A realization of a weighted chain whose Gram form is a nonzero multiple
of the chain Gram form is injective.
Formerly `New.Data.lowerChainAtLevel_injective` supplied the standard realization. -/
lemma IsTriangle.injective_of_inner_eq_mul_weightedChain
    {I V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
    {m : ℕ} {w : I → ℕ → ℕ} [∀ (t : I) (n : ℕ), NeZero (w t n)]
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n} {j : ∀ i, V →ₗᵢ[ℂ] F i 0}
    (h_tri : IsTriangle m w a d j) {t : I} {i n : ℕ} (hi : i + n ≤ m)
    (lift : V →ₗ[ℂ] Z) {c : ℂ} (hc : c ≠ 0)
    (h_gram : ∀ y, inner ℂ (lift y) (lift y) = c *
      inner ℂ (weightedChain w a t i n (j i y)) (weightedChain w a t i n (j i y))) :
    Function.Injective lift :=
  h_tri.injective_of_inner_eq_mul_weightedChain_of_isometry hi
    (LinearIsometry.id : V →ₗᵢ[ℂ] V) lift hc h_gram

/-- Transfer the pairing around a commuting square to the opposite diagonal.
The descent and ascent are paired after translation on the lower row, which
the lower lift intertwines up to the scalar `η`. -/
lemma inner_descent_eq_of_reversed_square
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

/-- Taking reciprocals reverses the modulus exponent when the other factor is one.
Formerly `New.Data.exists_inner_triangleReversedLift_eq` used this for the kernel swap factor. -/
lemma HasAbsUpToNormPower.inv_of_one
    {I : Type} {q : I → ℕ} {c : I → ℂ} {k : ℤ}
    (h : HasAbsUpToNormPower q c 1 k) : HasAbsUpToNormPower q c⁻¹ 1 (-k) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C⁻¹, fun i ↦ ?_⟩
  simp [hC, _root_.zpow_neg]
  rw [mul_comm]

/-- The exponents of the reversed square and of the two adjacent pairs
combine into the square of the increment in rank. -/
lemma HasAbsUpToNormPower.mul_reversedSquare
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
lemma HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one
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
norm changes only the constant in the norm formula.
Formerly `New.Data.exists_triangleLift_triangleReversedLift_comm` supplied the blocks and characters. -/
lemma HasAbsUpToNormPower.squareLawFourierFactor_mul_div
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

open ComplexConjugate in
/-- Dividing the coefficient of the transposed square by its common scalar
and conjugating it preserves the dependence on the critical-value ratio.
Formerly `New.Data.exists_triangleLift_triangleTransposedLift_comm` supplied the critical pair. -/
lemma CriticalPair.hasAbsUpToNormPower_conj_div_of_norm_sq_eq_lValueProd
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ} {level m : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (n : ℕ)
    (M : MFoldTwist E level m → Modulus E)
    (h_places : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (h_allowed : allowed.Finite) (h_disjoint : ∀ ϑ : MFoldTwist E level m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {c : MFoldTwist E level m → ℂ}
    (κ : ℂ) (h_norm : ∀ ϑ, ‖c ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ conj (c ϑ / κ))
      (fun ϑ ↦ let ξ := ϑ.pow n
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z) ((p.z : ℤ) ^ 2) := by
  refine p.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd n M h_places h_allowed h_disjoint
    (C := C / ‖κ‖ ^ 2) fun ϑ ↦ ?_
  rw [RCLike.norm_conj, norm_div, div_pow, h_norm, div_mul_eq_mul_div]

open ComplexConjugate in
/-- If the critical character is the quotient of two stage characters, the norm
of the conjugated square coefficient involves the corresponding stage ratio.
Formerly `New.Data.exists_triangleLift_triangleTransposedLift_comm` computed
this quotient separately at each twist. -/
lemma CriticalPair.hasAbsUpToNormPower_conj_div_of_quotient
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ} {level m i n : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (liftCharacter : ℕ → AutChar E)
    (h_char : p.character = liftCharacter (i + n) / liftCharacter i) (h_z : p.z = pointUpper)
    (M : MFoldTwist E level m → Modulus E)
    (h_places : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (h_allowed : allowed.Finite) (h_disjoint : ∀ ϑ : MFoldTwist E level m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {c : MFoldTwist E level m → ℂ}
    (κ : ℂ) (h_norm : ∀ ϑ, ‖c ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ conj (c ϑ / κ))
      (ThetaLift.quotientRatio liftCharacter allowed pointUpper i (i + n))
      ((pointUpper : ℤ) ^ 2) := by
  rw [funext (ThetaLift.quotientRatio_add_eq_lValueNormRatioProd liftCharacter p h_char h_z)]
  simpa only [h_z] using
    p.hasAbsUpToNormPower_conj_div_of_norm_sq_eq_lValueProd n M h_places h_allowed h_disjoint κ h_norm

end ClassField

namespace Representation

/-- An intertwiner with a scalar factor at two group elements has the same factor
when the inverse actions are moved to opposite sides. Formerly
`New.Data.triangleReversalFactor_spec` cancelled the two translations directly. -/
lemma map_inv_apply_eq_smul_of_apply_map
    {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
    {g : G} {h : H} {L : V →ₗ[ℂ] W} {c : ℂ}
    (h_apply : ∀ x, σ h (L x) = c • L (ρ g x)) (y : V) :
    L (ρ g⁻¹ y) = c • σ h⁻¹ (L y) := by
  apply (σ.apply_bijective h).injective
  rw [h_apply, map_smul, Representation.self_inv_apply, Representation.self_inv_apply]

end Representation

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace ThetaLift.Exchange

/-- Along an edge, `⟪Θ y, x⟫ = ⟪y, conjForm (Θᵗ (conjForm x))⟫`, where `Θᵗ` is the
transposed lift between the conjugate types. -/
lemma IsEdgeFamily.inner_modLift_adjoint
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
      inner ℂ y (conjForm (star_star (k d)).symm
        (modTransposedLift S T (a i) P Ψ (star (k' d)) (star (k d)) (conjForm rfl x))) := by
  have h_edge := h.isPairEdge
  exact (h_edge.isArrow_lift S T Ψ i).inner_formLift_adjoint
    (h_edge.isArrow_swap_star S T Ψ i) rfl (star_star (k d)).symm x y

/-- An edge and its opposite admit adjoint finite data, with one real
convolver for the whole family. The original finite data may vary with the
modulus and the parameter.
Formerly `New.Data.exists_isTriangle` supplied the first edges of the standard rows. -/
theorem IsEdgeFamily.exists_adjoint_finiteDatum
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
            (k' false) (typeKernel l (-s)) x) (New.formNegEquiv S l y) := by
  obtain ⟨α, hα⟩ := h_neg.exists_lift_eq_realConv (Φ.map (starRingEnd ℂ))
  exact ⟨fun t ↦ adjointThetaDatum S T (k' true) α (Ψ t),
    fun t ↦ h_edge.inner_modLift_eq_inner_modTransposedLift S T h_neg hα t (Ψ t)⟩

open ComplexConjugate ComplexInnerProductSpace MatrixAlgebra.Exchange in
/-- First-column adjoint data determine all descents. If the two square
pairings hold for any first-column data, the chosen descents form a triangle
with those square moduli. Construct the first-column data from the first
edges and their opposites. Formerly `New.Data.exists_isTriangle` chose this
data for the standard triangle. -/
theorem _root_.MatrixAlgebra.Exchange.exists_isTriangle_of_firstColumn
    {E N N' I V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)] {B : Type*} [CommMonoid B]
    {m : ℕ} {w : I → ℕ → ℕ} {S : Submodule ℂ V}
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {s : ℕ → N → ℤˣ} {s' : ℕ → N' → ℤˣ}
    {l : ℕ → NumberField.InfinitePlace E → N → ℤ}
    {χ : ℕ → I → ∀ (K : Type) [Fintype K], AutChar E}
    {k' : ∀ i, Bool → GInf E (s' i) → ℂ}
    {Φ Φ' : ℕ → MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (M₀ : I → Modulus E) (Ψ : ∀ t, Matrix N' N (M₀ t).ResidueRing → ℂ)
    (S₀ : ∀ i, Space E N (s i)) (T₀ : ∀ i, Space E N' (s' i))
    (h_edge : ∀ i < m, IsEdgeFamily (χ i) (kernelPair (l i) (s i)) (k' i) false (Φ i))
    (h_neg : ∀ i < m, IsEdgeFamily (fun t : I ↦ oppositeChar (χ i t))
      (kernelPair (l i) (-s i)) (k' i) true (Φ' i))
    (descend : ∀ t, (Matrix N' N (M₀ t).ResidueRing → ℂ) →
      ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n)
    (row : ∀ i : ℕ, V ≃ₗᵢ[ℂ] F i 0)
    (source : ∀ i, F i 0 →ₗᵢ[ℂ] (S₀ i).Form (typeKernel (l i) (s i)))
    (target : ∀ i, F i 1 →ₗᵢ[ℂ] (T₀ i).Form (k' i false))
    (opposite : ∀ i, F (i + 1) 0 →ₗᵢ[ℂ] (S₀ i).neg.Form (typeKernel (l i) (-s i)))
    (h_row : ∀ i < m, ∀ y, opposite i (row (i + 1) y) = New.formNegEquiv (S₀ i) (l i) (source i (row i y)))
    (h_lift : ∀ i < m, ∀ t y,
      target i (a t i 0 y) =
        modLift (S₀ i) (T₀ i) (χ i t) (Φ i) (Ψ t) (typeKernel (l i) (s i)) (k' i false) (source i y))
    (h_descent : ∀ i < m, ∀ t q x,
      opposite i (descend t q i 0 x) =
        modTransposedLift (S₀ i).neg (T₀ i) (oppositeChar (χ i t)) (Φ' i) q
          (k' i false) (typeKernel (l i) (-s i)) (target i x))
    (h_base : ∀ i < m, ∀ t : I, ∀ (y : S) (v : V),
      (∀ x : V, ⟪v, x⟫ = ⟪a t i 0 (row i y), a t i 0 (row i x)⟫) →
      v ∈ S ∧ (v = 0 → y = 0))
    {hasModuli : Prop} {M : (I → ℂ) → B → Prop} {L : ℕ → ℕ → B} {A : B}
    (h_one : M 1 1)
    (h_mul : ∀ {c c' f f'}, M c f → M c' f' → M (c * c') (f * f'))
    (h_square : ∀ i n, i + (n + 1) < m → ∀ q : ∀ t, Matrix N' N (M₀ t).ResidueRing → ℂ, ∃ β : I → ℂ,
      (∀ t y x, w t n * ⟪x, a t (i + 1) n (descend t (q t) i n y)⟫ =
        conj (β t)⁻¹ * w t (n + 2) * ⟪x, descend t (q t) i (n + 1) (a t i (n + 1) y)⟫) ∧
      (hasModuli → M β (L (i + 1) (i + 1 + n + 1))))
    (adj : I → ∀ i n : ℕ, F i (n + 1 + 1) → F i (n + 1))
    (h_adj : ∀ i n, i + (n + 1) < m → ∀ t x y,
      ⟪a t i (n + 1) y, x⟫ = ⟪y, adj t i n x⟫)
    (h_adjoint : hasModuli → ∀ i n, i + (n + 1) < m → ∀ q : ∀ t, Matrix N' N (M₀ t).ResidueRing → ℂ,
      ∃ κ : I → ℂ, M κ A ∧
        ∀ t x y, ⟪descend t (q t) i n (adj t i n x), y⟫ =
          κ t * ⟪descend t (q t) i (n + 1) x, a t (i + 1) n y⟫) :
    ∃ d, IsTriangle m w a d (fun i ↦ (row i).toLinearIsometry.comp S.subtypeₗᵢ) ∧
      (hasModuli → HasSquareModuli m w M L A a d) := by
  classical
  have h_first (i : ℕ) (hi : i < m) : ∃ q : ∀ t, Matrix N' N (M₀ t).ResidueRing → ℂ,
      ∀ t (y : V) (x : F i 1), ⟪x, a t i 0 (row i y)⟫ = ⟪descend t (q t) i 0 x, row (i + 1) y⟫ := by
    obtain ⟨q, hq⟩ := (h_edge i hi).exists_adjoint_finiteDatum (h_neg i hi) (S₀ i) (T₀ i) M₀ Ψ
    refine ⟨q, fun t y x ↦ ?_⟩
    rw [← (target i).inner_map_map, ← (opposite i).inner_map_map, h_lift i hi, h_descent i hi, h_row i hi]
    exact hq t (source i (row i y)) (target i x)
  choose! q hq using h_first
  let d t i n := descend t (q i t) i n
  exact ⟨d, isTriangle_and_hasSquareModuli_of_inner row hq h_base h_one h_mul
    (fun i n hi ↦ h_square i n hi (q i)) adj h_adj
    (fun h i n hi ↦ h_adjoint h i n hi (q i))⟩

/-- The four edge families give a square law and hence compare the two composites
with arbitrary finite data on the transposed edges. The far edge uses
`nextDatum` of the datum on the near edge.
Formerly `New.Data.exists_triangleLift_triangleTransposedLift_comm` used the standard triangle. -/
theorem exists_inner_modTransposedLift_eq_of_isEdgeFamily
    {E a n b I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN : n → ℤˣ} {sAB : a ⊕ b → ℤˣ} {sNB : n ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E n sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E (n ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {M : I → Modulus E} {ν : I → AutChar E} {χ : ∀ i, MulChar (M i).ResidueRing ℂ}
    {α β : I → ∀ (m : Type) [Fintype m], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × n × a) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × (a ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × n) ℂ}
    (h_leftTop : IsEdgeFamily α kAB kNB true Φ₁)
    (h_liftTop : IsEdgeFamily β kN kNB false P₁)
    (h_liftBottom : IsEdgeFamily β kA kAB false P₀)
    (h_leftBottom : IsEdgeFamily α kA kN true Φ₀)
    (h_signs : negCount (sN ⊕ᵥ sAB) = negCount sNB + negCount sA) (gap : ℕ)
    (h_rank : card (n ⊕ b) = card a + 2 * gap)
    (h_few_neg : 2 * negCount (sN ⊕ᵥ sAB) + 2 ≤ card (n ⊕ (a ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (n ⊕ (a ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sN ⊕ᵥ sAB))
    (h_tame : ∀ i, IsTameFor (M i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n + card (a ⊕ b) → β i p * α i q = rankTwist (ν i)⁻¹ (n ⊕ (a ⊕ b))) :
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C * lValueProd (M i).places (ν i) gap ∧
      ∀ (Ψ : Matrix n a (M i).ResidueRing → ℂ) (y : N.Form (kN false)) (x : AB.Form (kAB false)),
        card (GL a (M i).ResidueRing) * inner ℂ x
          (modLift A AB (β i) P₀ (pointDatum (M i).ResidueRing) (kA false) (kAB false)
            (modTransposedLift A N (α i) Φ₀ Ψ (kN false) (kA false) y)) =
        κ / c * card (GL (n ⊕ b) (M i).ResidueRing) * inner ℂ x
          (modTransposedLift AB NB (α i) Φ₁ (nextDatum Ψ) (kNB false) (kAB false)
            (modLift N NB (β i) P₁ (pointDatum (M i).ResidueRing) (kN false) (kNB false) y)) := by
  obtain ⟨C, κ, h_square⟩ := _root_.Exchange.one_square_identity_of_isEdgeFamily A NB N AB
    h_leftTop h_liftTop h_liftBottom h_leftBottom swapFirstTwo h_signs gap h_rank h_few_neg hμ h_tame h_chars
  refine ⟨C, κ, fun i ↦ ?_⟩
  obtain ⟨c, _, hc, h_law⟩ := h_square i
  refine ⟨c, hc, fun Ψ y x ↦ ?_⟩
  rw [modTransposedLift_eq_sum A N (α i) Φ₀ Ψ,
      modTransposedLift_eq_sum AB NB (α i) Φ₁ (nextDatum Ψ)]
  simpa [map_sum, map_smul, inner_sum, inner_smul_right, LinearMap.comp_apply, innerₛₗ_apply_apply] using!
    (h_law y (innerₛₗ ℂ x)).sum_eq_nextDatum Ψ

/-- For a square with reversed edges, the four edge families give the
point-data comparison. Fourier transformation then multiplies the
coefficient by the matrix Gauss factor.
Formerly `New.Data.exists_triangleLift_triangleReversedLift_comm` used the standard triangle. -/
theorem exists_inner_modTransposedLift_fourier_eq_of_isEdgeFamily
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
the scalar for the transposed lift. Formerly
`New.Data.exists_inner_triangleTransposedLift_eq` used this on the standard grid. -/
lemma inner_eq_of_conj_translate_and_petersson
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
multiple of a form. Formerly `New.Data.exists_inner_triangleReversedLift_eq`
cancelled the kernel swap factor in this pairing. -/
lemma inner_eq_inv_mul_of_conj_and_petersson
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
minus the product of the two ranks in the twist norm.
Formerly `New.Data.leftPairSwapFactor_spec` used the standard triangle. -/
lemma kernelSwapFactor_spec_of_twistPlaces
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
a scalar. Its norm exponent is minus the product of the ranks.
Formerly `New.Data.exists_inner_triangleTransposedLift_eq` used the standard triangle. -/
lemma exists_inner_modTransposedLift_eq_of_reversed_edges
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
The norm exponent of the scalar is the product of the two ranks.
Formerly `New.Data.exists_inner_triangleReversedLift_eq` used the standard triangle. -/
lemma exists_inner_modReversedLift_eq_of_reversed_edges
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
    New.Data.flipPoly_map_conj_involutive s t Φ'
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
pair character. The scalar has norm one at any modulus.
Formerly `New.Data.triangleReversalFactor_spec` used the standard triangle. -/
lemma IsEdgeFamily.modLift_formRep_inv_flipScalar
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
theorem exists_adjoint_comm_of_edges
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

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

namespace Data

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-! ### The two squares -/

/-- The first commutation relation, in the square with nodes `(i, n + 1)`, `(i, n + 2)`,
`(i + 1, n)`, `(i + 1, n + 1)` of the triangle `z`, for `i + n + 1 < D.m`, the number of lifts of
the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and
are formed with polynomials at infinity `Φ₀`, `Φ₁` that make edges along the left pairs at `(i, n)`,
`(i, n + 1)` (`IsLeftPair`). For every twist `ϑ` and function `Ψ` on matrices modulo the modulus,
the transposed lift with datum `Ψ` followed by the lift, weighted by the group order
`triangleGLCard z ϑ n`, is a multiple of the lift followed by the transposed lift with datum
`nextDatum Ψ`, weighted by `triangleGLCard z ϑ (n + 2)`. The factor is `conj (β ϑ)⁻¹`, which is `0`
where `β ϑ = 0`. For `z = false`, `‖β ϑ‖²` is the square of `quotientRatio`, a product of ratios of
Hecke values, times a constant and a fixed power of the norm of the modulus Q of `ϑ`. -/
theorem exists_triangleLift_triangleTransposedLift_comm {P : Parameters} (D : Data P) (z : Bool)
    {i n : ℕ} (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly z n (n + 1)}
    {Φ₁ : D.EdgePoly z (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair z i n Φ₀)
    (h_pair₁ : D.IsLeftPair z i (n + 1) Φ₁) :
    ∃ β : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ℂ,
      (∀ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (Ψ : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n)
        (triangleModulus z ϑ).ResidueRing → ℂ) (y : D.TriangleForm z i (n + 1))
          (x : D.TriangleForm z (i + 1) (n + 1)),
        triangleGLCard z ϑ n * ⟪x, D.triangleLift z ϑ (i + 1) n
          (D.triangleTransposedLift z ϑ i n Φ₀ Ψ y)⟫ =
          conj (β ϑ)⁻¹ * triangleGLCard z ϑ (n + 2) *
            ⟪x, D.triangleTransposedLift z ϑ i (n + 1) Φ₁ (nextDatum Ψ)
              (D.triangleLift z ϑ i (n + 1) y)⟫) ∧
      (z = false → ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) β (ThetaLift.quotientRatio (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap) {w : FinPlace D.E | D.IsChosen w} D.t (i + 1) (i + 1 + n + 1))
        ((D.t : ℤ) ^ 2)) := by
  -- Expand both finite data in point data, for which the square law holds, and apply
  -- `SquareLaw.sum_eq_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν := D.quotientPair dist
  have h_gap := card_add_block_le_two_mul_halfGap D.basisNumber
    (Nat.le_of_add_right_le D.r_add_six_le_t)
    (by have := D.k_add_t_add_one_le_halfGap; omega : D.t + 1 ≤ D.halfGap)
  have h_bounds :=
    gridSquare_middle_bounds (k := D.k) D.basisNumber z i n D.r_add_six_le_t h_gap
  have h_upperIndex : n + 1 + i = n + i + 1 := by omega
  have h_lowerIndex : n + (i + 1) = n + i + 1 := by omega
  have h_upper := D.isEdgeFamily_triangleKernel z h_lt
  have h_lower := D.isEdgeFamily_triangleKernel z (i := i + 1) (n := n) (by lia)
  rw [h_upperIndex] at h_upper
  rw [h_lowerIndex] at h_lower
  have h_size : card (D.GridIndex z 0 n ⊕ Fin (D.t - z.toNat)) =
      card (D.GridIndex z 0 (n + 1)) := by
    simp only [card_sum, card_gridIndex, card_fin, zero_mul, add_zero, Nat.add_mul, one_mul, add_assoc]
  have h_even : Even (card (D.GridIndex z 0 (n + 1) ⊕ (D.GridIndex z 0 n ⊕ Fin (D.t - z.toNat)))) := by
    rw [card_sum, h_size]
    exact ⟨_, rfl⟩
  have h_tame (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :=
    ClassField.CriticalPair.isTameFor_inv_mul_pow ν (fun w ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (dist.val : ℤ)
        (by grind [dist.2]) (by grind [dist.2]) w)
      (D.levelPlaces (triangleTwist ϑ z).toTameChar) D.range_chosenPlace
      (D.triangleExponent z) dist (triangleTwist ϑ z) Subtype.range_coe
  have h_laws := ThetaLift.Exchange.exists_inner_modTransposedLift_eq_of_isEdgeFamily
    (E := D.E) (I := ClassField.MFoldTwist D.E (D.M * D.N) D.m)
    (a := D.GridIndex z 0 n) (n := D.GridIndex z 0 (n + 1)) (b := Fin (D.t - z.toNat))
    (M := triangleModulus z)
    (kA := D.triangleKernel z (i + 1) n) (kN := D.triangleKernel z i (n + 1))
    (kAB := D.triangleKernel z (i + 1) (n + 1)) (kNB := D.triangleKernel z i (n + 1 + 1))
    (α := fun ϑ ↦ D.leftPairChar z ϑ i)
    (β := fun ϑ ↦ D.gridChar ϑ (!z) (n + i + 1))
    (Φ₀ := Φ₀) (Φ₁ := Φ₁)
    (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1))
    (D.gridSpace (i + 1) z 0 (n + 1)) (D.gridSpace i z 0 (n + 1 + 1))
    h_pair₁ h_upper h_lower h_pair₀
    (by rw [negCount_sumElim]; exact negCount_gridSignsAt_add D.basisNumber D.k D.t z i n)
    (D.t - z.toNat) (by simp +arith [card_gridIndex, add_mul])
    h_bounds.1 (μ := fun _ ↦ (((n + 1) * D.gap : ℕ) : ℤ)) (fun _ ↦ h_bounds.2) h_tame
    (fun ϑ p q _ _ h_card ↦ by
      rw [inv_inv]
      have h_mul := ThetaLift.gridLiftCharOn_mul_oppositeChar_eq_rankTwist
        D.chiZero D.chiM D.gap ϑ.toTwist.toTameChar (!z) i n p q
        (D.GridIndex z 0 (n + 1) ⊕ (D.GridIndex z 0 n ⊕ Fin (D.t - z.toNat)))
        (h_card.trans card_sum.symm) h_even
      have h_twist : (bif !z then ϑ.toTwist.toTameChar.toAutChar else 1) =
          (triangleTwist ϑ z).toAutChar := by cases z <;> rfl
      rw [h_twist] at h_mul
      simpa only [leftPairChar, oppositeChar_eq, gridChar, ThetaLift.gridLiftCharOn,
        ThetaLift.gridLiftChar, Data.liftChar, Nat.zero_add] using! h_mul)
  choose C κ c hc_norm h_comm using h_laws
  refine ⟨fun ϑ ↦ conj (c ϑ / κ), fun ϑ Ψ y x ↦ ?_, ?_⟩
  · simpa only [triangleGLCard, triangleLift, triangleTransposedLift, map_inv₀, conj_conj, inv_div,
      h_upperIndex, h_lowerIndex] using! h_comm ϑ Ψ y x
  · rintro rfl
    exact ν.hasAbsUpToNormPower_conj_div_of_quotient
      (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap)
      (ThetaLift.quotientPair_character D.chiZero D.chiM D.gap (i + 1) dist.val) rfl
      (fun ϑ ↦ (D.levelPlaces ϑ.toTameChar).levelModulus 1)
      (fun ϑ ↦ places_twistModulus ϑ.toTameChar) D.finite_isChosen
      (fun ϑ ↦ ClassField.TameChar.disjoint_divides_Q ϑ.toTameChar D.piM D.piM_mul_star)
      κ hc_norm

/-! ### Adjoints of descents and the triangle conditions -/

/-- The adjoint from `(i, n + 1)` to `(i, n)` applies `conjForm`, the transposed theta lift between
the conjugate types at those two nodes, and then `conjForm` again. -/
def triangleLiftAdjoint {P : Parameters} (D : Data P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))
    {i n : ℕ} (x : D.TriangleForm z i (n + 1)) : D.TriangleForm z i n :=
  let S := D.gridSpace i z 0 n
  let T := D.gridSpace i z 0 (n + 1)
  let e := D.triangleKernel z i n false
  let e' := D.triangleKernel z i (n + 1) false
  let adj : T.Form (star e') →ₗ[ℂ] S.Form (star e) :=
    modTransposedLift S T (ThetaLift.gridLiftCharOn D.chiZero D.chiM D.gap ϑ.toTwist.toTameChar (!z) (n + i))
      (triangleHarmonic(D, i, z, n + i, n, n + 1))
      (pointDatum (triangleModulus z ϑ).ResidueRing) (star e') (star e)
  conjForm (S := S) (e := star e) (star_star e).symm
    (adj (conjForm (S := T) (e := e') rfl x))

/-- Extend the supplied first-column descent data by iterating `nextDatum`. -/
def triangleDescentDatum {P : Parameters} (D : Data P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))
    (Ψ : Matrix (D.GridIndex z 0 1) (D.GridIndex z 0 0)
        (triangleModulus z ϑ).ResidueRing → ℂ) : ∀ n : ℕ, Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n)
        (triangleModulus z ϑ).ResidueRing → ℂ :=
  Nat.rec Ψ fun _ ↦ nextDatum

/-- The descent at a node, given the first-column descent data in that row. -/
def triangleDescent {P : Parameters} (D : Data P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))
    (Ψ : Matrix (D.GridIndex z 0 1) (D.GridIndex z 0 0)
        (triangleModulus z ϑ).ResidueRing → ℂ) (i n : ℕ) :
    D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n :=
  D.triangleTransposedLift z ϑ i n (D.leftTrianglePair z i n) (D.triangleDescentDatum z ϑ Ψ n)


end Data

end New

end TriangleArrows

namespace DiscreteSeries

open MatrixAlgebra Subgroup

/-- At two blocks the first-block opposite parabolic has the index of the upper triangular
block parabolic. Formerly `New.Data.index_rangeParabolic_inl_eq`. -/
lemma index_rangeParabolic_firstBlock_eq {S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] (R : Type) [CommRing R] :
    (rangeParabolic (R := R) (.inl : S ↪ BlockIndex S T 1)).index =
      (parabolic (R := R) (blockNumber (R := S) (T := T) 1)).index := by
  rw [index_rangeParabolic]
  congr 1
  exact ext fun _ ↦ forall₂_congr (by simp! [lt_iff_le_and_ne])

end DiscreteSeries

namespace AutomorphicForm.LevelPlaces

open Finset Fintype MatrixAlgebra Subgroup

/-- At the chosen places the reduction is the identity, and at the twist places it is block
upper triangular. The corresponding index is the product of these two families of local indices.
Formerly `New.Data.stdLevelIndex_lastLevel_eq_prod` used the terminal blocks of the standard chain. -/
lemma stdLevelIndex_blockParabolicLevel_eq_prod {E n B : Type}
    [Field E] [CMType E] [Fintype n] [DecidableEq n] [LinearOrder B]
    (places : LevelPlaces E) (block : n → B) :
    stdLevelIndex (blockParabolicLevel places.placeAt block) =
      (∏ i : places.ChosenIndex, Nat.card (GL n (ResField (places.chosenPlace i)))) *
        ∏ w : places.TwistIndex, (parabolic (R := ResField (places.twistPlace w)) block).index := by
  simp +instances [blockParabolicLevel, blockParabolicResidueLevel, relIndex_levelOf,
    Seesaw.index_pi_univ, placeAt, -Nat.card_eq_fintype_card]

/-- The general linear group modulo the product of the chosen and twist places has order
equal to the product of the orders over their residue fields.
Formerly `New.Data.triangleGLCard_false_eq_prod` supplied a node of the standard triangle. -/
lemma card_GL_levelModulus_one_eq_prod {E : Type} [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] (places : LevelPlaces E) :
    card (GL n (places.levelModulus 1).ResidueRing) =
      (∏ i : places.ChosenIndex, Nat.card (GL n (ResField (places.chosenPlace i)))) *
        ∏ w : places.TwistIndex, Nat.card (GL n (ResField (places.twistPlace w))) := by
  simp +instances [card_GL_levelModulus, relIndex_levelOf, Nat.card_pi, placeAt,
    -Nat.card_eq_fintype_card, -Bool.cond_eq_ite]

end AutomorphicForm.LevelPlaces

namespace ThetaLift

open Finset Fintype Subgroup LevelPlaces

/-- The index at the last block parabolic level is the first-stage Gram factor
and the group orders of the initial and first stages, with a correction given
by the number of entries above the diagonal blocks. The chosen places agree
with those of the level without a twist.
Formerly `New.Data.lastLevelIndexFactors_spec` supplied the blocks and both levels. -/
lemma lastLevelIndex_eq_of_firstBlock {E R T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (O₀ O : DescentPair E R (R ⊕ T)) [IsEmpty O₀.TwistIndex] (m : ℕ)
    (e : O₀.ChosenIndex ≃ O.ChosenIndex)
    (h_places : ∀ i, O₀.chosenPlace i = O.chosenPlace (e i))
    (h₀ : O₀.incl = Function.Embedding.inl) (h : O.incl = Function.Embedding.inl) :
    (stdLevelIndex (blockParabolicLevel O.placeAt (blockNumber (R := R) (T := T) m)) : ℂ) =
      lastLevelIndexConstant O₀ m *
        (card (O.levelModulus 0).ResidueRing : ℂ) ^ lastLevelIndexExponent R T m *
        O.gramFactor ^ m * card (GL (BlockIndex R T m) (O.levelModulus 1).ResidueRing) /
        (card (GL R (O.levelModulus 1).ResidueRing) *
          (card (GL (R ⊕ T) (O.levelModulus 1).ResidueRing) : ℂ) ^ m) := by
  let κ (w : O.TwistIndex) := ResField (O.twistPlace w)
  have h_order (n : ℕ) (w : O.TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := R) (T := T) n)).index *
        (Nat.card (GL R (κ w)) * Nat.card (GL T (κ w)) ^ n *
          Nat.card (κ w) ^ parabolicEntryCount R T n) =
        Nat.card (GL (BlockIndex R T n) (κ w)) := by
    rw [← card_parabolic_blockNumber]
    exact index_mul_card _
  have h_chosen (N : Type) [Fintype N] [DecidableEq N] :
      (∏ i : O₀.ChosenIndex, Nat.card (GL N (ResField (O₀.chosenPlace i)))) =
        ∏ i : O.ChosenIndex, Nat.card (GL N (ResField (O.chosenPlace i))) :=
    Fintype.prod_equiv e _ _ (fun i ↦ by rw [h_places i])
  have h_stabilizer :
      (∏ i : O₀.ChosenIndex, (MulAction.stabilizer (GL (R ⊕ T) (ResField (O₀.chosenPlace i)))
        (inclMatrix (ResField (O₀.chosenPlace i)) (Function.Embedding.inl : R ↪ R ⊕ T)).col).index) =
      ∏ i : O.ChosenIndex, (MulAction.stabilizer (GL (R ⊕ T) (ResField (O.chosenPlace i)))
        (inclMatrix (ResField (O.chosenPlace i)) (Function.Embedding.inl : R ↪ R ⊕ T)).col).index :=
    Fintype.prod_equiv e _ _ (fun i ↦ by rw [h_places i])
  have h_first (w : O.TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := R) (T := T) 1)).index *
        (Nat.card (GL R (κ w)) * Nat.card (GL T (κ w)) *
          Nat.card (κ w) ^ parabolicEntryCount R T 1) =
        Nat.card (GL (R ⊕ T) (κ w)) := by
    simpa only [pow_one, BlockIndex] using h_order 1 w
  simp only [lastLevelIndexConstant, lastLevelIndexExponent_eq, ← Fintype.card_eq_nat_card]
  simp only [stdLevelIndex_blockParabolicLevel_eq_prod, card_GL_levelModulus_one_eq_prod]
  have h_empty : (univ : Finset O₀.TwistIndex) = ∅ :=
    univ_eq_empty_iff.2 inferInstance
  let := Prop.linearOrder
  simp +instances [κ, h_empty, index_rangeParabolic_firstBlock_eq, ← h_first, ← h_order m,
    DescentPair.gramFactor, DescentPair.levelGroup, DescentPair.rankDiff, h₀, h, descentResidueLevel,
    card_levelModulus_residueRing, card_ResField, relIndex_levelOf, Nat.card_pi,
    Seesaw.index_pi_univ, h_chosen, h_stabilizer, div_pow, prod_eq_zero_iff, zpow_sub₀,
    zpow_mul, prod_pow, -Nat.card_eq_fintype_card, prod_mul_distrib]
  field_simp [prod_eq_zero_iff, NeZero.ne, index_ne_zero_of_finite]
  ring!

/-- Weighting the steps by their principal-level indices gives the same chain
as weighting them by the orders of the residue general linear groups.
Formerly `New.Data.lowerChainUpTo_eq_weightedChain` used the standard lower row. -/
lemma compUpTo_eq_weightedChain_of_levelIndex
    {E : Type} [Field E] [CMType E] (places : LevelPlaces E)
    (R : ℕ → Type) [∀ k, Fintype (R k)] [∀ k, DecidableEq (R k)]
    {F : ℕ → ℕ → Type} [∀ i k, NormedAddCommGroup (F i k)] [∀ i k, InnerProductSpace ℂ (F i k)]
    (a : ∀ i k, F i k →ₗ[ℂ] F i (k + 1)) (i n : ℕ) :
    compUpTo (fun k ↦ (stdLevelIndex (levelOf (n := R k) places.placeAt ⊥) : ℂ) • a i k) n =
      weightedChain (fun (_ : Unit) k ↦ card (GL (R k) (places.levelModulus 1).ResidueRing))
        (fun _ ↦ a) () i n := by
  simp only [weightedChain, card_GL_levelModulus]

end ThetaLift

namespace AutomorphicForm.LevelPlaces

open SchurModule UnitaryGroups

/-- Passing from analytic forms to their algebraic realizations at a residue
level multiplies their inner product by the level index and the Weyl dimension.
Formerly `New.Data.inner_lowerChainAtLevel` used this comparison at the terminal level. -/
lemma LevelForm.inner_eq_mul_inner_of_toAlgForm_eq
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) [V.IsStd]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ} {φ ψ : S.LevelForm H χ κ e}
    {f g : V.Form (FormKernel.ofWeight V κ e h_param)}
    (hf : V.toAlgForm h_param f = φ.val) (hg : V.toAlgForm h_param g = ψ.val) :
    inner ℂ φ ψ = stdLevelIndex (levelOf S.placeAt H) * Fintype.card (WeylIndex n κ) * inner ℂ f g := by
  rw [LevelForm.inner_eq_petersson V h_param φ ψ, ← hf, ← hg,
    Space.ofAlgForm_toAlgForm h_param, Space.ofAlgForm_toAlgForm h_param, Space.inner_eq_petersson]

end AutomorphicForm.LevelPlaces

namespace New.Data

open Finset Fintype Exchange Subgroup LevelPlaces

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

/-- The lifts of the lower row, weighted by the indices of their principal levels, give
the weighted chain in the lower triangle. -/
lemma lowerChainUpTo_eq_weightedChain {P : Parameters} (D : Data P) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))
    (n : ℕ) (v : D.PrincipalForm (D.spaceY 0)) :
    compUpTo (liftY ϑ) n v.val =
      weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 n v.val := by
  have h := ThetaLift.compUpTo_eq_weightedChain_of_levelIndex
    (D.levelPlaces ϑ) D.Y (D.triangleLift false ϑ) 0 n
  exact DFunLike.congr_fun h v.val

/-! ## Standard data -/

/-- The cardinality of the Weyl index for the branching columns of the terminal row. -/
noncomputable abbrev targetWeylDimension {P : Parameters} (D : Data P) : ℕ :=
  Fintype.card (WeylIndex (D.Y D.m)
    (branchingColumnCountsAt
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (keptColumnsAt D.k D.t D.halfGap)))

/-- Let m = `D.m` be the number of lifts of the data `D`, let ϑ be an m-fold twist, and let x, y be
forms on Y₀ = `spaceY 0` fixed by J_M, the principal level at the prime divisors of `D.piM`
(`PrincipalForm`). Their images ι_ϑ x and ι_ϑ y (`lowerChainAtLevel`) are algebraic forms on the
definite space Y_m, and their inner product, a sum over the classes of the level, is
[K₀ : J]·d·⟨u x, u y⟩. Here J is the terminal block parabolic level, [K₀ : J] = `stdLevelIndex J`,
and d is `D.targetWeylDimension`, the dimension of the weight on Y_m. The chain u consists of m lifts Y₀ → Y_m, each multiplied by its weight
`triangleGLCard`. -/
lemma inner_lowerChainAtLevel {P : Parameters} (D : Data P) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))
    (x y : D.PrincipalForm (D.spaceY 0)) :
    let u : D.TriangleForm false 0 0 →ₗ[ℂ] D.TriangleForm false 0 D.m :=
      weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
    inner ℂ (D.lowerChainAtLevel ϑ x) (D.lowerChainAtLevel ϑ y) =
      stdLevelIndex (blockParabolicLevel (D.levelPlaces ϑ).placeAt
        (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) *
        D.targetWeylDimension *
        inner ℂ (u x.val) (u y.val) := by
  intro u
  have h_weighted : compUpTo (liftY (D := D) ϑ.toTameChar) D.m = u :=
    ThetaLift.compUpTo_eq_weightedChain_of_levelIndex
      (D.levelPlaces ϑ) D.Y (D.triangleLift false ϑ) 0 D.m
  refine LevelForm.inner_eq_mul_inner_of_toAlgForm_eq (D.spaceY D.m) D.isHCParam_paramY
    (f := u x.val) (g := u y.val) ?_ ?_ <;> rw [← h_weighted] <;> rfl

section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap Rows Exchange
  WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-- The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one),
for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts
`triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the left pairs at `(i, n)`, `(i, n + 1)` (`IsLeftPair`). Let `x'` be the
image of `x` under the adjoint of `triangleLift` from `(i, n + 1)` to `(i, n + 2)`. Take the
transposed lift of `x` with `nextDatum Ψ`, the extension of the datum `Ψ` to the next column, and
pair it with the lift of a test vector `y` from `(i + 1, n)` to `(i + 1, n + 1)`. The inner product
of the transposed lift of `x'` with `Ψ` against `y` is `κ ϑ` times that pairing, where `‖κ ϑ‖²` is a
constant times the modulus norm of the twist `ϑ` to the power `t ^ 2`.
The proof uses `reversedTrianglePair`. -/
theorem exists_triangleTransposedLift_adjoint_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false n (n + 1)}
    {Φ₁ : D.EdgePoly false (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair false i n Φ₀)
    (h_pair₁ : D.IsLeftPair false i (n + 1) Φ₁) :
    ∃ κ : ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℂ, ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) κ 1 ((D.t : ℤ) ^ 2) ∧
      ∀ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (Ψ : Matrix (D.GridIndex false 0 (n + 1)) (D.GridIndex false 0 n)
        (triangleModulus false ϑ).ResidueRing → ℂ)
          (x : D.TriangleForm false i (n + 1 + 1)) (x' : D.TriangleForm false i (n + 1)),
        (∀ y : D.TriangleForm false i (n + 1), ⟪D.triangleLift false ϑ i (n + 1) y, x⟫ = ⟪y, x'⟫) →
        ∀ y : D.TriangleForm false (i + 1) n, ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ =
          κ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
            D.triangleLift false ϑ (i + 1) n y⟫ := by
  -- Turn the first descent into a reversed lift, commute it with the lift, and turn it back.
  have h_rev₀ := D.reversedTrianglePair_spec (i := i) (n := n) false h_lt.le
  set Φ₀' := D.reversedTrianglePair false i n
  have h_rev₁ := D.reversedTrianglePair_spec false h_lt
  set Φ₁' := D.reversedTrianglePair false i (n + 1)
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν := D.quotientPair dist
  let χ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : MulChar (triangleModulus false ϑ).ResidueRing ℂ :=
    ((triangleModulus false ϑ).charOfTamePart (ν.tamePart * ϑ.tamePart ^ (n + 1)))⁻¹
  have h_tame (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : IsTameFor (triangleModulus false ϑ)
      (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹ (fun τ ↦ ν.negWeight τ) (χ ϑ) :=
    ClassField.CriticalPair.isTameFor_inv_mul_pow ν (fun w ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (dist.val : ℤ)
      (by grind [dist.2]) (by grind [dist.2]) w)
      (D.levelPlaces ϑ.toTameChar) D.range_chosenPlace 1 dist ϑ Subtype.range_coe
  have h_primitive (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      IsPrimitiveMulChar (χ ϑ) :=
    (D.levelPlaces ϑ.toTameChar).isPrimitiveMulChar_of_isTameFor (h_tame ϑ)
  have h_gap := card_add_block_le_two_mul_halfGap D.basisNumber
    (Nat.le_of_add_right_le D.r_add_six_le_t)
    (by have := D.k_add_t_add_one_le_halfGap; omega : D.t + 1 ≤ D.halfGap)
  obtain ⟨h_ranks, h_signs, h_lower, h_higher⟩ :=
    gridSquare_outer_bounds (k := D.k) D.basisNumber false i n D.r_add_six_le_t h_gap
  have h_upperIndex : n + 1 + i = n + i + 1 := by omega
  have h_lowerIndex : n + (i + 1) = n + i + 1 := by omega
  have h_upperEdge := D.isEdgeFamily_triangleKernel false h_lt
  have h_lowerEdge := D.isEdgeFamily_triangleKernel false (i := i + 1) (n := n) (by lia)
  rw [h_upperIndex] at h_upperEdge
  rw [h_lowerIndex] at h_lowerEdge
  have h_even : Even (card (D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1))) :=
    ⟨_, h_ranks.trans (two_mul _)⟩
  have h := ThetaLift.Exchange.exists_adjoint_comm_of_edges
    (E := D.E) (level := D.M * D.N) (m := D.m)
    (a := D.GridIndex false 0 n) (b := Fin D.t) (χ := χ)
    (ν := fun ϑ ↦ (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹) (μ := fun τ ↦ ν.negWeight τ)
    (kA := D.triangleKernel false (i + 1) n) (kN := D.triangleKernel false i (n + 1))
    (kAB := D.triangleKernel false (i + 1) (n + 1)) (kNB := D.triangleKernel false i (n + 1 + 1))
    (α := fun ϑ ↦ D.leftPairChar false ϑ i)
    (β := fun ϑ ↦ D.gridChar ϑ true (n + i + 1))
    (Φ₀ := Φ₀') (Φ₁ := Φ₁')
    (D.gridSpace (i + 1) false 0 n) (D.gridSpace i false 0 (n + 1))
    (D.gridSpace (i + 1) false 0 (n + 1)) (D.gridSpace i false 0 (n + 1 + 1))
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) 1
    (fun ϑ ↦ (D.levelPlaces ϑ.toTameChar).apart)
    h_pair₀ h_pair₁ h_rev₁ h_lowerEdge h_upperEdge h_rev₀
    (by
      refine h_signs.trans ?_
      rw [negCount_sumElim, add_comm]
      exact rfl)
    h_lower (fun _ ↦ h_higher) h_tame
    (fun ϑ p q _ _ h_card ↦ by
      rw [inv_inv]
      have h_mul := ThetaLift.gridLiftCharOn_mul_oppositeChar_eq_rankTwist
        D.chiZero D.chiM D.gap ϑ.toTwist.toTameChar true i n p q
        (D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1))
        (h_card.trans card_sum.symm) h_even
      simpa only [leftPairChar, oppositeChar_eq, gridChar, ThetaLift.gridLiftCharOn,
        ThetaLift.gridLiftChar, Data.liftChar, Nat.zero_add] using! h_mul)
    h_primitive
  simpa only [triangleLift, h_upperIndex, h_lowerIndex, Fintype.card_fin] using! h

/-- There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following
properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders
`triangleGLCard` as weights and the embeddings at `(i, 0)` of the forms at
`(0, 0)` fixed by the base level, they form a triangle `IsTriangle` of size `D.m`: each square
commutes up to a constant, on the copies of the base forms the first lift is adjoint to the first
descent, and their composite maps the copy in row `i` injectively to that in row `i + 1`. For
`z = false` the squares satisfy `HasSquareModuli`: their commutation constants have the moduli
`quotientRatio` and their adjoint constants have modulus `1`, both with exponent `t ^ 2` in
`HasAbsUpToNormPower`.
The proof uses `leftTrianglePair`. -/
theorem exists_isTriangle {P : Parameters} (D : Data P) (z : Bool) :
    ∃ d : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ∀ i n : ℕ, D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n,
      IsTriangle D.m (D.triangleGLCard z) (D.triangleLift z) d (fun i ↦ ((LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
      (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i)).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ) ∧
      (z = false →
        HasSquareModuli D.m (D.triangleGLCard z)
          (fun c (b : Multiplicative ℤ × (ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℝ)) ↦
            ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c b.2 b.1.toAdd)
          (fun i k ↦ (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), ThetaLift.quotientRatio (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap) {w : FinPlace D.E | D.IsChosen w} D.t i k))
          (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), 1) (D.triangleLift z) d) := by
  -- The datum at `n = 0` makes the descent the adjoint of the lift; `nextDatum` gives the others.
  let Φ (i n : ℕ) : D.EdgePoly z n (n + 1) :=
    D.leftTrianglePair z i n
  have h_left_pair (i n : ℕ) (h : i + n < D.m) : D.IsLeftPair z i n (Φ i n) := by
    exact D.leftTrianglePair_spec z h
  have h_horizontalAdjoint (i n : ℕ) (h_lt : i + n < D.m)
      (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
      (x : D.TriangleForm z i (n + 1)) (y : D.TriangleForm z i n) :
      ⟪D.triangleLift z ϑ i n y, x⟫ = ⟪y, D.triangleLiftAdjoint z ϑ x⟫ := by
    let S := D.gridSpace i z 0 n
    let T := D.gridSpace i z 0 (n + 1)
    let M := triangleModulus z ϑ
    let Ψ : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) M.ResidueRing → ℂ :=
      pointDatum M.ResidueRing
    exact (D.isEdgeFamily_triangleKernel z h_lt).inner_modLift_adjoint S T (M := M) Ψ ϑ x y
  let row := LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
    (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0))
  refine MatrixAlgebra.Exchange.exists_isTriangle_of_firstColumn
    (N := D.GridIndex z 0 0) (N' := D.GridIndex z 0 1)
    (l := fun i ↦ D.gridParam z i 0 0) (χ := fun i ϑ ↦ D.gridChar ϑ (!z) (0 + i))
    (k' := fun i ↦ D.triangleKernel z i 1)
    (Φ := fun i ↦ D.gridHarmonic i false (!z) (0 + i) z 0 0 0 1)
    (Φ' := fun i ↦ Φ i 0)
    (triangleModulus z) (fun ϑ ↦ pointDatum (triangleModulus z ϑ).ResidueRing)
    (fun i ↦ D.gridSpace i z 0 0) (fun i ↦ D.gridSpace i z 0 1)
    (fun i hi ↦ D.isEdgeFamily_triangleKernel z hi) (fun i hi ↦ h_left_pair i 0 hi)
    (fun ϑ Ψ₀ ↦ D.triangleDescent z ϑ Ψ₀) row
    (fun _ ↦ LinearIsometry.id) (fun _ ↦ LinearIsometry.id) (fun _ ↦ LinearIsometry.id)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun i h ϑ y v hv ↦ (D.triangleFirstLiftRallis_spec z i h ϑ y).1 v hv)
    ⟨1, by simp⟩ (fun hc hc' ↦ ClassField.HasAbsUpToNormPower.mul_twistNorm hc hc') ?_
    (fun ϑ i n ↦ D.triangleLiftAdjoint z ϑ (i := i) (n := n + 1))
    (fun i n hi ϑ ↦ h_horizontalAdjoint i (n + 1) hi ϑ) ?_
  · intro i n hi Ψ₀
    obtain ⟨β, h_comm, hβ⟩ :=
      D.exists_triangleLift_triangleTransposedLift_comm z hi (h_left_pair i n hi.le)
        (h_left_pair i (n + 1) hi)
    exact ⟨β, fun ϑ y x ↦ h_comm ϑ (D.triangleDescentDatum z ϑ (Ψ₀ ϑ) n) y x, hβ⟩
  · rintro rfl i n hi Ψ₀
    obtain ⟨κ, hκ, h_adj⟩ :=
      D.exists_triangleTransposedLift_adjoint_comm hi (h_left_pair i n hi.le)
        (h_left_pair i (n + 1) hi)
    exact ⟨κ, hκ, fun ϑ x ↦ h_adj ϑ (D.triangleDescentDatum false ϑ (Ψ₀ ϑ) n) x _
      (h_horizontalAdjoint i (n + 1) hi ϑ x)⟩

/-- For every m-fold twist ϑ, the chain ι_ϑ (`New.Data.lowerChainAtLevel`) from forms of level J_M
on U(Y₀) to forms of the terminal block parabolic level on U(Y_m) is injective. -/
lemma lowerChainAtLevel_injective {P : Parameters} (D : Data P) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) :
    Function.Injective (D.lowerChainAtLevel ϑ) := by
  obtain ⟨d, h_triangle, -⟩ := D.exists_isTriangle false
  exact h_triangle.injective_of_inner_eq_mul_weightedChain (t := ϑ) (i := 0) (n := D.m)
    (by simp) (D.lowerChainAtLevel ϑ)
    (by simp [relIndex_ne_zero_of_isLevel, -Fintype.card_pi])
    (fun y ↦ D.inner_lowerChainAtLevel ϑ y y)

end

end New.Data

end
