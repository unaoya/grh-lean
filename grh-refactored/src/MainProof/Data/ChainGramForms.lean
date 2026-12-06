module

public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import MainProof.Data.GridTriangleCharacters

/-!
# The triangle of lifts on the standard data

The chosen spaces, levels and critical pairs give the weighted triangle of lifts.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists
open Exchange
open PoincareMap

noncomputable section

local notation "triangleHarmonic(" data ", " offset ", " flip ", " stage ", " column ", " nextColumn ")" =>
  ThetaLift.jointHarmonic
    (New.Data.gridWeight data (!flip) stage (New.Data.GridIndex data flip 0 column))
    (New.Data.gridWeight data (!flip) stage (New.Data.GridIndex data flip 0 nextColumn))
    (New.Data.gridParam data flip offset 0 column)
    (New.Data.gridParam data flip offset 0 nextColumn)
    (New.Data.gridSigns data flip offset 0 column)
    (New.Data.gridSigns data flip offset 0 nextColumn)

namespace New.Data

open Finset Fintype Exchange Subgroup LevelPlaces

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

/-! ## Standard data -/

section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap Rows Exchange
  WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-- The base rank and one block fit in the gap `2 * D.halfGap`. -/
private lemma card_rowIndex_add_block_le_two_mul_halfGap {P : Parameters} (D : Data P) :
    card D.RowIndex + 1 + D.t ≤ 2 * D.halfGap :=
  card_add_block_le_two_mul_halfGap D.basisNumber (Nat.le_of_add_right_le D.r_add_six_le_t)
    (by have := D.k_add_t_add_one_le_halfGap; omega)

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
      IsTriangle D.m (D.triangleGLCard z) (D.triangleLift z) d
        (fun i ↦ (D.triangleRowIsometry z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ) ∧
      (z = false →
        HasSquareModuli D.m (D.triangleGLCard z)
          (fun c (b : Multiplicative ℤ × (ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℝ)) ↦
            ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c b.2 b.1.toAdd)
          (fun i k ↦ (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), ThetaLift.quotientRatio (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap) {w : FinPlace D.E | D.IsChosen w} D.t i k))
          (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), 1) (D.triangleLift z) d) := by
  -- The datum at `n = 0` makes the descent the adjoint of the lift; `nextDatum` gives the others.
  let Φ (i n : ℕ) : D.EdgePoly z n (n + 1) :=
    D.leftTrianglePair z i n
  have h_leftParams (i n : ℕ) (h_lt : i + n < D.m) :
      ParamsCorrespond
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 n) - D.gridWeight (!z) i (D.GridIndex z 0 n) τ)
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 (n + 1)) -
          D.gridWeight (!z) i (D.GridIndex z 0 (n + 1)) τ)
        (-D.gridParam z (i + 1) 0 n) (-D.gridParam z i 0 (n + 1))
        (D.gridSigns z (i + 1) 0 n) (D.gridSigns z i 0 (n + 1)) := by
    intro τ
    simp only [Pi.neg_apply]
    exact DiscreteSeries.isBlockRule_neg_grid_insert_first (weight := D.weight τ)
      D.basisNumber z D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd h_lt
      (D.triangle_downBlock_separation z (by omega))
  have h_left_pair (i n : ℕ) (h_lt : i + n < D.m) : D.IsLeftPair z i n (Φ i n) := by
    have h : D.IsLeftPair z i n _ :=
      isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
        (by simpa only [zero_add, negIf] using! h_leftParams i n h_lt)
    simpa only [Φ, zero_add, leftTrianglePair, sub_eq_add_neg, Pi.neg_apply, negIf] using h
  let datum (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :=
    _root_.Exchange.iteratedNextDatum (R := (triangleModulus z ϑ).ResidueRing)
      (S := D.GridIndex z 0 0) (B := Fin (D.t - z.toNat))
  let descend (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
      (Ψ : Matrix (D.GridIndex z 0 1) (D.GridIndex z 0 0) (triangleModulus z ϑ).ResidueRing → ℂ)
      (i n : ℕ) : D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n :=
    ThetaLift.Exchange.modTransposedLift (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1))
      (D.leftPairChar z ϑ i) (Φ i n) (datum ϑ Ψ n)
      (D.triangleKernel z i (n + 1) false) (D.triangleKernel z (i + 1) n false)
  let adjoint (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i n : ℕ) :
      D.TriangleForm z i (n + 1) → D.TriangleForm z i n :=
    ThetaLift.Exchange.modLiftAdjoint (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1))
      (ThetaLift.gridLiftCharOn D.chiZero D.chiM D.gap ϑ.toTwist.toTameChar (!z) (n + i))
      (triangleHarmonic(D, i, z, n + i, n, n + 1)) (pointDatum (triangleModulus z ϑ).ResidueRing)
      (D.triangleKernel z i n false) (D.triangleKernel z i (n + 1) false)
  have h_rightEdge (i n : ℕ) (h_lt : i + n < D.m) :=
    ThetaLift.isEdgeFamily_gridTriangle_right (n := n) (offset := i) D.basisNumber z
      D.chiZero_hasWeight D.chiM_hasWeight (fun ϑ : MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar)
      D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd (by omega)
      (D.triangle_downBlock_separation z (by omega))
  have h_upperIndex (i n : ℕ) : n + 1 + i = n + i + 1 := by omega
  have h_lowerIndex (i n : ℕ) : n + (i + 1) = n + i + 1 := by omega
  have h_rightSquare (i n : ℕ) (hi : i + (n + 1) < D.m) := by
    have h_upper := h_rightEdge i (n + 1) hi
    have h_lower := h_rightEdge (i + 1) n (by omega)
    dsimp only at h_upper h_lower
    rw [h_upperIndex i n] at h_upper
    rw [h_lowerIndex i n] at h_lower
    exact And.intro h_upper h_lower
  have h_horizontalAdjoint (i n : ℕ) (h_lt : i + n < D.m)
      (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
      (x : D.TriangleForm z i (n + 1)) (y : D.TriangleForm z i n) :
      ⟪D.triangleLift z ϑ i n y, x⟫ = ⟪y, adjoint ϑ i n x⟫ := by
    let S := D.gridSpace i z 0 n
    let T := D.gridSpace i z 0 (n + 1)
    let M := triangleModulus z ϑ
    let Ψ : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) M.ResidueRing → ℂ :=
      pointDatum M.ResidueRing
    exact (h_rightEdge i n h_lt).inner_modLift_adjoint S T (M := M) Ψ ϑ x y
  have h_base (i : ℕ) (hi : i < D.m) (ϑ : MFoldTwist D.E (D.M * D.N) D.m)
      (y : D.triangleBase z) (v : D.TriangleForm z 0 0)
      (hv : ∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleLift z ϑ i 0 (D.triangleRowIsometry z i y),
        D.triangleLift z ϑ i 0 (D.triangleRowIsometry z i x)⟫) : v ∈ D.triangleBase z ∧ (v = 0 → y = 0) := by
    obtain ⟨h_principal, h_std⟩ := D.triangleCornerLevel_bounds z ϑ
    have h_correspond : ParamsCorrespond
        (D.gridWeight (!z) (0 + i) (D.GridIndex z 0 0))
        (D.gridWeight (!z) (0 + i) (D.GridIndex z 0 1))
        (D.gridParam z i 0 0) (D.gridParam z i 0 1)
        (D.gridSigns z i 0 0) (D.gridSigns z i 0 1) := fun τ ↦
      DiscreteSeries.isBlockRule_grid_insert_last (weight := D.weight τ) D.basisNumber z D.k_pos
        D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd D.m.zero_le (by omega) (.inr rfl)
        (D.triangle_downBlock_separation z (by omega : 0 < D.m))
    have h_rank := two_mul_card_gridNodeIndex_zero_lt (I := D.RowIndex) D.t
      (by simpa only [D.card_rowIndex] using D.r_add_six_le_t) z
    have h_arrow := (h_rightEdge i 0 hi).isArrow_lift (D.gridSpace i z 0 0) (D.gridSpace i z 0 1)
      (pointDatum (triangleModulus z ϑ).ResidueRing) ϑ
    have h_rallis := ThetaLift.SiegelWeil.pointDatum_rallis_formula_on_levelSpace
      (R := D.gridSpace 0 z 0 0) (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 1)
      (a := D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 0))
      (b := D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 1))
      h_correspond.isEdge_jointHarmonic h_rank
      (.inr ((D.levelPlaces (triangleTwist ϑ z)).nonempty_levelModulus_places (D.triangleExponent z) true))
      (D.gridChar_tamePart_eq_one_off_triangleModulus z ϑ i)
      h_arrow (D.triangleRowIsometry z i) (D.triangleRowIsometry_formRep z i)
      h_principal h_std y.val y.prop
    obtain ⟨h_level, h_zero⟩ := h_rallis.1 v hv
    exact ⟨h_level, fun hv_zero ↦ Subtype.ext (h_zero hv_zero)⟩
  refine MatrixAlgebra.Exchange.exists_isTriangle_of_firstColumn
    (N := D.GridIndex z 0 0) (N' := D.GridIndex z 0 1)
    (l := fun i ↦ D.gridParam z i 0 0) (χ := fun i ϑ ↦ D.gridChar ϑ (!z) (0 + i))
    (k' := fun i ↦ D.triangleKernel z i 1)
    (Φ := fun i ↦ D.gridHarmonic i false (!z) (0 + i) z 0 0 0 1)
    (Φ' := fun i ↦ Φ i 0)
    (triangleModulus z) (fun ϑ ↦ pointDatum (triangleModulus z ϑ).ResidueRing)
    (fun i ↦ D.gridSpace i z 0 0) (fun i ↦ D.gridSpace i z 0 1)
    (fun i hi ↦ h_rightEdge i 0 hi) (fun i hi ↦ h_left_pair i 0 hi)
    descend (D.triangleRowIsometry z)
    (fun _ ↦ LinearIsometry.id) (fun _ ↦ LinearIsometry.id) (fun _ ↦ LinearIsometry.id)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    h_base
    ⟨1, by simp⟩ (fun hc hc' ↦ ClassField.HasAbsUpToNormPower.mul_twistNorm hc hc') ?_
    (fun ϑ i n ↦ adjoint ϑ i (n + 1))
    (fun i n hi ϑ ↦ h_horizontalAdjoint i (n + 1) hi ϑ) ?_
  · intro i n hi Ψ₀
    -- Expand both finite data in point data, for which the square law holds, and apply
    -- `SquareLaw.sum_eq_nextDatum`.
    let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := D.quotientPair dist
    have h_bounds :=
      gridSquare_middle_bounds (k := D.k) D.basisNumber z i n D.r_add_six_le_t
        (card_rowIndex_add_block_le_two_mul_halfGap D)
    obtain ⟨h_upper, h_lower⟩ := h_rightSquare i n hi
    obtain ⟨h_rank, h_even⟩ := gridSquare_middle_rank (I := D.RowIndex) D.t z n
    have h_tame := D.isTameFor_triangleModulus_quotient z dist
    have h_laws := ThetaLift.Exchange.exists_inner_modTransposedLift_eq_of_isEdgeFamily
      (E := D.E) (I := ClassField.MFoldTwist D.E (D.M * D.N) D.m)
      (a := D.GridIndex z 0 n) (n := D.GridIndex z 0 (n + 1)) (b := Fin (D.t - z.toNat))
      (M := triangleModulus z)
      (kA := D.triangleKernel z (i + 1) n) (kN := D.triangleKernel z i (n + 1))
      (kAB := D.triangleKernel z (i + 1) (n + 1)) (kNB := D.triangleKernel z i (n + 1 + 1))
      (α := fun ϑ ↦ D.leftPairChar z ϑ i)
      (liftCharacter := fun ϑ ↦ D.gridChar ϑ (!z) (n + i + 1))
      (Φ₀ := Φ i n) (Φ₁ := Φ i (n + 1))
      (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1))
      (D.gridSpace (i + 1) z 0 (n + 1)) (D.gridSpace i z 0 (n + 1 + 1))
      (h_left_pair i (n + 1) hi) h_upper h_lower (h_left_pair i n hi.le)
      (by rw [negCount_sumElim]; exact negCount_gridSignsAt_add D.basisNumber D.k D.t z i n)
      (D.t - z.toNat) h_rank
      h_bounds.1 (μ := fun _ ↦ (((n + 1) * D.gap : ℕ) : ℤ)) (fun _ ↦ h_bounds.2) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact D.gridSquare_character_product z i n (by omega) ϑ p q
          (D.GridIndex z 0 (n + 1) ⊕ (D.GridIndex z 0 n ⊕ Fin (D.t - z.toNat)))
          (h_card.trans card_sum.symm) h_even)
    obtain ⟨C, β, h_norm, h_comm⟩ := h_laws
    refine ⟨β, fun ϑ y x ↦ ?_, ?_⟩
    · simpa only [triangleGLCard, triangleLift, map_inv₀, h_upperIndex i n, h_lowerIndex i n]
        using! h_comm ϑ (datum ϑ (Ψ₀ ϑ) n) y x
    · rintro rfl
      exact ν.hasAbsUpToNormPower_of_quotient
        (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap)
        (ThetaLift.quotientPair_character D.chiZero D.chiM D.gap (i + 1) dist.val) rfl
        (fun ϑ ↦ (D.levelPlaces ϑ.toTameChar).levelModulus 1)
        (fun ϑ ↦ places_twistModulus ϑ.toTameChar) D.finite_isChosen
        (fun ϑ ↦ ClassField.TameChar.disjoint_divides_Q ϑ.toTameChar D.piM D.piM_mul_star)
        h_norm
  · rintro rfl i n hi Ψ₀
    -- Turn the first descent into a reversed lift, commute it with the lift, and turn it back.
    have h_reverse (j : ℕ) (hj : i + j < D.m) :
        D.IsReversedPair false i j (D.reversedTrianglePair false i j) := by
      have h : D.IsReversedPair false i j _ :=
        isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
          (by simpa only [zero_add, negIf] using! (h_leftParams i j hj).symm)
      simpa only [zero_add, reversedTrianglePair, sub_eq_add_neg, Pi.neg_apply, negIf] using h
    have h_rev₀ := h_reverse n hi.le
    set Φ₀' := D.reversedTrianglePair false i n
    have h_rev₁ := h_reverse (n + 1) hi
    set Φ₁' := D.reversedTrianglePair false i (n + 1)
    let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := D.quotientPair dist
    let χ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : MulChar (triangleModulus false ϑ).ResidueRing ℂ :=
      ((triangleModulus false ϑ).charOfTamePart (ν.tamePart * ϑ.tamePart ^ (n + 1)))⁻¹
    have h_tame (ϑ : MFoldTwist D.E (D.M * D.N) D.m) : IsTameFor (triangleModulus false ϑ)
        (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹ (fun τ ↦ ν.negWeight τ) (χ ϑ) :=
      D.isTameFor_triangleModulus_quotient false dist ϑ
    have h_primitive (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
        IsPrimitiveMulChar (χ ϑ) :=
      (D.levelPlaces ϑ.toTameChar).isPrimitiveMulChar_of_isTameFor (h_tame ϑ)
    obtain ⟨h_ranks, h_signs, h_lower, h_higher⟩ :=
      gridSquare_outer_bounds (k := D.k) D.basisNumber false i n D.r_add_six_le_t
        (card_rowIndex_add_block_le_two_mul_halfGap D)
    obtain ⟨h_upperEdge, h_lowerEdge⟩ := h_rightSquare i n hi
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
      (h_left_pair i n hi.le) (h_left_pair i (n + 1) hi)
      h_rev₁ h_lowerEdge h_upperEdge h_rev₀
      (by
        refine h_signs.trans ?_
        rw [negCount_sumElim, add_comm]
        exact rfl)
      h_lower (fun _ ↦ h_higher) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact D.gridSquare_character_product false i n (by omega) ϑ p q
          (D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1))
          (h_card.trans card_sum.symm) h_even)
      h_primitive
    obtain ⟨κ, hκ, h_adj⟩ := h
    refine ⟨κ, by simpa only [Fintype.card_fin] using! hκ, fun ϑ x y ↦ ?_⟩
    simpa only [triangleLift, h_upperIndex i n, h_lowerIndex i n] using!
      h_adj ϑ (datum ϑ (Ψ₀ ϑ) n) x (adjoint ϑ i (n + 1) x)
        (fun v ↦ by
          simpa only [triangleLift, h_upperIndex i n] using! h_horizontalAdjoint i (n + 1) hi ϑ x v) y

end

end New.Data

end
