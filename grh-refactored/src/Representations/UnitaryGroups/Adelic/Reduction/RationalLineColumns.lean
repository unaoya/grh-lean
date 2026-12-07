module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Rational columns in a unitary space with an added line

The last column determines the coset by the unitary group fixing the added line.
Deep principal level separates these columns in the archimedean metric.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups

@[expose] public section

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

/-- The embedding `h ↦ h ⊕ 1` of the unitary group of signs `s` in that of signs `s ⊕ 1`. Its
image fixes the last basis vector. -/
noncomputable def UnitaryGroups.G.inlLine (E : Type) {n : Type} (s : n → ℤˣ) [Field E] [CMType E]
    [Fintype n] [DecidableEq n] : G E s →* G E (s ⊕ᵥ (1 : Unit → ℤˣ)) :=
  sum.comp (.inl (G E s) (G E 1))

/-- The infinite component of the embedding is the block diagonal matrix with last entry 1. -/
lemma UnitaryGroups.G.inlLine_fst {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (h : G E s) :
    (inlLine E s h).1 = inl s 1 ∘ h.1 := rfl

/-- The block matrix `h ⊕ 1` has principal level `a` if and only if `h` has. -/
lemma UnitaryGroups.G.inlLine_snd_mem_principalLevel_iff {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (h : G E s) :
    (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a := by
  have zero_dvd (c : 𝔸f E) : ∃ y ∈ Ô E, 0 = c * y := ⟨0, by simp⟩
  simp [principalLevel, mem_stdLevel, ← adeleMatrix_snd, inlLine, zero_dvd, Subgroup.copy,
    Matrix.one_apply]

/-- The adelic coordinates of the rational vector `y` at the reference point of `V ⊕ ⟨1⟩` are
the last column of `γ`. The added line is the standard line `signedSpace E 1`. -/
def UnitaryGroups.Space.IsLastColumn {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : n ⊕ Unit → E) : Prop :=
  (V.sum (signedSpace (n := Unit) E 1)).vecAtPoint y =
    γ.adeleMatrix *ᵥ Pi.single (.inr ()) 1

/-- The last column at a translated point. The right factor `k ⊕ 1` fixes the final basis vector,
while the inverse of `u` changes the coordinates. -/
lemma UnitaryGroups.Space.IsLastColumn.vecAtPoint_move {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (h : V.IsLastColumn γ y)
    (k : G E s) (u : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ((V.sum (signedSpace (n := Unit) E 1)).move u).vecAtPoint y =
      (u⁻¹ * γ * inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1 := by
  have h_matrix : (inlLine E s k).adeleMatrix = fromBlocks k.adeleMatrix 0 0 1 :=
    (adeleMatrix_sum _).trans (by simp)
  have h_fixed : (inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
      Pi.single (.inr ()) 1 := by
    rw [h_matrix, Matrix.mulVec_single_one]
    funext i
    cases i <;> simp [Matrix.col]
  have h_reference : (V.sum (signedSpace (n := Unit) E 1)).vecAtPoint y =
      γ.adeleMatrix *ᵥ Pi.single (.inr ()) 1 := h
  calc
    _ = (u⁻¹).adeleMatrix *ᵥ (γ.adeleMatrix *ᵥ Pi.single (.inr ()) 1) := by
      rw [Space.vecAtPoint_move, h_reference]
    _ = (u⁻¹).adeleMatrix *ᵥ (γ.adeleMatrix *ᵥ
        ((inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1)) :=
      congrArg (fun z ↦ (u⁻¹).adeleMatrix *ᵥ (γ.adeleMatrix *ᵥ z)) h_fixed.symm
    _ = _ := by simp only [mulVec_mulVec, adeleMatrix_mul, Matrix.mul_assoc]

/-- Take the last column of the inverse image under the rational point embedding. -/
noncomputable def UnitaryGroups.Space.rationalLineLastColumn {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : (V.sum (signedSpace (n := Unit) E 1)).Γ) : n ⊕ Unit → E :=
  let Z := V.sum (signedSpace (n := Unit) E 1)
  ((MonoidHom.ofInjective Z.ratEmbed_injective).symm γ).val.val.col (.inr ())

/-- The computed column agrees with the adelic coordinates at every point. -/
lemma UnitaryGroups.Space.rationalLineLastColumn_spec {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : (V.sum (signedSpace (n := Unit) E 1)).Γ) :
    V.IsLastColumn γ (V.rationalLineLastColumn γ) := by
  let Z := V.sum (signedSpace (n := Unit) E 1)
  let g := (MonoidHom.ofInjective Z.ratEmbed_injective).symm γ
  have hg : Z.ratEmbed g = (γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) :=
    MonoidHom.apply_ofInjective_symm Z.ratEmbed_injective γ
  have h_last : V.rationalLineLastColumn γ = g.val.val *ᵥ (0 ⊕ᵥ 1) := by
    have h_basis : ((0 : n → E) ⊕ᵥ (1 : Unit → E)) = Pi.single (.inr ()) 1 := by
      funext i
      cases i <;> simp
    rw [h_basis, Matrix.mulVec_single_one]
    rfl
  have h_basis : (V.sum (signedSpace (n := Unit) E 1)).vecAtPoint ((0 : n → E) ⊕ᵥ 1) =
      Pi.single (.inr ()) 1 := by
    rw [sum_vecAtPoint]
    simp [funext_iff, Space.vecAtPoint, signedSpace]
  rw [IsLastColumn, h_last, ← ratEmbed_mulVec_vecAtPoint, h_basis, hg]

/-- If `γ` and `γ'` have the same last column `y` (`V.IsLastColumn`), then `γ⁻¹ * γ'` lies in the
image of `inlLine E s`. -/
lemma UnitaryGroups.Space.IsLastColumn.inv_mul_mem_range {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hγ : V.IsLastColumn γ y)
    (hγ' : V.IsLastColumn γ' y) : γ⁻¹ * γ' ∈ (inlLine E s).range := by
  -- both send the last basis vector to the coordinates of `y`
  have fixes : (γ⁻¹ * γ').adeleMatrix *ᵥ Pi.single (.inr ()) 1 = Pi.single (.inr ()) 1 := by
    have h_col : (γ⁻¹ * γ' * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
        (γ⁻¹ * γ * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 :=
      (hγ'.vecAtPoint_move 1 γ).symm.trans (hγ.vecAtPoint_move 1 γ)
    simpa [-mulVec_single] using h_col
  obtain ⟨g, hg⟩ : ∃ g, U.sum stdForm_sum (g, 1) = G.toUnitary (γ⁻¹ * γ') := by
    refine (mem_range_sum_left stdForm_sum (by simp)).2 ?_
    simpa [adeleMatrix, ← ext_iff, funext_iff, Unique.forall_iff] using fixes
  refine ⟨G.toUnitary.symm g, G.toUnitary.injective ?_⟩
  rw [← hg]
  -- both elements have the block matrix `diag(g, 1)`
  have h_blocks : (G.toUnitary (inlLine E s (G.toUnitary.symm g))).val.val =
      fromBlocks (G.toUnitary.symm g).adeleMatrix 0 0 1 :=
    (adeleMatrix_sum _).trans (by simp)
  exact Subtype.ext (Units.ext h_blocks)

/-- Separation of last columns, for `E` with a primitive root of unity of order `5040`. Let
`y ≠ y'` be the last columns of `γ` and `γ'`, and let `(x ⊕ 1)⁻¹ γ (k ⊕ 1)` and
`(x ⊕ 1)⁻¹ γ' (k' ⊕ 1)` have finite part of level `a ≠ 0`. If `|a| ≥ R ≥ 0` at all infinite
places, the distance of `y` and `y'` at the point `x ⊕ 1` is at least `R` times the first minimum
of `V` at `x`: the least length of a nonzero lattice vector there, cut off at `1`. -/
lemma UnitaryGroups.Space.IsLastColumn.le_norm_archCoords_sub {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y y' : n ⊕ Unit → E}
    (hγ : V.IsLastColumn γ y) (hγ' : V.IsLastColumn γ' y') (h_ne : y ≠ y')
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) {x k k' : G E s}
    (hk : ((inlLine E s x)⁻¹ * γ * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a)
    (hk' : ((inlLine E s x)⁻¹ * γ' * inlLine E s k').2 ∈ principalLevel (n ⊕ Unit) a) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖) :
    R * (V.move x).firstMinimum ≤
      ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords (y - y')‖ := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  let w := a.val⁻¹ • (y - y')
  have hw : a.val • w = y - y' := smul_inv_smul₀ (a.ext.mt ha) _
  have w_ne : w ≠ 0 := fun h_zero ↦ h_ne (sub_eq_zero.1 (by simp [← hw, h_zero]))
  -- both columns are congruent to the last basis vector mod `a`, so `w` is a lattice vector
  have w_mem : w ∈ Zx.baseLattice := by
    intro i
    obtain ⟨t, t_mem, ht⟩ := hk.2 i (.inr ())
    obtain ⟨t', t'_mem, ht'⟩ := hk'.2 i (.inr ())
    convert sub_mem t_mem t'_mem
    apply (isUnit_algebraMap_finAdele ha).mul_left_cancel
    have h_entry : (Zx.vecAtPoint (a.val • w) i).2 = (Zx.vecAtPoint (y - y') i).2 := by rw [hw]
    -- the left side is `a * (vecAtPoint w i)`, the right one the difference of the two entries
    have h_left : (Zx.vecAtPoint (a.val • w) i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (Zx.vecAtPoint w i).2 := by
      simp [↓map_smulₛₗ, IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers E) E (𝔸f E)]
    have h_right : (Zx.vecAtPoint (y - y') i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (t - t') := by
      simp [Zx, hγ.vecAtPoint_move k, hγ'.vecAtPoint_move k', mul_sub, ← ht, ← ht', -adeleMatrix_mul]
    exact h_left.symm.trans (h_entry.trans h_right)
  -- the definite summand `⟨1⟩` has no short vector, so it does not lower the first minimum
  have firstMinimum_le_sum : (V.move x).firstMinimum ≤ Zx.firstMinimum := by
    refine .trans (le_inf le_rfl ?_) Rows.inf_le_firstMinimum_sum
    exact firstMinimum_le_one.trans (one_le_firstMinimum fun _ _ ↦ rfl)
  -- a nonzero lattice vector has norm at least `firstMinimum`; `a` stretches it by at least `R`
  calc
    R * (V.move x).firstMinimum ≤ R * ‖Zx.archCoords w‖ := by
      grw [firstMinimum_le_sum, firstMinimum_le w_mem w_ne]
    _ ≤ ‖Zx.archCoords (a.val • w)‖ := by
      rw [← norm_smul_of_nonneg hR_nonneg, norm_eq, norm_eq]
      gcongr with p
      -- the coordinates at the place `p.1` are stretched by `|a|`, which is at least `R`
      simpa [archCoords, -algebraMap_smul, abs_of_nonneg hR_nonneg] using
        mul_le_mul_of_nonneg_right (hR_le p.1) (norm_nonneg _)
    _ = ‖Zx.archCoords (y - y')‖ := by rw [hw]

/-- If `y` is the last column of `1` in `V ⊕ ⟨1⟩` (`hy : V.IsLastColumn 1 y`), then in the space
moved to the point `x ⊕ 1` the length of `y` (the norm of `archCoords y`) is at most the number of
infinite places of `E`. -/
lemma UnitaryGroups.Space.IsLastColumn.norm_archCoords_one_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {y : n ⊕ Unit → E}
    (hy : V.IsLastColumn 1 y) (x : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      Core.numInfPlaces E := by
  have sqrt_le : √(Core.numInfPlaces E : ℝ) ≤ Core.numInfPlaces E := by
    simp [Real.sqrt_le_self_iff, NeZero.one_le]
  simpa [hy.vecAtPoint_move x, archCoords, -adeleMatrix_mul, sum_prod_type, norm_eq] using sqrt_le

/-- At the point `x ⊕ 1`, the last column of `γ` has length at most the number of infinite places
times the product of the local operator norms of `(x ⊕ 1)⁻¹ γ (k ⊕ 1)`, for every `k`. -/
lemma UnitaryGroups.Space.IsLastColumn.norm_archCoords_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hy : V.IsLastColumn γ y) (x k : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      (∏ w : NumberField.InfinitePlace E,
        ‖(((inlLine E s x)⁻¹ * γ * inlLine E s k).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) *
        Core.numInfPlaces E := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  set g := (inlLine E s x)⁻¹ * γ * inlLine E s k
  let y₀ := V.rationalLineLastColumn 1
  have hy₀ := V.rationalLineLastColumn_spec 1
  -- `g` maps the last column of `1` to that of `γ`
  have vec_eq : Zx.vecAtPoint y = (1 : ℕ) • g.adeleMatrix *ᵥ Zx.vecAtPoint y₀ := by
    rw [hy.vecAtPoint_move k, hy₀.vecAtPoint_move x, mulVec_mulVec]
    simp [g]
  have norm_le : ‖Zx.archCoords y‖ ≤
      (1 : ℕ) * (∏ w : NumberField.InfinitePlace E, ‖(g.1 w).val.val‖) * ‖Zx.archCoords y₀‖ :=
    (mem_and_norm_le_of_vecAtPoint y Zx y₀ g.adeleMatrix 1 (le_prod_opNorm g.1).2 vec_eq).2
  grw [norm_le, hy₀.norm_archCoords_one_le x, Nat.cast_one, one_mul]
