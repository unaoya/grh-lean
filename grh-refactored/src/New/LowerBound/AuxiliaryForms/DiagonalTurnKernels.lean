module

public import New.LowerBound.AuxiliaryForms.TurnPeriodTransfer

/-!
# The kernel identity for a diagonal turn

A turn on the diagonal replaces the node `(j, j)` of a path through the two grids by
`(j + 1, j + 1)`. A seesaw moves the period to the space `S = Ỹ^(j+1)_j = Y^(j+1)_j` common to both
paths, where the line contributes a theta kernel. There the line is reversed and the two maps are
exchanged, and a second seesaw moves the period on. This proves the period identity for that one turn.

## Main definitions and results

* `New.Data.columnPeriod`, `New.Data.rowPeriod`: the integrals over the group of `S`.
* `ThetaLift.diagonalLinePeriod_proportional_of_columnPeriod`,
  `ThetaLift.rowPeriod_mem_span_of_diagonalLinePeriod`: the two seesaws.
* `Weil.lineFlipFactor_single_spec`: reversing the line.

Notions from other files:
* `D.gridSpace 0 false a b` is the space `Y^a_b` and `D.gridSpace 0 true a b` is `Ỹ^b_a`; their
  bases are indexed by `D.GridIndex`.
* `modKernel S T a b 𝔪 Ψ p` is the theta kernel of the pair `(S, T)` with characters `a`, `b` of
  `[U(1)]`, for a function `Ψ` on matrices modulo `𝔪` and a polynomial `p`. On a space of rank `k`
  the character `a` gives the splitting character `ClassField.AutChar.spaceChar`, the base change of `a`
  times `υ ^ (-k)`.
* `D.GridForm false a b` holds the conjugate forms on `Y^a_b`, and `D.GridForm true a b` the forms
  on `Ỹ^b_a`. In sums over tuples of matrices, one for each edge, the letter `S` names the tuple.
* `ThetaLift.GridPeriodProportionalTo gridPeriod Γ Ψ Ξ`, written `Ψ ∝ Ξ`: the periods of `Ψ` on the path `Γ` are multiples of `Ξ`
  by numbers that depend neither on the twist nor on the forms.
* `ThetaLift.TransfersGridPeriods · · · Γ' Γ k c F`: path data `Ψ'` on `Γ'` give path data `Ψ` on `Γ`, with the bound for
  the number of roots of unity in a value multiplied by `k`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
* `ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c f`: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²`, with `Q` the modulus of the twist `ϑ`
  and with `C`, `k` independent of `ϑ`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace New.Exchange
end New.Exchange

@[expose] public section

open Exchange

noncomputable section

namespace UnitaryGroups.Space

open MeasureTheory Finset

/-- A finite linear relation between moderate weights with the same comparison map gives
the corresponding relation between their periods. -/
lemma periodPairing_eq_mul_sum {E n m I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype I]
    {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {W : Space E m t}
    {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E t → ℂ}
    (hk : IsConjKernelPair k) (w : V.ModerateWeight W) (u : I → V.ModerateWeight W)
    (h_compare : ∀ i, (u i).comparisonMap = w.comparisonMap)
    (a : I → ℂ) {c : ℂ} (h_weight : ∀ g, w.weightFn g = c * ∑ i, a i * (u i).weightFn g)
    (z : GInf E t) (f : V.Form (k d)) (y : W.Form κ) :
    periodPairing hk w z f y = c * ∑ i, a i * periodPairing hk (u i) z f y := by
  let F (i : I) (g : G E s) :=
    (u i).weightFn g * (f g * y (w.comparisonMap g * (z, 1)))
  have h_int (i : I) : Integrable (F i) V.quotMeasure := by
    simpa only [F, h_compare i, mul_assoc] using integrable_moderate_mul_forms hk (u i) f y
  have h_swap : ∫ g, ∑ i, a i * F i g ∂V.quotMeasure =
      ∑ i, a i * ∫ g, F i g ∂V.quotMeasure := by
    simp [integral_finsetSum _ fun i _ ↦ (h_int i).const_mul _, integral_const_mul]
  simp only [periodPairing, LinearMap.mk₂_apply, h_weight, h_compare, sum_mul, mul_assoc,
    integral_const_mul]
  exact congrArg (c * ·) h_swap

end UnitaryGroups.Space

namespace UnitaryGroups

open Function Space

variable {E I J : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {s : I → ℤˣ} {t : J → ℤˣ}

/-- The inverse of relabelling the coordinates of an adelic unitary group, as a continuous map. -/
def G.continuousReindexInv (e : I ≃ J) (h : s ∘ e.symm = t) :
    C(G E t, G E s) where
  toFun := (G.reindex e h).symm
  continuous_toFun := by
    apply G.continuous_iff.2
    have h_matrix (g : G E t) :
        ((G.reindex e h).symm g).adeleMatrix = g.adeleMatrix.submatrix e e := by
      let f : G E s ≃* G E t := G.reindex e h
      have h_relabelled : g.adeleMatrix = (f.symm g).adeleMatrix.submatrix e.symm e.symm :=
        (congrArg (fun k : G E t ↦ k.adeleMatrix) (f.apply_symm_apply g)).symm.trans
          (G.adeleMatrix_reindex (E := E) e h (f.symm g))
      funext i j
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
        (congr_fun (congr_fun h_relabelled (e i)) (e j)).symm
    simp only [h_matrix]
    fun_prop

/-- Relabelling is inverse to the reverse relabelling on the adelic group. -/
lemma G.reindex_continuousReindexInv (e : I ≃ J) (h : s ∘ e.symm = t) (g : G E t) :
    G.reindex e h (G.continuousReindexInv e h g) = g :=
  (G.reindex e h).apply_symm_apply g

/-- Relabelling a space and its adelic point preserves height. -/
lemma Space.height_continuousReindexInv (V : Space E I s) (W : Space E J t)
    (e : I ≃ J) (h : s ∘ e.symm = t) (hW : W = V.reindex e h) (g : G E t) :
    V.height (G.continuousReindexInv e h g) = W.height g := by
  rw [hW, ← Space.height_reindex (S := V) e h, G.reindex_continuousReindexInv]

/-- Pull back a moderate function by a continuous map that preserves height. -/
def Space.ModerateWeight.ofHeightPreservingMap (V : Space E I s) (W : Space E J t)
    (f : C(G E t, G E s)) (h_height : ∀ g, V.height (f g) = W.height g)
    (θ : C(G E s, ℂ)) (hθ : V.IsModerate θ) : ModerateWeight W V where
  weightFn := θ.comp f
  comparisonMap := f
  isModerate := by
    obtain ⟨C, N, h_bound⟩ := hθ
    exact ⟨C, N, fun g ↦ by simpa [h_height] using h_bound (f g)⟩
  height_le := ⟨1, by simp [h_height]⟩

end UnitaryGroups

namespace Weil

open Function Matrix Space

section

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {s : I → ℤˣ} {t : J → ℤˣ} {u : K → ℤˣ}

/-- Fix the left point in a theta kernel of a residue point mass, and pull back along the
inverse of a relabelling of the right space. -/
def modKernelWeightAtLeft (V : Space E I s) (W : Space E J t) (L : Space E K u)
    (e : I ≃ J) (he : s ∘ e.symm = t) (hW : W = V.reindex e he)
    (a b : AutChar E) (𝔪 : Modulus E) (k : UnitaryGroups.G E u)
    (X : Matrix I K 𝔪.ResidueRing) (p : MvPolynomial (NumberField.InfinitePlace E × I × K) ℂ) :
    ModerateWeight W V :=
  Space.ModerateWeight.ofHeightPreservingMap V W (G.continuousReindexInv e he)
    (Space.height_continuousReindexInv V W e he hW)
    ⟨modKernel L V a b 𝔪 (Pi.single X 1) p k, by fun_prop [modKernel]⟩
    ((pairThetaKer L V a b).swap.isModerate ..)

/-- Fix the right point in a theta kernel of a residue point mass, and pull back along the
inverse of a relabelling of the left space. -/
def modKernelWeightAtRight (V : Space E I s) (W : Space E J t) (L : Space E K u)
    (e : I ≃ J) (he : s ∘ e.symm = t) (hW : W = V.reindex e he)
    (a b : AutChar E) (𝔪 : Modulus E) (k : UnitaryGroups.G E u)
    (X : Matrix K I 𝔪.ResidueRing) (p : MvPolynomial (NumberField.InfinitePlace E × K × I) ℂ) :
    ModerateWeight W V :=
  Space.ModerateWeight.ofHeightPreservingMap V W (G.continuousReindexInv e he)
    (Space.height_continuousReindexInv V W e he hW)
    ⟨fun g ↦ modKernel V L a b 𝔪 (Pi.single X 1) p g k, by fun_prop [modKernel]⟩
    ((pairThetaKer V L a b).isModerate ..)

end

/-- The point mass factors through two coordinates whose joint value determines the index. -/
private lemma single_apply_eq_mul_of_eq_iff {X Y Z : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] {x x' : X} {y y' : Y} {z z' : Z}
    (h : x = x' ↔ y = y' ∧ z = z') :
    (Pi.single x' (1 : ℂ) : X → ℂ) x =
      (Pi.single y' (1 : ℂ) : Y → ℂ) y * (Pi.single z' (1 : ℂ) : Z → ℂ) z := by
  simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, h]

section

variable {E I I' J J' K : Type} [Field E] [CMType E] [WeilData E]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J'] [Fintype K] [DecidableEq K]
  {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ} {u : K → ℤˣ}

/-- For a relabelled orthogonal sum on the left, the kernel of a residue point mass factors
along the two column blocks. -/
lemma modKernelWeightAtLeft_mul_of_sum (S : Space E I s) (S' : Space E I' s')
    (T : Space E J t) (T' : Space E J' t') (L : Space E K u)
    (e : I ⊕ K ≃ I') (he : Sum.elim s u ∘ e.symm = s') (hS' : S' = (S.sum L).reindex e he)
    (f : J ≃ J') (hf : t ∘ f.symm = t') (hT' : T' = T.reindex f hf)
    (a a' b : AutChar E) (𝔪 : Modulus E) (X : Matrix J' I' 𝔪.ResidueRing)
    (A : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ)
    (B : MvPolynomial (NumberField.InfinitePlace E × J × K) ℂ)
    (h : G E s) (k : G E u) (g : G E t') :
    modKernel S' T' (a * a') b 𝔪 (Pi.single X 1)
        (renameRowsCols f (e ∘ .inl) A * renameRowsCols f (e ∘ .inr) B)
        (G.reindex e he (G.sum (h, k))) g =
      (modKernelWeightAtLeft T T' L f hf hT' a' b 𝔪 k (X.submatrix f e).toCols₂ B).weightFn g *
        modKernel S T a b 𝔪 (Pi.single (X.submatrix f e).toCols₁ 1) A h (G.continuousReindexInv f hf g) := by
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix f e).toCols₁ 1 : _ → ℂ) (Y.submatrix f e).toCols₁ *
        (Pi.single (X.submatrix f e).toCols₂ 1 : _ → ℂ) (Y.submatrix f e).toCols₂ := by
    ext Y
    have h_inj : (Y.submatrix f e = X.submatrix f e) ↔ Y = X :=
      (Matrix.reindex f.symm e.symm).injective.eq_iff
    apply single_apply_eq_mul_of_eq_iff
    simp only [← fromCols_ext_iff, fromCols_toCols, h_inj]
  have h_poly : renameRowsCols f (e ∘ .inl) A * renameRowsCols f (e ∘ .inr) B =
      renameRowsCols f e (renameRowsCols id .inl A * renameRowsCols id .inr B) := by
    simp [Prod.map_comp_map]
  simp only [modKernelWeightAtLeft, Space.ModerateWeight.ofHeightPreservingMap, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rw [eq_comm, mul_comm, ← modKernel_sum_left, ← modKernel_reindex e he f hf,
    G.reindex_continuousReindexInv (E := E) f hf g, h_datum, h_poly, hS', hT']

/-- For a relabelled orthogonal sum on the right, the kernel of a residue point mass factors
along the two row blocks. -/
lemma modKernelWeightAtRight_mul_of_sum (S : Space E I s) (S' : Space E I' s')
    (T : Space E J t) (T' : Space E J' t') (L : Space E K u)
    (e : I ≃ I') (he : s ∘ e.symm = s') (hS' : S' = S.reindex e he)
    (f : J ⊕ K ≃ J') (hf : Sum.elim t u ∘ f.symm = t') (hT' : T' = (T.sum L).reindex f hf)
    (a b b' : AutChar E) (𝔪 : Modulus E) (X : Matrix J' I' 𝔪.ResidueRing)
    (A : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ)
    (B : MvPolynomial (NumberField.InfinitePlace E × K × I) ℂ)
    (g : G E s') (h : G E t) (k : G E u) :
    (modKernelWeightAtRight S S' L e he hS' a b' 𝔪 k (X.submatrix f e).toRows₂ B).weightFn g *
        modKernel S T a b 𝔪 (Pi.single (X.submatrix f e).toRows₁ 1) A (G.continuousReindexInv e he g) h =
      modKernel S' T' a (b * b') 𝔪 (Pi.single X 1)
        (renameRowsCols f e (renameRowsCols .inl id A * renameRowsCols .inr id B)) g
        (G.reindex f hf (G.sum (h, k))) := by
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix f e).toRows₁ 1 : _ → ℂ) (Y.submatrix f e).toRows₁ *
        (Pi.single (X.submatrix f e).toRows₂ 1 : _ → ℂ) (Y.submatrix f e).toRows₂ := by
    ext Y
    have h_inj : (Y.submatrix f e = X.submatrix f e) ↔ Y = X :=
      (Matrix.reindex f.symm e.symm).injective.eq_iff
    apply single_apply_eq_mul_of_eq_iff
    simp only [← fromRows_ext_iff, fromRows_toRows, h_inj]
  simp only [modKernelWeightAtRight, Space.ModerateWeight.ofHeightPreservingMap, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rw [mul_comm, ← modKernel_sum_right, ← modKernel_reindex e he f hf,
    G.reindex_continuousReindexInv (E := E) e he g, h_datum, hS', hT']

end

end Weil

open Function Matrix Submodule in
/-- Products of polynomials in the two column blocks span the polynomials
on the relabelled matrix space. -/
lemma MatrixAlgebra.top_le_of_column_products
    {I I' J J' K Φ : Type} (e : I ⊕ K ≃ I') (f : J ≃ J')
    (W : Submodule ℂ (MvPolynomial (Φ × J' × I') ℂ))
    (h_products : ∀ (A : MvPolynomial (Φ × J × I) ℂ) (C : MvPolynomial (Φ × J × K) ℂ),
      renameRowsCols f (e ∘ Sum.inl) A *
        renameRowsCols f (e ∘ Sum.inr) C ∈ W) :
    ⊤ ≤ W := by
  have h_cover : ∀ i : Φ × J' × I',
      i ∈ Set.range (Prod.map id (Prod.map f (e ∘ Sum.inl))) ∪
        Set.range (Prod.map id (Prod.map f (e ∘ Sum.inr))) := by
    rintro ⟨τ, b, c⟩
    obtain ⟨b, rfl⟩ := f.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    rcases c with c | c
    · exact Or.inl ⟨(τ, b, c), rfl⟩
    · exact Or.inr ⟨(τ, b, c), rfl⟩
  intro p _
  refine mul_le.2 ?_ (mem_rename_range_mul _ _ h_cover p)
  rintro _ ⟨A, rfl⟩ _ ⟨C, rfl⟩
  exact h_products A C

namespace ThetaLift.GridCorner

open Fintype Finset Matrix

/-- The corner at a diagonal square. The lower and upper extensions each add one line, and the
second preserved node is relabelled using the supplied matching. -/
abbrev atDiagonal {ι : GridNode → Type}
    (matching : ∀ j, ι (false, j + 1, j) ≃ ι (true, j, j + 1))
    (diagonal : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j)) (j : ℕ) :
    GridCorner ι (ι (false, j + 1, j)) Unit where
  low := (false, j, j)
  lowExt := (true, j, j)
  fst := (false, j, j + 1)
  snd := (true, j, j + 1)
  high := (false, j + 1, j + 1)
  highExt := (true, j + 1, j + 1)
  sndEquiv := matching j
  lowEquiv := diagonal j
  highEquiv := diagonal (j + 1)

/-- The matching character on a diagonal corner is the inverse product of its edge characters. -/
lemma matchingCharacter_atDiagonal
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i)) (j : ℕ)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ) :
    let χ := gridEdgeResidueCharacter M tame
    (GridCorner.atDiagonal matching diagonal j).matchingCharacter χ =
      (χ (columnEdge false j j) * χ (rowEdge false j j))⁻¹ := by
  simp [GridCorner.matchingCharacter, gridEdgeResidueCharacter, IsGridVerticalEdge]

/-- The two halves of the diagonal path avoid the replaced nodes. At the lower diagonal points
the group action can be updated by an arbitrary matrix and its extension by one. -/
lemma isTurn_atDiagonal {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m j : ℕ} (hj : j < m)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ z, Subgroup (GL (ι (z, 0, m)) M.ResidueRing))
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i))
    (q : Bool → GridPath 0 m j (j + 1)) :
    (atDiagonal matching diagonal j).IsTurn
      (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      (gridEdgeResidueCharacter M tame) ((q false).edges false ∪ (q true).edges true) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem := by
    rintro ⟨u, v⟩ he
    dsimp only [atDiagonal]
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  vertical := by simp [IsGridVerticalEdge]
  edgeChar_fst := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  edgeChar_snd := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  apply_highExt _ := fun ⟨_, h_diag⟩ ↦ h_diag (j + 1)
  updateLow_spec g hg k := by
    obtain ⟨h_end, h_diag⟩ := hg
    dsimp only [atDiagonal, GridCorner.updateLow]
    refine ⟨⟨fun z ↦ ?_, fun i ↦ ?_⟩, by simp, by simp, fun p hp hp' ↦ ?_⟩
    · have h_ne (b : Bool) : (z, 0, m) ≠ (b, j, j) := by grind
      rw [Function.update_of_ne (h_ne false), Function.update_of_ne (h_ne true)]
      exact h_end z
    · obtain rfl | ha := eq_or_ne i j
      · simp
      · simpa [ha] using h_diag i
    · rw [Function.update_of_ne hp, Function.update_of_ne hp']

/-- A diagonal turn preserves the matching condition and grows the root count
by at most the vector count at a bound for the middle rank. -/
lemma isGridPathDatum_turned_atDiagonal
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m j bound N : ℕ} (hj : j < m)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ z, Subgroup (GL (ι (z, 0, m)) M.ResidueRing))
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i))
    (q : Bool → GridPath 0 m j (j + 1))
    (σ : ι (false, j, j) ⊕ ι (false, j + 1, j + 1) ≃ ι (false, j, j + 1) ⊕ ι (false, j + 1, j))
    (ψ : AddChar M.ResidueRing ℂ) (h_rank : Fintype.card (ι (false, j + 1, j)) ≤ bound)
    {Ψ' : GridEdgeTuple M.ResidueRing ι → ℂ}
    (h_datum : IsGridPathDatum (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      (gridEdgeResidueCharacter M tame) N (TwoGridPath.downPath q).edges Ψ') :
    let corner := GridCorner.atDiagonal matching diagonal j
    let χ := gridEdgeResidueCharacter M tame
    let Ψ := corner.turned (corner.matchingCharacter χ) σ ψ Ψ'
    IsGridPathDatum (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      χ (vectorCountBound M.ResidueRing bound * N) (TwoGridPath.rightPath q).edges Ψ ∧
      ∀ S v', AreMatched ⊤ σ (corner.matchingCharacter χ)
        (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v') := by
  dsimp only
  simp only [TwoGridPath.edges_downPath, TwoGridPath.edges_rightPath] at h_datum ⊢
  have h_turn := isTurn_atDiagonal hj M tame level matching diagonal q
  obtain ⟨h_data, h_match⟩ := h_turn.isGridPathDatum_turned_atModulus M h_datum σ ψ
  exact ⟨h_data.mono (Nat.mul_le_mul_right _
    (card_column_le_vectorCountBound (R := M.ResidueRing) (I := ι (false, j + 1, j)) h_rank)), h_match⟩

end ThetaLift.GridCorner

namespace ThetaLift.GridCorner.IsTurn

open Finset Function Matrix Space

/-- Fourier reversal of the line and the square law give the corresponding relation between
the sums of periods on the two paths. The two arriving forms depend only on the common edges. -/
lemma periodPairing_sum_eq_of_columnFourier_and_squareLaw
    {E n m R B T U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R] [Fintype R]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {corner : GridCorner ι B T} {G : Subgroup (GridNodeFamily R ι)}
    {χ : GridNode × GridNode → MulChar R ℂ} {edges : Finset (GridNode × GridNode)}
    (h_turn : corner.IsTurn G χ edges)
    {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {W : Space E m t}
    {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E t → ℂ}
    (hk : IsConjKernelPair k) (z : GInf E t)
    (column : Matrix B T R → V.ModerateWeight W)
    (row : Matrix T B R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (newMove : Matrix (ι corner.high) (ι corner.fst ⊕ B) R → U → W.Form κ)
    (oldMove : Matrix (ι corner.fst ⊕ B) (ι corner.low) R → U → W.Form κ)
    (h_left : DependsOn leftForm (↑edges : Set (GridNode × GridNode)))
    (h_right : DependsOn rightForm (↑edges : Set (GridNode × GridNode)))
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ} {ψ : AddChar R ℂ} {c C : ℂ}
    {σ : ι corner.low ⊕ ι corner.high ≃ ι corner.fst ⊕ B}
    (h_compare : ∀ v v', (row v').comparisonMap = (column v).comparisonMap)
    (h_line : ∀ v g, (column v).weightFn g =
      c * ∑ v', ψ (v' * v).trace * (row v').weightFn g)
    (h_law : ∀ (f : U) (l : W.Form κ →ₗ[ℂ] ℂ),
      SquareLaw (corner.matchingCharacter χ) σ C
        (fun X ↦ l (newMove X f)) (fun Y ↦ l (oldMove Y f)))
    (h_match : ∀ S v', AreMatched ⊤ σ (corner.matchingCharacter χ)
      (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v')) :
    ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges), Ψ' S *
      periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
        (oldMove (corner.oldMatrix S) (leftForm S)) =
    c * (C * ∑ S ∈ gridTuplesOn R ι (corner.newEdges edges), Ψ S *
      periodPairing hk (row (corner.newRow S)) z (rightForm S)
        (newMove (corner.newMatrix S) (leftForm S))) := by
  let f (S : GridEdgeTuple R ι) (v' : Matrix T B R) : U × (W.Form κ →ₗ[ℂ] ℂ) :=
    (leftForm S, periodPairing hk (row v') z (rightForm S))
  let L (i : U × (W.Form κ →ₗ[ℂ] ℂ)) X := i.2 (newMove X i.1)
  let L' (i : U × (W.Form κ →ₗ[ℂ] ℂ)) Y := i.2 (oldMove Y i.1)
  have h_dep : DependsOn f (↑edges : Set (GridNode × GridNode)) := by
    intro S S' h
    simp only [f, h_left h, h_right h]
  calc
    _ = c * ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges), Ψ' S *
        ∑ v', ψ (v' * corner.oldColumn S).trace * L' (f S v') (corner.oldMatrix S) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [periodPairing_eq_mul_sum hk (column (corner.oldColumn S)) row
        (h_compare _) (fun v' ↦ ψ (v' * corner.oldColumn S).trace)
        (h_line _) z (rightForm S) (oldMove (corner.oldMatrix S) (leftForm S)),
        mul_left_comm]
    _ = _ := congrArg (c * ·)
      (h_turn.sum_eq_of_squareLaw h_match (fun i ↦ h_law i.1 i.2) h_dep)

/-- At a diagonal turn, the arriving forms depend only on the two common path halves. -/
lemma periodPairing_sum_eq_of_diagonal_paths
    {E R : Type} [Field E] [CMType E] [WeilData E] [CommRing R] [Fintype R]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ} {m j : ℕ}
    {matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1)}
    {diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i)}
    {G : Subgroup (GridNodeFamily R ι)} {χ : GridNode × GridNode → MulChar R ℂ}
    (q : Bool → GridPath 0 m j (j + 1))
    (h_turn : (GridCorner.atDiagonal matching diagonal j).IsTurn G χ
      ((q false).edges false ∪ (q true).edges true))
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, Bool → GInf E (sign z i j) → ℂ)
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V z i (j + 1)).Form (κ z i (j + 1) true) →ₗ[ℂ] (V z i j).Form (κ z i j true))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V z i j).Form (κ z i j true) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j true))
    (hk : IsConjKernelPair (κ true j (j + 1))) (z : GInf E (sign false (j + 1) j))
    (column : Matrix (ι (false, j + 1, j)) Unit R →
      (V true j (j + 1)).ModerateWeight (V false (j + 1) j))
    (row : Matrix Unit (ι (false, j + 1, j)) R →
      (V true j (j + 1)).ModerateWeight (V false (j + 1) j))
    (y : (V false 0 m).Form (κ false 0 m true)) (φ : (V true 0 m).Form (κ true 0 m true))
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ} {ψ : AddChar R ℂ} {c C : ℂ}
    {σ : ι (false, j, j) ⊕ ι (false, j + 1, j + 1) ≃
      ι (false, j, j + 1) ⊕ ι (false, j + 1, j)}
    (h_compare : ∀ v v', (row v').comparisonMap = (column v).comparisonMap)
    (h_line : ∀ v g, (column v).weightFn g =
      c * ∑ v', ψ (v' * v).trace * (row v').weightFn g)
    (h_law : ∀ (f : (V false j (j + 1)).Form (κ false j (j + 1) true))
      (l : (V false (j + 1) j).Form (κ false (j + 1) j true) →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ) σ C
        (fun X : Matrix (ι (false, j + 1, j + 1)) (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) R ↦
          l (down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f)))
        (fun Y : Matrix (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) (ι (false, j, j)) R ↦
          l (right false j j Y.toRows₂ (down false j j Y.toRows₁ f))))
    (h_match : ∀ S v', AreMatched ⊤ σ ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ)
      (fun X ↦ Ψ ((GridCorner.atDiagonal matching diagonal j).newTuple S X v'))
      ((GridCorner.atDiagonal matching diagonal j).columnFourier ψ Ψ' S v')) :
    let corner := GridCorner.atDiagonal matching diagonal j
    let leftForm S := (q false).formMap S false (V false) (κ false · · true) (down false) (right false) y
    let rightForm S := (q true).formMap S true (V true) (κ true · · true) (down true) (right true) φ
    (∑ S ∈ gridTuplesOn R ι (TwoGridPath.downPath q).edges, Ψ' S *
      periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
        (right false j j (corner.oldMatrix S).toRows₂
          (down false j j (corner.oldMatrix S).toRows₁ (leftForm S)))) =
    c * (C * ∑ S ∈ gridTuplesOn R ι (TwoGridPath.rightPath q).edges, Ψ S *
      periodPairing hk (row (corner.newRow S)) z (rightForm S)
        (down false (j + 1) j (corner.newMatrix S).toCols₂
          (right false j (j + 1) (corner.newMatrix S).toCols₁ (leftForm S)))) := by
  intro corner leftForm rightForm
  have h_dep (b : Bool) :
      DependsOn
        (fun S ↦ (q b).formMap S b (V b) (κ b · · true) (down b) (right b))
        ↑((q false).edges false ∪ (q true).edges true) := by
    intro S S' h
    exact (q b).formMap_congr b (V b) (κ b · · true) (down b) (right b)
      fun e he ↦ h e (by cases b <;> simp [he])
  rw [TwoGridPath.edges_downPath, TwoGridPath.edges_rightPath]
  exact h_turn.periodPairing_sum_eq_of_columnFourier_and_squareLaw (d := true)
    hk z column row leftForm rightForm
    (fun X f ↦ down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f))
    (fun Y f ↦ right false j j Y.toRows₂ (down false j j Y.toRows₁ f))
    (fun _ _ h ↦ congrArg (fun a ↦ a y) (h_dep false h))
    (fun _ _ h ↦ congrArg (fun a ↦ a φ) (h_dep true h))
    h_compare h_line h_law h_match

end ThetaLift.GridCorner.IsTurn

/-- An extra rank at an odd node contributes the splitting character on a vertical edge. -/
lemma ThetaLift.gridLiftChar_succ_of_odd_rank
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j rank : ℕ) (hr : Odd rank) :
    gridLiftChar base levelChar gap ϑ vertical j (rank + 1) =
      gridLiftChar base levelChar gap ϑ vertical j rank *
        WeilData.upsilonU1 ^ vertical.toNat := by
  obtain ⟨u, hu⟩ := hr
  have h_exp : (rank + 1 + (!vertical).toNat) / 2 =
      (rank + (!vertical).toNat) / 2 + vertical.toNat := by
    cases vertical <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;> omega
  simp only [gridLiftChar, h_exp, pow_add, mul_assoc]

/-- Adding a line to an odd-rank space contributes the splitting character on a vertical edge. -/
lemma ThetaLift.gridLiftChar_card_sum_unit_of_odd
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    {n n' : Type} [Fintype n] [Fintype n']
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j : ℕ) (e : n ⊕ Unit ≃ n') (h_odd : Odd (Fintype.card n)) :
    gridLiftChar base levelChar gap ϑ vertical j (Fintype.card n') =
      gridLiftChar base levelChar gap ϑ vertical j (Fintype.card n) *
        WeilData.upsilonU1 ^ vertical.toNat := by
  have h_card := (Fintype.card_congr e).symm
  rw [Fintype.card_sum, Fintype.card_unit] at h_card
  rw [h_card]
  exact gridLiftChar_succ_of_odd_rank base levelChar gap ϑ vertical j _ h_odd

/-- The two seesaws turn a comparison of line periods into a transfer of path
periods. Dividing by the square-law scalar and multiplying by the line scalar
combines to division by their quotient. -/
lemma ThetaLift.TransfersGridPeriods.of_column_row_comparison
    {m : ℕ} {T X A : Type*} {F : T → Type*} {Point : TwoGridPath m → Type*}
    {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
    {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ}
    {twist : X → T} {Γ' Γ : TwoGridPath m} {k : T → ℕ}
    {c line : T → ℂˣ} (κ : ℂ) {transfer : ((θ : T) → F θ) → ((θ : T) → F θ)}
    (column row : ((θ : T) → F θ) → A → X → ℂ)
    (h_column : ∀ Ψ' Ξ, (∀ a, ∃ β : ℂ, ∀ x, column Ψ' a x = β * Ξ x) →
      GridPeriodProportionalTo period Γ' Ψ' Ξ)
    (h_row : ∀ Ψ Ξ, GridPeriodProportionalTo period Γ Ψ Ξ →
      ∀ a, ∃ β : ℂ, ∀ x, row Ψ a x = β * Ξ x)
    (h_turn : ∀ (N : T → ℕ) (Ψ' : (θ : T) → F θ), (∀ θ, admissible θ Γ' (N θ) (Ψ' θ)) →
      (∀ θ, admissible θ Γ (k θ * N θ) (transfer Ψ' θ)) ∧
      ∀ a x, column Ψ' a x = line (twist x) * (κ / c (twist x) * row (transfer Ψ') a x)) :
    TransfersGridPeriods admissible period twist Γ' Γ k (c / line) transfer := by
  intro N Ψ' hΨ'
  obtain ⟨h_admissible, h_compare⟩ := h_turn N Ψ' hΨ'
  refine ⟨h_admissible, fun Ξ hΞ ↦ h_column _ _ fun a ↦ ?_⟩
  obtain ⟨β, hβ⟩ := h_row _ _ hΞ a
  refine ⟨κ * β, fun x ↦ ?_⟩
  rw [h_compare, hβ]
  simp [Units.val_div_eq_div_val, field]

open Fintype Function Matrix Space Submodule in
/-- The row seesaw sends a proportional family of periods on the diagonal
to a row period on the same line. The odd rank determines the splitting character. -/
lemma ThetaLift.rowPeriod_mem_span_of_diagonalLinePeriod
    {E I I' J J' B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ}
    (V : Space E I s) (V' : Space E I' s') (S : Space E J t) (S' : Space E J' t')
    (line : Unit → ℤˣ)
    (e : I ≃ I') (he : s ∘ e.symm = s') (hV' : V' = V.reindex e he)
    (f : J ⊕ Unit ≃ J') (hf : Sum.elim t line ∘ f.symm = t')
    (hS' : S' = (S.sum (signedSpace E line)).reindex f hf) (h_odd : Odd (card J))
    {level : ℕ} (base levelChar : AutChar E) (gap j : ℕ) (twist : B → TameChar E level)
    (M : B → Modulus E) (q : B → Gf E Unit)
    {X : B → Type} (W : ∀ o, Finset (X o)) (u : ∀ o, X o → ℂ) (c : B → ℂ)
    (matrix : ∀ o, X o → Matrix J' I' (M o).ResidueRing)
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l : Bool → GInf E t → ℂ} {l' : Bool → GInf E t' → ℂ}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × J' × I') ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ}
    (y : ∀ o, X o → V'.Form (k' true)) (z : ∀ o, X o → S.Form (l true))
    (r : GInf E s) (p : MvPolynomial (NumberField.InfinitePlace E × Unit × I) ℂ) :
    let a (o : B) (n : Type) [Fintype n] :=
      gridLiftChar base levelChar gap (twist o) true j (card n)
    ∀ (h_edge : IsEdgeFamily a k' l' true Φ) (h_edge' : IsEdgeFamily a k l false Φ'),
      (∀ g : GInf E t', ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          diagonalLinePeriod h_edge'.isConjKernelPair_target line f hf hS' (q o) g (z o i)
            (modLift V' S' (a o) Φ (Pi.single (matrix o i) 1) (k' true) (l' true) (y o i)) =
          β * c o) →
      (fun o ↦ ∑ i ∈ W o, u o i *
        periodPairing h_edge.isConjKernelPair_source
          (Weil.modKernelWeightAtRight V V' (signedSpace E line) e he hV'
            (a o I) WeilData.upsilonU1 (M o) (1, q o)
            ((matrix o i).submatrix f e).toRows₂ p)
          r (y o i)
          (modTransposedLift V S (a o) Φ' (Pi.single ((matrix o i).submatrix f e).toRows₁ 1)
            (l true) (k true) (z o i))) ∈ ℂ ∙ c := by
  intro a h_edge h_edge' h_path
  refine mem_span_singleton.2 ?_
  refine (seesaw_periods B (T := S') (W := W) (u := u) h_edge h_edge' fun A _ ↦ subset_span ?_).imp
    fun _ hβ ↦ funext fun o ↦ (hβ o).symm
  refine ⟨renameRowsCols f e (renameRowsCols .inl id A * renameRowsCols .inr id p),
    fun o i ↦ Pi.single (matrix o i) 1,
    fun o _ ↦ {
      weightFn := 1
      comparisonMap := ⟨fun x ↦ G.reindex f hf (G.sum (x, 1, q o)), by fun_prop⟩
      isModerate := ⟨1, 0, by simp⟩
      height_le := ⟨_, fun _ ↦ hS' ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ },
    h_path, fun o i g h ↦ Eq.trans ?_ (one_mul _).symm⟩
  have h_char : a o J' = a o J * WeilData.upsilonU1 := by
    simpa only [a, Bool.toNat_true, pow_one] using
      gridLiftChar_card_sum_unit_of_odd base levelChar gap (twist o) true j f h_odd
  have h_subdiag : a o I' = a o I :=
    congrArg (gridLiftChar base levelChar gap (twist o) true j) (card_congr e.symm)
  simp only [h_char, h_subdiag]
  exact Weil.modKernelWeightAtRight_mul_of_sum V V' S S' (signedSpace E line) e he hV' f hf hS'
    (a o I) (a o J) WeilData.upsilonU1 (M o) (matrix o i) A p g h (1, q o)

open Fintype Function Matrix Space Submodule in
/-- The column seesaw sends proportional column periods to proportional
diagonal periods. The block products span the polynomials on the enlarged edge. -/
lemma ThetaLift.diagonalLinePeriod_proportional_of_columnPeriod
    {E I I' J J' B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ}
    (S : Space E I s) (S' : Space E I' s') (V : Space E J t) (V' : Space E J' t')
    (line : Unit → ℤˣ)
    (e : I ⊕ Unit ≃ I') (he : Sum.elim s line ∘ e.symm = s')
    (hS' : S' = (S.sum (signedSpace E line)).reindex e he) (h_odd : Odd (card I))
    (f : J ≃ J') (hf : t ∘ f.symm = t') (hV' : V' = V.reindex f hf)
    {level : ℕ} (base levelChar : AutChar E) (gap j : ℕ) (twist : B → TameChar E level)
    (M : B → Modulus E) (q : B → Gf E Unit)
    {X : B → Type} (W : ∀ o, Finset (X o)) (u : ∀ o, X o → ℂ) (c : B → ℂ)
    (matrix : ∀ o, X o → Matrix J' I' (M o).ResidueRing)
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l : Bool → GInf E t → ℂ} {l' : Bool → GInf E t' → ℂ}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × J' × I') ℂ}
    (y : ∀ o, X o → S.Form (k true)) (z : ∀ o, X o → V'.Form (l' true)) :
    let a (o : B) (n : Type) [Fintype n] :=
      gridLiftChar base levelChar gap (twist o) false j (card n)
    ∀ (h_edge : IsEdgeFamily a k l true Φ) (h_edge' : IsEdgeFamily a k' l' false Φ'),
      (∀ (r : GInf E t) (p : MvPolynomial (NumberField.InfinitePlace E × J × Unit) ℂ), ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          periodPairing h_edge'.isConjKernelPair_target
            (Weil.modKernelWeightAtLeft V V' (signedSpace E line) f hf hV'
              1 (a o J) (M o) (1, q o) ((matrix o i).submatrix f e).toCols₂ p)
            r (z o i)
            (modLift S V (a o) Φ (Pi.single ((matrix o i).submatrix f e).toCols₁ 1)
              (k true) (l true) (y o i)) =
          β * c o) →
      ∀ g : GInf E s', ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          diagonalLinePeriod h_edge.isConjKernelPair_source line e he hS' (q o) g (y o i)
            (modTransposedLift S' V' (a o) Φ' (Pi.single (matrix o i) 1)
              (l' true) (k' true) (z o i)) =
          β * c o := by
  intro a h_edge h_edge' h_column g
  refine seesaw_periods B (T := V) (𝔪 := M) (W := W) (u := u) (r := g)
    (y := y) (f := z) (Ψ' := fun o i ↦ Pi.single (matrix o i) 1)
    (N := fun o _ ↦ {
      weightFn := 1
      comparisonMap := ⟨fun x ↦ G.reindex e he (G.sum (x, 1, q o)), by fun_prop⟩
      isModerate := ⟨1, 0, by simp⟩
      height_le := ⟨_, fun _ ↦ hS' ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ })
    h_edge h_edge' (MatrixAlgebra.top_le_of_column_products e f _ fun A C ↦ ?_)
  refine subset_span ⟨A, fun o i ↦ Pi.single ((matrix o i).submatrix f e).toCols₁ 1,
    fun o i ↦ Weil.modKernelWeightAtLeft V V' (signedSpace E line) f hf hV'
      1 (a o J) (M o) (1, q o) ((matrix o i).submatrix f e).toCols₂ C,
    fun r ↦ h_column r C, fun o i h h' ↦ (one_mul _).trans ?_⟩
  have h_char : a o I' = a o I * 1 := by
    simpa only [a, Bool.toNat_false, pow_zero] using
      gridLiftChar_card_sum_unit_of_odd base levelChar gap (twist o) false j e h_odd
  have h_subdiag : a o J' = a o J :=
    congrArg (gridLiftChar base levelChar gap (twist o) false j) (card_congr f.symm)
  simp only [h_char, h_subdiag]
  exact Weil.modKernelWeightAtLeft_mul_of_sum S S' V V' (signedSpace E line) e he hS' f hf hV'
    (a o I) 1 (a o J) (M o) (matrix o i) A C h (1, q o) h'

namespace New.Data

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule

variable {P : Parameters} {D : Data P} {j : ℕ}

/-- The integral `I^S(Ψ; z, p)` over the group of `S = Y^(j+1)_j`, on the path through `(j, j)`. The
halves `q b` are monotone paths from `(0, m)` to `(j, j + 1)`, and `formMap` carries a form along
one of them by the matrices of the edges, by a `liftMove` (lift) where the first index grows and a
`transposedMove` (transposed lift) where the second drops. The `periodPairing` integrates the kernel
of the line times the form that reaches `S` in the grid of the `Ỹ` times the conjugate form that
reaches it through `Y^j_j`, translated by the point `z` of the archimedean group `GInf`. This is
summed against `Ψ` over the tuples `S` in `gridTuplesOn`, one matrix for each edge. The triple `x` holds
the twist and the two initial forms, and `D.Φ` indexes the infinite places. -/
def columnPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (Ψ : ∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m, ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ) (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex (TwoGridPath.downPath q).edges, Ψ x.1 S *
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (Weil.modKernelWeightAtLeft (D.gridSpace 0 false (j + 1) j) (D.gridSpace 0 true j (j + 1))
        (signedSpace D.E fun _ : Unit ↦ (-1) ^ j)
        (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
          D.r_add_one D.t_odd j).symm (orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m
          D.r_add_one D.t_odd j)
        (ThetaLift.gridNodeSpace_subdiagonal_eq_reindex (ι := D.GridIndex) D.gridSigns D.spaceY
          (fun _ _ ↦ rfl) (D.gridSpace 0 true 0 0) j
          (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m D.r_add_one D.t_odd j)
          (orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m D.r_add_one D.t_odd j)) 1 (gridChar x.1 false j (D.GridIndex false (j + 1) j))
        (gridModulus x.1) (1, (gridModulus x.1).flipScalar ^ j) ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).oldColumn S) p) z
        ((q true).formMap S true (D.gridSpace 0 true)
          (fun a i ↦ kernelPair (D.gridParam true 0 a i) (D.gridSigns true 0 a i) true)
          (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i))
          (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i)) x.2.2)
      (liftMove ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).oldMatrix S).toRows₂
        (transposedMove ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
            (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
              D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).oldMatrix S).toRows₁
          ((q false).formMap S false (D.gridSpace 0 false)
            (fun a i ↦ kernelPair (D.gridParam false 0 a i) (D.gridSigns false 0 a i) true)
            (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i))
            (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i)) x.2.1)))

/-- The integral `I^S(Ψ; z, p)` over the group of `S = Y^(j+1)_j`, on the path through
`(j + 1, j + 1)` that continues the halves `q b`, which are monotone paths from `(0, m)` to
`(j, j + 1)`: as `columnPeriod`, with the kernel to the line `E ẽ_(j+1)`, and with the conjugate
form reaching `S` by a lift to `Y^(j+1)_(j+1)` (`liftMove`) and a transposed lift
(`transposedMove`). -/
def rowPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (Ψ : ∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m, ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ) (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex (TwoGridPath.rightPath q).edges, Ψ x.1 S *
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (Weil.modKernelWeightAtRight (D.gridSpace 0 false (j + 1) j) (D.gridSpace 0 true j (j + 1))
        (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
        (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
          D.r_add_one D.t_odd j).symm (orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m
          D.r_add_one D.t_odd j)
        (ThetaLift.gridNodeSpace_subdiagonal_eq_reindex (ι := D.GridIndex) D.gridSigns D.spaceY
          (fun _ _ ↦ rfl) (D.gridSpace 0 true 0 0) j
          (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m D.r_add_one D.t_odd j)
          (orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m D.r_add_one D.t_odd j)) (gridChar x.1 true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1
        (gridModulus x.1) (1, (gridModulus x.1).flipScalar ^ (j + 1)) ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).newRow S) p) z ((q true).formMap S true (D.gridSpace 0 true)
        (fun a i ↦ kernelPair (D.gridParam true 0 a i) (D.gridSigns true 0 a i) true)
        (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i))
        (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i)) x.2.2)
      (transposedMove ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).newMatrix S).toCols₂
        (liftMove ((ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
            (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
              D.r_add_one D.t_odd i).symm) D.gridDiagEquiv j).newMatrix S).toCols₁
          ((q false).formMap S false (D.gridSpace 0 false)
            (fun a i ↦ kernelPair (D.gridParam false 0 a i) (D.gridSigns false 0 a i) true)
            (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i))
            (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i)) x.2.1)))

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The theta kernel is linear in the function `Ψ` on matrices modulo `𝔪`: it is the sum of the
kernels of the point masses, weighted by `Ψ`. -/
lemma _root_.New.Exchange.modKernel_eq_sum_single {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ) (g : UnitaryGroups.G E s) (h : UnitaryGroups.G E s') :
    modKernel S T a b 𝔪 Ψ p g h =
      ∑ v : Matrix n' n 𝔪.ResidueRing, Ψ v * modKernel S T a b 𝔪 (Pi.single v 1) p g h := by
  simp [modKernel, pairTheta, modDatum_eq_sum _ _ Ψ]

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The Fourier transform of a matrix point mass is the trace character evaluated against
the indexing matrix. -/
lemma _root_.New.Exchange.matrixFourier_single_apply {R a b : Type} [CommRing R]
    [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : AddChar R ℂ) (X : Matrix b a R) (Y : Matrix a b R) :
    matrixFourier ψ (Pi.single X 1) Y = ψ (Y * X).trace := by
  simp [matrixFourier, Pi.single_apply]

/-- Flipping a line sends a column point mass to a sum of row point masses weighted by the
additive character of the trace. The flip factor has the same norm as for general datum. -/
lemma _root_.Weil.lineFlipFactor_single_spec {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} (S : Space E n s)
    (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ‖lineFlipFactor S ε 𝔪 b a' k‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (p : MvPolynomial (NumberField.InfinitePlace E × n × Unit) ℂ)
        (v : Matrix n Unit 𝔪.ResidueRing) (h : UnitaryGroups.G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 (Pi.single v 1) p (1, k) h =
          lineFlipFactor S ε 𝔪 b a' k * ∑ v' : Matrix Unit n 𝔪.ResidueRing,
            lineFlipChar ε 𝔪 (v' * v).trace *
              modKernel S (signedSpace E fun _ : Unit ↦ ε) a' WeilData.upsilonU1 𝔪
                (Pi.single v' 1) (flipPoly (fun _ : Unit ↦ ε) s p) h (1, k * 𝔪.flipScalar Unit) := by
  obtain ⟨h_norm, h_flip⟩ := lineFlipFactor_spec S ε 𝔪 b a' k
  refine ⟨h_norm, fun p v h ↦ ?_⟩
  rw [h_flip, modKernel_eq_sum_single]
  simp only [matrixFourier_single_apply]

/-- The line-flip coefficient is a unit by the norm formula for the flip. -/
noncomputable def _root_.Weil.lineFlipFactorUnit
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (S : Space E n s) (ε : ℤˣ) (M : Modulus E)
    (b a' : AutChar E) (k : Gf E Unit) : ℂˣ :=
  Units.mk0 (lineFlipFactor S ε M b a' k) fun h ↦ by
    simpa [h] using (lineFlipFactor_spec S ε M b a' k).1

/-- The inverse line-flip coefficient contributes only a power of the twist
norm when the residue cardinality is a fixed multiple of that norm. -/
lemma _root_.ClassField.HasAbsUpToSomeNormPower.div_lineFlipFactorUnit
    {E n Θ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (S : Space E n s) (ε : ℤˣ) (M : Θ → Modulus E)
    (b a' : Θ → AutChar E) (k : Θ → Gf E Unit)
    {q : Θ → ℕ} (h_q : ∀ θ, q θ ≠ 0) {a : ℕ}
    (h_card : ∀ θ, Fintype.card (M θ).ResidueRing = a * q θ)
    {c : Θ → ℂˣ} {f : Θ → ℝ}
    (h_c : HasAbsUpToSomeNormPower q (fun θ ↦ (c θ : ℂ)) f) :
    HasAbsUpToSomeNormPower q
      (fun θ ↦ ((c θ / Weil.lineFlipFactorUnit S ε (M θ) (b θ) (a' θ) (k θ) : ℂˣ) : ℂ)) f := by
  refine ClassField.HasAbsUpToSomeNormPower.div_of_norm_sq_mul_residueCard_eq_one
    M h_q h_card h_c (n := Fintype.card n) fun θ ↦ ?_
  change ‖lineFlipFactor S ε (M θ) (b θ) (a' θ) (k θ)‖ ^ 2 *
    Fintype.card (M θ).ResidueRing ^ Fintype.card n = 1
  simpa only [Fintype.card_fun, Nat.cast_pow] using (lineFlipFactor_spec S ε (M θ) (b θ) (a' θ) (k θ)).1

/-- The line-flip Fourier expansion after pulling the kernel back along the reindexing. -/
lemma _root_.Weil.modKernelWeightAtLeft_eq_sum_lineFlip
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
    (e : n ≃ n') (he : s ∘ e.symm = t) (hT : T = S.reindex e he)
    (ε : ℤˣ) (M : Modulus E) (b a' : AutChar E) (k : Gf E Unit)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × Unit) ℂ)
    (v : Matrix n Unit M.ResidueRing) (g : G E t) :
    (Weil.modKernelWeightAtLeft S T (signedSpace E fun _ : Unit ↦ -ε) e he hT 1 b M (1, k) v P).weightFn g =
      (lineFlipFactorUnit S ε M b a' k : ℂ) * ∑ v' : Matrix Unit n M.ResidueRing,
        lineFlipChar ε M (v' * v).trace *
          (Weil.modKernelWeightAtRight S T (signedSpace E fun _ : Unit ↦ ε) e he hT a' WeilData.upsilonU1
            M (1, k * M.flipScalar Unit) v' (flipPoly (fun _ : Unit ↦ ε) s P)).weightFn g := by
  simp only [modKernelWeightAtLeft, modKernelWeightAtRight,
    Space.ModerateWeight.ofHeightPreservingMap,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact (lineFlipFactor_single_spec S ε M b a' k).2 P v _

end New.Data

namespace ThetaLift.GridCorner.IsTurn

open Matrix Function Space

/-- Fourier reversal of the kernel on the diagonal line gives the transition
between the column and row period sums across the square. -/
lemma periodPairing_sum_eq_of_diagonal_lineFlip
    {E : Type} [Field E] [CMType E] [WeilData E] (M : Modulus E)
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ} {m j : ℕ}
    {matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1)}
    {diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i)}
    {G : Subgroup (GridNodeFamily M.ResidueRing ι)} {χ : GridNode × GridNode → MulChar M.ResidueRing ℂ}
    (q : Bool → GridPath 0 m j (j + 1))
    (h_turn : (GridCorner.atDiagonal matching diagonal j).IsTurn G χ
      ((q false).edges false ∪ (q true).edges true))
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, Bool → GInf E (sign z i j) → ℂ)
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V z i (j + 1)).Form (κ z i (j + 1) true) →ₗ[ℂ] (V z i j).Form (κ z i j true))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V z i j).Form (κ z i j true) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j true))
    (hk : IsConjKernelPair (κ true j (j + 1))) (z : GInf E (sign false (j + 1) j))
    (h_sign : sign false (j + 1) j ∘ (matching j).symm = sign true j (j + 1))
    (h_space : V true j (j + 1) = (V false (j + 1) j).reindex (matching j) h_sign)
    (ε : ℤˣ) (b a' : AutChar E) (k : Gf E Unit)
    (P : MvPolynomial (NumberField.InfinitePlace E × ι (false, j + 1, j) × Unit) ℂ)
    (y : (V false 0 m).Form (κ false 0 m true)) (φ : (V true 0 m).Form (κ true 0 m true))
    {Ψ Ψ' : GridEdgeTuple M.ResidueRing ι → ℂ} {C : ℂ}
    {σ : ι (false, j, j) ⊕ ι (false, j + 1, j + 1) ≃
      ι (false, j, j + 1) ⊕ ι (false, j + 1, j)}
    (h_law : ∀ (f : (V false j (j + 1)).Form (κ false j (j + 1) true))
      (l : (V false (j + 1) j).Form (κ false (j + 1) j true) →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ) σ C
        (fun X : Matrix (ι (false, j + 1, j + 1)) (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) M.ResidueRing ↦
          l (down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f)))
        (fun Y : Matrix (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) (ι (false, j, j)) M.ResidueRing ↦
          l (right false j j Y.toRows₂ (down false j j Y.toRows₁ f))))
    (h_match : ∀ S v', AreMatched ⊤ σ ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ)
      (fun X ↦ Ψ ((GridCorner.atDiagonal matching diagonal j).newTuple S X v'))
      ((GridCorner.atDiagonal matching diagonal j).columnFourier (Weil.lineFlipChar ε M) Ψ' S v')) :
    let c := (Weil.lineFlipFactorUnit (V false (j + 1) j) ε M b a' k : ℂ)
    let column v := Weil.modKernelWeightAtLeft (V false (j + 1) j) (V true j (j + 1))
      (signedSpace E fun _ : Unit ↦ -ε) (matching j) h_sign h_space 1 b M (1, k) v P
    let row v' := Weil.modKernelWeightAtRight (V false (j + 1) j) (V true j (j + 1))
      (signedSpace E fun _ : Unit ↦ ε) (matching j) h_sign h_space a' WeilData.upsilonU1 M
      (1, k * M.flipScalar Unit) v' (Weil.flipPoly (fun _ : Unit ↦ ε) (sign false (j + 1) j) P)
    let corner := GridCorner.atDiagonal matching diagonal j
    let leftForm S := (q false).formMap S false (V false) (κ false · · true) (down false) (right false) y
    let rightForm S := (q true).formMap S true (V true) (κ true · · true) (down true) (right true) φ
    (∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.downPath q).edges, Ψ' S *
      periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
        (right false j j (corner.oldMatrix S).toRows₂
          (down false j j (corner.oldMatrix S).toRows₁ (leftForm S)))) =
    c * (C * ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.rightPath q).edges, Ψ S *
      periodPairing hk (row (corner.newRow S)) z (rightForm S)
        (down false (j + 1) j (corner.newMatrix S).toCols₂
          (right false j (j + 1) (corner.newMatrix S).toCols₁ (leftForm S)))) := by
  intro c column row corner leftForm rightForm
  exact periodPairing_sum_eq_of_diagonal_paths q h_turn V κ down right hk z column row y φ
    (fun _ _ ↦ rfl) (fun v g ↦ Weil.modKernelWeightAtLeft_eq_sum_lineFlip
      (V false (j + 1) j) (V true j (j + 1)) (matching j) h_sign h_space ε M b a' k P v g) h_law h_match

end ThetaLift.GridCorner.IsTurn

end
