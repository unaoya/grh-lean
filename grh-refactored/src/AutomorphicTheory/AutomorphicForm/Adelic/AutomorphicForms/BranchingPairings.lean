module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import AutomorphicTheory.AutomorphicForm.GLn.MixedCartanProduct
public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# Branching pairings for interlacing weights

The integer branching pairing of Weyl modules gives the block period of two algebraic forms.
It satisfies block equivariance and has an explicit bound in the Gram norms.
-/

open Analysis DiscreteSeries DiscreteSeries.Exchange FormalSeries MatrixAlgebra NumberFields
  SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Matrix Finset Fintype «GL» Space Seesaw Real
open NumberField (InfinitePlace)

section Interlacing

variable {Φ : Type} [Fintype Φ] {κ κ₀ : Φ → ℕ → ℕ} {e e₀ : Φ → ℤ}

/-- Row `i` of the diagram in rank `N` exceeds row `i + 1` by the number `κ τ (i + 1)` of columns
of height `i + 1`, if `i + 1 < N`. -/
lemma diagramWeight_eq_add_succ {N i : ℕ} (τ : Φ) (hi : i + 1 < N) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) =
      κ τ (i + 1) + diagramWeight (fun _ : Φ ↦ N) κ (τ, i + 1) := by
  have h_Ioo : Ioo i N = insert (i + 1) (Ioo (i + 1) N) := by grind
  rw [diagramWeight_apply, diagramWeight_apply, h_Ioo, sum_insert (by simp)]

/-- With the constant bound `N`, `diagramWeight` vanishes at `(τ, i)` whenever `N ≤ i + 1`. Only
columns of height `h < N` count, and no such `h` has `i < h`. -/
lemma diagramWeight_eq_zero_of_le_succ {N i : ℕ} (τ : Φ) (hi : N ≤ i + 1) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) = 0 := by
  simp [diagramWeight_apply, show Ioo i N = ∅ by grind]

/-- Let `l'` list twice the Harish-Chandra parameter of the weight `(κ, e)` of `GL n'` and `l` that
of the weight `(κ₀, e₀)` of `GL n`, where `#n' = #n + 1`. If `l` and `l'` interlace, then the
highest weights interlace: entry `q` of the highest weight of `(κ₀, e₀)` lies between the entries
`q + 1` and `q` of that of `(κ, e)`. An entry is the exponent of the determinant plus a row length
`diagramWeight`. -/
lemma add_diagramWeight_mem_Icc_of_interlace {n n' : Type} [Fintype n]
    [Fintype n'] {l : Φ → n → ℤ} {l' : Φ → n' → ℤ}
    (hn : card n' = card n + 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ₀ e₀ l)
    (h_interlace : ∀ (w : Φ) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : Φ) {q : ℕ} (hq : q < card n) :
    (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
      Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
        (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q)) := by
  classical
  -- Take the index `i` at position `q` of `l w` and `j`, `j'` at positions `q`, `q + 1` of `l' w`.
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  refine (Fintype.truncEquivFin n').induction_on fun order' ↦ ?_
  let i := decreasingPositionIndex (hl.injective w) order.symm ⟨q, hq⟩
  let j := decreasingPositionIndex (hl'.injective w) order'.symm ⟨q, by lia⟩
  let j' := decreasingPositionIndex (hl'.injective w) order'.symm ⟨q + 1, by lia⟩
  obtain ⟨hi_pos, hi_val, hi_count⟩ :=
    hl.decreasingPositionIndex_spec w order.symm ⟨q, hq⟩
  obtain ⟨hj_pos, hj_val, -⟩ :=
    hl'.decreasingPositionIndex_spec w order'.symm ⟨q, by lia⟩
  obtain ⟨-, hj'_val, hj'_count⟩ :=
    hl'.decreasingPositionIndex_spec w order'.symm ⟨q + 1, by lia⟩
  rw [decreasingPosition] at hi_pos hj_pos
  have h_upper : l w i ≤ l' w j := by
    by_contra! h_lt
    -- More than `q` entries of `l w`, but only `q` entries of `l' w`, would exceed `l' w j`.
    have h_many : q < #{k : n | l' w j < l w k} := hi_count _ h_lt
    linarith [(mem_Icc.1 (h_interlace w (l' w j))).1]
  have h_lower : l' w j' ≤ l w i := by
    by_contra! h_lt
    -- More than `q + 1` entries of `l' w`, but only `q` entries of `l w`, would exceed `l w i`.
    have h_many : q + 1 < #{k : n' | l w i < l' w k} := hj'_count _ h_lt
    linarith [(mem_Icc.1 (h_interlace w (l w i))).2]
  change l w i = hcParameter κ₀ e₀ (card n) w q at hi_val
  change l' w j = hcParameter κ e (card n') w q at hj_val
  change l' w j' = hcParameter κ e (card n') w (q + 1) at hj'_val
  simp only [hi_val, hj_val, hj'_val, hcParameter] at h_upper h_lower
  rw [mem_Icc]
  lia

/-- Suppose that at each place `w : Φ` the highest weight of `(κ₀, e₀)` for `GL n` interlaces that
of `(κ, e)` for `GL n'`, where `#n' = #n + 1`. Here `boxes κ N` is the total over all places of the
boxes in the columns of height less than `N`: the sum of `h * κ w h` over `w : Φ` and `h < N`. Then
`κ₀` has, in this total, at most as many boxes in columns of height below `#n` as `κ` has in columns
of height below `#n'`. -/
lemma boxes_le_boxes_of_interlace {n n' : Type} [Fintype n] [Fintype n'] (hn : card n' = card n + 1)
    (h_interlace : ∀ w : Φ, ∀ q < card n,
      (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q))) :
    boxes κ₀ (card n) ≤ boxes κ (card n') := by
  classical
  -- No height lies strictly between `#n` and `#n + 1`.
  have h_fits : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ := by grind
  rw [← FitsRanks.refl.sum_diagramWeight_eq_boxes, ← h_fits.sum_diagramWeight_eq_boxes]
  -- Each row of `κ₀` is at most the row of `κ` with the same number.
  refine sum_le_sum fun ⟨w, q, hq⟩ _ ↦ ?_
  have h_row : (e₀ w + diagramWeight (fun _ ↦ card n) κ₀ (w, q) : ℤ) ≤
      e w + diagramWeight (fun _ ↦ card n') κ (w, q) := (mem_Icc.1 (h_interlace w q hq)).2
  -- The last rows are empty, so the lower bound at the last entry compares the exponents.
  have h_exp : e w ≤ e₀ w := by
    simpa (disch := lia) [diagramWeight_eq_zero_of_le_succ] using
      (mem_Icc.1 (h_interlace w (card n - 1) (by lia))).1
  lia

/-- If the highest weight of `(κ₀, e₀)` in rank `N > 0` interlaces that of `(κ, e)` in rank `N + 1`,
then `κ₀` arises from `κ` by removing a horizontal strip: of the `κ τ q` columns of height `q`,
`γ τ q` lose a box and `κ₁ τ q` keep theirs, and the columns of height `N` that keep their box are
added to the exponent of the determinant.
The added weight is the difference of the adjacent weights. -/
def interlacingWeightDifference (N : ℕ) (κ κ₀ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ) (τ : Φ) (q : ℕ) : ℤ :=
  e₀ τ + diagramWeight (fun _ ↦ N) κ₀ (τ, q) - (e τ + diagramWeight (fun _ ↦ N + 1) κ (τ, q + 1))

/-- Columns losing a box in `interlacingColumns`. -/
def interlacingRemovedColumns (N : ℕ) (κ κ₀ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ) (τ : Φ) (q : ℕ) : ℕ :=
  κ τ q - (interlacingWeightDifference N κ κ₀ e e₀ τ (q - 1)).toNat

/-- Columns retaining their box in `interlacingColumns`. -/
def interlacingRetainedColumns (N : ℕ) (κ κ₀ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ) (τ : Φ) (q : ℕ) : ℕ :=
  min (κ τ q) (interlacingWeightDifference N κ κ₀ e e₀ τ (q - 1)).toNat

/-- The removed and retained columns partition the original columns. -/
lemma interlacingColumns_add (N : ℕ) (κ κ₀ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ) :
    interlacingRemovedColumns N κ κ₀ e e₀ + interlacingRetainedColumns N κ κ₀ e e₀ = κ :=
  funext₂ fun τ q ↦ Nat.sub_add_min_cancel (κ τ q) _

/-- The difference of the two column counts satisfies the horizontal-strip identities. -/
lemma interlacingColumns_spec {N : ℕ} (hN : 0 < N)
    (h_interlace : ∀ w : Φ, ∀ q < N,
      (e₀ w + diagramWeight (fun _ : Φ ↦ N) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q))) :
    let γ := interlacingRemovedColumns N κ κ₀ e e₀
    let κ₁ := interlacingRetainedColumns N κ κ₀ e e₀
    γ + κ₁ = κ ∧
      (∀ τ : Φ, ∀ q ∈ Ioo 0 N, κ₀ τ q = κ₁ τ q + γ τ (q + 1)) ∧
      ∀ τ : Φ, e₀ τ = e τ + κ₁ τ N := by
  intro γ κ₁
  -- The difference of adjacent highest weights counts the columns retaining their bottom box.
  let d := interlacingWeightDifference N κ κ₀ e e₀
  have hd (τ : Φ) (q : ℕ) (hq : q < N) : 0 ≤ d τ q ∧ d τ q ≤ κ τ (q + 1) := by
    simpa [d, interlacingWeightDifference, diagramWeight_eq_add_succ τ (Nat.succ_lt_succ hq),
      sub_le_iff_le_add, add_left_comm] using h_interlace τ q hq
  have h_removed (τ : Φ) (q : ℕ) : γ τ q = κ τ q - (d τ (q - 1)).toNat := rfl
  have h_retained (τ : Φ) (q : ℕ) : κ₁ τ q = min (κ τ q) (d τ (q - 1)).toNat := rfl
  refine ⟨interlacingColumns_add N κ κ₀ e e₀, fun τ q hq ↦ ?_, fun τ ↦ ?_⟩
  · obtain _ | q := q
    · simp at hq
    have hq_lt : q + 1 < N := (mem_Ioo.1 hq).2
    have h_diff : d τ q - d τ (q + 1) = κ₀ τ (q + 1) - κ τ (q + 2) := by
      simp only [d, interlacingWeightDifference, diagramWeight_eq_add_succ τ hq_lt,
        diagramWeight_eq_add_succ τ (Nat.succ_lt_succ hq_lt)]
      lia
    simp only [h_removed, h_retained, add_tsub_cancel_right]
    grind [hd τ q, hd τ (q + 1)]
  · have h_diff : d τ (N - 1) = e₀ τ - e τ := by
      simp (disch := lia) [d, interlacingWeightDifference, diagramWeight_eq_zero_of_le_succ]
    simp only [h_retained]
    grind [hd τ (N - 1)]

end Interlacing

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}

/-- Cauchy–Schwarz for a duality pairing. Let the integer matrix `A` be a duality (`IsDualPairing`)
between the weights `(κ', e')` and `(κ, e)` of `GL n` for the doubled Harish-Chandra parameter `l`:
its pairing `v' ⬝ᵥ A *ᵥ v` of coordinate vectors of the two Weyl modules is invariant under `GL n`,
and pairing with `v` is the Hermitian product with a vector of the same Gram norm as `v`. Then the
pairing is bounded by the product of the Gram norms, the square roots of `weylNormSq`. -/
lemma norm_dotProduct_mulVec_le_of_isDualPairing [DecidableEq n] {l : InfinitePlace E → n → ℤ}
    {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ} (hA : IsDualPairing κ κ' e e' l A)
    (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n κ → ℂ) :
    ‖v' ⬝ᵥ A.map (↑) *ᵥ v‖ ≤ √(weylNormSq v' * weylNormSq v) := by
  obtain ⟨x, hx_norm, hx_pairing⟩ := hA.exists_eq_gramForm v
  rw [hx_pairing, gramForm_apply, ← hx_norm, weylNormSq, weylNormSq]
  exact le_sqrt_of_sq_le (posDef_cauchy_schwarz weylGramOver_posDef x v')

/-- The determinant exponent of the line in the branching character, given by the first row of
the removed columns and the determinant twist. -/
def branchingLineExponent (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (τ : InfinitePlace E) : ℤ :=
  diagramWeight (rankAt fun _ ↦ n')
    (interlacingRemovedColumns (card n) κ (regularParameterColumns l) e (regularParameterDetExp l))
    (τ, 0) + e τ

/-- The branching map for the columns obtained by interlacing with the smaller parameter. -/
noncomputable def parameterBranchingMatrix [DecidableEq n]
    (σ : n ⊕ Unit ≃ n') (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) : Matrix (WeylIndex n (regularParameterColumns l))
      (WeylIndex n' κ) ℤ :=
  branchingMatrix (fun _ ↦ σ) (regularParameterColumns l) 0
    (interlacingColumns_add (card n) κ (regularParameterColumns l) e (regularParameterDetExp l))

/-- The explicit smaller weight has the opposite parameter to its dual weight. -/
lemma isHCParam_regularParameter_of_neg {l : InfinitePlace E → n → ℤ}
    (hl : IsHCParam κ' e' (-l)) : IsHCParam (regularParameterColumns l) (regularParameterDetExp l) l :=
  weightsOfRegularParameter_spec fun w ↦ by simpa using (hl.hasGap w 0).neg

/-- The normalized integer branching pairing is the duality matrix times the branching map. -/
noncomputable def branchingPairingMatrix [DecidableEq n]
    (σ : n ⊕ Unit ≃ n') (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    {l : InfinitePlace E → n → ℤ} (hl : IsHCParam κ' e' (-l)) :
    Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ :=
  dualPairingMatrix (isHCParam_regularParameter_of_neg hl) hl * parameterBranchingMatrix σ κ e l

/-- The bilinear pairing of the two Weyl coordinate spaces defined by the normalized
integer branching matrix. -/
abbrev branchingPairingBilin [DecidableEq n]
    (σ : n ⊕ Unit ≃ n') (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    {l : InfinitePlace E → n → ℤ} (hl : IsHCParam κ' e' (-l)) :
    (WeylIndex n κ' → ℂ) →ₗ[ℂ] (WeylIndex n' κ → ℂ) →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ ((branchingPairingMatrix σ κ e hl).map (↑)).mulVecLin

/-- Average the translated highest-weight functional against the explicit branching map. -/
noncomputable def branchingPairingPeriodFactor [DecidableEq n] [DecidableEq n']
    (σ : n ⊕ Unit ≃ n') (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (g : GInf E (1 : n' → ℤˣ)) : ℂ :=
  blockPeriodCoefficient (regularParameterDetExp l) e
    (by simp : (1 : n' → ℤˣ) ∘ σ = (1 : n → ℤˣ) ⊕ᵥ 1)
    ((parameterBranchingMatrix σ κ e l).map (↑))
    (gramForm (highestVector κ l') ∘ₗ conjWeylRep κ e g⁻¹)
    (highestVector (regularParameterColumns l) l)

/-- The properties of a branching pairing over the CM field `E`. Here `(κ, e)` is a weight of
`GL n'` (column multiplicities and exponents of the determinant at the infinite places of `E`) with
doubled Harish-Chandra parameter `l'`, and `(κ', e')` is a weight of the smaller group `GL n` with
doubled parameter `-l`. The bijection `σ` adds one index to `n`, compatibly with the signs `s`, `r`
and `t` of the Hermitian forms. The integer matrix `B` pairs coordinate vectors `v'`, `v` of the two
Weyl modules (indexed by `WeylIndex`, with the action `weylRep`) to `v' ⬝ᵥ B *ᵥ v`. The properties
are that this pairing is equivariant for block matrices, is bounded in the Gram norms, and computes
periods: an integral over the rank-`n` adelic group of a product of two algebraic forms, read as
functions, is a constant times an integral over finite points of the pairing of their values. -/
structure IsBranchingPairing [DecidableEq n'] [DecidableEq n]
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (e e' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ) (C : GInf E t → ℂ) : Prop where
  /-- The pairing is invariant under a unitary matrix `g` acting on the left and `diag (g, u)` on
  the right, up to `∏ τ, det (f τ u) ^ N τ`, where the exponents `N τ` are bounded. -/
  equivariant_spec :
    let N := branchingLineExponent (n' := n') κ e l;
    (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R]
        (f : InfinitePlace E → S →+* R) (g : U (1 : Matrix n n S)) (u : U (1 : Matrix Unit Unit S))
        (v' : WeylIndex n κ' → R) (v : WeylIndex n' κ → R),
      weylRep κ' e' (fun τ : InfinitePlace E ↦ g.val.map (f τ)) *ᵥ v' ⬝ᵥ
          B.map (↑) *ᵥ
            weylRep κ e (fun τ : InfinitePlace E ↦ (U.block σ (g, u)).val.map (f τ)) *ᵥ v =
        (∏ τ : InfinitePlace E, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ B.map (↑) *ᵥ v) ∧
    ∀ τ : InfinitePlace E, (N τ).natAbs ≤ boxes κ (Fintype.card n') + (e τ).natAbs
  /-- If `M` bounds the number of boxes of `κ`, the pairing is at most `(M ^ M) ^ 3` times the
  product of the Gram norms. -/
  norm_le : ∀ M : ℕ, boxes κ (Fintype.card n') ≤ M →
    ∀ (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n' κ → ℂ),
      ‖v' ⬝ᵥ B.map (↑) *ᵥ v‖ ≤ ((M ^ M) ^ 3 : ℕ) * √(SchurModule.weylNormSq v') * √(SchurModule.weylNormSq v)
  /-- The pairing gives the periods over the group of rank `n`. Read algebraic forms `η`, `φ` as
  functions on the adelic groups by `ofAlgForm`. The coefficient at a real point `g` is `C g`.
  Let `V` be standard (`IsStd`: all signs are `1` and its point is the
  identity). The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of `V` is `c` over
  the index `stdLevelIndex K = [K₀ : K ∩ K₀]` of the level `K` in the integral points `K₀`, times
  the integral (`classIntegral`) of the pairing of `η(h)` and `φ(diag (h, u))` over the finite
  points `h` modulo the rational points. -/
  integral_eq : ∀ g : GInf E t,
    ∀ (V : Space E n s) [V.IsStd] (η : AlgForm n κ' e') (φ : AlgForm n' κ e) (u : Gf E Unit)
      (K : Subgroup (Gf E n)) [IsLevel K],
    ∫ x : G E s, ofAlgForm (-l) s η x *
        ofAlgForm l' t φ (G.reindex σ hσ (G.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure =
      C g / stdLevelIndex K *
        classIntegral stdRatPoints K fun h : Gf E n ↦
          η.val h ⬝ᵥ B.map (↑) *ᵥ φ.val (U.block σ (h, u))

/-- Let `(κ, e)` be a weight of `GL n'`, `#n' = #n + 1` by the bijection `σ`, with doubled
Harish-Chandra parameter `l'`. Let `(κ', e')` be a weight of the smaller group `GL n` with doubled
parameter `-l`, where `l` and `l'` interlace, and let all signs be `1`, so that the unitary groups
are definite. The matrix `branchingPairingMatrix` is a branching pairing. -/
lemma branchingPairingMatrix_spec [DecidableEq n'] [DecidableEq n] [Nonempty n]
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (ht : t = 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ' e' (-l))
    (h_interlace : ∀ (w : InfinitePlace E) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1) :
    IsBranchingPairing hσ e e' l l' (branchingPairingMatrix σ κ e hl)
      (fun g ↦ branchingPairingPeriodFactor σ κ e l l' (ht ▸ g)) := by
  -- Take the weight `(κ₀, e₀)` of parameter `l`. Interlacing makes `κ / κ₀` a horizontal strip
  -- `γ`, so there is a branching matrix `b` from `κ` to `κ₀`; compose it with the duality
  -- pairing `A` between `κ'` and `κ₀`.
  subst ht
  obtain rfl : s = 1 := funext fun i ↦ by simpa using congrFun hσ (σ (.inl i))
  obtain rfl : r = 1 := funext fun i ↦ by simpa using congrFun hσ (σ (.inr i))
  have hn : card n' = card n + 1 := by simpa using card_congr σ.symm
  have hl₀ := isHCParam_regularParameter_of_neg hl
  set κ₀ := regularParameterColumns l
  set e₀ := regularParameterDetExp l
  have h_weights (w : InfinitePlace E) (q : ℕ) (hq : q < card n) :=
    add_diagramWeight_mem_Icc_of_interlace hn hl' hl₀ h_interlace w hq
  have h_boxes : boxes κ₀ (card n) ≤ boxes κ (card n') := boxes_le_boxes_of_interlace hn h_weights
  have spec := interlacingColumns_spec (e := e) (e₀ := e₀)
    (κ := κ) (κ₀ := κ₀) card_pos (by simpa only [hn] using h_weights)
  set γ := interlacingRemovedColumns (card n) κ κ₀ e e₀
  set κ₁ := interlacingRetainedColumns (card n) κ κ₀ e e₀
  obtain ⟨h_split, h_strip, h_last⟩ := spec
  let A := dualPairingMatrix hl₀ hl
  have hA := dualPairingMatrix_spec hl₀ hl
  -- `b` is equivariant for `diag (g, u)` up to a power of `u` (`hb_inv`), has bounded norm
  -- (`hb_norm`) and satisfies multiplicity one (`hb_uniq`).
  let b := branchingMatrix (fun _ ↦ σ) κ₀ 0 h_split
  obtain ⟨hb_inv, hb_norm, hb_uniq⟩ :=
    branchingMatrix_spec (fun _ ↦ σ) κ₀ 0 e e₀ h_split h_strip nofun h_last
  let N := branchingLineExponent (n' := n') κ e l
  change IsBranchingPairing hσ e e' l l' (A * b) (branchingPairingPeriodFactor σ κ e l l')
  refine ⟨⟨?_, fun τ ↦ ?_⟩, fun M hM v' v ↦ ?_, fun g ↦ ?_⟩
  · -- `b` turns `diag (g, u)` into `g` and a power of `u`; then `A` is invariant under `g`.
    intro S R _ _ _ _ f g u v' v
    have h_block : b.map (↑) *ᵥ weylRep κ e (fun τ ↦ (U.block σ (g, u)).val.map (f τ)) *ᵥ v =
        (∏ τ, (u.val.map (f τ)).det ^ N τ : Rˣ) •
          weylRep κ₀ e₀ (fun τ ↦ g.val.map (f τ)) *ᵥ b.map (↑) *ᵥ v := by
      rw [mulVec_mulVec v, hb_inv R (fun τ ↦ g.val.map (f τ)) (fun τ ↦ (u.val.map (f τ)).det) _
        (by simp [← ext_iff, GL.blockScalar, reindex_equiv σ]), smul_mulVec, ← mulVec_mulVec]
      rfl
    rw [map_intCast_mul_mulVec, map_intCast_mul_mulVec, h_block, mulVec_smul, dotProduct_smul,
      hA.invariant, Units.smul_def, smul_eq_mul]
  · -- The first row of `γ` is at most the first row of `κ`, which is one term of `boxes`.
    have h_row : diagramWeight (rankAt fun _ ↦ n') γ (τ, 0) ≤
        diagramWeight (rankAt fun _ ↦ n') κ (τ, 0) := by
      simp only [diagramWeight_apply, ← h_split]
      exact sum_le_sum fun q _ ↦ Nat.le_add_right (γ τ q) (κ₁ τ q)
    have h_term : diagramWeight (rankAt fun _ ↦ n') κ (τ, 0) ≤ boxes κ (card n') := by
      grw [← FitsRanks.refl.sum_diagramWeight_eq_boxes,
        ← single_le_sum (by simp) (mem_univ (τ, ⟨0, by omega⟩))]
    change ((diagramWeight (rankAt fun _ ↦ n') γ (τ, 0) : ℤ) + e τ).natAbs ≤ _
    grw [Int.natAbs_add_le, Int.natAbs_natCast, h_row, h_term]
  · calc ‖v' ⬝ᵥ (A * b).map (↑) *ᵥ v‖
        ≤ √(weylNormSq v' * weylNormSq (b.map (↑) *ᵥ v)) := by
          rw [map_intCast_mul_mulVec]
          exact norm_dotProduct_mulVec_le_of_isDualPairing hA v' _
      _ ≤ √(weylNormSq v' * (((M ^ M) ^ 3) ^ 2 * weylNormSq v)) := by
          grw [hb_norm M (by simpa using h_boxes.trans hM) v]
          simp
      _ = _ := by simp [field, sqrt_sq_eq_abs]
  · -- Right translation by `(g, 1)` only changes the linear form that is integrated. By
    -- multiplicity one, the integral over the real points is a multiple of the pairing.
    let t := gramForm (highestVector κ l') ∘ₗ conjWeylRep κ e g⁻¹
    let v := highestVector κ₀ l
    have hσ : (1 : n' → ℤˣ) ∘ σ = (1 : n → ℤˣ) ⊕ᵥ 1 := by simp
    have hc := integral_algFormCoeff_blockEmb_std hσ hb_uniq t v
    intro V _ η φ u K _
    obtain rfl : V = stdSpace E n := IsStd.eq_stdSpace V
    -- By definition `G.blockEmb` is `G.sum` followed by `G.reindex`; its finite part is `U.block`.
    simpa [branchingPairingPeriodFactor, t, algFormCoeff, map_intCast_mul_mulVec] using!
      hc φ (ofAlgForm (-l) 1 η) u _ K (isAutomorphic_algFormCoeff η) (hA.ofAlgForm_eq_bilin 1 η)

end AutomorphicForm

end
