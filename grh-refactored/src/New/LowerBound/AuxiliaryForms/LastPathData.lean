module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import New.LowerBound.AuxiliaryForms.GridFirstColumns
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters

/-!
# Interlacing weights and the last path datum
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace New.Exchange
end New.Exchange

@[expose] public section

open Exchange

noncomputable section

/-! ## Branching pairing of interlacing weights of GL(n+1) and GL(n) -/

namespace New.Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange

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
lemma add_diagramWeight_mem_Icc_of_interlace {n n' : Type} [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {l : Φ → n → ℤ} {l' : Φ → n' → ℤ}
    (hn : card n' = card n + 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ₀ e₀ l)
    (h_interlace : ∀ (w : Φ) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : Φ) {q : ℕ} (hq : q < card n) :
    (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
      Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
        (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q)) := by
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
noncomputable def parameterBranchingMatrix [DecidableEq n] [DecidableEq n']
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
noncomputable def branchingPairingMatrix [DecidableEq n] [DecidableEq n'] [Nonempty n]
    (σ : n ⊕ Unit ≃ n') (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    {l : InfinitePlace E → n → ℤ} (hl : IsHCParam κ' e' (-l)) :
    Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ :=
  dualPairingMatrix (isHCParam_regularParameter_of_neg hl) hl * parameterBranchingMatrix σ κ e l

/-- Average the translated highest-weight functional against the explicit branching map. -/
noncomputable def branchingPairingPeriodFactor [DecidableEq n] [DecidableEq n'] [Nonempty n]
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

omit [CMType E] in
/-- Let the doubled parameters `l` and `l'` of definite groups (all signs `1`) of ranks `#n < #n'`
correspond under a theta lift with exponents `γ`, `γ'` (`ParamsCorrespond`). This includes that at
each place `w` the shifted entries `l' w j - 2 γ w + #n` are the shifted entries
`l w i - 2 γ' w + #n'` together with a block of `#n' - #n` numbers centred at `0`, and that the
sign of a common entry is determined by the signs of the spaces. Then
`γ' w ≤ l w i / 2 + #n / 2` for every entry of `l`, in integer division, since every shifted entry
of `l` exceeds `#n' - #n`. -/
lemma le_div_two_add_of_paramsCorrespond {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond (n := n) (n' := n') γ γ' l l' 1 1)
    (h_lt : card n < card n') (w : InfinitePlace E) (i : n) :
    γ' w ≤ l w i / 2 + card n / 2 := by
  obtain ⟨r, h_eq, h_outside⟩ :=
    (isBlockRule_iff_isMatch.1 (h_corr w)).exists_row_of_le h_lt.le i
  have h_large : |(card n' : ℤ) - card n| < l w i - 2 * γ' w + card n' := by
    rw [h_eq] at h_outside
    simpa [shiftedEntry, toHCParam] using h_outside
  rw [abs_lt] at h_large
  omega

end New.Exchange

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open Fintype Subgroup Exchange Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The index type of the space at the node `(z, j, m)` of the last path, which is `Y^j_m` if
`z = false` and `Ỹ^m_j` if `z = true`. Here `D` is a choice of admissible data for the parameters
`P`, `m = D.m` is the number of lifts, and `GridIndex` indexes the coordinates at a node. -/
abbrev LastPathIndex : Type := D.GridIndex z j D.m

/-- Column multiplicities on the last path. The sorted gaps of the initial parameter give these multiplicities, with extra columns at the subsequent ranks. -/
def lastPathColumns : D.Φ → ℕ → ℕ :=
  columnsFromHalves (fun _ ↦ (Set.range fun j ↦ card (D.LastPathIndex z j)).indicator
    fun _ ↦ D.gap - D.t - z.toNat) (D.gridWeight z 0 (D.LastPathIndex z 1))
    (-D.gridParam z 0 0 D.m)

/-- Determinant powers on the last path. The determinant power is the upper-end weight plus the multiplicity at the current rank. -/
def lastPathDetExp (j : ℕ) (τ : D.Φ) : ℤ :=
  D.gridWeight z j (D.LastPathIndex z (j + 1)) τ + D.lastPathColumns z τ (card (D.LastPathIndex z j))

/-- The last-path columns and determinant powers satisfy the lift-weight law on every edge.
At node `i`, the grid weight at the old rank equals `D.lastPathDetExp z (i + 1)`.
For `i ≤ D.m`, the Harish-Chandra parameter of these columns and powers is
`-D.gridParam z 0 i D.m`. -/
theorem lastPathWeights_spec :
    (∀ i : ℕ, IsLiftWeight (D.LastPathIndex z i) (D.LastPathIndex z (i + 1)) (D.lastPathColumns z)
      (D.gridWeight z i (D.LastPathIndex z (i + 1))) (D.lastPathDetExp z i)) ∧
    (∀ i : ℕ, D.gridWeight z i (D.LastPathIndex z i) = D.lastPathDetExp z (i + 1)) ∧
    ∀ i ≤ D.m, IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z i) (-D.gridParam z 0 i D.m) := by
  -- Choose `κ` to fit the parameter at `j = 0`, with `D.gap - D.t - z` columns of each height
  -- `card (ι j)`, `j ≥ 1`, and no other columns higher than `card (ι 0)`. The parameters at larger
  -- `j` follow by induction: across an edge where the weight lifts, parameters correspond exactly
  -- when the second is that of the new weight.
  let ι : ℕ → Type := D.LastPathIndex z
  have h_edge (j : ℕ) (hj : j + 1 ≤ D.m) :
      ParamsCorrespond (D.gridWeight z j (ι j)) (D.gridWeight z j (ι (j + 1)))
        (-D.gridParam z 0 j D.m) (-D.gridParam z 0 (j + 1) D.m) 1 1 := by
    simpa [gridSigns_eq_one] using D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl
  have h_mono : StrictMono fun j ↦ card (ι j) :=
    strictMono_nat_of_lt_succ (by simp [ι, card_gridIndex, D.t_odd.pos])
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let κ₁ : ℕ → ℕ := (Set.range fun j ↦ card (ι j)).indicator fun _ ↦ D.gap - D.t - z.toNat
  let κ := D.lastPathColumns z
  let e := D.lastPathDetExp z
  obtain ⟨h_param, h_above⟩ := columnsFromHalves_spec (fun _ ↦ κ₁)
    (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
    (le_div_two_add_of_paramsCorrespond (h_edge 0 hm) (h_mono one_pos))
  change IsHCParam κ (e 0) _ at h_param
  change ∀ w : D.Φ, ∀ k > card (ι 0), κ w k = κ₁ k at h_above
  have h_up (j : ℕ) :
      IsLiftWeight (ι j) (ι (j + 1)) κ (D.gridWeight z j (ι (j + 1))) (e j) := by
    refine ⟨fun τ ↦ ⟨(h_mono j.lt_add_one).le, fun k hk ↦ ?_⟩, h_mono j.lt_add_one, rfl⟩
    obtain ⟨h_lower, h_upper⟩ := Finset.mem_Ioo.1 hk
    have h_not_rank (i : ℕ) : card (ι i) ≠ k :=
      h_mono.monotone.ne_of_lt_of_lt_nat j h_lower h_upper i
    rw [h_above τ k ((h_mono.monotone j.zero_le).trans_lt h_lower)]
    simp [κ₁, h_not_rank]
  have h_next (j : ℕ) : D.gridWeight z j (ι j) = e (j + 1) := by
    ext τ
    have h_columns : κ τ (card (ι (j + 1))) = D.gap - D.t - z.toNat := by
      simp [h_above τ _ (h_mono j.succ_pos), κ₁]
    change _ = D.gridWeight z (j + 1) (ι (j + 1 + 1)) τ + κ τ (card (ι (j + 1)))
    rw [h_columns]
    -- `D.liftWeight` grows by `D.gap` from `j + 1` to `j + 2`, and half the rank by `D.t + z` in
    -- two steps.
    simp only [gridWeight, card_gridIndex, ι]
    cases z <;> grind
  refine ⟨h_up, h_next, fun j hj ↦ ?_⟩
  induction j with
  | zero => exact h_param
  | succ j ih =>
    change IsHCParam κ (e (j + 1)) _
    rw [← h_next j]
    exact ((ih (by lia)).paramsCorrespond_iff (h_up j)).1 (h_edge j hj)

/-- The weight at the node `(z, j, m)` goes up to the rank of the node `(z, j + 1, m)`, along the
weight at the upper end of the character of the edge between them. -/
lemma isLiftWeight_lastPathColumns :
    IsLiftWeight (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
      (D.gridWeight z j (D.LastPathIndex z (j + 1))) (D.lastPathDetExp z j) := by
  exact (D.lastPathWeights_spec z).1 j

/-- The weight at the lower end of the character of the edge from `(z, j, m)` to `(z, j + 1, m)` is
the exponent of the determinant at `(z, j + 1, m)`. -/
lemma gridWeight_eq_lastPathDetExp :
    D.gridWeight z j (D.LastPathIndex z j) = D.lastPathDetExp z (j + 1) := by
  exact (D.lastPathWeights_spec z).2.1 j

/-- For `j ≤ m`, the weight at the node `(z, j, m)` has the doubled Harish-Chandra parameter
`-gridParam z 0 j m`. -/
lemma isHCParam_lastPathColumns {j : ℕ} (hj : j ≤ D.m) :
    IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z j) (-D.gridParam z 0 j D.m) := by
  exact (D.lastPathWeights_spec z).2.2 j hj

/-- Values at `(z, j, m)` are Weyl coordinates in the basis of `lastPathColumns`. An algebraic
form evaluated at an adelic point therefore has this same coordinate type. -/
abbrev LastPathVector : Type := WeylIndex (D.LastPathIndex z j) (D.lastPathColumns z) → ℂ

/-- Algebraic forms at the node `(z, j, m)`, of the weight given by `lastPathColumns` and
`lastPathDetExp`. -/
abbrev LastPathForm : Type := AlgForm (D.LastPathIndex z j) (D.lastPathColumns z)
  (D.lastPathDetExp z j)

/-- Finite data for the theta lift along the edge from `(z, j, m)` to `(z, j + 1, m)`. In the space
of data on the matrices (`hom`) between the standard spaces of the two ranks, this is the span
(`finitePart`) of the translates of the vacuum under the finite Heisenberg operators. The theta
kernel uses this `finitePart` directly when tensoring with the real Fock vector. -/
abbrev LastPathFiniteDatum : Type :=
  ((stdSpace D.E (D.LastPathIndex z j)).hom (stdSpace D.E (D.LastPathIndex z (j + 1)))).finitePart

/-- The normalized integer branching pairing between the weights of the two last-path endpoints. -/
def lastPathBranching : Matrix (WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false))
    (WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true)) ℤ :=
  branchingPairingMatrix (D.gridDiagEquiv D.m) (D.lastPathColumns true) (D.lastPathDetExp true D.m)
    (D.isHCParam_lastPathColumns false le_rfl)

/-- The explicit coefficient of the period at the last path's endpoints. -/
def lastPathPeriodFactor (g : GInf D.E (D.gridSigns true 0 D.m D.m)) : ℂ :=
  branchingPairingPeriodFactor (D.gridDiagEquiv D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m)
    (D.gridSigns_eq_one le_rfl ▸ g)

/-- The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the
nodes `(true, m, m)` and `(false, m, m)`. -/
lemma isBranchingPairing_lastPathBranching :
    IsBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.lastPathDetExp true D.m)
      (D.lastPathDetExp false D.m)
      (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m) D.lastPathBranching D.lastPathPeriodFactor :=
  branchingPairingMatrix_spec (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace

/-- The bilinear pairing `(v', v) ↦ v' ⬝ᵥ B *ᵥ v` of the matrix `B = D.lastPathBranching`. -/
abbrev lastPathPairing : D.LastPathVector false D.m →ₗ[ℂ] D.LastPathVector true D.m →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ (D.lastPathBranching.map (↑)).mulVecLin

/-- The exponent for the extra line of the last path branching pairing. -/
def lastPathBranchingExponent : D.Φ → ℤ :=
  branchingLineExponent (n' := D.LastPathIndex true D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m)

/-- Let `D` be admissible data with `m = D.m` lifts and infinite places `D.Φ`. The weights on
`Y^m_m` (`false`) and `Ỹ^m_m` (`true`) have column multiplicities `lastPathColumns` and exponents of
the determinant `lastPathDetExp`; the integer matrix `B = lastPathBranching` pairs their Weyl
modules by `v' ⬝ᵥ B *ᵥ v`. Let `f τ : S →+* R` be
homomorphisms, one for each place `τ`, from a commutative star ring to a field of characteristic
zero, and let unitary matrices over `S` act through them (`weylRep`). Moving `v'` by `g` and `v` by
`diag (g, u)` multiplies the pairing by `∏ τ, det (f τ u) ^ N τ`. Also `|N τ|` is at most the number
of boxes of the weight on `Ỹ^m_m` plus the absolute value of its exponent of the determinant at
`τ`. -/
lemma lastPathBranchingExponent_spec :
    let N := D.lastPathBranchingExponent;
      (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R] (f : D.Φ → S →+* R)
          (g : U (1 : Matrix (D.LastPathIndex false D.m) (D.LastPathIndex false D.m) S))
          (u : U (1 : Matrix Unit Unit S))
          (v' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → R)
          (v : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → R),
        weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m)
          (fun τ : D.Φ ↦ g.val.map (f τ)) *ᵥ
            v' ⬝ᵥ
            D.lastPathBranching.map (↑) *ᵥ weylRep (D.lastPathColumns true)
              (D.lastPathDetExp true D.m)
              (fun τ : D.Φ ↦ (U.block (D.gridDiagEquiv D.m) (g, u)).val.map (f τ)) *ᵥ v =
          (∏ τ : D.Φ, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v) ∧
      ∀ τ : D.Φ, (N τ).natAbs ≤ boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) +
        (D.lastPathDetExp true D.m τ).natAbs :=
  D.isBranchingPairing_lastPathBranching.equivariant_spec

/-- If `M` bounds the number of boxes of the weight at `(true, m, m)`, then
`‖v' ⬝ᵥ lastPathBranching *ᵥ v‖` is at most `(M ^ M) ^ 3 * √(weylNormSq v') * √(weylNormSq v)`, i.e.
`(M ^ M) ^ 3` times the product of the Gram norms of `v'` and `v`. -/
lemma norm_dotProduct_lastPathBranching_mulVec_le {M : ℕ}
    (hM : boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) ≤ M)
    (v' : D.LastPathVector false D.m) (v : D.LastPathVector true D.m) :
    ‖v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v‖ ≤
      ((M ^ M) ^ 3 : ℕ) * √(weylNormSq v') * √(weylNormSq v) :=
  D.isBranchingPairing_lastPathBranching.norm_le M hM v' v

/-- The period at `(m, m)`. At a real point `g` of `Ỹ^m_m`, the coefficient `c` is
`D.lastPathPeriodFactor g`. Read algebraic forms `η`, `φ` as functions on the adelic groups by
`ofAlgForm`.
The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of a standard space `V` of the rank
of `Y^m_m` is `c` over the index of the level `K` times the integral (`classIntegral`) of the
branching pairing of `η(h)` and `φ(diag (h, u))` over the finite points `h` modulo the rational
points. -/
lemma integral_eq_lastPathPairing (g : GInf D.E (D.gridSigns true 0 D.m D.m)) :
    let c := D.lastPathPeriodFactor g
    ∀ (V : Space D.E (D.LastPathIndex false D.m) (D.gridSigns false 0 D.m D.m)) [V.IsStd]
        (η : D.LastPathForm false D.m) (φ : D.LastPathForm true D.m) (u : Gf D.E Unit)
        (K : Subgroup (Gf D.E (D.LastPathIndex false D.m))) [IsLevel K],
      ∫ x : UnitaryGroups.G D.E (D.gridSigns false 0 D.m D.m),
        ofAlgForm (-D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) η x *
          ofAlgForm (-D.gridParam true 0 D.m D.m) (D.gridSigns true 0 D.m D.m) φ
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (G.sum (x, 1, u)) *
              (g, 1)) ∂V.quotMeasure =
        c / stdLevelIndex K *
          classIntegral stdRatPoints K fun h : Gf D.E (D.LastPathIndex false D.m) ↦
            D.lastPathPairing (η.val h) (φ.val (U.block (D.gridDiagEquiv D.m) (h, u))) :=
  D.isBranchingPairing_lastPathBranching.integral_eq g

/-- The spaces of the last path are standard positive definite spaces. -/
instance isStd_gridSpace_last {D : Data P} {z : Bool} {i : ℕ} :
    (D.gridSpace 0 z i D.m).IsStd := by
  -- The space is `Y_m` at `z = false`, `i = 0`, and diagonal with all signs `1` at the other nodes.
  -- Writing `D.m` as a successor decides the case distinction in `gridSpace`.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  obtain _ | i := i
  · cases z
    · exact D.isStd_spaceY_last
    · rw [hm]; exact isStd_signedSpace (D.gridSigns_eq_one hm.le)
  · rw [hm]; cases z <;> exact isStd_signedSpace (D.gridSigns_eq_one hm.le)

/-- Forms at the outer end `(z, 0, m)` of a half of the last path, as algebraic forms. -/
def lastPathToAlgForm : D.GridForm z 0 D.m ≃ₗ[ℂ] D.LastPathForm z 0 :=
  (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le)

variable {D}

/-- The rank at the node `(z, j, m)` with `j ≤ m` is at most `2 n_m`, twice the rank `n_m = D.n m`
in the sequence `n_j = k + j (t + 1)` of the data. -/
lemma card_lastPathIndex_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    card (D.LastPathIndex z j) ≤ 2 * D.n D.m :=
  D.card_gridIndex_le hj le_rfl

/-- At the node `(z, j, m)` with `j ≤ m` the exponents of the determinant are at most `⌈20 b⌉` in
absolute value, where `b = D.b` is the large weight of the data. -/
lemma natAbs_lastPathDetExp_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) (τ : D.Φ) :
    (D.lastPathDetExp z j τ).natAbs ≤ ⌈20 * D.b⌉₊ :=
  natAbs_le_of_isHCParam (D.isHCParam_lastPathColumns z hj)
    (by simpa using D.abs_gridParam_le τ hj le_rfl)

/-- At the node `(z, j, m)` with `j ≤ m`, the number of boxes of the weight `D.lastPathColumns z` is
at most `b r ^ 4`, where `b` is `D.natB` and `r` is `D.r`. -/
lemma boxes_lastPathColumns_le_natB_mul (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    boxes (D.lastPathColumns z) (card (D.LastPathIndex z j)) ≤ D.natB * D.r ^ 4 := by
  have h_entry (τ : D.Φ) (i : D.LastPathIndex z j) :
      |(-D.gridParam z 0 j D.m) τ i| ≤ (⌈20 * D.b⌉₊ : ℕ) := by
    simpa using D.abs_gridParam_le τ hj le_rfl i
  calc boxes (D.lastPathColumns z) (card (D.LastPathIndex z j))
      ≤ card D.Φ * card (D.LastPathIndex z j) * ⌈20 * D.b⌉₊ :=
        boxes_le_card_mul_of_isHCParam (D.isHCParam_lastPathColumns z hj) h_entry
    _ ≤ card D.Φ * (2 * D.n D.m) * ⌈20 * D.b⌉₊ := by grw [card_lastPathIndex_le z hj]
    -- This compares orders of magnitude of the constants of `D`.
    _ ≤ D.natB * D.r ^ 4 := by simpa using D.nat_le_of_hasLogBound

section Twist

variable (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ)

/-- The level at the node `(z, j, m)` of the last path, inside `Gf D.E (D.LastPathIndex z j)`: the
integral points whose reduction modulo `𝔪 = gridModulus ϑ` lies in `nodeLevel`, which is trivial on
`Y_m` (the node `(false, 0, m)`) and elsewhere the kernel of the reduction modulo the part `𝔟` of
`𝔪` that does not depend on the twist `ϑ`. So it is `J(𝔪)` on `Y_m` and `J(𝔟)` on the other spaces,
where `J(𝔞)` consists of the integral points that reduce to `1` modulo `𝔞`. -/
def lastPathLevel : Subgroup (Gf D.E (D.LastPathIndex z j)) :=
  (gridModulus ϑ).levelOfSubgroup (n := D.LastPathIndex z j) (nodeLevel ϑ (z, j, D.m))
  deriving IsLevel

/-- For every twist `ϑ`, the level `lastPathLevel ϑ z j` at the node `(z, j, m)` of the last path
lies in the principal level `J(𝔟)`, the integral points that reduce to `1` modulo `𝔟`. Here `𝔟` is
generated by `D.gridLevelGen = ϖ ^ D.natB`, with `ϖ = D.piM`. It is the part of the modulus
`𝔪 = 𝔟 Q` of `ϑ` that does not depend on the places `Q` of `ϑ`. -/
theorem lastPathLevel_le_principalLevel (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ) :
    lastPathLevel ϑ z j ≤ principalLevel (D.LastPathIndex z j) D.gridLevelGen := by
  rintro _ ⟨k, hk, rfl⟩
  -- `nodeLevel` is trivial or the kernel of the reduction to the modulus of the trivial twist.
  have h_le : nodeLevel ϑ (z, j, D.m) ≤ (GeneralLinearGroup.map (reduceToTriangle ϑ true)).ker := by
    aesop (add simp nodeLevel)
  -- Reducing in two steps is reducing modulo the modulus of the trivial twist.
  have h_factor : GeneralLinearGroup.map (reduceToTriangle ϑ true)
      ((gridModulus ϑ).reductionGL k) = (gridModulus 1).reductionGL k :=
    Units.ext Modulus.factor_reductionGL
  exact (Modulus.mem_principalLevel_iff gridModulus_one_ideal k).2
    (h_factor.symm.trans (h_le hk))

/-- The character at the lower end of the edge from `(z, j, m)` to `(z, j + 1, m)` has as its weight
the exponent of the determinant at `(z, j + 1, m)`. Its tame part, the family of characters of the
residue fields that gives it on integral finite points, is `gridTamePart ϑ z j`. -/
lemma gridChar_hasWeight_lastPathDetExp :
    (gridChar ϑ z j (D.LastPathIndex z j)).HasWeight (D.lastPathDetExp z (j + 1))
      (gridTamePart ϑ z j) := by
  rw [← D.gridWeight_eq_lastPathDetExp z j]
  exact gridChar_hasWeight ϑ z j (D.LastPathIndex z j)

/-- The theta kernel of the edge from `(z, j, m)` to `(z, j + 1, m)`, for the characters `gridChar`
at the two ends and the level at `(z, j, m)`. The derivatives in the Taylor series of the theta
functions are scaled by the constant `jetScale` of the field `D.E = P.E D.towerExp`. -/
def lastPathKernel : Kernel (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
  (D.lastPathDetExp z j)
    (D.lastPathDetExp z (j + 1)) (lastPathLevel ϑ z j) (D.LastPathFiniteDatum z j) :=
  thetaKernel (D.isLiftWeight_lastPathColumns z j) (1 * P.jetScale D.towerExp)
    (gridChar_hasWeight_lastPathDetExp ϑ z j) (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1)))
    (lastPathLevel ϑ z j)

/-- The point `diag (h, u ^ m)` of `Ỹ^m_m` for a finite point `h` of `Y^m_m`, where `u` is the
scalar `flipScalar` of the modulus `𝔪`, acting on the line. -/
def lastPathBlockPoint (h : Gf D.E (D.LastPathIndex false D.m)) :
    Gf D.E (D.LastPathIndex true D.m) :=
  U.block (D.gridDiagEquiv D.m) (h, (gridModulus ϑ).flipScalar ^ D.m)

/-- The two forms have the levels at the outer ends of the last path: `J(𝔪)` for the conjugate form
`y false` on `Y_m` and `J(𝔟)` for the form `y true` on `Ỹ^m_0`. -/
abbrev FixedByOuterLevels (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∀ z : Bool, D.lastPathToAlgForm z (y z) ∈
    levelSpace (algFormRep (D.lastPathColumns z) (D.lastPathDetExp z 0)) (lastPathLevel ϑ z 0)

end Twist

variable {ϑ : D.MFoldTwist}

/-- The finite datum of an edge of the last path: the indicator of the matrix of the edge, on the
vacuum scaled by a power of `vacuumScale`. -/
def lastPathEdgeDatum (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) : D.LastPathFiniteDatum z j :=
  P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j) •
    vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
      (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)

/-- The algebraic form of `F` on the outer node `(z, 0, m)`, lifted along the first `j` edges of the
half `z` of the last path with the data that the tuple `S` gives. -/
abbrev lastPathChain (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (F : D.GridForm z 0 D.m) :
    D.LastPathForm z j :=
  chain (lastPathKernel ϑ z) (lastPathEdgeDatum S z) j (D.lastPathToAlgForm z F)

/-- The finite sum `Ξ` on the last path. An `EdgeTuple` is a matrix modulo `𝔪` for each pair of
nodes, and `tuplesOn` lists the tuples `S` that vanish off the edges of the last path. For each such
`S` the two chains of lifts of `y false` and `y true` are paired and integrated over the finite
points of `Y^m_m` modulo the rational points; `Ξ` is the sum of these integrals against `Ψ S`. -/
def lastPathPeriod (Ψ : EdgeTuple ϑ → ℂ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : ℂ :=
  ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
    classIntegral stdRatPoints (lastPathLevel ϑ false D.m)
      fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))

end LastPathDefs

end New.Data

end
