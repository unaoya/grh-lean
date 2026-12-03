module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.YoungDiagram.Weights.Weights

/-!
# Forms on the column and row spaces

The forms on the definite spaces `X_j` use the column weight and the
determinant exponent. The forms on `Y_j` use its doubled Harish-Chandra
parameter and signs, with the conjugate type used in the Petersson pairing.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Exchange Finset Fintype Nat

variable {P : Parameters} (D : Data P)

/-- The definite standard space on the column index `D.X j`. -/
abbrev spaceX (j : ℕ) : Space D.E (D.X j) 1 := stdSpace D.E (D.X j)

/-- The common definite target of the lifts from the spaces `W_j`. -/
abbrev spaceV : Space D.E (D.RowIndex ⊕ Fin D.t) 1 := stdSpace D.E (D.RowIndex ⊕ Fin D.t)

/-- Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). -/
abbrev FormX (j : ℕ) : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.columnCount → ℂ) :=
  AlgForm (D.X j) D.columnCount (D.lastEntry j)

variable {D}

instance (j : ℕ) : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

/-- The forms on U(Y_j) of the type given by the parameter `New.Data.paramY` and the signs of Y_j,
with the Petersson product. -/
abbrev FormY (j : ℕ) : Type :=
  (D.spaceY j).Form (FormKernel.ofHC (D.paramY j) (D.signsY j))

/-- Forms on `Y_j` of the conjugate type; they are paired with the forms of the lower chain. -/
abbrev ConjFormY (D : Data P) (j : ℕ) : Type :=
  (D.spaceY j).Form (star (typeKernel (D.paramY j) (D.signsY j)))

variable (D)

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `D.columnsY` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := by
  intro τ
  -- The decreasing list `sortedParamY` is twice the Harish-Chandra parameter of the weight.
  have h_sorted (p : ℕ) (hp : p < D.n D.m - 1) :
      D.sortedParamY τ p = hcParameter D.columnsY (D.lastEntry D.m) (D.n D.m - 1) τ p := by
    have h_weight : 2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p :=
      D.two_mul_weightY τ
    rw [D.weightY_eq τ hp, twiceBlockEntry] at h_weight
    rw [hcParameter, diagramWeight_apply]
    linarith
  -- It remains to find every entry of the parameter in the decreasing list.
  suffices h_occurs : ∀ i : D.Y D.m, ∃ p < D.n D.m - 1, D.paramY D.m τ i = D.sortedParamY τ p by
    refine ⟨(D.hasGap_gridParam τ false 0 0 D.m).injective, fun i ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ := h_occurs i
    rw [card_Y_m]
    exact ⟨p, hp, h_eq.trans (h_sorted p hp)⟩
  have h_rank (l : ℕ) (hl : l < D.m) : D.n l + (D.t + 1) ≤ D.n D.m :=
    (D.n_succ l).ge.trans (D.n_mono hl)
  have h_even : D.m % 2 = 0 := even_iff.1 D.m_even -- nothing is lowered
  refine (D.gridBlockEquiv (z := false) (i := 0)).forall_congr_left.2 ?_
  rintro ((⟨y, hy⟩ | ⟨⟨-, ⟨⟩⟩, -⟩) | ⟨l, b⟩)
  · -- The entry `y` of the target parameter; the summand indexed by `Fin 0` is empty.
    suffices h_row : ∃ p < D.n D.m - 1, 2 * D.targetParameter τ y = D.sortedParamY τ p by
      simpa [paramY, gridParam, h_even] using h_row
    by_cases h_head : y + 1 < D.k
    · -- An entry of `[k - 1]` keeps its position.
      exact ⟨y, by grind [D.k_le_n D.m], (ite_eq_left h_head).symm⟩
    · -- The entry `halfGap - w_{i + 1}` of the target parameter stands just above block `i + 1`.
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = D.k - 1 + i := Nat.exists_eq_add_of_le (by omega)
      have hi : i < D.m := by grind [D.r_add_one]
      exact ⟨D.n i - 1, by grind [D.n_pos i, h_rank i hi], (D.sortedParamY_n_sub_one i τ).symm⟩
  · -- Entry `b` of block `l + 1`.
    refine ⟨D.n l + b, by grind [h_rank l l.isLt], ?_⟩
    have h_entry : D.paramY D.m τ ((D.gridBlockEquiv (z := false) (i := 0) (j := D.m)).symm
        (.inr ⟨l, b⟩)) = twiceBlockEntry D.t b - 2 * D.liftWeight (l + 1) τ := by
      simp [paramY, gridParam, h_even, twiceBlockEntry]
      ring
    rw [h_entry, D.sortedParamY_block l τ b.isLt]

end New.Data

end
