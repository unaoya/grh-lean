module

public import New.LowerBound.AuxiliaryForms.DiagonalTurnKernels

/-!
# Transfer of periods along successive path turns

Combine the two off-diagonal turns and the diagonal turn, then compose them along the grid.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule

variable {P : Parameters} {D : Data P}

/-- At a square `(i, j)`, use the off-diagonal transform of sign `false` if `i < j`, of
sign `true` with exchanged indices if `j < i`, and the diagonal transform if `i = j`. -/
def turnPathDatum (D : Data P) (s : ℕ × ℕ) : D.GridPathDatum → D.GridPathDatum :=
  if s.1 < s.2 then D.offDiagonalTurnDatum false s.1 s.2
  else if s.2 < s.1 then D.offDiagonalTurnDatum true s.2 s.1
  else D.diagonalTurnDatum s.1

/-- Transfer the datum along the requested number of successive turns of the path. -/
def applyPathTurns (D : Data P) : ℕ → TwoGridPath D.m → D.GridPathDatum → D.GridPathDatum
  | 0, _, Ψ => Ψ
  | k + 1, Γ, Ψ =>
    let turn := Γ.nextTurn
    applyPathTurns D k turn.2 (D.turnPathDatum turn.1 Ψ)

/-- The datum on the last path, computed by traversing all the squares from the first path. -/
def firstLastPathDatum (D : Data P) : D.GridPathDatum → D.GridPathDatum :=
  D.applyPathTurns (D.m ^ 2) (.first D.m)

/-- The product of the supplied factors for all the squares. -/
def turnsPeriodFactor (D : Data P) (c : ℕ × ℕ → D.MFoldTwist → ℂˣ) : D.MFoldTwist → ℂˣ :=
  ∏ s ∈ range D.m ×ˢ range D.m, c s

/-- One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a
constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)`
path data `Ψ'` on the old path give path data `Ψ` on the new one, with the bound for the number of
roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
The transfer uses the path supplied by `turnPathDatum`. -/
theorem exists_transfersPeriods_of_turn {j i : ℕ} (hi : i < D.m) (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio i j) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn (i, j) Γ →
        TransfersPeriods Γ' Γ vectorCountBound c (D.turnPathDatum (i, j)) := by
  have h_one_le : (1 : D.MFoldTwist → ℕ) ≤ vectorCountBound := fun _ ↦ pow_pos Fintype.card_pos _
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal false hij hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [turnPathDatum, ite_eq_left hij]
    exact h_turn.corner_of_lt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono h_one_le
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_diagonal hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [turnPathDatum, lt_irrefl, ite_false]
    exact h_turn.diagonal_cases _ fun q hΓ' hΓ ↦ hΓ'.symm ▸ hΓ.symm ▸ h_transfer q
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal true hij hi
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [turnPathDatum, ite_eq_right (not_lt_of_ge hij.le), ite_eq_left hij]
    exact h_turn.corner_of_gt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono h_one_le

/-- The recursion transfers the periods with the product of the supplied single-turn factors. -/
lemma firstLastPathDatum_spec (D : Data P) {c : ℕ × ℕ → D.MFoldTwist → ℂˣ}
    (h_transfer : ∀ s ∈ range D.m ×ˢ range D.m, ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn s Γ →
      TransfersPeriods Γ' Γ vectorCountBound (c s) (D.turnPathDatum s)) :
    TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2)
      (D.turnsPeriodFactor c) D.firstLastPathDatum := by
  unfold firstLastPathDatum turnsPeriodFactor
  have h_squareCount : #(range D.m ×ˢ range D.m) = D.m ^ 2 := by simp [sq]
  rw [← h_squareCount]
  apply TwoGridPath.turn_induction
    (motive := fun Γ T ↦ TransfersPeriods Γ (.last D.m) (vectorCountBound ^ #T) (∏ s ∈ T, c s)
      (D.applyPathTurns #T Γ))
  · simpa [applyPathTurns] using TransfersPeriods.refl (.last D.m)
  · intro Γ T hΓ hs ih
    rw [card_insert_of_notMem hs, prod_insert hs, pow_succ']
    exact (h_transfer Γ.nextTurnSquare hΓ.mem_product Γ Γ.nextTurnPath hΓ).trans ih

/-- There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of
`turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that path data `Ψ'` on the first path give path data `Ψ` on the last, with the bound for the
number of roots of unity in a value multiplied by `vectorCountBound ^ m ^ 2`, and `Ψ ∝ Ξ` implies
`Ψ' ∝ Ξ / c`.
The transfer uses the path supplied by `firstLastPathDatum`. -/
theorem exists_transfersPeriods_first_last (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
    TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2) c
      D.firstLastPathDatum := by
  have h_turn (s : ℕ × ℕ) (hs : s ∈ range D.m ×ˢ range D.m) : ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToSomeNormPower (fun ϑ ↦ c ϑ) (D.turnRatio s.1 s.2) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn s Γ →
        TransfersPeriods Γ' Γ vectorCountBound c (D.turnPathDatum s) :=
    exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
      (mem_range.1 (mem_product.1 hs).2)
  choose! c hc h_transfer using h_turn
  refine ⟨D.turnsPeriodFactor c, ?_, D.firstLastPathDatum_spec h_transfer⟩
  simpa only [turnsPeriodFactor, Finset.prod_fn, Finset.prod_apply, Units.coe_prod] using
    HasAbsUpToSomeNormPower.prod hc

end New.Data

end
