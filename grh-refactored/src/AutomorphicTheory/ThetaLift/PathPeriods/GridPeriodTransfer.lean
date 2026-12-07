module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import AutomorphicTheory.ThetaLift.Grid.Paths

/-!
# Composition of period transfers on a grid

Each turn transports admissible path data and its proportionality relation.
Traversing the grid multiplies the scalar factors and the bounds for the number
of roots of unity.

## Relation to the literature

Source: undetermined.
-/

open Finset

@[expose] public section



noncomputable section

namespace ThetaLift

variable {m : ℕ} {T X : Type*} {F : T → Type*} {Point : TwoGridPath m → Type*}

/-- The period of the path datum is proportional to the same function of the
test forms at every real point. The proportionality factor may depend on that
point. -/
def GridPeriodProportionalTo
    (period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ)
    (Γ : TwoGridPath m) (Ψ : (θ : T) → F θ) (Ξ : X → ℂ) : Prop :=
  ∀ g : Point Γ, ∃ β : ℂ, ∀ x : X, period Γ Ψ g x = β * Ξ x

/-- A transfer changes the path datum, multiplies its root count bound, and
pulls back proportionality of the periods by division by the turn scalar. -/
def TransfersGridPeriods (admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop)
    (period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ) (twist : X → T)
    (Γ' Γ : TwoGridPath m) (k : T → ℕ) (c : T → ℂˣ)
    (transfer : ((θ : T) → F θ) → ((θ : T) → F θ)) : Prop :=
  ∀ (N : T → ℕ) (Ψ' : (θ : T) → F θ),
    (∀ θ, admissible θ Γ' (N θ) (Ψ' θ)) →
      (∀ θ, admissible θ Γ (k θ * N θ) (transfer Ψ' θ)) ∧
      ∀ Ξ : X → ℂ, GridPeriodProportionalTo period Γ (transfer Ψ') Ξ →
        GridPeriodProportionalTo period Γ' Ψ' (fun x ↦ Ξ x / c (twist x))

namespace TransfersGridPeriods

variable {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
  {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ} {twist : X → T}

/-- The unchanged path has transfer bound and scalar one. -/
lemma refl (Γ : TwoGridPath m) :
    TransfersGridPeriods admissible period twist Γ Γ 1 1 (fun Ψ ↦ Ψ) :=
  fun _ _ hΨ ↦ ⟨by simpa using hΨ, by simp⟩

/-- Increasing the admissible root count bound preserves the transfer identity. -/
lemma mono {Γ' Γ : TwoGridPath m} {k k' : T → ℕ} {c : T → ℂˣ}
    {transfer : ((θ : T) → F θ) → ((θ : T) → F θ)}
    (h_transfer : TransfersGridPeriods admissible period twist Γ' Γ k c transfer)
    (h_mono : ∀ θ Γ ψ, Monotone fun N ↦ admissible θ Γ N ψ) (hk : k ≤ k') :
    TransfersGridPeriods admissible period twist Γ' Γ k' c transfer := by
  intro N Ψ hΨ
  obtain ⟨h_adm, h_prop⟩ := h_transfer N Ψ hΨ
  exact ⟨fun θ ↦ h_mono θ Γ (transfer Ψ θ) (Nat.mul_le_mul_right (N θ) (hk θ)) (h_adm θ), h_prop⟩

/-- The composite transfer multiplies the root count bounds and scalars of the
two transfers. -/
lemma trans {Γ₁ Γ₂ Γ₃ : TwoGridPath m} {k k' : T → ℕ} {c c' : T → ℂˣ}
    {f f' : ((θ : T) → F θ) → ((θ : T) → F θ)}
    (h₁₂ : TransfersGridPeriods admissible period twist Γ₁ Γ₂ k c f)
    (h₂₃ : TransfersGridPeriods admissible period twist Γ₂ Γ₃ k' c' f') :
    TransfersGridPeriods admissible period twist Γ₁ Γ₃ (k * k') (c * c') (f' ∘ f) := by
  intro N Ψ₁ hΨ₁
  obtain ⟨hΨ₂, h_prop₁₂⟩ := h₁₂ N Ψ₁ hΨ₁
  obtain ⟨hΨ₃, h_prop₂₃⟩ := h₂₃ (fun θ ↦ k θ * N θ) (f Ψ₁) hΨ₂
  refine ⟨fun θ ↦ ?_, fun Ξ hΞ g ↦ ?_⟩
  · rw [Function.comp_apply, Pi.mul_apply, Nat.mul_comm (k θ) (k' θ), Nat.mul_assoc]
    exact hΨ₃ θ
  · obtain ⟨β, hβ⟩ := h_prop₁₂ _ (h_prop₂₃ Ξ hΞ) g
    refine ⟨β, fun x ↦ ?_⟩
    simpa only [div_div, Pi.mul_apply, Units.val_mul,
      mul_comm (c' (twist x) : ℂ) (c (twist x) : ℂ)] using hβ x

end TransfersGridPeriods

/-- Use the off-diagonal transform on the relevant half of the grid,
exchanging the indices on the second half. Use the diagonal transform
when the two indices agree. -/
def gridTurnTransform {V : Type*} (offDiagonal : Bool → ℕ → ℕ → V → V)
    (diagonal : ℕ → V → V) (s : ℕ × ℕ) : V → V :=
  if s.1 < s.2 then offDiagonal false s.1 s.2
  else if s.2 < s.1 then offDiagonal true s.2 s.1
  else diagonal s.1

/-- Apply the prescribed transforms along successive turns, starting at the
given path. -/
def applyGridPathTurns
    {V : Type*} (turn : ℕ × ℕ → V → V) : ℕ → TwoGridPath m → V → V
  | 0, _, Ψ => Ψ
  | j + 1, Γ, Ψ =>
    let next := Γ.nextTurn
    applyGridPathTurns turn j next.2 (turn next.1 Ψ)

/-- A root count bound after turning from the first path to `Γ`, with an initial
bound and a common factor for each square traversed. -/
def gridPathDatumRootCountBound (Γ : TwoGridPath m)
    (turnRootCount initialRootCount : ℕ) : ℕ :=
  turnRootCount ^ #Γ.squares * initialRootCount

/-- The traversal to the last path makes one turn per square of the whole grid. -/
lemma gridPathDatumRootCountBound_last (m turnRootCount initialRootCount : ℕ) :
    gridPathDatumRootCountBound (TwoGridPath.last m) turnRootCount initialRootCount =
      turnRootCount ^ m ^ 2 * initialRootCount := by
  simp [gridPathDatumRootCountBound, TwoGridPath.squares_last, sq]

/-- The product of the transfer scalars on the squares between the given path and the last path. -/
def turnsPeriodFactor (Γ : TwoGridPath m) (c : ℕ × ℕ → T → ℂˣ) : T → ℂˣ :=
  ∏ s ∈ (range m ×ˢ range m) \ Γ.squares, c s

/-- If each turn transfers periods, the traversal from the first path to the last
transfers periods with the product of the square scalars. -/
theorem transfersGridPeriods_first_last
    {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
    {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ} {twist : X → T}
    {k : T → ℕ} {c : ℕ × ℕ → T → ℂˣ}
    {turn : ℕ × ℕ → ((θ : T) → F θ) → ((θ : T) → F θ)}
    (h_turn : ∀ s ∈ range m ×ˢ range m, ∀ Γ' Γ : TwoGridPath m, Γ'.Turn s Γ →
      TransfersGridPeriods admissible period twist Γ' Γ k (c s) (turn s)) :
    TransfersGridPeriods admissible period twist (.first m) (.last m) (k ^ m ^ 2)
      (turnsPeriodFactor (.first m) c) (applyGridPathTurns turn (m ^ 2) (.first m)) := by
  simp only [turnsPeriodFactor, TwoGridPath.squares_first, sdiff_empty]
  have h_squareCount : #(range m ×ˢ range m) = m ^ 2 := by simp [sq]
  rw [← h_squareCount]
  apply TwoGridPath.turn_induction
    (motive := fun Γ S ↦ TransfersGridPeriods admissible period twist Γ (.last m) (k ^ #S)
      (∏ s ∈ S, c s) (applyGridPathTurns turn #S Γ))
  · simpa [applyGridPathTurns] using
      (TransfersGridPeriods.refl (admissible := admissible) (period := period) (twist := twist) (.last m))
  · intro Γ S hΓ hs ih
    rw [card_insert_of_notMem hs, prod_insert hs, pow_succ']
    exact (h_turn Γ.nextTurnSquare hΓ.mem_product Γ Γ.nextTurnPath hΓ).trans ih

/-- Choosing a scalar for each square and traversing the grid gives a
first-to-last transfer with the product of the reference norms, up to a
common integer power of the modulus. -/
theorem exists_transfersGridPeriods_first_last_of_modulusNormPowers
    {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
    {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ} {twist : X → T}
    {k : T → ℕ} {q : T → ℕ} (hq : ∀ θ, q θ ≠ 0) {f : ℕ × ℕ → T → ℝ}
    {turn : ℕ × ℕ → ((θ : T) → F θ) → ((θ : T) → F θ)}
    (h_turn : ∀ s ∈ range m ×ˢ range m, ∃ c : T → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower q (fun θ ↦ (c θ : ℂ)) (f s) ∧
      ∀ Γ' Γ : TwoGridPath m, Γ'.Turn s Γ →
        TransfersGridPeriods admissible period twist Γ' Γ k c (turn s)) :
    ∃ c : T → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower q (fun θ ↦ (c θ : ℂ)) (∏ s ∈ range m ×ˢ range m, f s) ∧
      TransfersGridPeriods admissible period twist (.first m) (.last m) (k ^ m ^ 2)
        c (applyGridPathTurns turn (m ^ 2) (.first m)) := by
  classical
  choose! c hc h_transfer using h_turn
  refine ⟨turnsPeriodFactor (.first m) c, ?_, ?_⟩
  · simpa only [turnsPeriodFactor, TwoGridPath.squares_first, sdiff_empty,
      Finset.prod_fn, Finset.prod_apply, Units.coe_prod] using
      ClassField.HasAbsUpToSomeNormPower.prod hq hc
  · exact transfersGridPeriods_first_last (turn := turn) h_transfer

end ThetaLift

end
