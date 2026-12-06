module

public import AutomorphicTheory.ThetaLift.DescentPair.BlockMass
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-!
# Terminal level of the Rallis formula

Reindexing the chosen places preserves their Gram contribution. The twist places
at the terminal level supply the remaining factor and its residue cardinality.
-/

open AutomorphicForm ClassField NumberFields Weil

@[expose] public section


open Exchange

namespace ThetaLift

open DiscreteSeries Matrix in
/-- The first-block levels have the same chosen places. The group and residue
ring orders and the Gram factor give the scalar at the terminal level. -/
structure HasRallisTerminalLevel {E Row Tail : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Tail] [DecidableEq Tail]
    {level m : ℕ} (O₀ : DescentPair E Row (Row ⊕ Tail))
    (O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail))
    (indexEquiv : ∀ v, O₀.ChosenIndex ≃ (O v).ChosenIndex)
    (order : MFoldTwist E level m → ℕ → ℕ)
    (matrixCard : MFoldTwist E level m → ℂ) (chosenFactor : ℂ) : Prop where
  chosenPlace_eq : ∀ v i, O₀.chosenPlace i = (O v).chosenPlace (indexEquiv v i)
  initial_incl : O₀.incl = Function.Embedding.inl
  twisted_incl : ∀ v, (O v).incl = Function.Embedding.inl
  groupOrders : ∀ v,
    order v 0 = Fintype.card (GL Row ((O v).levelModulus 1).ResidueRing) ∧
    order v 1 = Fintype.card (GL (Row ⊕ Tail) ((O v).levelModulus 1).ResidueRing) ∧
    order v m = Fintype.card (GL (BlockIndex Row Tail m) ((O v).levelModulus 1).ResidueRing)
  residueCard_eq : ∀ v, Nat.card ((O v).levelModulus 0).ResidueRing = v.normQ
  gramFactor_div_eq : ∀ v, (O v).gramFactor / matrixCard v = chosenFactor * (O v).twistFactor

/-- The chosen contribution to the Gram factor is invariant under a reindexing of
the chosen places: `O₁.chosenFactor = O₂.chosenFactor`. -/
theorem DescentPair.chosenFactor_eq_of_chosenPlace_equiv
    {E Row Col : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (O₁ O₂ : DescentPair E Row Col) (e : O₁.ChosenIndex ≃ O₂.ChosenIndex)
    (h_places : ∀ i, O₁.chosenPlace i = O₂.chosenPlace (e i)) :
    O₁.chosenFactor = O₂.chosenFactor := by
  unfold DescentPair.chosenFactor
  exact Fintype.prod_equiv e _ _ fun i ↦ by rw [h_places i]

/-- The Gram factor at `O₂`, divided by the number of its residue matrices,
is `O₁.chosenFactor * O₂.twistFactor` when the chosen places of the two pairs agree. -/
theorem DescentPair.gramFactor_div_card_eq_of_chosenPlace_equiv
    {E Row Col : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (O₁ O₂ : DescentPair E Row Col) (e : O₁.ChosenIndex ≃ O₂.ChosenIndex)
    (h_places : ∀ i, O₁.chosenPlace i = O₂.chosenPlace (e i)) :
    O₂.gramFactor / Fintype.card (Col × Row → (O₂.levelModulus 1).ResidueRing) =
      O₁.chosenFactor * O₂.twistFactor := by
  rw [O₂.gramFactor_div_card, O₁.chosenFactor_eq_of_chosenPlace_equiv O₂ e h_places]

open DiscreteSeries Matrix in
/-- When the chosen places agree and the twist places enumerate the twist support, the
terminal Rallis level has residue cardinality equal to the twist norm. Its Gram factor,
normalized by the number of residue matrices, is the chosen factor times the twist factor. -/
theorem HasRallisTerminalLevel.of_twistPlaces
    {E Row Tail : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Tail] [DecidableEq Tail]
    {level m : ℕ} {O₀ : DescentPair E Row (Row ⊕ Tail)}
    {O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail)}
    {order : MFoldTwist E level m → ℕ → ℕ} {matrixCard : MFoldTwist E level m → ℂ}
    (chosenEquiv : ∀ v, O₀.ChosenIndex ≃ (O v).ChosenIndex)
    (twistEquiv : ∀ v, (O v).TwistIndex ≃ ↥v.Q)
    (h_chosen : ∀ v i, O₀.chosenPlace i = (O v).chosenPlace (chosenEquiv v i))
    (h_twist : ∀ v i, (O v).twistPlace i = (twistEquiv v i).val)
    (h₀ : O₀.incl = Function.Embedding.inl) (h_incl : ∀ v, (O v).incl = Function.Embedding.inl)
    (h_order : ∀ v,
      order v 0 = Fintype.card (GL Row ((O v).levelModulus 1).ResidueRing) ∧
      order v 1 = Fintype.card (GL (Row ⊕ Tail) ((O v).levelModulus 1).ResidueRing) ∧
      order v m = Fintype.card (GL (BlockIndex Row Tail m) ((O v).levelModulus 1).ResidueRing))
    (h_matrixCard : ∀ v,
      matrixCard v = Fintype.card ((Row ⊕ Tail) × Row → ((O v).levelModulus 1).ResidueRing)) :
    HasRallisTerminalLevel O₀ O chosenEquiv order matrixCard O₀.chosenFactor := by
  refine ⟨h_chosen, h₀, h_incl, h_order, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_eq_nat_card]
    calc
      _ = ∏ i : (O v).TwistIndex, ((O v).twistPlace i).q := by
        simpa only [pow_zero, one_mul] using LevelPlaces.card_levelModulus_residueRing (O v).toLevelPlaces 0
      _ = ∏ i : ↥v.Q, i.1.q := Fintype.prod_equiv (twistEquiv v) _ _ (fun i ↦ by rw [h_twist v i])
      _ = v.normQ := Finset.prod_coe_sort _ _
  · intro v
    rw [h_matrixCard v]
    exact O₀.gramFactor_div_card_eq_of_chosenPlace_equiv (O v) (chosenEquiv v) (h_chosen v)

end ThetaLift
