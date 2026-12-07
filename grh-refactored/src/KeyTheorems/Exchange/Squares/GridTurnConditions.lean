module

public import AutomorphicTheory.ThetaLift.Grid.PathData
public import KeyTheorems.Exchange.Squares.GridTurn

/-!
# Conditions for a turn of grid paths

## Relation to the literature
Source: undetermined.
-/

open Exchange Finset Matrix

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.GridCorner

/-- The character in the matching across a turn is the inverse product of the characters
on the two incoming edges. In the standard grid this is `AdmissibleData.Corner.char`. -/
noncomputable def matchingCharacter {R : Type} [CommRing R] {ι : GridNode → Type} {B T : Type}
    (c : GridCorner ι B T) (χ : GridNode × GridNode → MulChar R ℂ) : MulChar R ℂ :=
  (χ (c.low, c.fst) * χ (c.lowExt, c.snd))⁻¹

variable {ι : GridNode → Type} {B T : Type} (c : GridCorner ι B T)

/-- The sides of the corner are distinct from the preserved edges of the path. -/
structure HasDisjointTurnEdges (w : Finset (GridNode × GridNode)) : Prop where
  /-- The two kept nodes differ. -/
  fst_ne_snd : c.fst ≠ c.snd
  /-- The removed nodes are not on the new edges. -/
  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt
  /-- The other edges avoid the removed nodes and do not end at the added ones. -/
  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]

section TurnSides

variable {R : Type} [CommRing R]
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [Fintype T] [DecidableEq T]

/-- The group actions, edge directions, and characters on the sides of a turn are compatible. -/
structure HasCompatibleTurnSides (G : Subgroup (GridNodeFamily R ι))
    (χ : GridNode × GridNode → MulChar R ℂ) : Prop where
  /-- One old edge is vertical, and the new edge at the same kept node is not. -/
  vertical : IsGridVerticalEdge c.low c.fst ∧ ¬IsGridVerticalEdge c.fst c.high ∨
    IsGridVerticalEdge c.lowExt c.snd ∧ ¬IsGridVerticalEdge c.snd c.highExt
  /-- Opposite edges have the same character. -/
  edgeChar_fst : χ (c.fst, c.high) = χ (c.lowExt, c.snd)
  /-- Opposite edges have the same character. -/
  edgeChar_snd : χ (c.snd, c.highExt) = χ (c.low, c.fst)
  /-- Only the group of `V` acts at `Ṽ`. -/
  apply_highExt (g : GridNodeFamily R ι) (hg : g ∈ G) :
    g c.highExt = blockInlGL c.highEquiv (g c.high)
  /-- The node `V'` is inner: any element `k` may act there, through `k ⊕ 1` at `Ṽ'`. -/
  updateLow_spec (g : GridNodeFamily R ι) (hg : g ∈ G)
      (k : GL (ι c.low) R) :
    c.updateLow g k ∈ G ∧ c.updateLow g k c.low = k ∧
      c.updateLow g k c.lowExt = blockInlGL c.lowEquiv k ∧
      ∀ q : GridNode, q ≠ c.low → q ≠ c.lowExt → c.updateLow g k q = g q

/-- A turn combines the path conditions with the group and character conditions at the corner. -/
structure IsTurn (G : Subgroup (GridNodeFamily R ι))
    (χ : GridNode × GridNode → MulChar R ℂ) (w : Finset (GridNode × GridNode)) : Prop
    extends c.HasDisjointTurnEdges w, c.HasCompatibleTurnSides G χ

end TurnSides

namespace HasDisjointTurnEdges

variable {c} {w : Finset (GridNode × GridNode)}

lemma low_notMem (hc : c.HasDisjointTurnEdges w) : (c.low, c.fst) ∉ w := by grind [→ hc.endpoints_notMem]

lemma lowExt_notMem (hc : c.HasDisjointTurnEdges w) : (c.lowExt, c.snd) ∉ w := by grind [→ hc.endpoints_notMem]

lemma high_notMem (hc : c.HasDisjointTurnEdges w) : (c.fst, c.high) ∉ w := by grind [→ hc.endpoints_notMem]

lemma highExt_notMem (hc : c.HasDisjointTurnEdges w) : (c.snd, c.highExt) ∉ w := by
  grind [→ hc.endpoints_notMem]

end HasDisjointTurnEdges

end ThetaLift.GridCorner
