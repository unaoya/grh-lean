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

variable {R : Type} [CommRing R] {ι : GridNode → Type} {B T : Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [Fintype T] [DecidableEq T]
    (c : GridCorner ι B T)

/-- The conditions for a corner to turn a path with preserved edges `w`. The group `G`
acts at the nodes, and `χ` gives the determinant characters on the edges. -/
structure IsTurn (G : Subgroup (GridNodeFamily R ι))
    (χ : GridNode × GridNode → MulChar R ℂ) (w : Finset (GridNode × GridNode)) : Prop where
  /-- The two kept nodes differ. -/
  fst_ne_snd : c.fst ≠ c.snd
  /-- The removed nodes are not on the new edges. -/
  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt
  /-- The other edges avoid the removed nodes and do not end at the added ones. -/
  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]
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
    let g' := c.updateLow g k;
    g' ∈ G ∧ g' c.low = k ∧
      g' c.lowExt = blockInlGL c.lowEquiv k ∧ ∀ q : GridNode, q ≠ c.low → q ≠ c.lowExt → g' q = g q

namespace IsTurn

variable {c} {G : Subgroup (GridNodeFamily R ι)} {χ : GridNode × GridNode → MulChar R ℂ}
    {w : Finset (GridNode × GridNode)}

lemma low_notMem (hc : c.IsTurn G χ w) : (c.low, c.fst) ∉ w := by grind [→ hc.endpoints_notMem]

lemma lowExt_notMem (hc : c.IsTurn G χ w) : (c.lowExt, c.snd) ∉ w := by grind [→ hc.endpoints_notMem]

lemma high_notMem (hc : c.IsTurn G χ w) : (c.fst, c.high) ∉ w := by grind [→ hc.endpoints_notMem]

lemma highExt_notMem (hc : c.IsTurn G χ w) : (c.snd, c.highExt) ∉ w := by
  grind [→ hc.endpoints_notMem]

end IsTurn

end ThetaLift.GridCorner
