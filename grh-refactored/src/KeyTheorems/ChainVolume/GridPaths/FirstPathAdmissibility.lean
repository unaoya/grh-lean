module

public import AutomorphicTheory.ThetaLift.Grid.FirstPathData
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.ResidueDeterminant

/-!
# Admissibility of the first-path datum

The determinant characters on the upper columns factor through the residue level.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Rows

noncomputable section

namespace ThetaLift

section

open Fintype Finset MatrixAlgebra

variable {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
  [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m : ℕ}

open Matrix in
/-- Factoring the determinant characters on the second column through the
second residue modulus makes the first-path datum invariant at the specified
residue levels. The matrix bound controls the number of roots of unity. -/
private lemma isGridPathDatum_firstPathDatum_of_det_char
    (M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (diagonal : ∀ i, GL (ι (false, i, i)) M.ResidueRing →*
      GL (ι (true, i, i)) M.ResidueRing)
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (ψ : ℕ → MulChar (T true).ResidueRing ℂ)
    (h_char : ∀ b i (g : stdLevel E (ι (true, 0, i))),
      χ (columnEdge true 0 b) (M.reductionGL g).val.det =
        ψ b ((T true).reductionGL g).val.det)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (T z).ResidueRing)
    (lift : ∀ i, Matrix (ι (false, 0, i + 1)) (ι (false, 0, i)) M.ResidueRing)
    (h_lift : ∀ i < m, (lift i).map (Ideal.Quotient.factor (h false)) = reference false i ∧ HasLeftInv (lift i))
    (N : ℕ) (h_bound : ∀ p : Bool × Fin m,
      Fintype.card (Matrix (ι (p.1, 0, p.2)) (ι (p.1, 0, p.2)) M.ResidueRing) ≤ N) :
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level z m) diagonal)
      χ (N ^ (2 * m)) (TwoGridPath.first m).edges
      (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference)) := by
  intro ρ level
  let : IsLocalHom (ρ false) := h_local
  refine isGridPathDatum_firstPathDatum (ι := ι) m level diagonal χ ρ
    reference lift h_lift rfl ?_ ?_
  · intro k h_level U
    have h_action (z : Bool) (b i : ℕ) (hi : i ≤ m) :
        (k (z, 0, i)).map (ρ z) = 1 ∧ χ (columnEdge z 0 b) (k (z, 0, i)).val.det = 1 := by
      cases z
      · have hk : k (false, 0, i) = 1 := by
          simpa [level, gridNodeResidueLevel] using h_level false i hi
        simp [hk]
      have hk : (k (true, 0, i)).map (Ideal.Quotient.factor (h true)) = 1 :=
        gridNodeResidueLevel_le_ker (ι := ι) (ρ true) (true, 0, i) (h_level true i hi)
      refine ⟨hk, ?_⟩
      simpa [hk] using Modulus.det_char_eq_of_reductionGL (h true)
        (χ (columnEdge true 0 b)) (ψ b) (h_char b i) (k (true, 0, i))
    have h_red (z : Bool) (i : ℕ) (hi : i ≤ m) :
        (k (z, 0, i)).map (ρ z) = 1 :=
      (h_action z 0 i hi).1
    have h_prod : gridEdgeCharProd χ k (TwoGridPath.first m).edges = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.1 he
      simp [(h_action z i i hi.le).2, (h_action z i (i + 1) hi).2]
    exact firstPointDatum_gridTupleAction ρ m reference χ k h_red h_prod U
  · exact card_firstPathLevelCosets_le (ι := ι) (m := m)
      (fun p ↦ level p.1 p.2) h_bound

end

open Matrix in
/-- The initial data are admissible when the two upper-column residue characters come from the same tame part. -/
lemma isGridPathDatum_firstPathDatum_of_tame_columns
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {m : ℕ}
    (M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (diagonal : ∀ i, GL (ι (false, i, i)) M.ResidueRing →*
      GL (ι (true, i, i)) M.ResidueRing)
    (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    {chosen : Set (FinPlace E)} (h_base : ∀ w ∉ chosen, base w = 1)
    (h_M : chosen ⊆ M.places) (h_T : chosen ⊆ (T true).places)
    {a : ℕ → AutChar E} {weight : ℕ → NumberField.InfinitePlace E → ℤ}
    (h_weight : ∀ b, (a b).HasWeight (weight b) (gridLiftTamePart base twist false b))
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (T z).ResidueRing)
    (lift : ∀ i, Matrix (ι (false, 0, i + 1)) (ι (false, 0, i)) M.ResidueRing)
    (h_lift : ∀ i < m, (lift i).map (Ideal.Quotient.factor (h false)) = reference false i ∧ HasLeftInv (lift i))
    (N : ℕ) (h_bound : ∀ p : Bool × Fin m,
      Fintype.card (Matrix (ι (p.1, 0, p.2)) (ι (p.1, 0, p.2)) M.ResidueRing) ≤ N) :
    let χ := gridEdgeResidueCharacter M (gridLiftTamePart base twist)
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level z m) diagonal)
      χ (N ^ (2 * m)) (TwoGridPath.first m).edges
      (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference)) := by
  intro χ
  refine isGridPathDatum_firstPathDatum_of_det_char (ι := ι) M T h h_local diagonal χ
    (fun b ↦ (T true).charOfTamePart (gridLiftTamePart base twist false b))
    ?_ reference lift h_lift N h_bound
  intro b i g
  have h_det (S : Modulus E) (hS : chosen ⊆ S.places) :
      (a b).val (G.det (s := (1 : ι (true, 0, i) → ℤˣ)) (1, g.val)) =
        S.charOfTamePart (gridLiftTamePart base twist false b) (S.reductionGL g).val.det := by
    refine (h_weight b).apply_det_eq_charOfTamePart (fun w hw ↦ ?_) g
    simp [gridLiftTamePart, h_base w (fun hw' ↦ hw (hS hw'))]
  simpa [χ, gridEdgeResidueCharacter, IsGridVerticalEdge] using
    (h_det M h_M).symm.trans (h_det (T true) h_T)

end ThetaLift

end
