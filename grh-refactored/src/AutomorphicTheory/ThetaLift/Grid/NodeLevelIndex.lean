module

public import AutomorphicTheory.ThetaLift.Grid.PathData
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Adelic grid node levels and their indices

On the lower first column the index is the order of the full residue group.
At other nodes it is the order of the group over the target residue ring.

## Relation to the literature
Source: known.
-/

open Ideal.Quotient Matrix NumberFields NumberFields.Modulus UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

/-- The cosets of a node's residue level are finite over a finite ring. This applies to the
standard node quotient previously enumerated by `AdmissibleData.fintypeQuotientNodeLevel`. -/
noncomputable instance instFintypeQuotientGridNodeResidueLevel
    {R A : Type*} [CommRing R] [Fintype R] [CommRing A]
    {ι : GridNode → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (reduce : R →+* A) (p : GridNode) :
    Fintype (GL (ι p) R ⧸ gridNodeResidueLevel (ι := ι) reduce p) :=
  .ofFinite _

variable {E : Type} [Field E] [CMType E]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- The adelic level at a grid node, obtained by pulling back its residue level
along the reduction at the given grid modulus. On the lower first column it is the
principal level at that modulus. Elsewhere the reduction to the target must be the identity. -/
noncomputable def gridNodeLevel (grid : Modulus E) {A : Type} [CommRing A]
    (reduce : grid.ResidueRing →+* A) (p : GridNode) : Subgroup (Gf E (ι p)) :=
  grid.levelOfSubgroup (gridNodeResidueLevel (ι := ι) reduce p)

instance instIsLevelGridNodeLevel (grid : Modulus E) {A : Type} [CommRing A]
    (reduce : grid.ResidueRing →+* A) (p : GridNode) :
    IsLevel (gridNodeLevel (ι := ι) grid reduce p) :=
  inferInstanceAs (IsLevel (grid.levelOfSubgroup (gridNodeResidueLevel (ι := ι) reduce p)))

/-- When the target modulus is principal, the level at any grid node reduces to the
identity at that modulus. -/
lemma gridNodeLevel_le_principalLevel {M N : Modulus E} {a : NumberField.RingOfIntegers E}
    (h : M.ideal ≤ N.ideal) (hN : N.ideal = Ideal.span {a}) (p : GridNode) :
    gridNodeLevel (ι := ι) M (factor h) p ≤ principalLevel (ι p) a := by
  rintro _ ⟨k, hk, rfl⟩
  have h_factor : GeneralLinearGroup.map (factor h) (M.reductionGL k) = N.reductionGL k :=
    Units.ext Modulus.factor_reductionGL
  exact (Modulus.mem_principalLevel_iff hN k).2
    (h_factor.symm.trans (gridNodeResidueLevel_le_ker (ι := ι) (factor h) p hk))

/-- The index of the trivial level in the first column is the order of the full residue group. -/
lemma index_gridNodeResidueLevel_firstColumn {M N : Modulus E} (h : M.ideal ≤ N.ideal) (b : ℕ) :
    (gridNodeResidueLevel (ι := ι) (factor h) (false, 0, b)).index =
      Nat.card (GL (ι (false, 0, b)) M.ResidueRing) :=
  Subgroup.index_bot

/-- Away from the lower first column the index is the order of the reduced group. -/
lemma index_gridNodeResidueLevel_of_ne_firstColumn {M N : Modulus E}
    (h : M.ideal ≤ N.ideal) {z : Bool} {a b : ℕ} (h_node : z = true ∨ a ≠ 0) :
    (gridNodeResidueLevel (ι := ι) (factor h) (z, a, b)).index =
      Nat.card (GL (ι (z, a, b)) N.ResidueRing) := by
  have h_onto : (GeneralLinearGroup.map (n := ι (z, a, b)) (factor h)).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun y ↦ by
      obtain ⟨k, rfl⟩ := Weil.Rows.reductionGL_surjective y
      exact ⟨M.reductionGL k, Units.ext Modulus.factor_reductionGL⟩
  have h_level : gridNodeResidueLevel (ι := ι) (factor h) (z, a, b) =
      (GeneralLinearGroup.map (n := ι (z, a, b)) (factor h)).ker := by
    rcases h_node with rfl | ha
    · simp [gridNodeResidueLevel]
    · simp [gridNodeResidueLevel, ha]
  rw [h_level, Subgroup.index_ker, h_onto, Subgroup.card_top]

/-- Away from the lower first column the index depends only on the target modulus of reduction. -/
lemma index_gridNodeResidueLevel_eq_of_same_target {M M' N : Modulus E}
    (h : M.ideal ≤ N.ideal) (h' : M'.ideal ≤ N.ideal)
    {z : Bool} {a b : ℕ} (h_node : z = true ∨ a ≠ 0) :
    (gridNodeResidueLevel (ι := ι) (factor h) (z, a, b)).index =
      (gridNodeResidueLevel (ι := ι) (factor h') (z, a, b)).index :=
  (index_gridNodeResidueLevel_of_ne_firstColumn h h_node).trans
    (index_gridNodeResidueLevel_of_ne_firstColumn h' h_node).symm

end ThetaLift
