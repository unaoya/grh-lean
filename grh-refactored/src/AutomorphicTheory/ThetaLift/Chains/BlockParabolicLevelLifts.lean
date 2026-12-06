module

public import AutomorphicTheory.AutomorphicForm.General.ParabolicLevels
public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-!
# The terminal level and first-block action of a theta chain

The block-parabolic action law places the terminal lift at the level that fixes the
chosen reductions. The first-block action on the source is right translation at
the terminal lift by an integral adelic point.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open LevelPlaces Matrix Fin Units

variable {E R T : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (S : LevelPlaces E) (m : ℕ)
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (ρ : Representation ℂ (S.ChosenGL R) V)
  (L : V →ₗ[ℂ] AlgForm (BlockIndex R T m) κ e)
  (ψ : (x : S.ChosenIndex ⊕ S.TwistIndex) → Fin m → MulChar (ResField (S.placeAt x)) ℂ)

local notation "Y" => BlockIndex R T m
local notation "H" => blockParabolicResidueLevel S.placeAt (blockNumber (R := R) (T := T) m)

/-- Lift the prescribed matrix on the first block at the chosen places, with identity reduction
on the other blocks and at the twist places. The previous name `AdmissibleData.firstBlockLift`
referred to this lift on the terminal space of the lower theta chain. -/
def liftFirstBlockResidue (s : S.ChosenGL R) :
    stdLevel E Y :=
  liftResidue (firstBlockHom S (BlockIndex.firstBlock (T := T) m) s)

/-- The terminal lift intertwines an integral translation with the action of the first
block on the source and the determinant characters of the remaining diagonal blocks. -/
def HasBlockParabolicLiftLaw : Prop :=
  ∀ (s : S.ChosenGL R) (v : V) (k : stdLevel E Y)
    (g : ∀ x : S.ChosenIndex ⊕ S.TwistIndex, GL Y (ResField (S.placeAt x))),
    stdLevel.reduceFamily S.placeAt k = g →
    (∀ x, (g x).val.BlockTriangular (blockNumber m)) →
    (∀ x : S.ChosenIndex, (g (.inl x)).val.submatrix
      (BlockIndex.firstBlock m) (BlockIndex.firstBlock m) = (s x).val) →
    algFormRep κ e k.val (L v) =
      (∏ x, ∏ l : Fin m, ψ x l ((g x).val.toSquareBlock (blockNumber m) l.succ).det) •
        L (ρ s v)

/-- At `liftFirstBlockResidue S m s`, right translation of `L v` is `L (ρ s v)`.
The later diagonal blocks are identities, so their determinant characters are one. -/
lemma algForm_firstBlockLift (h_action : HasBlockParabolicLiftLaw S m ρ L ψ)
    (s : S.ChosenGL R) (v : V) :
    L (ρ s v) =
      algFormRep κ e (liftFirstBlockResidue (T := T) S m s).val
        (L v) := by
  let g := firstBlockHom S (BlockIndex.firstBlock (T := T) m) s
  have h_row (x : S.ChosenIndex ⊕ S.TwistIndex) (a b : Y) (ha : blockNumber m a ≠ 0) :
      g x a b = if a = b then 1 else 0 := by
    cases x with
    | inl x => exact extendGL_apply_of_notMem_range _ (s x) (by rwa [← blockNumber_eq_zero_iff]) b
    | inr x => rfl
  have h_first (x : S.ChosenIndex) : (g (.inl x)).val.submatrix (BlockIndex.firstBlock m)
      (BlockIndex.firstBlock m) = (s x).val := submatrix_extendGL _ (s x)
  have h_tri (x : S.ChosenIndex ⊕ S.TwistIndex) : (g x).val.BlockTriangular (blockNumber m) := by
    intro a b hab
    rw [h_row x a b (Fin.ne_zero_of_lt hab), ite_eq_right fun h_eq : a = b ↦ hab.ne (by rw [h_eq])]
  have h_block (x : S.ChosenIndex ⊕ S.TwistIndex) (l : Fin m) :
      (g x).val.toSquareBlock (blockNumber m) l.succ = 1 := by
    simp +contextual [← ext_iff, one_apply, toSquareBlock_def, h_row]
  simpa [h_block, liftFirstBlockResidue] using
    (h_action s v (liftResidue g) g (reduceFamily_liftResidue g)
    h_tri h_first).symm

/-- The terminal action law imposes the residual character on the parabolic level
with trivial reduction at the chosen places. -/
lemma mem_levelSpace_of_blockParabolicLiftLaw (χ : H →* ℂ)
    (h_action : HasBlockParabolicLiftLaw S m ρ L ψ)
    (hχ : ∀ g : H, χ g = ∏ x, ∏ l : Fin m,
      ψ x l ((g.val x).val.toSquareBlock (blockNumber m) l.succ).det) (v : V) :
    L v ∈ levelSpace (algFormRep κ e) (levelOf S.placeAt H)
      (χ.comp (levelOf.reduction S.placeAt H)) := by
  refine mem_levelSpace.2 fun k ↦ ?_
  obtain ⟨hk, hg_mem⟩ := mem_levelOf.1 k.prop
  let g := stdLevel.reduceFamily S.placeAt ⟨k.val, hk⟩
  have h_tri (x : S.ChosenIndex ⊕ S.TwistIndex) : (g x).val.BlockTriangular (blockNumber m) :=
    mem_parabolic_of_mem_blockParabolicResidueLevel hg_mem x
  have h_first (x : S.ChosenIndex) : (g (.inl x)).val.submatrix (BlockIndex.firstBlock m)
      (BlockIndex.firstBlock m) = ((1 : S.ChosenGL R) x).val := by
    have h_id : g (.inl x) = 1 :=
      Subgroup.mem_bot.1 ((Subgroup.mem_pi Set.univ).1 hg_mem (.inl x) (Set.mem_univ _))
    rw [h_id]
    exact submatrix_one_embedding _
  have h_char : χ (levelOf.reduction S.placeAt H k) =
      ∏ x, ∏ l : Fin m, ψ x l ((g x).val.toSquareBlock (blockNumber m) l.succ).det :=
    hχ ⟨g, hg_mem⟩
  refine (h_action 1 v ⟨k.val, hk⟩ g rfl h_tri h_first).trans ?_
  rw [map_one, Module.End.one_apply, MonoidHom.comp_apply, h_char]

/-- The map with the block-parabolic action law and character `χ`, valued in forms of that level. -/
def blockParabolicLevelLift (χ : H →* ℂ) (h_action : HasBlockParabolicLiftLaw S m ρ L ψ)
    (hχ : ∀ g : H, χ g = ∏ x, ∏ l : Fin m,
      ψ x l ((g.val x).val.toSquareBlock (blockNumber m) l.succ).det) :
    V →ₗ[ℂ] LevelPlaces.LevelForm S H χ κ e :=
  L.codRestrict _ (mem_levelSpace_of_blockParabolicLiftLaw S m (ρ := ρ) (L := L) (ψ := ψ) χ h_action hχ)

/-- Forgetting the level of the lift gives its original value. -/
@[simp] lemma blockParabolicLevelLift_apply (χ : H →* ℂ) (h_action : HasBlockParabolicLiftLaw S m ρ L ψ)
    (hχ : ∀ g : H, χ g = ∏ x, ∏ l : Fin m,
      ψ x l ((g.val x).val.toSquareBlock (blockNumber m) l.succ).det)
    (v : V) (g : Gf E Y) :
    (blockParabolicLevelLift (R := R) (T := T) S m ρ L ψ χ h_action hχ v).val.val g = (L v).val g := rfl

/-- The first block action on the source is right translation of the level-valued lift
by the finite adelic point reducing to the first block action. -/
lemma blockParabolicLevelLift_apply_firstBlock (χ : H →* ℂ) (h_action : HasBlockParabolicLiftLaw S m ρ L ψ)
    (hχ : ∀ g : H, χ g = ∏ x, ∏ l : Fin m,
      ψ x l ((g.val x).val.toSquareBlock (blockNumber m) l.succ).det)
    (s : S.ChosenGL R) (v : V) (g : Gf E Y) :
    (blockParabolicLevelLift (R := R) (T := T) S m ρ L ψ χ h_action hχ (ρ s v)).val.val g =
      (blockParabolicLevelLift (R := R) (T := T) S m ρ L ψ χ h_action hχ v).val.val
        (g * (liftFirstBlockResidue (T := T) S m s).val) := by
  exact congrArg (fun f : AlgForm (E := E) Y κ e ↦ f.val g) (algForm_firstBlockLift S m ρ L ψ h_action s v)

end ThetaLift

end
