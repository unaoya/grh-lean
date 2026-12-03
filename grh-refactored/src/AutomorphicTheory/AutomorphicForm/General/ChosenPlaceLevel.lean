module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Containment in the chosen-place level

If a residual subgroup is trivial at the chosen places, its level is contained in the
level imposing trivial reduction at those places.

## Relation to the literature

Source: undetermined.
-/

open Matrix MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace AutomorphicForm

/-- The integral adelic group normalizes the kernel of reduction at the given places. -/
lemma stdLevel_le_normalizer_levelOf_bot {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (w : I → FinPlace E) :
    stdLevel E n ≤ Subgroup.normalizer (levelOf (n := n) w ⊥ : Set (Gf E n)) := by
  intro g hg
  let R := stdLevel.reduceFamily (n := n) w
  have h_ker : (⊥ : Subgroup _).comap R = R.ker := rfl
  rw [levelOf, h_ker]
  exact Subgroup.le_normalizer_map (stdLevel E n).subtype
    (Subgroup.mem_map.2 ⟨⟨g, hg⟩, by simp [Subgroup.normalizer_eq_top], rfl⟩)


section

open MonoidAlgebra Representation

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
  [Fintype n] [DecidableEq n]

/-- On a vector fixed by the kernel of reduction, a group-ring element acts in the same way through
any section of reduction as through the fixed lift `liftResidue`. The section is only a function. -/
lemma asAlgebraHom_mapDomain_liftResidue_eq {ι W : Type*} [Finite ι]
    {w : ι → FinPlace E} [IsConjApart w] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Gf E n) W}
    (r : (∀ i : ι, GL n (ResField (w i))) → stdLevel E n)
    (hr : Function.RightInverse r (stdLevel.reduceFamily w))
    (x : ℂ[∀ i : ι, GL n (ResField (w i))])
    (y : levelSpace ρ (levelOf w (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))))) :
    ρ.asAlgebraHom (mapDomain (fun g ↦ (liftResidue g).val) x) y =
      ρ.asAlgebraHom (mapDomain (fun g ↦ (r g).val) x) y := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [mapDomain_add, hx, hx']
  | single g c =>
    have h := apply_liftResidue_eq
      (χ := (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))) →* ℂ)) y (r g) (hr g)
    simpa using congrArg (c • ·) h

end

end AutomorphicForm

namespace AutomorphicForm.LevelPlaces

open Subgroup

section

variable {E : Type} [Field E] [CMType E]

/-- The product of the general linear groups over the residue fields of the chosen and twisting
places. Reducing an integral finite adelic point at these places gives an element of this group. -/
abbrev ResidueGL (S : LevelPlaces E) (n : Type) [Fintype n] [DecidableEq n] : Type :=
  ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))


/-- The product of the ratios of the indicated determinant characters on two residue
matrix families. The numerator is evaluated on the second family. -/
noncomputable def residueDetCharRatio (S : LevelPlaces E) {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (ψ : ∀ x : S.ChosenIndex ⊕ S.TwistIndex, MulChar (ResField (S.placeAt x)) ℂ)
    (g : S.ResidueGL n) (g' : S.ResidueGL n') : ℂ :=
  ∏ x, ψ x (g' x).val.det / ψ x (g x).val.det

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- If every reduction in `H` is the identity at the chosen places of `S`, then its
level lies in the level of elements trivial at those places. -/
lemma levelOf_le_chosen_of_eq_one (S : LevelPlaces E)
    {H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))}
    (h_one : ∀ g ∈ H, ∀ i, g (.inl i) = 1) :
    levelOf S.placeAt H ≤ levelOf S.chosenPlace ⊥ := by
  intro k hk
  obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
  exact mem_levelOf.2 ⟨h_int, mem_bot.2 (funext fun i ↦ h_one _ h_red i)⟩

end AutomorphicForm.LevelPlaces

end
