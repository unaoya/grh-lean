module

public import KeyTheorems.HeckeColength.General.ParahoricCosets
public import Foundations.LinearAlgebra.General.Groups.BesselGroups

/-!
# Root subgroups of the general linear group

The determinant-one subgroup in two coordinates lies in the Levi subgroup when the labels agree.

## Relation to the literature

Source: undetermined. General statements that are not specific to this proof; no reference is
recorded here.
-/

open MatrixAlgebra

@[expose] public section



namespace HeckeColength

open Matrix

variable {W : Type} [CommRing W] [IsLocalRing W] {k : ℕ} {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

omit [IsLocalRing W] in
lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ :=
  fun _ hg i j hij ↦ (hg.1 i j (by grind)).trans (one_apply_ne (ne_of_apply_ne τ hij))

end HeckeColength

end
