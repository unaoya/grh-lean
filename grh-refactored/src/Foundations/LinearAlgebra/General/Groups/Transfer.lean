module

public import Mathlib.GroupTheory.Transfer

/-!
# Transfer and homomorphisms of the target group

## Relation to the literature

Source: known. Transfer is natural in the commutative target group, by its product formula
on a left transversal (`MonoidHom.transfer_def` in Mathlib).
-/

open Subgroup

public section

namespace MonoidHom

/-- Postcomposition with `g` commutes with transfer from a subgroup of finite index. -/
lemma transfer_comp {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {H : Subgroup G} [H.FiniteIndex] (f : H →* A) (g : A →* B) :
    (g.comp f).transfer = g.comp f.transfer := by
  ext x
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def _ default, MonoidHom.transfer_def _ default]
  simp [Subgroup.leftTransversals.diff, map_prod]

end MonoidHom

end
