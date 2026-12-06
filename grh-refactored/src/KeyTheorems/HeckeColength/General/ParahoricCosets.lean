module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups

/-!
# Cosets of a parahoric with two blocks

## Relation to the literature

Source: undetermined. General statements that are not specific to this proof; no reference is
recorded here.
-/

open MatrixAlgebra

@[expose] public section



namespace HeckeColength

/-- For natural `r`, the labelling of the indices `b : Fin k` that is `0` if `b < r` and `1`
otherwise. -/
def twoBlock (k r : ℕ) (b : Fin k) : ℕ := if (b : ℕ) < r then 0 else 1

/-- The left cosets of the parahoric subgroup with blocks of sizes `r` and `k - r`. For `r ≤ k` they
index the edges into the lattice `W ^ k`, that is, the sublattices that contain `𝔪 W ^ k`, for the
maximal ideal `𝔪` of `W`, and have a quotient of dimension `r` over the residue field: the
parahoric subgroup is the stabilizer of one of them. As matrices act transposed, the same cosets
index the edges from a lattice, which is how they are used here. -/
abbrev ParahoricCosets (W : Type) [CommRing W] [IsLocalRing W] (k r : ℕ) : Type :=
  GL (Fin k) W ⧸ parahoric W (twoBlock k r)

end HeckeColength
