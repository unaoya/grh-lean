module

public import MainProof.Data.Defs

/-!
# Auxiliary form norm bound

## Relation to the literature

Source: new. The bound records the rounded exponents used for auxiliary forms in this proof.
-/

@[expose] public section


namespace AdmissibleData

/-- `D.x ^ 99 + D.x ^ 202 * D.b ^ 2` is the logarithmic bound on the conjugate squared norms
in the auxiliary spanning theorem. The two terms bound the projection and period norm factors. -/
noncomputable def auxiliaryFormLogNormSqBound {P : CyclotomicTower.Parameters} (D : AdmissibleData P) : ℝ :=
  D.x ^ 99 + D.x ^ 202 * D.b ^ 2

end AdmissibleData
