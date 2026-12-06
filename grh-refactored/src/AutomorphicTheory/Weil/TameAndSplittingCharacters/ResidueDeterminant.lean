module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Determinant characters under reduction of moduli

Equality on determinants of integral adelic lifts descends to the invertible matrices
over the finer residue ring.

## Relation to the literature
Source: known.
-/

open ClassField Ideal.Quotient Matrix UnitaryGroups

@[expose] public section


namespace NumberFields.Modulus

/-- If two characters agree on the determinants of their reductions from the standard level,
the character at the finer modulus is obtained by reducing the matrix to the coarser modulus.
In the first grid column this supplies the character step of the former
`AdmissibleData.map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel`. -/
lemma det_char_eq_of_reductionGL
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {M N : Modulus E} (h : M.ideal ≤ N.ideal)
    (χ : MulChar M.ResidueRing ℂ) (ψ : MulChar N.ResidueRing ℂ)
    (h_char : ∀ g : stdLevel E n, χ (M.reductionGL g).val.det = ψ (N.reductionGL g).val.det)
    (k : GL n M.ResidueRing) :
    χ k.val.det = ψ (k.map (factor h)).val.det := by
  obtain ⟨g, rfl⟩ := Weil.Rows.reductionGL_surjective k
  have h_reduce : (M.reductionGL g).map (factor h) = N.reductionGL g :=
    Units.ext Modulus.factor_reductionGL
  rw [h_reduce]
  exact h_char g

end NumberFields.Modulus

end
