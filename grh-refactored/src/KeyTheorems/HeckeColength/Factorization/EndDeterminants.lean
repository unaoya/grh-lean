module

public import KeyTheorems.HeckeColength.DeepForms.Dimension
public import KeyTheorems.HeckeColength.Pairing.Edges

/-!
# Determinants of the end matrices in the edge factorization

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section



noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

omit [CharZero O] in
variable {T} in
/-- Let `T` be a Frobenius cycle with `N` letters (ring maps `W → O`) whose prime `p = w ^ 2`,
`w = T.sqrtPrime`, is not a unit of `O`. Forms have `k` variables and degree `n` in each letter, and
their monomials are indexed by `Exponents N k n`. Let `0 < r ≤ k / 2`. The edge `e ∈ E` has
the origin `src e ∈ X` and the basis change `g e`, and every edge from every origin occurs: each
pair of a point of `X` and a coset of the parahoric subgroup of `GL_k(W)` with blocks `r` and
`k - r` is `(src e, (g e)⁻¹)` for some `e`. The columns of a matrix `Q` with a left inverse lie
in `T.originFunctions`. The inclusion `T.edgeRestriction` of the integral functions on origins
is `Q * d`, where `det d`
divides `w ^ l` and `l` is at most `c_div = divisorConstant N T.P k n r` times the rank.
The former `IsLargeDegree.exists_basis_det_dvd` obtained this bound from the large-degree conditions. -/
lemma exists_basis_det_dvd {r : ℕ} (hr : 0 < r) (hk : 2 * r ≤ k)
    (hp : ¬IsUnit (T.p : O)) {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r)) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      Q.mulVecLin.range ≤ T.originFunctions n r src g ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ⌊divisorConstant N T.P k n r * Fintype.card
        (Exponents N k n)⌋₊) := by
  have h_char : CharP (ResidueField O) (T.map (residue O)).p := T.charP_residueField hp
  obtain ⟨x, hx : ∀ β : Exponents N k n, T.depth k n r β ≤ x⟩ := Finite.exists_le (T.depth k n r)
  obtain ⟨Q, R, d, hQ : ∀ φ : X × Exponents N k n → O, Q *ᵥ φ ∈ T.originFunctions n r src g,
      hR, hQd, hd : d.det ∣ T.sqrtPrime ^ (Fintype.card X * ∑ δ ∈ range x,
        finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)))⟩ :=
    T.exists_originFunctions_factorization_det_dvd h_surj hx
  have h_count :
      ∑ δ ∈ range x, finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)) ≤
        ⌊divisorConstant N T.P k n r * Fintype.card (Exponents N k n)⌋₊ :=
    Nat.le_floor <| by
      simpa only [Nat.cast_sum, Fintype.card_fun, ZMod.card, Nat.cast_pow, FrobeniusCycle.P,
        FrobeniusCycle.map] using (T.map (residue O)).sum_finrank_deepForms_le n hr hk x
  exact ⟨Q, R, d, Set.range_subset_iff.2 hQ, hR, hQd,
    hd.trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ h_count))⟩

end ValuationRing

end FrobeniusCycle

end HeckeColength

end
