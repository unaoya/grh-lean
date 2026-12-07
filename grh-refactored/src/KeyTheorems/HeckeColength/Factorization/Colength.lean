module

public import Foundations.LinearAlgebra.Colength
public import KeyTheorems.HeckeColength.Factorization.EndDeterminants
public import KeyTheorems.HeckeColength.Factorization.NearInverse

/-!
# Colength of the edge restriction followed by the pairing

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open Analysis FormalSeries MatrixAlgebra NumberFields SchurModule Selmer

@[expose] public section



noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

/-- The elementary divisors of the operator factored through the functions on edges. Let `T` be a
Frobenius cycle with `N` letters whose prime `p = T.p` is not a unit of `O`. Forms have `k`
variables and degree `n` in each letter, and their monomials are indexed by `Exponents N k n`. Let
the degree be large for the size `r` of the first block and the proportion `θ ∈ (0, 1]` of
exceptional elementary divisors. Let `Ed` be a finite set of edges, let `H` index a basis of the
free module `O ^ H` of coefficients, and let `V` be a finite set of origins. A pair `e ∈ H × Ed` has
the origin `src e ∈ V` with basis change `g e`, and for the dual edge the origin `src' e ∈ V` with
basis change `g' e`. On both sides every pair of a point of `V` and a coset of the parahoric
subgroup of `GL_k(W)` with blocks `r` and `k - r` occurs, and there are no more pairs than that. The
weights `b` pair forms, with `b * b' = p ^ (N c₀)` for `c₀ = T.multinomialExponent k` (`hb`), and
`u` assigns to each edge an invertible matrix on `O ^ H`. Let `A` be the restriction to edges,
followed by the pairing with the functions restricted to the dual edges. Then the image of `A` plus
`p ^ m O ^ (V × exponents)` has colength dividing `p ^ l` (`MatrixAlgebra.ColengthDvd`) with `l` at most
`c_div + 2 N c₀ + θ m` times `|V × exponents|`, where `c_div = divisorConstant N T.P k n r`. -/
lemma colengthDvd_range_pairingMap_mul_edgeRestriction {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] {src src' : H × Ed → V} {g g' : H × Ed → GL (Fin k) W} (u : Ed → GL H O)
    (h_origin : Surjective fun e : H × Ed ↦ ((src e, ↑(g e)⁻¹) : V × ParahoricCosets W k r))
    (h_dual : Surjective fun e : H × Ed ↦ ((src' e, ↑(g' e)⁻¹) : V × ParahoricCosets W k r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) (m : ℕ) :
    ∃ exponent : ℕ, (exponent : ℝ) ≤
      (elementaryDivisorConstant N T.P k n r T.frobExp + θ * m) *
        (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      ColengthDvd ⊤
        ((pairingMap u b (T.edgeRestriction n r src' g') *
          T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ exponent) := by
  let c₂ : ℕ := 2 * (N * T.multinomialExponent k)
  obtain ⟨C, S, Av, hC⟩ := T.exists_edgeConditionData hp h_large hb.adjoint
  -- The two ends have small colength: the columns of `Q` and `Q'` are bases of the functions that
  -- depend only on the origin, for the edges and for the dual edges. Between them lie few further
  -- generators, and the colengths add along `d'ᵀ * (pairingMap u b Q' * Q) * d`.
  let D : ℕ := ⌊divisorConstant N T.P k n r * Fintype.card (Exponents N k n)⌋₊
  have hD : (D : ℝ) ≤ divisorConstant N T.P k n r * Fintype.card (Exponents N k n) :=
    Nat.floor_le (mul_nonneg (divisorConstant_nonneg N T.P k n r) (Nat.cast_nonneg _))
  obtain ⟨Q, R, d, hQ : Q.mulVecLin.range ≤ T.originFunctions n r src g, hR : R * Q = 1,
      hQd : Q * d = T.edgeRestriction n r src g,
      hd : d.det ∣ T.sqrtPrime ^ (Fintype.card V * D)⟩ := T.exists_basis_det_dvd h_large.block_pos h_large.two_mul_block_le hp h_origin
  obtain ⟨Q', R', d', hQ' : Q'.mulVecLin.range ≤ T.originFunctions n r src' g', hR' : R' * Q' = 1,
      hQd' : Q' * d' = T.edgeRestriction n r src' g',
      hd' : d'.det ∣ T.sqrtPrime ^ (Fintype.card V * D)⟩ := T.exists_basis_det_dvd h_large.block_pos h_large.two_mul_block_le hp h_dual
  have h_ends : d'ᵀ.det * d.det ∣ (T.p : O) ^ (Fintype.card V * D) := by
    rw [det_transpose, ← T.sqrtPrime_sq, ← pow_mul, two_mul, pow_add]
    exact mul_dvd_mul hd' hd
  obtain ⟨s, hs : (#s : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponents N k n)), hs_span⟩ :=
    hC.exists_finset_smul_top_le_range_sup_span hp h_large.two_le_rank hb u hR hR'
      (fun ψ hψ ↦ mem_valuedIn.2 (fun e ↦ T.apply_mem_allEdgesForms h_origin (hQ hψ) e))
      (fun ψ hψ ↦ mem_valuedIn.2 (fun e ↦ T.apply_mem_allEdgesForms h_dual (hQ' hψ) e)) h_card
  let l := Fintype.card V * D + (c₂ * Fintype.card (V × Exponents N k n) + m * #s)
  have h_bound : (l : ℝ) ≤ (divisorConstant N T.P k n r + c₂ + θ * m) *
      (Fintype.card V * Fintype.card (Exponents N k n)) := by
    push_cast [l, Fintype.card_prod]
    calc (Fintype.card V * D +
          (c₂ * (Fintype.card V * Fintype.card (Exponents N k n)) + m * #s) : ℝ)
        ≤ Fintype.card V * (divisorConstant N T.P k n r * Fintype.card (Exponents N k n)) +
            (c₂ * (Fintype.card V * Fintype.card (Exponents N k n)) +
              m * (θ * (Fintype.card V * Fintype.card (Exponents N k n)))) := by gcongr
      _ = (divisorConstant N T.P k n r + c₂ + θ * m) *
            (Fintype.card V * Fintype.card (Exponents N k n)) := by ring
  have h_colength : ColengthDvd ⊤
      ((pairingMap u b (T.edgeRestriction n r src' g') *
        T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ l) := by
    have h_factor :
        pairingMap u b (T.edgeRestriction n r src' g') * T.edgeRestriction n r src g =
          d'ᵀ * (pairingMap u b Q' * Q) * d := by
      simp only [pairingMap, ← hQd, ← hQd', transpose_mul, Matrix.mul_assoc]
    rw [h_factor]
    refine (colengthDvd_mul_mul_of_smul_top_le d'ᵀ _ d hs_span (T.p ^ m)).of_dvd ?_
    -- The bound is the product of two determinants, `p ^ c₂` for each dimension and `p ^ m` for
    -- each element of `s`.
    dsimp only [l]
    rw [pow_add _ (Fintype.card V * D)]
    calc d'ᵀ.det * (((T.p : O) ^ c₂) ^ Fintype.card (V × Exponents N k n) *
          (d.det * ((T.p : O) ^ m) ^ #s))
        = d'ᵀ.det * d.det * (T.p : O) ^ (c₂ * Fintype.card (V × Exponents N k n) + m * #s) := by
          ring
      _ ∣ _ := mul_dvd_mul_right h_ends _
  refine ⟨l, ?_, h_colength⟩
  simpa only [elementaryDivisorConstant, c₂, FrobeniusCycle.multinomialExponent,
    Nat.cast_mul, Nat.cast_ofNat] using h_bound

end FrobeniusCycle

end HeckeColength

end
