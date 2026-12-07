module

public import KeyTheorems.HeckeColength.Pairing.Edges
public import KeyTheorems.HeckeColength.Pieri.RootLemma
public import Foundations.PowerSeries.General.Algebra.HomogeneousMonomials

/-!
# Divisibility of the coefficients at large defect

Forms in the halfway lattices of all edges have coefficients divisible by
a power of the square root of the prime at the monomials of large defect.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section



noncomputable section

namespace HeckeColength

open MvPolynomial Matrix IsLocalRing Function Module Finset Fintype Ideal

namespace FrobeniusCycle

/-! ### Large defect -/

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
variable (T : FrobeniusCycle N W O) [IsDomain O] [CharZero O]
variable {a r : Fin k}

/-- A large defect forces a divisible coefficient. Let `O` be a domain of characteristic zero, `T` a
Frobenius cycle and `w = T.sqrtPrime`, so `w ^ 2 = p`. Let `a < r` be indices of variables, so `a`
is in the first and `r` in the second of the blocks `b < r`, `b ≥ r`. In a letter `s` let
`(u_s, ū_s)` be `(r, a)` if `s` is even and `(a, r)` if it is odd. The defect of `β` at the letter
`i`, which is its weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N)
(β_s(u_s) - β_s(ū_s)) / (q - 1)`, for `P = p ^ T.frobExp` and `q = P ^ N`.

If `w ^ m` divides `w ^ depth β * (ρ(g) F) β` for all `g` and `β`, where `ρ = T.letterRep n`, then
`w ^ (m + j)` divides it at the exponents `β` of defect at least `3 j`. -/
lemma pow_add_dvd_of_le_defect {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
  -- The depth rises by `1` along the root `(a, r)` in each letter.
  have h_depth (δ : Exponents N k n) : (exponentOf δ).weight (fun x : Fin k × ZMod N ↦
      (T.deepIndicator r x : ℝ)) = T.depth k n r δ := by simp [depth, Finsupp.weight_eq_sum]
  have h_step (s : ZMod N) :
      (T.deepIndicator r (T.rootVar a r s) : ℝ) - T.deepIndicator r (T.rootVar r a s) = 1 := by
    by_cases h_even : T.isEven s <;> simp [deepIndicator, rootVar, h_even, ha]
  have h_translates (γ : GL (Fin k) W) (_ : γ ∈ rootSL W a r) :
      T.polyAction γ (polyOfCoeffs (T.letterRep n g *ᵥ F)) ∈
        gaussFiltration (adicFiltration T.sqrtPrime)
          (fun x : Fin k × ZMod N ↦ (T.deepIndicator r x : ℝ)) m := by
    rw [polyAction_polyOfCoeffs, mulVec_mulVec, ← map_mul, polyOfCoeffs, LinearMap.sum_apply]
    refine _root_.sum_mem fun δ _ ↦ monomial_mem_gaussFiltration ?_
    change T.sqrtPrime ^ ⌈m - (exponentOf δ).weight fun x ↦ (T.deepIndicator r x : ℝ)⌉₊ ∣ _
    rw [h_depth, Nat.ceil_sub_natCast, Nat.ceil_natCast]
    exact pow_sub_dvd_of_pow_dvd_pow_mul T.sqrtPrime_ne_zero (hF (γ * g) δ)
  -- Hence the depth may be lowered by a third of the defect.
  set defect : ℝ := (exponentOf β).weight (T.defectWeight i a r) with h_defect
  have h_gain : T.sqrtPrime ^ ⌈m - (T.depth k n r β - defect / 3)⌉₊ ∣ (T.letterRep n g *ᵥ F) β := by
    simpa [h_defect, weight_sub_defectWeight_div_three, h_depth, polyOfCoeffs, coeff_sum] using
      T.mem_gaussFiltration_sub_defect_div_three i ha.ne h_step h_translates (exponentOf β)
  have h_exponent : m + j ≤ T.depth k n r β + ⌈m - (T.depth k n r β - defect / 3)⌉₊ := by
    rify
    linarith [Nat.le_ceil (m - (T.depth k n r β - defect / 3))]
  exact (pow_dvd_pow T.sqrtPrime h_exponent).trans
    (by simpa only [pow_add] using mul_dvd_mul_left _ h_gain)

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` the square root of the prime of
the Frobenius cycle `T`, and `a < r` indices of variables, one in each of the blocks `b < r`,
`b ≥ r`. Let `v` lie in `T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`,
the power `w ^ m` divides all coefficients of `Δ ρ(γ) h` for every `γ ∈ GL_k(W)`. Here
`ρ = T.letterRep n` and `Δ = T.depthScaling k n r` multiplies the coefficient at `β` by
`w ^ depth β`. Let `g` be block diagonal (`levi`). If `β` has defect at least `3 j` at the letter
`i`, that is, `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) - β_s(ū_s)) / (q - 1) ≥ 3 j` with
`(u_s, ū_s)` equal to `(r, a)` for even and `(a, r)` for odd `s` (`T.defectWeight i a r`;
`P = p ^ T.frobExp`, `q = P ^ N`), then `w ^ j` divides the coefficient at `β` of `ρ(g) v`. -/
lemma pow_dvd_letterRep_mulVec_of_mem_allEdgesForms (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {j : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ j ∣ (T.letterRep n g *ᵥ v) β := by
  obtain ⟨m, F, hvF : T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ F, h_dvd⟩ := hv
  have h_normalized (γ : GL (Fin k) W) (δ : Exponents N k n) :
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r δ * (T.letterRep n γ *ᵥ F) δ := by
    simpa only [depthScaling_mulVec_apply] using h_dvd γ δ
  have h_translate : T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β =
      T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β :=
    calc T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β
      _ = (T.letterRep n g *ᵥ T.depthScaling k n r *ᵥ F) β := by simp [← hvF, mulVec_smul]
      _ = T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
          rw [mulVec_mulVec, ← (T.commute_depthScaling_letterRep hg).eq, ← mulVec_mulVec,
            depthScaling_mulVec_apply]
  rw [← mul_dvd_mul_iff_left (pow_ne_zero m T.sqrtPrime_ne_zero), ← pow_add, h_translate]
  exact T.pow_add_dvd_of_le_defect i ha h_normalized hβ

/-- Let `O` be a domain of characteristic zero. The forms in the halfway lattices of all edges
(`allEdgesForms`) satisfy the conditions on an edge (`defectConditions`): their block diagonal
translates have, modulo `sqrtPrime ^ c`, no term of defect above `3 c*` along the root `(a, r)`,
where `c* = 3 k c` is `defectThreshold k c` and `a < r` are indices, one in each block. -/
lemma allEdgesForms_le_defectConditions (ha : a < r) (c : ℕ) :
    T.allEdgesForms k n r ≤ T.defectConditions n a r (span {T.sqrtPrime ^ c})
      (3 * defectThreshold k c) := by
  rintro v hv g hg β ⟨i, h_defect :
    (3 * defectThreshold k c : ℝ) < (exponentOf β).weight (T.defectWeight i a r)⟩
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  exact mem_span_singleton.2
    (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg (j := c) (by linarith))

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` (so `w ^ 2 = p`) and
`ρ = T.letterRep n`. Let `(b, b')` be an edge pairing: `ρ(g)` and `ρ(gᵀ)` are adjoint for
`∑_β h'_β b_β h_β`, and `b_β b'_β` is a fixed power of `p` (`IsEdgePairing`). Let `v` lie in
`T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`, the power `w ^ m` divides
all coefficients of `Δ ρ(γ) h` for every `γ`, where `Δ = T.depthScaling k n r`. Let `a < r` be
indices of variables, one in each of the blocks `b < r`, `b ≥ r`, let `g` be block diagonal, and let
`β` have defect above `c* = 3 k c` (`defectThreshold k c`) at the letter `i`. This defect, the
weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) -
β_s(ū_s)) / (q - 1)`, with `(u_s, ū_s) = (r, a)` for even and `(a, r)` for odd `s`,
`P = p ^ T.frobExp`, `q = P ^ N`. Then `w ^ c` divides the pairing, by the weights `b`, of `v` with
the image under `ρ(g)` of the unit vector at `β`. This generalizes the pairing
divisibility bound `IsEdgePairing.pow_dvd_pairing_letterRep` to any adjoint weight. -/
lemma IsEdgeAdjointWeight.pow_dvd_pairing_letterRep {b : Exponents N k n → O}
    (hb : T.IsEdgeAdjointWeight b) (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {c : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : defectThreshold k c < (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ c ∣ v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) := by
  have hg' : transposeGL g ∈ levi W (twoBlock k r) := fun i j hij ↦ hg j i hij.symm
  -- The pairing is `b β` times the coefficient at `β` of the translate of `v` by the transpose.
  have h_pairing : v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) =
      (T.letterRep n (transposeGL g) *ᵥ v) β * b β := by
    rw [hb.dotProduct_letterRep_mulVec]
    simp [dotProduct, Pi.single_apply]
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  rw [h_pairing]
  exact (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg' (h_le.trans hβ.le)).mul_right _

end FrobeniusCycle

end HeckeColength

end
