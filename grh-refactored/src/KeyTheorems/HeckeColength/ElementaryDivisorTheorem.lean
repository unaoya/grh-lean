module

public import KeyTheorems.HeckeColength.Factorization.Colength
public import KeyTheorems.HeckeColength.Pairing.OperatorFactorization

/-!
# Elementary divisors of the edge Hecke operator

The main result `HeckeColength.FrobeniusCycle.elementary_divisors` bounds the mean exponent of the elementary
divisors of an edge Hecke operator `A`, outside a small proportion of them, under the size
conditions `HeckeColength.FrobeniusCycle.IsLargeDegree`. Colengths in the sense of `MatrixAlgebra.ColengthDvd` take
the place of lengths, because the ring of coefficients need not be discrete;

Let `w ^ 2 = p`, let `N` be the number of letters of the Frobenius cycle `T` and
`c₀ = T.multinomialExponent k`. Write `M` for the integral functions on lattices, `M_all` for the
functions on edges that depend only on the origin (`HeckeColength.FrobeniusCycle.originFunctions`) and
`M_edge` for all functions on edges. The operator `A` acts on `M°`, the functions whose value at `L`
is dual to the integral forms on the dual lattice `L*`. Let `𝒩 ⊆ M°` consist of the functions whose
value at `L` is dual to the forms in the halfway lattices of all edges from `L*`. The map
`Add : M_edge → 𝒩` (`MatrixAlgebra.pairingMap`) adds the values at the edges into `L`. It is written in
coordinates dual to these forms, with one basis for all lattices `L` at once. Then, on vectors
multiplied by the pairing `b`, `A` is the composite `M ⊆ M_all ⊆ M_edge → 𝒩 ⊆ M°`
(`HeckeColength.FrobeniusCycle.IsEdgePairing.edgeHeckeOperator_regroup`), and the image of `Add` contains
`p ^ (N c₀) 𝒩` (`HeckeColength.FrobeniusCycle.pairingMap_mul_nearInverse_one`). At each edge
there are conditions modulo `w ^ c`, with the precision `c = T.congruencePrecision k`
(`HeckeColength.FrobeniusCycle.exists_edgeConditionData`).

1. The functions that satisfy the conditions have nearly the full image: `Add` has a near inverse
   `Inv` (`MatrixAlgebra.nearInverse`, `HeckeColength.FrobeniusCycle.pow_dvd_pairingMap_mul_nearInverse_sub_smul_one`) whose
   values satisfy them.
2. The conditions hold on `M_all` and leave room for few further generators. By Nakayama's lemma the
   span of `Add M_all` and these generators contains `p ^ (2 N c₀) 𝒩`
   (`MatrixAlgebra.exists_finset_card_le_smul_top_le_sup_span`).
3. Both ends have small colength (`HeckeColength.FrobeniusCycle.exists_basis_det_dvd`, used
   twice), and the colengths add along the chain (`MatrixAlgebra.colengthDvd_mul_mul_of_smul_top_le`).

The three steps are put together in
`HeckeColength.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction`.

Notions from other files:
* `HeckeColength.FrobeniusCycle N W O`: a prime `p` with a square root `w` in `O`, a power `P` of `p` such
  that the residue field of `W` has `q = P ^ N` elements, and `N` maps `W → O` (the letters), each
  the `P`-th power of the one before modulo `p`.
* `HeckeColength.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from a
  lattice; `HeckeColength.FrobeniusCycle.IsEdgePairing`: the pairing of an edge with its dual.
* `HeckeColength.divisorConstant`: the bound `c_div` for the mean depth of the forms that are
  deep for all edges.

## Relation to the literature

Source: new. Shown for this proof.

The references below concern ingredients of the proof. A source for the stated elementary
divisor bound is unknown.

The averaging step uses the finite-field span of the Schur algebra.
[Benson and Doty, Schur–Weyl duality over finite fields](https://arxiv.org/abs/0805.1235).

The estimates on deep forms count roots with multiplicity, as in Stepanov's method.
[Bombieri, Counting points on curves over finite fields](https://www.numdam.org/item/SB_1972-1973__15__234_0/).
-/

open New Analysis FormalSeries MatrixAlgebra NumberFields SchurModule Selmer

@[expose] public section


noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

/-- The elementary divisor bound on the edge Hecke operator with its natural coordinates.
The bound adds the cost of the two end matrices, the cost of the middle near inverse, and
the cost of the extra generators at the requested precision `m`. -/
theorem elementary_divisors_edgeHeckeOperator {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    [Fintype (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) (m : ℕ) :
    IsOntoUpToColength (T.p : O) ⊤ m (T.edgeHeckeOperator n (Equiv.refl _) 𝓔)
      ((divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) *
        (Nat.card X * Nat.card (Exponents N k n × H))) := by
  classical
  let b := (T.edgePairingWeights k n).1
  let b' := (T.edgePairingWeights k n).2
  have hb : T.IsEdgePairing b b' := T.edgePairingWeights_spec hp h_large.degree_lt_q
  -- Every pair of a point of `H × X` and a coset occurs among the edges, and by construction
  -- also among the dual edges.
  have h_origin : Surjective fun e : H × X × ParahoricCosets W k r ↦
      ((Prod.map id 𝓔.origin e, ↑(transposeGL (𝓔.originBasisChange e.2))⁻¹) :
        (H × X) × ParahoricCosets W k r) :=
    (Equiv.prodAssoc H X _).symm.surjective.comp
      (surjective_id.prodMap 𝓔.surjective_origin_originBasisChange)
  have h_dual : Surjective fun e : H × X × ParahoricCosets W k r ↦
      ((Prod.map id Prod.fst e, ↑(𝓔.terminusBasisChange e.2.2)⁻¹) :
        (H × X) × ParahoricCosets W k r) :=
    fun q ↦ ⟨Equiv.prodAssoc H X _ q, Prod.ext rfl (𝓔.mk_terminusBasisChange_inv q.2)⟩
  let A : Matrix ((H × X) × Exponents N k n) ((H × X) × Exponents N k n) O :=
    pairingMap 𝓔.transition b (T.edgeRestriction n r (Prod.map id Prod.fst)
        (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd)) *
      T.edgeRestriction n r (Prod.map id 𝓔.origin)
        fun e : H × X × ParahoricCosets W k r ↦ transposeGL (𝓔.originBasisChange e.2)
  obtain ⟨l, hl,
      h_colength : ColengthDvd ⊤ (A.mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ l)⟩ :=
    T.colengthDvd_range_pairingMap_mul_edgeRestriction hp h_large hb 𝓔.transition h_origin
      h_dual
      (by simp only [Fintype.card_prod, Subgroup.index, Nat.card_eq_fintype_card, mul_assoc]) m
  let J : (Exponents N k n × H) ≃ (Exponents N k n × H) := Equiv.refl _
  let π : ((H × X) × Exponents N k n → O) →ₗ[O] (X → Exponents N k n × H → O) := regroup J
  have h_range : Submodule.map π ⊤ = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.2 (regroup_surjective J)
  refine ⟨le_top, l, hl.trans_eq ?_, h_colength.map π (le_sup_of_le_left h_range.ge) ?_⟩
  · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
    ring
  · rw [Submodule.map_sup, Submodule.map_pointwise_smul, h_range]
    refine sup_le_sup_right ?_ _
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨_, mem_top, hb.edgeHeckeOperator_regroup J 𝓔 F⟩

/-- The theorem on elementary divisors. Let `O` be a valuation domain of characteristic zero and `T`
a Frobenius cycle with `N` letters, prime `p = T.p` and power `P = T.P` of `p`, so that the residue
field of `W` has `q = T.q = P ^ N` elements. Let `k` be the rank and `n` the degree in each letter,
and let `J` split the index set `I` into exponents and `H`. Let `p` be a non-unit of `O`, and let
`Y ∘ f = f ∘ A` for the edge Hecke operator `A` of the edges `𝓔` between the representatives `X`.
Let `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `q ≥ n ^ 4` and `n ≥ (N k log q / θ) ^ 5 P ^ (3 r)`. Then `Y`
keeps the image `L` of `f`, and for every `m` the colength of `Y L + p ^ m L` in `L` divides `p ^ l`
for some `l ≤ (3 c_div + θ m) |X| |I|`, with `c_div = divisorConstant N T.P k n r`. -/
theorem elementary_divisors {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)
    {X : Type*} [Fintype X] (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {H : Type*} {I M : Type} [Fintype H] [DecidableEq H]
    [Fintype (ParahoricCosets W k r)] [Fintype I] [AddCommGroup M] [Module O M]
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (f : (X → I → O) →ₗ[O] M)
    {Y : End O M} (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) :
    IsOntoUpToColength (T.p : O) f.range m Y
      ((3 * divisorConstant N T.P k n r + θ * m) * (Nat.card X * Nat.card I)) := by
  classical
  let reindex : (X → Exponents N k n × H → O) →ₗ[O] X → I → O :=
    LinearMap.pi fun x ↦ (LinearMap.funLeft O O J) ∘ₗ LinearMap.proj x
  have h_reindex_apply (F : X → Exponents N k n × H → O) (x : X) (i : I) :
      reindex F x i = F x (J i) := rfl
  have h_reindex_surj : Surjective reindex := fun F ↦
    ⟨fun x j ↦ F x (J.symm j), by ext x i; simp [h_reindex_apply]⟩
  have h_reindex (F : X → Exponents N k n × H → O) :
      T.edgeHeckeOperator n J 𝓔 (reindex F) =
        reindex (T.edgeHeckeOperator n (Equiv.refl _) 𝓔 F) := by
    ext x i
    simp only [edgeHeckeOperator_apply, h_reindex_apply, Equiv.refl_apply]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← J.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  let π := f ∘ₗ reindex
  have h_comm : Y ∘ₗ π = π ∘ₗ T.edgeHeckeOperator n (Equiv.refl _) 𝓔 := by
    refine LinearMap.ext fun F ↦ ?_
    simp only [π, LinearMap.comp_apply]
    rw [← h_reindex F]
    exact LinearMap.congr_fun hY (reindex F)
  have hπ_range : Submodule.map π ⊤ = f.range := by
    simp [π, LinearMap.range_comp, LinearMap.range_eq_top.2 h_reindex_surj]
  have h_transported := IsOntoUpToColength.map_of_intertwines
    (T.elementary_divisors_edgeHeckeOperator hp h_large 𝓔 m) π h_comm
  rw [hπ_range] at h_transported
  obtain ⟨h_keep, l, hl, h_colength⟩ := h_transported
  refine ⟨h_keep, l, hl.trans ?_, h_colength⟩
  rw [← Nat.card_congr J]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [h_large.mul_multinomialExponent_le_divisorConstant]

end FrobeniusCycle

end HeckeColength

end
