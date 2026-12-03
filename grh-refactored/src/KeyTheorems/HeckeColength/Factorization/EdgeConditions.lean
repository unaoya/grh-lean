module

public import KeyTheorems.HeckeColength.Averaging.AveragingMap
public import KeyTheorems.HeckeColength.BoundedDefect.DefectCount
public import KeyTheorems.HeckeColength.Setting.LargeDegreeBounds

/-!
# Congruence conditions on the values at an edge

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open New Analysis FormalSeries MatrixAlgebra NumberFields SchurModule

@[expose] public section


noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

/-- Conditions modulo `w ^ c` on the value of a function at an edge. Vectors are coefficients in the
normalized monomials, and `(h, h') ↦ h' ⬝ᵥ (b * h)` is the pairing with the dual edge. The module
`C` consists of the values that satisfy the conditions, `Av` is the averaging map, and `S` contains
the reductions of the vectors `h` with `w ^ (c - 1) • h ∈ C`. -/
structure IsEdgeCondition {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] (T : FrobeniusCycle N W O) (r c : ℕ) (θ : ℝ)
    (b : Exponents N k n → O)
    (C : Submodule O (Exponents N k n → O))
    (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
    (Av : Matrix (Exponents N k n) (Exponents N k n) O) : Prop where
  /-- The conditions hold for the forms in the halfway lattices of all edges from the origin. -/
  allEdgesForms_le : T.allEdgesForms k n r ≤ C
  /-- The values of `Av` satisfy the conditions. -/
  average_mem : ∀ h : Exponents N k n → O, Av *ᵥ h ∈ C
  /-- Against the forms in the halfway lattices of all edges from the origin of the dual edge, `Av`
  is multiplication by `p ^ (N c₀)` modulo `w ^ c`, with `c₀ = T.multinomialExponent k`. -/
  pow_dvd_pairing_average : ∀ h : Exponents N k n → O, ∀ h' ∈ T.allEdgesForms k n r,
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) - (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ
      (b * h)
  /-- If `w ^ (c - 1) • h` satisfies the conditions, then `h` reduces into `S`. -/
  residue_mem : ∀ h : Exponents N k n → O,
    T.sqrtPrime ^ (c - 1) • h ∈ C → (fun β : Exponents N k n ↦ residue O (h β)) ∈ S
  /-- The number of edges into a lattice times `dim S` is at most `1 + θ` times the number of
  monomials. -/
  index_mul_finrank_le : ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S : ℝ) ≤
    (1 + θ) * Fintype.card (Exponents N k n)

omit [ValuationRing O] in
/-- The module `T.translatesIn n τ J B` consists of the vectors whose translates by the Levi
subgroup of `τ` have their coefficients at `B` in the ideal `J`. Let `0 < c`. If
`T.sqrtPrime ^ (c - 1) • h` lies in this module for the ideal `(T.sqrtPrime ^ c)`, then `h` lies in
it for every ideal `J` that contains `T.sqrtPrime`. -/
lemma mem_translatesIn_of_pow_smul_mem {τ : Fin k → ℕ} {B : Set (Exponents N k n)} {c : ℕ}
    (hc : 0 < c) {J : Ideal O} (hw : T.sqrtPrime ∈ J) {h : Exponents N k n → O}
    (h_mem : T.sqrtPrime ^ (c - 1) • h ∈ T.translatesIn n τ (span {T.sqrtPrime ^ c}) B) :
    h ∈ T.translatesIn n τ J B := by
  intro g hg β hβ
  have h_dvd : T.sqrtPrime ^ (c - 1) * T.sqrtPrime ∣ T.sqrtPrime ^ (c - 1) * (T.letterRep n g *ᵥ h)
    β := by
    simpa [pow_sub_one_mul hc.ne', mulVec_smul] using Ideal.mem_span_singleton.1 (h_mem g hg β hβ)
  exact mem_of_dvd J ((mul_dvd_mul_iff_left (pow_ne_zero _ T.sqrtPrime_ne_zero)).1 h_dvd) hw

/-- Let `W` be a local ring, `O` a valuation domain of characteristic zero and `T` a Frobenius cycle
with `N` letters (ring maps `W → O`). Its prime `p = T.p = w ^ 2`, `w = T.sqrtPrime`, is not a unit
of `O`, and the residue field of `W` has `q = P ^ N` elements for the power `P = T.P` of `p`. Forms
have `k` variables and degree `n` in each letter and are given by their coefficients, and
`g ∈ GL_k(W)` acts on them by the matrix `ρ(g) = T.letterRep n g`. Let `0 < r ≤ k / 2`, `0 < θ ≤ 1`,
`n ^ 4 ≤ q` and `(N k log q / θ) ^ 5 P ^ (3 r) ≤ n` (`h_large`). Let `b` be weights such that `ρ(g)`
and `ρ(gᵀ)` are adjoint for `(h, h') ↦ h' ⬝ᵥ (b * h)`, with `b * b' = p ^ (N c₀)` for
`c₀ = T.multinomialExponent k` (`hb`). Put `c = T.congruencePrecision k = 5 N c₀`, and let
`M = T.allEdgesForms k n r` be the module of forms that lie in the halfway lattices of all edges
from a lattice. Then there are
* a module `C` of forms that contains `M`,
* a matrix `Av` with values in `C` that, paired against `M`, is multiplication by `p ^ (N c₀)`
  modulo `w ^ c`,
* a space `S` over the residue field of `O` that contains the reductions of the `h` with
  `w ^ (c - 1) • h ∈ C`, such that `dim S` times the index in `GL_k(W)` of the parahoric subgroup
  with blocks `r` and `k - r` is at most `1 + θ` times the number of monomials.

The previous `edgeConditionData_spec` gave these congruence data with separate definitions
for their witnesses. -/
lemma exists_edgeConditionData (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') :
    ∃ (C : Submodule O (Exponents N k n → O))
      (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
      (Av : Matrix (Exponents N k n) (Exponents N k n) O),
      T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av := by
  -- `C` and `S` are the defect conditions over `O` modulo `w ^ c` and over the residue field;
  -- `Av` is the averaging map, and `dim S` is bounded by counting monomials of small defect.
  set c : ℕ := T.congruencePrecision k
  have hr_pos : 0 < r := h_large.block_pos
  have h_two : 2 ≤ N * T.multinomialExponent k :=
    T.two_le_mul_multinomialExponent h_large.two_le_rank
  have hc : 0 < c := Nat.mul_pos (by norm_num) (zero_lt_two.trans_le h_two)
  let R : Fin k := ⟨r, by linarith [h_large.two_mul_block_le]⟩
  let a : Fin k := ⟨r - 1, by have := R.isLt; dsimp [R] at this; lia⟩
  have ha : a + 1 = R.val := by change r - 1 + 1 = r; lia
  have h_char : CharP (ResidueField O) (T.map (residue O)).p := T.charP_residueField hp
  let C : Submodule O (Exponents N k n → O) :=
    T.defectConditions n a R (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c)
  let S : Submodule (ResidueField O) (Exponents N k n → ResidueField O) :=
    (T.map (residue O)).defectConditions n a R ⊥ (3 * defectThreshold k c)
  have h_size := h_large.mul_degree_add_lt_P_pow T.card_isEven_add_self
  let Av := T.defectAverage a R T.card_isEven_add_self h_size c
  obtain ⟨h_mem : ∀ h : Exponents N k n → O, Av *ᵥ h ∈ C, h_pairing⟩ :=
    T.defectAverage_spec hp ha T.card_isEven_add_self h_size hb.adjoint c
  have h_index : ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S : ℝ) ≤
      (1 + θ) * Fintype.card (Exponents N k n) := by
    have h_rank : 2 * (k + 1) ≤ defectThreshold k c :=
      (by lia : 2 * (k + 1) ≤ 3 * k).trans (Nat.le_mul_of_pos_right _ hc)
    simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using
      (T.map (residue O)).index_mul_finrank_defectConditions_le ha h_large.one_lt_degree.le h_rank
        h_large.proportion_le_one h_large.mul_defectThreshold_le_mul_degree
  exact ⟨C, S, Av,
    { allEdgesForms_le := T.allEdgesForms_le_defectConditions ha.le c
      average_mem := h_mem
      pow_dvd_pairing_average := h_pairing
      residue_mem := fun h h_cond ↦ T.residue_mem_translatesIn
        (T.mem_translatesIn_of_pow_smul_mem hc (T.sqrtPrime_mem_maximalIdeal hp) h_cond)
      index_mul_finrank_le := h_index }⟩

end ValuationRing

end FrobeniusCycle

end HeckeColength

end
