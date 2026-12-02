module

public import New.Heights.Colength
public import New.ElementaryDivisors.AveragingMap
public import New.ElementaryDivisors.DefectCount
public import New.ElementaryDivisors.LargeDegreeBounds
public import New.ElementaryDivisors.EdgeHeckeOperator

/-!
# Elementary divisors of the edge Hecke operator

The main result `New.FrobeniusCycle.elementary_divisors` bounds the mean exponent of the elementary
divisors of an edge Hecke operator `A`, outside a small proportion of them, under the size
conditions `New.FrobeniusCycle.IsLargeDegree`. Colengths in the sense of `New.ColengthDvd` take
the place of lengths, because the ring of coefficients need not be discrete;

Let `w ^ 2 = p`, let `N` be the number of letters of the Frobenius cycle `T` and
`c₀ = T.multinomialExponent k`. Write `M` for the integral functions on lattices, `M_all` for the
functions on edges that depend only on the origin (`New.FrobeniusCycle.originFunctions`) and
`M_edge` for all functions on edges. The operator `A` acts on `M°`, the functions whose value at `L`
is dual to the integral forms on the dual lattice `L*`. Let `𝒩 ⊆ M°` consist of the functions whose
value at `L` is dual to the forms in the halfway lattices of all edges from `L*`. The map
`Add : M_edge → 𝒩` (`New.pairingMap`) adds the values at the edges into `L`. It is written in
coordinates dual to these forms, with one basis for all lattices `L` at once. Then, on vectors
multiplied by the pairing `b`, `A` is the composite `M ⊆ M_all ⊆ M_edge → 𝒩 ⊆ M°`
(`New.FrobeniusCycle.IsEdgePairing.edgeHeckeOperator_regroup`), and the image of `Add` contains
`p ^ (N c₀) 𝒩` (`New.FrobeniusCycle.pairingMap_mul_nearInverse_one`). At each edge
there are conditions modulo `w ^ c`, with the precision `c = T.congruencePrecision k`
(`New.FrobeniusCycle.exists_edgeConditionData`).

1. The functions that satisfy the conditions have nearly the full image: `Add` has a near inverse
   `Inv` (`New.nearInverse`, `New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one`) whose
   values satisfy them.
2. The conditions hold on `M_all` and leave room for few further generators. By Nakayama's lemma the
   span of `Add M_all` and these generators contains `p ^ (2 N c₀) 𝒩`
   (`New.exists_finset_card_le_smul_top_le_sup_span`).
3. Both ends have small colength (`New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd`, used
   twice), and the colengths add along the chain (`New.colengthDvd_mul_mul_of_smul_top_le`).

The three steps are put together in
`New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction`.

Notions from other files:
* `New.FrobeniusCycle N W O`: a prime `p` with a square root `w` in `O`, a power `P` of `p` such
  that the residue field of `W` has `q = P ^ N` elements, and `N` maps `W → O` (the letters), each
  the `P`-th power of the one before modulo `p`.
* `New.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from a
  lattice; `New.FrobeniusCycle.IsEdgePairing`: the pairing of an edge with its dual.
* `New.divisorConstant`: the bound `c_div` for the mean depth of the forms that are
  deep for all edges.

## Relation to the literature

The references below concern ingredients of the proof. A source for the stated elementary
divisor bound is unknown.

The averaging step uses the finite-field span of the Schur algebra.
[Benson and Doty, Schur–Weyl duality over finite fields](https://arxiv.org/abs/0805.1235).

The estimates on deep forms count roots with multiplicity, as in Stepanov's method.
[Bombieri, Counting points on curves over finite fields](https://www.numdam.org/item/SB_1972-1973__15__234_0/).
-/

@[expose] public section

noncomputable section

namespace New

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

/-! ### Conditions on an edge -/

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

/-! ### The proof of the theorem -/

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

omit [IsDomain O] [ValuationRing O] [CharZero O] in
variable {T} in
/-- The sums over the edges nearly fill the target of `Add = pairingMap u b Q'`. Let `T` be a
Frobenius cycle with `N` letters and prime `p`, and `c₀ = T.multinomialExponent k`. Forms are given
by their coefficients, indexed by `Exponents N k n`, and the weights `b` pair forms, with
`b * b' = p ^ (N c₀)` (`hb`). Let `Ed` be the set of edges and `u e` an invertible matrix on `O ^ H`
for each edge `e`. The columns of `Q'`, indexed by `ι`, are functions from `H × Ed` to forms, and
`R'` is a left inverse of `Q'`. The map `nearInverse u 1 b' R'` applies `R'ᵀ` and then, at each
edge, `(u e)⁻¹` on `O ^ H` and multiplication by `b'` on forms. It is a right inverse of `Add` up to
the factor `p ^ (N c₀)`, as in the previous `IsEdgePairing.pairingMap_mul_nearInverse_one`. -/
lemma pairingMap_mul_nearInverse_one {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [DecidableEq ι] {b b' : Exponents N k n → O}
    (hb : ∀ β, b β * b' β = (T.p : O) ^ (N * T.multinomialExponent k))
    (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1) :
    pairingMap u b Q' * nearInverse u 1 b' R' =
      (T.p : O) ^ (N * T.multinomialExponent k) • (1 : Matrix ι ι O) := by
  ext i j
  set a : O := (T.p : O) ^ (N * T.multinomialExponent k)
  calc (pairingMap u b Q' * nearInverse u 1 b' R') i j
      = ∑ x : H × Ed, (fun β : Exponents N k n ↦ Q' (x, β) i) ⬝ᵥ
          (b * (b' * fun β : Exponents N k n ↦ R' j (x, β))) := by
        simp only [pairingMap_mul_nearInverse_apply, one_mulVec]
    _ = ∑ x : H × Ed, a * ∑ β : Exponents N k n, R' j (x, β) * Q' (x, β) i := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [pairing_mul_eq_pow_mul_dotProduct hb, dotProduct_comm, dotProduct]
    _ = a * (R' * Q') j i := by rw [mul_apply, Fintype.sum_prod_type (α₁ := H × Ed), mul_sum]
    _ = (a • (1 : Matrix ι ι O)) i j := by simp [hR', one_apply, eq_comm]

/-- A near inverse. Let `T` be a Frobenius cycle with `N` letters and prime `p = w ^ 2`, `k` the
rank, `n` the degree and `c₀ = T.multinomialExponent k`. The weights `b` pair forms, with
`b * b' = p ^ (N c₀)` (`hb`). Let `M = T.allEdgesForms k n r` be the module of forms that lie in the
halfway lattices of all edges from a lattice, where `r` is the size of the first block of the
parahoric subgroup. Let `C, S, Av` be conditions on an edge of precision `c` (`hC`). Only one of
their properties is used, which involves neither `C`, `S` nor `θ`: the matrix `Av`, paired against
`M`, is multiplication by `p ^ (N c₀)` modulo `w ^ c`. Let `Ed` be the set of edges and `u e` an
invertible matrix on `O ^ H` for each edge `e`. Let the columns of `Q'`, indexed by `ι`, be
functions from `H × Ed` to forms with all values in `M` (`hQ'`), and let `R'` be a left inverse of
`Q'`.
The map `Add = pairingMap u b Q'` sends a function on edges to its pairings with these columns, by
`u e` on `O ^ H` and by `b` on forms. The map `Inv = nearInverse u Av b' R'` applies `R'ᵀ` and then,
at each edge, `(u e)⁻¹` on `O ^ H` and multiplication by `b'` followed by `Av` on forms. Then
`Add * Inv ≡ p ^ (2 N c₀)` modulo `w ^ c`, entry by entry. -/
lemma IsEdgeCondition.pow_dvd_mul_sub_smul_one {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] {T : FrobeniusCycle N W O}
    {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [Fintype ι] [DecidableEq ι] {r c : ℕ} {θ : ℝ}
    {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O} (hC : T.IsEdgeCondition r c θ b C S Av)
    (hb : ∀ β, b β * b' β = (T.p : O) ^ (N * T.multinomialExponent k))
    (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1)
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r)) (i j : ι) :
    T.sqrtPrime ^ c ∣ (pairingMap u b Q' * nearInverse u Av b' R' -
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) • (1 : Matrix ι ι O)) i j := by
  -- Write `p ^ (2 N c₀)` as `a = p ^ (N c₀)` times the product with `1` in place of `Av`. Both
  -- terms are sums over the edges; at each edge the congruence is that of `Av`.
  let a : O := (T.p : O) ^ (N * T.multinomialExponent k)
  let col (x : H × Ed) : Exponents N k n → O := fun β ↦ Q' (x, β) i
  let row (x : H × Ed) : Exponents N k n → O := b' * fun β ↦ R' j (x, β)
  have h_scalar : (T.p : O) ^ (2 * (N * T.multinomialExponent k)) • (1 : Matrix ι ι O) =
      a • (pairingMap u b Q' * nearInverse u 1 b' R') := by
    rw [T.pairingMap_mul_nearInverse_one hb u hR', two_mul, pow_add, mul_smul]
  have h_entry : (pairingMap u b Q' * nearInverse u Av b' R' -
        a • (pairingMap u b Q' * nearInverse u 1 b' R')) i j =
      ∑ x : H × Ed, (col x ⬝ᵥ (b * Av *ᵥ row x) - a * col x ⬝ᵥ (b * row x)) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, pairingMap_mul_nearInverse_apply, one_mulVec,
      smul_eq_mul, mul_sum, sum_sub_distrib, col, row]
  have h_col : Q'.col i ∈ valuedIn (H × Ed) (T.allEdgesForms k n r) :=
    hQ' ⟨Pi.single i 1, by simp⟩
  rw [h_scalar, h_entry]
  exact dvd_sum fun x _ ↦ hC.pow_dvd_pairing_average (row x) (col x) (mem_valuedIn.1 h_col x)

end ValuationRing

/-- Few further generators for the image of a pairing matrix. Let `O` be a valuation domain of
characteristic zero and `T` a Frobenius cycle with `N` letters for `W` and `O`, whose prime
`p = w ^ 2`, `w = T.sqrtPrime`, is not a unit of `O`. Let `k ≥ 2` be the rank, `n` the degree and
`c₀ = T.multinomialExponent k`. A form is given by its coefficients, which are indexed by
`New.Exponents N k n`. The data are the following.
* The weights `b` pair forms by `(h, h') ↦ h' ⬝ᵥ (b * h)`, and `b * b' = p ^ (N c₀)` (`hb`).
* The module `C` of forms describes conditions modulo `w ^ c`, `c = 5 N c₀`, on the value of a
  function at an edge, and the averaging map `Av` has values in `C`. The space `S` over the residue
  field contains the reductions of the `h` with `w ^ (c - 1) • h ∈ C`, and `θ` bounds its dimension
  (`hC`, see `New.FrobeniusCycle.IsEdgeCondition`).
* A vector indexed by `(H × Ed) × exponents` is a function from `H × Ed` to forms, where `Ed` is
  the set of edges and `H` indexes a basis of the coefficient module. The columns of `Q` and `Q'`
  are such functions, indexed by `V × exponents` for a finite set `V` (the origins of the edges).
  Both matrices have left inverses, and their images have values in `T.allEdgesForms k n r`, the
  forms in the halfway lattices of all edges from a lattice.
* The number `|H × Ed|` is `|V|` times the index of the parahoric subgroup with blocks `r` and
  `k - r`.

The matrix `pairingMap u b Q' * Q` pairs the columns of `Q` with those of `Q'`, by `u e` on `O ^ H`
at the edge `e` and by `b` on forms. Then `p ^ (2 N c₀) O ^ (V × exponents)` lies in the span of its
image and of at most `θ |V × exponents|` further vectors. -/
lemma IsEdgeCondition.exists_finset_smul_top_le_range_sup_span {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    {T : FrobeniusCycle N W O} (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (hk : 2 ≤ k) {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O}
    (hC : T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av) (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] (u : Ed → GL H O)
    {Q Q' : Matrix ((H × Ed) × Exponents N k n) (V × Exponents N k n) O}
    {R R' : Matrix (V × Exponents N k n) ((H × Ed) × Exponents N k n) O}
    (hR : R * Q = 1) (hR' : R' * Q' = 1)
    (hQ : Q.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) :
    ∃ s : Finset (V × Exponents N k n → O),
      (#s : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) •
          (⊤ : Submodule O (V × Exponents N k n → O)) ≤
        (pairingMap u b Q' * Q).mulVecLin.range ⊔ span O (s : Set (V × Exponents N k n → O)) := by
  -- Apply `exists_finset_card_le_smul_top_le_sup_span` to the pairing map and its near inverse, and
  -- bound the number of generators by the dimension of `S`.
  let c : ℕ := T.congruencePrecision k
  let c₂ : ℕ := 2 * (N * T.multinomialExponent k)
  -- `O` need not be discrete, so the threshold is `w ^ (c - 1)`; it has to exceed `p ^ c₂`.
  have h_precision : (T.p : O) ^ c₂ * T.sqrtPrime ∣ T.sqrtPrime ^ (c - 1) := by
    have hc : 2 * c₂ + 1 ≤ c - 1 := by
      have h_two : 2 ≤ N * T.multinomialExponent k := T.two_le_mul_multinomialExponent hk
      grind [congruencePrecision]
    rw [← T.sqrtPrime_sq, ← pow_mul, ← pow_succ]
    exact pow_dvd_pow _ hc
  have h_near (i j : V × Exponents N k n) :
      T.sqrtPrime ^ (c - 1) ∣ (pairingMap u b Q' * nearInverse u Av b' R' - (T.p : O) ^ c₂ •
        (1 : Matrix (V × Exponents N k n) (V × Exponents N k n) O)) i j :=
    (pow_dvd_pow _ (Nat.sub_le c 1)).trans (hC.pow_dvd_mul_sub_smul_one hb.mul_eq_pow u hR' hQ' i j)
  have hQ_cond : Q.mulVecLin.range ≤ valuedIn (H × Ed) C :=
    hQ.trans (iInf_mono fun _ ↦ Submodule.comap_mono hC.allEdgesForms_le)
  have hInv_cond : (nearInverse u Av b' R').mulVecLin.range ≤ valuedIn (H × Ed) C := by
    rintro _ ⟨η, rfl⟩
    refine mem_valuedIn.2 fun e ↦ ?_
    rw [mulVecLin_apply, nearInverse, ← mulVec_mulVec, edgewise_mulVec, ← mulVec_mulVec]
    exact hC.average_mem _
  obtain ⟨s, hs_card : Fintype.card (V × Exponents N k n) + #s ≤
        Fintype.card (H × Ed) * finrank (ResidueField O) S,
      hs_span⟩ :=
    exists_finset_card_le_smul_top_le_sup_span hR (T.sqrtPrime_mem_maximalIdeal hp) h_precision
      h_near hQ_cond hInv_cond hC.residue_mem
  refine ⟨s, ?_, hs_span⟩
  have h_count : (Fintype.card V * Fintype.card (Exponents N k n) + #s : ℝ) ≤
      Fintype.card V * ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S) := by
    rw [h_card, Fintype.card_prod, mul_assoc] at hs_card
    exact_mod_cast hs_card
  -- `dim S` times the index is at most `1 + θ` times the number of monomials.
  linarith [mul_le_mul_of_nonneg_left hC.index_mul_finrank_le (Fintype.card V).cast_nonneg]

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
`p ^ m O ^ (V × exponents)` has colength dividing `p ^ l` (`New.ColengthDvd`) with `l` at most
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
      (divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) *
        (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      ColengthDvd ⊤
        ((pairingMap u b (T.edgeRestriction n r src' g') *
          T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ exponent) := by
  let c₂ : ℕ := 2 * (N * T.multinomialExponent k)
  obtain ⟨C, S, Av, hC⟩ := T.exists_edgeConditionData hp h_large hb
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
  exact ⟨l, by simpa only [c₂, Nat.cast_mul, Nat.cast_ofNat] using h_bound, h_colength⟩

/-! ### The theorem -/

/-- Every pair of a representative `x` and a coset of the parahoric subgroup is the origin and the
coset of the inverse transposed basis change of an edge of `𝓔`: this map is injective on a finite
set, hence onto. -/
lemma _root_.New.EdgeCoordinates.surjective_origin_originBasisChange {k : ℕ} {W O : Type}
    [CommRing W]
    [IsLocalRing W] [CommRing O] {r : ℕ} {X H : Type*} [Finite X] [Fintype H] [DecidableEq H]
    [Finite (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) :
    Surjective fun e : X × ParahoricCosets W k r ↦
      ((𝓔.origin e, ↑(transposeGL (𝓔.originBasisChange e))⁻¹) : X × ParahoricCosets W k r) := by
  refine Finite.surjective_of_injective fun e e' h ↦ ?_
  obtain ⟨h_origin, h_coset⟩ := Prod.mk.inj h
  exact 𝓔.eq_of_origin_eq e e' h_origin (by simpa only [inv_inv] using QuotientGroup.eq.1 h_coset)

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

end New

end
