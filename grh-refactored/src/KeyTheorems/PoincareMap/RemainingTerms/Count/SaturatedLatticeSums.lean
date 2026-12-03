module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.LatticeRowCongruences

/-!
# Discriminant weights summed over sublattices

Group the sublattices by rational span. The bounds for the
finite-index sublattices of each saturation and the discriminants
of the saturations give the weighted sum.

## Relation to the literature

Source: undetermined. General facts on sums of discriminant weights over sublattices; no reference
is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : BesselSeriesData E 𝔰}

/-- Let `d, i ≥ 1` be real numbers with `d i ≤ H`, and let `r ≤ k`. Then `i (d i) ^ (-k)` is at most
`H ^ (μ + 2) d ^ (-k-1) i ^ (-r-μ)` for every `μ`. -/
lemma mul_inv_pow_le_of_mul_le {d i H : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i) (hH : d * i ≤ H) {r k : ℕ}
    (hr : r ≤ k) (μ : ℕ) :
    i * ((d * i) ^ k)⁻¹ ≤ H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by
  have hi_le : i ≤ H := (le_mul_of_one_le_left (by positivity) hd).trans hH
  have hH_pos : 0 < H := by linarith
  calc i * ((d * i) ^ k)⁻¹
    _ = i * (d * i) ^ (μ + 1) * (d ^ (k + μ + 1) * i ^ (k + μ + 1))⁻¹ := by
      field_simp
      ring
    _ ≤ H * H ^ (μ + 1) * (d ^ (k + 1) * i ^ (r + μ))⁻¹ := by
      have hd_pow : d ^ (k + 1) ≤ d ^ (k + μ + 1) := pow_le_pow_right₀ hd (by lia)
      have hi_pow : i ^ (r + μ) ≤ i ^ (k + μ + 1) := pow_le_pow_right₀ hi (by lia)
      gcongr
    _ = H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by ring

/-- For a finite adelic unitary `u` and a subspace `V` of `E ^ κ`, the lattice of the adelic points
of `V` in `u Ô ^ κ` has discriminant at least `1`. -/
lemma one_le_sublatticeDiscriminant_unimodular (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    1 ≤ sublatticeDiscriminant u.val.val_inv V := by
  refine one_le_sublatticeDiscriminant u.1.val_inv V fun m hm ↦ ?_
  -- As `u⁻¹` is unitary, the Gram matrix of `m` is that of the integral matrix `u⁻¹ m`.
  have h_unitary : (u.1.inv)ᴴ * u.1.inv = 1 := by simpa using mem_U.1 u⁻¹.2
  have h_gram : (u.1.inv * m)ᴴ * (u.1.inv * m) = mᴴ * m := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ u.1.inv, h_unitary,
      Matrix.one_mul]
  rw [← h_gram]
  exact hm.conjTranspose.mul hm

/-- The weight of the subspace `V` of `E ^ κ`: it is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of the lattice of the adelic points of `V` in `u Ô ^ κ`, and `0` otherwise. -/
abbrev subspaceDiscWeight (u : Gf E 𝔰.κ) (l : ℕ) (V : Submodule E (𝔰.κ → E)) : ℝ≥0∞ :=
  if finrank E V + l = 𝔰.k then ENNReal.ofReal (sublatticeDiscriminant u.1.val_inv V ^ (𝔰.k + 1))⁻¹
    else 0

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, let `y` assign an element `y φ` of `stdLevel E 𝔰.κ` to each coset `φ`
in `S.LatticeStabilizerCoset`, and let `L` be an `Ô`-submodule of `𝔸f E ^ 𝔰.κ`. The sum over these
cosets `φ` of the weights `S.discWeightIfRowVanishes u (y φ) r L` equals the number of cosets `φ`
for which the form of `y φ` vanishes on `L` modulo `piN`, times `(discriminant r L ^ 𝔰.k)⁻¹`. -/
lemma sum_discWeightIfRowVanishes_eq_encard_mul [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    (y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ) (r : ℕ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L =
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
        ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹ := by
  rw [← tsum_set_const,
    _root_.tsum_subtype _ fun _ : S.LatticeStabilizerCoset ↦
      ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹,
    tsum_fintype]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases h_kills : S.RowVanishesModPiN u (y φ) L <;> simp [discWeightIfRowVanishes, h_kills]

/-- Let `S` be filling data over `E` with shape `𝔰`, and let `u` be in `Gf E 𝔰.κ`. The set
`S.LatticeStabilizerCoset` is the quotient of `stdLevel`, the group of integral unitary matrices on
`κ`, by its subgroup of matrices whose row `k₀` is congruent to that of `1` modulo `S.piN`. Let
`y φ` be an element of each such coset `φ`, and call row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let
`k = #κ`, let `r + l = k`, and let `L` be a lattice of rank `r` in `u Ô ^ κ` with discriminant at
most `H`. Then `L` has a finite index `i` in the lattice of the adelic points in `u Ô ^ κ` of its
rational span `V`. Moreover, the sum of `(disc L) ^ (-k)` over the `φ` whose form vanishes on `L` modulo
`S.piN` is at most `(N ^ f) ^ l H ^ (μ + 2) * subspaceDiscWeight u l V * i ^ (-dim V - μ)`, for any
natural number `μ`. Here `subspaceDiscWeight u l V` is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of that lattice of `V`, and `0` otherwise. `N` is the prime of `S`, `H` is
`discriminantBound` and `f` is the number of infinite places. -/
lemma sum_discWeightIfRowVanishes_le_rationalSpan [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) (μ : ℕ) (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
    let V := rationalSpan L.val
    (L.val ≤ saturatedLattice u.val.val_inv V ∧
      submoduleIndex L.val (saturatedLattice u.val.val_inv V) ≠ 0) ∧
    ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
        (subspaceDiscWeight u l V *
          (submoduleIndex L.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
            (finrank E V + μ)) := by
  obtain ⟨L, hL, h_le, h_small⟩ := L
  -- At most `i (N ^ f) ^ l` forms vanish on `L`, and each of them contributes `(d i) ^ (-k)`.
  let V := rationalSpan L
  obtain ⟨h_dim, h_sat, h_index, h_disc, h_forms⟩ :=
    rationalSpan_encard_rowVanishesModPiN_le u hy h_rank hL h_le
  change (L ≤ saturatedLattice u.val.val_inv V ∧ _) ∧ _
  refine ⟨⟨h_sat, h_index⟩, ?_⟩
  have h_rank' : finrank E V + l = 𝔰.k :=
    (congrArg (fun n : ℕ ↦ n + l) (show finrank E V = r from h_dim)).trans h_rank
  set d : ℝ := sublatticeDiscriminant u.1.val_inv V
  set i : ℕ := submoduleIndex L (saturatedLattice u.1.val_inv V)
  have hd : 1 ≤ d := one_le_sublatticeDiscriminant_unimodular u V
  have hi : (1 : ℝ) ≤ i := Nat.one_le_cast.2 h_index.pos
  have hi_pos : (0 : ℝ) < i := one_pos.trans_le hi
  have h_di : d * i ≤ S.discriminantBound := h_disc.ge.trans h_small
  have h_exponents : i * ((d * i) ^ 𝔰.k)⁻¹ ≤
      S.discriminantBound ^ (μ + 2) * ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ)) :=
    mul_inv_pow_le_of_mul_le hd hi h_di (Nat.le.intro h_rank') μ
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound :=
    (hL.discriminant_pos.trans_le h_small).le
  calc ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L
    _ = {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
          ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      rw [sum_discWeightIfRowVanishes_eq_encard_mul, h_disc]
    _ ≤ ENNReal.ofReal (i * (S.N ^ numInfPlaces E) ^ l) * ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      gcongr
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * (i * ((d * i) ^ 𝔰.k)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm (i : ℝ), mul_assoc]
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2) *
          ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ))) := by
      grw [h_exponents, mul_assoc]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (ENNReal.ofReal (d ^ (𝔰.k + 1))⁻¹ * ENNReal.ofReal (i : ℝ)⁻¹ ^ (finrank E V + μ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (inv_pos.2 hi_pos).le,
        ← ENNReal.ofReal_mul (p := (d ^ (𝔰.k + 1))⁻¹) (by positivity)]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V * (i : ℝ≥0∞)⁻¹ ^ (finrank E V + μ)) := by
      rw [subspaceDiscWeight, ite_eq_left h_rank', ENNReal.ofReal_inv_of_pos hi_pos,
        ENNReal.ofReal_natCast]

/-- Let `u` be in the finite adelic unitary group `Gf E 𝔰.κ`, let `V` be a subspace of `E ^ 𝔰.κ`,
and let `Λ = saturatedLattice u.1.val_inv V` be the lattice of adelic points of `V` in `u Ô ^ 𝔰.κ`.
Here `𝔰.k = #𝔰.κ` is the size of the index set of the shape `𝔰`, and `𝔰.ϱ` is its number of
hyperbolic planes. The sum of `[Λ : M] ^ (-dim V - 2 𝔰.ϱ - 4)` over the sublattices `M` of finite
index in `Λ` is at most `2 ^ 𝔰.k`. The filling data `S : BesselSeriesData E 𝔰` are used only for a bound on
the degree of `E` in terms of `𝔰.ϱ`. -/
lemma tsum_index_saturatedLattice_le (S : BesselSeriesData E 𝔰) (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    ∑' M : {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex M (saturatedLattice u.val.val_inv V) ≠ 0},
      (submoduleIndex M.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
        (finrank E V + (2 * 𝔰.ϱ + 4)) ≤ 2 ^ 𝔰.k := by
  -- The sum is bounded by a power of the ideal zeta sum at `2 ϱ + 4`, which is at most `2`.
  have h_zeta_pow : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ (𝔰.ϱ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 0) := by
    simpa only [zero_add] using idealZeta_intAdeles_pow_le 0 S.mul_finrank_le_pow
  have h_zeta : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ≤ 2 := le_two_of_pow_le_ofReal h_zeta_pow
  have h_rank : finrank E V ≤ 𝔰.k := V.finrank_le.trans_eq (finrank_fintype_fun_eq_card E)
  calc _ ≤ idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ finrank E V :=
      (isLatticeOfRank_saturatedLattice u.1.val_inv V).tsum_submoduleIndex_inv_pow_le _
    _ ≤ 2 ^ finrank E V := by gcongr
    _ ≤ 2 ^ 𝔰.k := pow_le_pow_right₀ one_le_two h_rank

/-! ### The sum over the forms and the lattices in a unimodular lattice -/

/-- Let `S` be filling data over the CM field `E` with shape `𝔰`, and let `u` be in the finite
adelic unitary group `Gf E 𝔰.κ`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `k₀` is
congruent to that of `1` modulo `S.piN`. Let `y φ` be an element of each such coset `φ`, and call
row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let `r + l = k = #κ`. Take the sum of `(disc L) ^ (-k)`
over the pairs of a coset `φ` and a lattice `L` of rank `r` in `u Ô ^ κ` with discriminant at most
`H` on which the form of `φ` vanishes modulo `S.piN`. This sum is at most `(N ^ f) ^ l H ^ (2 ϱ + 6)
(200 f k rd) ^ (f (k + 1) l) 2 ^ k`. Here `N` is the prime of `S`, `H` is `discriminantBound`, `ϱ`
is the number of hyperbolic planes of `𝔰`, `f` is the number of infinite places and `rd` is the root
discriminant of `E`. -/
lemma sum_tsum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) :
    ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2)) *
        (ENNReal.ofReal ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^
          (numInfPlaces E * (𝔰.k + 1) * l)) * 2 ^ 𝔰.k) := by
  -- Each `L` is a sublattice of finite index in the saturated lattice of some subspace `V`. Sort
  -- the `L` by `V`, and sum first over the sublattices and then over the subspaces.
  set C : ℝ≥0∞ :=
    ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2))
  let Sub (V : Submodule E (𝔰.κ → E)) : Type :=
    {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.1.val_inv V ∧
      submoduleIndex M (saturatedLattice u.1.val_inv V) ≠ 0}
  let w (V : Submodule E (𝔰.κ → E)) (M : Sub V) : ℝ≥0∞ :=
    (submoduleIndex M.1 (saturatedLattice u.1.val_inv V) : ℝ≥0∞)⁻¹ ^ (finrank E V + (2 * 𝔰.ϱ + 4))
  let span (L : S.BoundedDiscSublattice r (unimodularLattice u)) := rationalSpan L.1
  have spec (L : S.BoundedDiscSublattice r (unimodularLattice u)) :=
    sum_discWeightIfRowVanishes_le_rationalSpan u hy h_rank (2 * 𝔰.ϱ + 4) L
  let M (L : S.BoundedDiscSublattice r (unimodularLattice u)) : Sub (span L) := ⟨L.1, (spec L).1⟩
  have hM (L : S.BoundedDiscSublattice r (unimodularLattice u)) : (M L).1 = L.1 := rfl
  have h_term (L : S.BoundedDiscSublattice r (unimodularLattice u)) :=
    (spec L).2
  let sort (L : S.BoundedDiscSublattice r (unimodularLattice u)) : Σ V : Submodule E (𝔰.κ → E), Sub V :=
    ⟨span L, M L⟩
  have h_sort : Function.Injective sort := by
    intro L L' h
    have h_eq : (sort L).snd.val = (sort L').snd.val := by rw [h]
    exact Subtype.ext (by rwa [← hM L, ← hM L'])
  calc _ = ∑' L : S.BoundedDiscSublattice r (unimodularLattice u), ∑ φ : S.LatticeStabilizerCoset,
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          C * (subspaceDiscWeight u l (span L) * w (span L) (M L)) := ENNReal.tsum_le_tsum h_term
    _ ≤ ∑' p : Σ V : Submodule E (𝔰.κ → E), Sub V, C * (subspaceDiscWeight u l p.1 * w p.1 p.2) :=
      tsum_comp_le_tsum_of_injective h_sort fun p ↦ C * (subspaceDiscWeight u l p.1 * w p.1 p.2)
    _ = C * ∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V * ∑' M : Sub V, w V M := by
      simp only [ENNReal.tsum_sigma', ENNReal.tsum_mul_left]
    _ ≤ C * ((∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V) * 2 ^ 𝔰.k) := by
      rw [← ENNReal.tsum_mul_right]
      gcongr with V
      exact S.tsum_index_saturatedLattice_le u V
    _ ≤ _ := by
      gcongr
      -- The weight vanishes off the subspaces of codimension `l`.
      have h_support : Function.support (subspaceDiscWeight u l) ⊆
          {V : Submodule E (𝔰.κ → E) | finrank E V + l = Fintype.card 𝔰.κ} :=
        fun V hV ↦ of_not_not fun h_codim ↦ hV (ite_eq_right h_codim)
      have h_weight (V : {V : Submodule E (𝔰.κ → E) // finrank E V + l = Fintype.card 𝔰.κ}) :
          subspaceDiscWeight u l V.val = ENNReal.ofReal
            (sublatticeDiscriminant u.1.val_inv V.val ^ (𝔰.k + 1))⁻¹ :=
        ite_eq_left V.property
      rw [← tsum_subtype_eq_of_support_subset h_support]
      exact (tsum_congr h_weight).trans_le (tsum_sublatticeDiscriminant_inv_le u l)

end Forms

end CrudeLattices

end PoincareMap.BesselSeriesData

end
