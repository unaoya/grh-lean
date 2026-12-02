module

public import New.PoincareMap.RemainingTerms.PairSizeBounds
public import New.PoincareMap.Terms.Contributing.TermStructure
public import New.PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize

/-!
# The remaining terms: a bound for their sum

Size, gain and count are combined: pairs of terms that do not lie in the same link class contribute
at most `b ^ (-k f) 𝒟_id`, and pairs in the same link class gain the norm of the places at which the
block meets.

* `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le`: sets of near pairs, one for each two classes, with
  `τ ^ (l + 6) D η ^ (-k) ≤ B` contribute at most `τ B` in all. Here `l` is the corank of the common
  lattice, the gain `η` is such that `(d η)²` is at most the product of the two gauges for the
  discriminant `d` of that lattice, and `D` bounds the second moments of both cell ranks.
* `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le`: pairs with different
  links, or with equal
  links and `𝗀 = 0`, contribute at most `b ^ (-k f) 𝒟_id`.
* `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le`: pairs with equal
  links and `𝗀 ≠ 0` over blocks
  that meet at places of total norm at least `z` contribute at most `(b ^ (2 f) / z) ^ k 𝒟_main`.
* `New.BesselSeriesData.secondMoment_remainingTerms_le`, `New.BesselSeriesData.linkSecondMoment_le_of_le_frameIntersectionPlaceNormProd`:
  the resulting bounds for the second moment of the remaining terms.

Here `b = S.b` is the scale, `M = S.M` the congruence level, `k = 𝔰.k` and `n = 𝔰.n` are sizes of
the shape, `f` is the number of infinite places, `τ = S.tailScale = b ^ (k f / 4)` is the number
whose powers may be lost, `𝗀 = S.termDisc`, `𝒟_id = S.identitySecondMoment` and
`𝒟_main = S.mainSecondMoment`.

Notions from other files:
* `S.cellRank γ`: the cell rank of a rational element `γ`, the index of its cell.
* `S.termsOver c s c'`: the rational elements that are integral in the position given by the classes
  `c`, `c'` and have reduction `s`; the triple `(c, s, c')` is called a block.
* `S.IsNearPairOverAgreeingBlock c c' q`: both terms of `q` are near, are the chosen elements of
  their orbits, have a cell rank, and lie over one block `(c, s, c')` whose `s` agrees
  (`S.Agrees s`).
* `S.pairDiscriminant c c' γ γ'`: the discriminant of the common lattice `L₁₂` of two terms, a
  lattice in `commonLinkX₀Projection γ γ'`; its corank is `k - finrank E (commonLinkX₀Projection γ γ')`.
* `S.orbitBoundAtMaxGauge c c' γ`: the bound `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)` for the orbit of `γ`, with the
  second moment `D_j = S.cellRankSecondMoment j`, the gauge `G = S.congruenceScaledGauge j c c' γ` and
  `n_p = S.normalizedBesselOrderTimesClassCount`.

## Relation to the literature

The second moment of the Poincaré series expands over pairs of rational elements congruent mod `M`.
Discriminant gains, lattice counts and a weighted Schur test show that degenerate terms and pairs
with different links are negligible, and that the remaining terms shrink where frames meet mod `M`,
which isolates the main term. Discarding small cells and off-diagonal terms of Petersson-type and
relative trace formulas by congruences and counts is known in the literature. Related work:
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman, Local
spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n), 2023.
-/

@[expose] public section

open ENNReal Fin Finset Module

namespace New.BesselSeriesData

open New.Filling

/-- The pieces into which a block is split: one for each link, and one for `𝗀 = 0`. -/
abbrev Piece (E : Type) [Field E] (𝔰 : Shape) : Type :=
  Option (Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E))

open scoped Classical in
/-- The piece of a term `γ`: its link if `𝗀(γ) = S.termDisc γ ≠ 0`; the terms with `𝗀 = 0` form one
further piece. -/
noncomputable def piece {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)
    (γ : S.G E) : Piece E 𝔰 :=
  if S.termDisc γ = 0 then none else some (link γ)

/-- The piece of `γ` is the submodule `Λ` if and only if `𝗀(γ) = S.termDisc γ` is not zero and the
link of `γ` is `Λ`. -/
lemma piece_eq_some_iff {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    {γ : S.G E} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)} :
    S.piece γ = some Λ ↔ S.termDisc γ ≠ 0 ∧ link γ = Λ := by
  by_cases h_disc : S.termDisc γ = 0 <;> simp [piece, h_disc]

/-- The part `T ∩ S.piece ⁻¹' {κ}` of a stable set `T` in one piece `κ` is stable. A stable set is
one invariant on both sides under the rational points of the Bessel unipotent group. This holds
because `S.termDisc` and the link are invariant. -/
lemma IsStable.inter_piece {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    {T : Set (S.G E)} (hT : S.IsStable T) (κ : Piece E 𝔰) :
    S.IsStable (T ∩ S.piece ⁻¹' {κ}) := by
  classical
  intro u hu u' hu' γ
  have h_piece : S.piece (u⁻¹ * γ * u') = S.piece γ := by
    simp [piece, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      link_inv_mul_mul_of_mem_besselU hu hu']
  simp [hT u hu u' hu' γ, h_piece]

/-- A near representative of `T` over a block `(c, s, c')` (a chosen near term, that has a cell
rank, where `s` agrees) belongs to `T`. -/
lemma mem_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {c c' : S.Classes} {T : Set (S.G E)} {s : S.ResidueGL}
    {p : S.G E} (hp : p ∈ S.nearRepresentativesOver T c s c') : p ∈ T :=
  hp.left.left

/-- A near representative of `T` over the block `(c, s, c')` is a term over this block. -/
lemma mem_termsOver_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {c c' : S.Classes} {T : Set (S.G E)}
    {s : S.ResidueGL} {p : S.G E} (hp : p ∈ S.nearRepresentativesOver T c s c') :
    p ∈ S.termsOver c s c' :=
  hp.left.right

/-- Two near representatives over the same block `(c, s, c')` form a near pair over an agreeing
block, that is, two near representatives over one block whose reduction `s` agrees. -/
lemma isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {c c' : S.Classes}
    {T T' : Set (S.G E)} {s : S.ResidueGL} {p p' : S.G E}
    (hp : p ∈ S.nearRepresentativesOver T c s c')
    (hp' : p' ∈ S.nearRepresentativesOver T' c s c') :
    S.IsNearPairOverAgreeingBlock c c' (p, p') := by
  obtain ⟨⟨-, h_over⟩, h_agrees, h_near⟩ := hp
  obtain ⟨⟨-, h_over'⟩, -, h_near'⟩ := hp'
  exact ⟨h_near, h_near', s, h_agrees, h_over, h_over'⟩

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the
filling theorem over `E` that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. Let `T`, `T'` be
subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the
rational points of the Bessel unipotent group. The product of the norms of the sums of the
amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T`
and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two
sizes.

A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral
with reduction `s`. Its amplitude is the integral over the archimedean points `y` of
`β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel
function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A
near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some
archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the
chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there
are none unless `S.Agrees s`. The size `S.orbitBoundAtMaxGauge c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`,
where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`,
`G = S.congruenceScaledGauge j c c' γ` is its gauge, `n_p = S.normalizedBesselOrderTimesClassCount` and `τ = S.tailScale`. -/
lemma enorm_amplitudeSum_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c c' : S.Classes} {T T' : Set (S.G E)}
    (hT : S.IsStable T) (hT' : S.IsStable T')
    (h_sub : T ⊆ S.remainingTerms) (h_sub' : T' ⊆ S.remainingTerms) {s : S.ResidueGL} :
    ‖S.amplitudeSum .cut T c s c'‖ₑ * ‖S.amplitudeSum .cut T' c s c'‖ₑ ≤
      ∑' q : S.nearRepresentativesOver T c s c' × S.nearRepresentativesOver T' c s c',
        .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.orbitBoundAtMaxGauge c c' q.1 * S.orbitBoundAtMaxGauge c c' q.2) := by
  grw [enorm_amplitudeSum_le_tsum_orbitBoundAtMaxGauge hT h_sub,
    enorm_amplitudeSum_le_tsum_orbitBoundAtMaxGauge hT' h_sub']
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_prod]
  refine ENNReal.tsum_le_tsum fun ⟨p, p'⟩ ↦ le_of_eq ?_
  have h_size : 0 ≤ S.orbitBoundAtMaxGauge c c' p := by
    unfold orbitBoundAtMaxGauge orbitBound
    positivity
  simp only [ofReal_mul S.unipotentCovolume_pos.le, ofReal_pow S.unipotentCovolume_pos.le,
    ofReal_mul h_size]
  ring

/-- Sum over a family of embedded sets whose images lie in `T` and whose labels are determined by
their elements. Each element contributes at most once. -/
private theorem tsum_by_label_le {ι β : Type*} {A : ι → Type*} {T : Set β}
    (term : (i : ι) → A i → β) (w : β → ℝ≥0∞)
    (h_mem : ∀ i x, term i x ∈ T)
    (h_injective : ∀ i, Function.Injective (term i))
    (h_label : ∀ {i j} {x : A i} {y : A j}, term i x = term j y → i = j) :
    ∑' i, ∑' x, w (term i x) ≤ ∑' t : T, w t := by
  let incl (x : Σ i, A i) : T := ⟨term x.1 x.2, h_mem x.1 x.2⟩
  have hincl : incl.Injective := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hxy : term i x = term j y := congrArg Subtype.val h
    obtain rfl := h_label hxy
    obtain rfl := h_injective i hxy
    rfl
  exact (ENNReal.tsum_sigma' fun x ↦ w (incl x)).symm.trans_le
    (tsum_comp_le_tsum_of_injective hincl fun t ↦ w t)

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the
filling theorem over `E` that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. Let
`T ⊆ Γ* = S.remainingTerms` be stable (invariant on both sides under the rational points of the
Bessel unipotent group). The squared norm of the sum of the amplitudes of the terms of `T` over
`(c, s, c')` is at most the sum over submodules `Λ` of the same squared norms for the terms of `T`
with `𝗀 = S.termDisc ≠ 0` and link `Λ`, plus `S.unipotentCovolume ^ 2` times the sum of the products
of the sizes over the pairs of near representatives of `T` whose links differ or for one of which
`𝗀` vanishes.

The link `link γ` is the module of pairs (class of `t`, class of `γ⁻¹ t`) in `X^⊥/X`,
`X = ⟨e₁, …, e_ϱ⟩`, `t ⊥ X, γ X`. A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'`
(`h_c = S.classRep c`) is integral with reduction `s`. Its amplitude is the integral over the
archimedean points `y` of `β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and
`W` is the cut Bessel function, the Bessel function times a cutoff in the length `besselLength` at
each infinite place. A near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')`
that is near (some archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size,
`S.boxedPoints`), is the chosen element of its double coset under the groups `S.classUnipotent₀` and
has a cell rank; there are none unless `S.Agrees s`. The size `S.orbitBoundAtMaxGauge c c' γ` is
`τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`, where `j = S.cellRank γ` is the index of the cell of `γ`,
`D_j = S.cellRankSecondMoment j`, `G = S.congruenceScaledGauge j c c' γ` is its gauge, `n_p = S.normalizedBesselOrderTimesClassCount`
and `τ = S.tailScale`. -/
lemma enorm_amplitudeSum_sq_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c c' : S.Classes} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_sub : T ⊆ S.remainingTerms) (s : S.ResidueGL) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 ≤
      ∑' Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E),
        ‖S.amplitudeSum .cut (T ∩ {γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 +
      .ofReal (S.unipotentCovolume ^ 2) *
        ∑' q : {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
            ¬S.InSameLinkClass q.1 q.2},
          .ofReal
            (S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).1 *
              S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).2) := by
  -- Expand the square into pairs of pieces. The squares of the pieces with `𝗀 ≠ 0` stay; every
  -- other product is bounded by the sizes of pairs of near representatives that do not lie in the
  -- same link class.
  let part (κ : Piece E 𝔰) : ℝ≥0∞ := ‖S.amplitudeSum .cut (T ∩ S.piece ⁻¹' {κ}) c s c'‖ₑ
  let product (p : Piece E 𝔰 × Piece E 𝔰) : ℝ≥0∞ := part p.1 * part p.2
  let diagonal : Set (Piece E 𝔰 × Piece E 𝔰) := Set.range fun Λ ↦ (some Λ, some Λ)
  have h_diagonal : ∑' p : diagonal, product p =
      ∑' Λ, ‖S.amplitudeSum .cut (T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 := by
    refine (tsum_range product fun Λ Λ' h ↦ by simpa using h).trans (tsum_congr fun Λ ↦ ?_)
    have h_set : T ∩ S.piece ⁻¹' {some Λ} = T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ} :=
      Set.ext fun γ ↦ by simp [piece_eq_some_iff, and_assoc]
    simp only [product, part, h_set, sq]
  let nearRepsOfPiece (κ : Piece E 𝔰) : Set (S.G E) :=
    S.nearRepresentativesOver (T ∩ S.piece ⁻¹' {κ}) c s c'
  let apart : Set (S.G E × S.G E) :=
    {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
      ¬S.InSameLinkClass q.1 q.2}
  have h_nearReps_subset {κ : Piece E 𝔰} :
      nearRepsOfPiece κ ⊆ S.nearRepresentativesOver T c s c' :=
    fun q ⟨⟨⟨hγ, _⟩, h_over⟩, h_rest⟩ ↦ ⟨⟨hγ, h_over⟩, h_rest⟩
  have h_piece {κ : Piece E 𝔰} {q : S.G E} (hq : q ∈ nearRepsOfPiece κ) : S.piece q = κ :=
    (mem_of_mem_nearRepresentativesOver hq).right
  have h_mem (p : ↥diagonalᶜ) (q : nearRepsOfPiece p.val.1) (q' : nearRepsOfPiece p.val.2) :
      (q.val, q'.val) ∈ apart := by
    refine ⟨⟨h_nearReps_subset q.prop, h_nearReps_subset q'.prop⟩,
      fun ⟨h_disc, h_disc', h_link⟩ ↦ p.prop ?_⟩
    have h_left := piece_eq_some_iff.2 ⟨h_disc, rfl⟩
    have h_right := piece_eq_some_iff.2 ⟨h_disc', h_link.symm⟩
    exact ⟨link q.val, Prod.ext (h_left.symm.trans (h_piece q.prop))
      (h_right.symm.trans (h_piece q'.prop))⟩
  have h_others : ∑' p : ↥diagonalᶜ, product p ≤
      .ofReal (S.unipotentCovolume ^ 2) * ∑' q : apart, .ofReal
        (S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).1 *
          S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).2) := by
    let terms (p : ↥diagonalᶜ) : nearRepsOfPiece p.val.1 × nearRepsOfPiece p.val.2 →
        S.G E × S.G E := Prod.map Subtype.val Subtype.val
    let size (q : S.G E × S.G E) : ℝ≥0∞ :=
      .ofReal (S.unipotentCovolume ^ 2) * .ofReal (S.orbitBoundAtMaxGauge c c' q.1 * S.orbitBoundAtMaxGauge c c' q.2)
    have h_label {p p' : ↥diagonalᶜ} {q : nearRepsOfPiece p.val.1 × nearRepsOfPiece p.val.2}
        {q' : nearRepsOfPiece p'.val.1 × nearRepsOfPiece p'.val.2} (h : terms p q = terms p' q') :
        p = p' := by
      apply Subtype.ext
      have h_first : q.1.val = q'.1.val := congrArg Prod.fst h
      have h_second : q.2.val = q'.2.val := congrArg Prod.snd h
      exact Prod.ext ((h_piece q.1.prop).symm.trans
        ((congrArg S.piece h_first).trans (h_piece q'.1.prop)))
        ((h_piece q.2.prop).symm.trans ((congrArg S.piece h_second).trans (h_piece q'.2.prop)))
    calc
      _ ≤ ∑' p, ∑' q, size (terms p q) :=
        ENNReal.tsum_le_tsum fun p ↦
          enorm_amplitudeSum_mul_le (hT.inter_piece p.val.1) (hT.inter_piece p.val.2)
            (Set.inter_subset_left.trans h_sub) (Set.inter_subset_left.trans h_sub)
      _ ≤ ∑' q : apart, size q :=
        tsum_by_label_le terms size (fun p q ↦ h_mem p q.1 q.2)
          (fun _ ↦ Subtype.val_injective.prodMap Subtype.val_injective) h_label
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ ≤ (∑' κ, part κ) ^ 2 := by grw [enorm_amplitudeSum_le_tsum_fibre S.piece]
    _ = ∑' p : Piece E 𝔰 × Piece E 𝔰, product p := by
      simp_rw [product, sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_prod]
    _ = ∑' p : diagonal, product p + ∑' p : ↥diagonalᶜ, product p :=
      (ENNReal.summable.tsum_add_tsum_compl (s := diagonal) ENNReal.summable).symm
    _ ≤ _ := add_le_add h_diagonal.le h_others

/-- **Remaining terms, reduction to one link.** Let `E` be a CM field with a primitive root of unity
of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing
hypotheses `S.HasLevelAndSizeBounds`. Let `Ω` be a set of reductions, `w ≥ 0` and `ν = S.unipotentCovolume`.
Suppose that the terms with `𝗀 = S.termDisc ≠ 0`, taken link by link, have sum of squared norms of
amplitude sums (`linkSecondMoment`) at most `w ν²` over `Ω`. Then the second moment over `Ω` of
`Γ* = S.remainingTerms`, for the cut Bessel function, is at most `w + b ^ (-k f) 𝒟_id`. -/
theorem secondMoment_remainingTerms_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {w : ℝ} {Ω : Set S.ResidueGL} (hw : 0 ≤ w)
    (h_linkMoment : linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤
      ENNReal.ofReal (w * S.unipotentCovolume ^ 2)) :
    secondMoment (S.amplitudeSum .cut S.remainingTerms) Ω ≤
      w + S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E) := by
  -- Bound each block by `enorm_amplitudeSum_sq_le`, and sum over the pairs that do not satisfy
  -- `InSameLinkClass` by `sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le`.
  classical
  set T : Set (S.G E) := S.remainingTerms with hT
  have h_inter : T ∩ {γ | S.termDisc γ ≠ 0} = {γ | S.termDisc γ ≠ 0} :=
    Set.inter_eq_right.2 fun γ hγ ↦ .inl hγ
  rw [← h_inter] at h_linkMoment
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb_pos : 0 < S.b := b_pos
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.orbitBoundAtMaxGauge c c' q.1 * S.orbitBoundAtMaxGauge c c' q.2)
  let apartOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) : Set (S.G E × S.G E) :=
    {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
      ¬S.InSameLinkClass q.1 q.2}
  let apart (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q | S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2}
  have h_mem {c c' : S.Classes} {s : S.ResidueGL} : apartOver c s c' ⊆ apart c c' :=
    fun q ⟨⟨hq, hq'⟩, h_class⟩ ↦ ⟨isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hq hq',
      h_class⟩
  -- A pair of terms determines its `s`.
  have h_blocks (c c' : S.Classes) :
      ∑' s : Ω, ∑' q : apartOver c s c', size c c' q ≤ ∑' q : apart c c', size c c' q := by
    refine tsum_by_label_le (fun (s : Ω) (q : apartOver c s c') ↦ q.val) (size c c')
      (fun _ q ↦ h_mem q.prop) (fun _ ↦ Subtype.val_injective) ?_
    intro s s' q q' h
    have h_first : q.val.1 = q'.val.1 := congrArg Prod.fst h
    have h_over' := mem_termsOver_of_mem_nearRepresentativesOver q'.prop.1.1
    rw [← h_first] at h_over'
    exact Subtype.ext (eq_of_mem_termsOver
      (mem_termsOver_of_mem_nearRepresentativesOver q.prop.1.1) h_over')
  have h_block (c c' : S.Classes) (s : Ω) : ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 ≤
      ∑' Λ, ‖S.amplitudeSum .cut (T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 +
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : apartOver c s c', size c c' q :=
    enorm_amplitudeSum_sq_le isStable_remainingTerms hT.subset s
  suffices ENNReal.ofReal (∑ c, ∑ c', ∑ s with s ∈ Ω, ‖S.amplitudeSum .cut T c s c'‖ ^ 2) ≤
      .ofReal ((w + S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) * S.unipotentCovolume ^
        2) by
    simp_rw [secondMoment, ← Finset.sum_div]
    rwa [div_le_iff₀ (by positivity), ← ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = ∑ c, ∑ c', ∑' s : Ω, ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 := by
      simp (disch := (intros; positivity)) [← sum_subtype_eq_sum_filter, ofReal_sum_of_nonneg]
    _ ≤ linkSecondMoment (T ∩ {γ | S.termDisc γ ≠ 0}) Ω + .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c, ∑ c', ∑' s : Ω, ∑' q : apartOver c s c', size c c' q := by
      grw [h_block]
      simp [linkSecondMoment, sum_add_distrib, mul_sum]
    _ ≤ .ofReal (w * S.unipotentCovolume ^ 2) + .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) := by
      grw [h_blocks, h_linkMoment]
      gcongr
      exact sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le
    _ = _ := by
      rw [add_mul, ofReal_add (by positivity) (by positivity),
        mul_comm (S.identitySecondMoment / _), ofReal_mul (sq_nonneg S.unipotentCovolume)]

/-- **Remaining terms, one link at a time.** Let `E` be a CM field with a primitive root of unity of
order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing hypotheses
`S.HasLevelAndSizeBounds`. Let `Ω` be a set of reductions, that is, of elements of `S.ResidueGL`, the product
of the general linear groups over the residue fields at the chosen places above the level `M = S.M`.
A reduction `s` meets at a place above `M` if, modulo that place, the span of the frame and its
image under `s` share a nonzero vector; `S.frameIntersectionPlaceNormProd s` is the norm of the product of the places at
which `s` meets. Let `z ≠ 0` be a natural number with `z ≤ S.frameIntersectionPlaceNormProd s` for every `s ∈ Ω`.

Let `T` be the set of rational points `γ` of the unitary group with `S.termDisc γ ≠ 0`. For classes
`c`, `c'`, a reduction `s` and a submodule `Λ`, take the sum of the amplitudes of the `γ ∈ T` that
lie over `(c, s, c')` and have link `Λ`. The squared norms of these sums, added over all `c`, `c'`,
`s ∈ Ω` and `Λ`, give `linkSecondMoment T Ω`, and this is at most `(b ^ (2 f) / z) ^ k 𝒟_main ν²`.
Here `b = S.b` is the size parameter, `k = 𝔰.k` is the dimension of the definite space, `f` is the
number of infinite places of `E`, and `𝒟_main = S.mainSecondMoment` and the covolume
`ν = S.unipotentCovolume` are real constants attached to `S`. -/
theorem linkSecondMoment_le_of_le_frameIntersectionPlaceNormProd {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    {Ω : Set S.ResidueGL} {z : ℕ} (hz : z ≠ 0)
    (h_meet : ∀ s ∈ Ω, z ≤ S.frameIntersectionPlaceNormProd s) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤
      ENNReal.ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The square of the block of one link is bounded by pairs of near representatives in the same
  -- link class.
  let Link : Type := Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)
  let terms (Λ : Link) : Set (S.G E) := {γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}
  have h_stable (Λ : Link) : S.IsStable (terms Λ) := by
    intro u hu u' hu' γ
    simp [terms, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      link_inv_mul_mul_of_mem_besselU hu hu']
  have h_sub (Λ : Link) : terms Λ ⊆ S.remainingTerms := fun γ ⟨h_disc, _⟩ ↦ .inl h_disc
  let nearRepsInLink (c c' : S.Classes) (p : Ω × Link) : Set (S.G E) :=
    S.nearRepresentativesOver (terms p.2) c p.1 c'
  let sameLinkPairs (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧ S.InSameLinkClass q.1 q.2 ∧
      ∃ s : S.ResidueGL, z ≤ S.frameIntersectionPlaceNormProd s ∧ q.1 ∈ S.termsOver c s c'}
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.orbitBoundAtMaxGauge c c' q.1 * S.orbitBoundAtMaxGauge c c' q.2)
  have h_mem {c c' : S.Classes} (p : Ω × Link) (q q' : nearRepsInLink c c' p) :
      (q.val, q'.val) ∈ sameLinkPairs c c' := by
    obtain ⟨⟨s, hs⟩, Λ⟩ := p
    obtain ⟨γ, hγ⟩ := q
    obtain ⟨γ', hγ'⟩ := q'
    obtain ⟨h_disc : S.termDisc γ ≠ 0, h_link : link γ = Λ⟩ := mem_of_mem_nearRepresentativesOver hγ
    obtain ⟨h_disc' : S.termDisc γ' ≠ 0, h_link' : link γ' = Λ⟩ :=
      mem_of_mem_nearRepresentativesOver hγ'
    have h_pair : S.IsNearPairOverAgreeingBlock c c' (γ, γ') :=
      isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hγ hγ'
    have h_class : S.InSameLinkClass γ γ' := ⟨h_disc, h_disc', h_link.trans h_link'.symm⟩
    exact ⟨h_pair, h_class, s, h_meet s hs, mem_termsOver_of_mem_nearRepresentativesOver hγ⟩
  have h_blocks (c c' : S.Classes) :
      ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 ≤
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : sameLinkPairs c c', size c c' q := by
    let pair (p : Ω × Link) : nearRepsInLink c c' p × nearRepsInLink c c' p → S.G E × S.G E :=
      Prod.map Subtype.val Subtype.val
    let weight (q : S.G E × S.G E) : ℝ≥0∞ := .ofReal (S.unipotentCovolume ^ 2) * size c c' q
    have h_label {p p' : Ω × Link} {q : nearRepsInLink c c' p × nearRepsInLink c c' p}
        {q' : nearRepsInLink c c' p' × nearRepsInLink c c' p'} (h : pair p q = pair p' q') :
        p = p' := by
      have h_first : q.1.val = q'.1.val := congrArg Prod.fst h
      have h_over' := mem_termsOver_of_mem_nearRepresentativesOver q'.1.prop
      obtain ⟨-, h_link : link q.1.val = p.2⟩ := mem_of_mem_nearRepresentativesOver q.1.prop
      obtain ⟨-, h_link' : link q'.1.val = p'.2⟩ := mem_of_mem_nearRepresentativesOver q'.1.prop
      rw [← h_first] at h_over' h_link'
      exact Prod.ext (Subtype.ext (eq_of_mem_termsOver
        (mem_termsOver_of_mem_nearRepresentativesOver q.1.prop) h_over')) (h_link.symm.trans h_link')
    calc
      _ = ∑' p : Ω × Link, ‖S.amplitudeSum .cut (terms p.2) c p.1 c'‖ₑ ^ 2 :=
        ENNReal.tsum_prod.symm
      _ ≤ ∑' p, ∑' q, weight (pair p q) :=
        ENNReal.tsum_le_tsum fun p ↦ (sq _).trans_le
          (enorm_amplitudeSum_mul_le (h_stable p.2) (h_stable p.2) (h_sub p.2) (h_sub p.2))
      _ ≤ ∑' q : sameLinkPairs c c', weight q :=
        tsum_by_label_le pair weight (fun p q ↦ h_mem p q.1 q.2)
          (fun _ ↦ Subtype.val_injective.prodMap Subtype.val_injective) h_label
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ = ∑ c : S.Classes, ∑ c' : S.Classes,
        ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 := by
      simp only [linkSecondMoment, tsum_fintype (β := S.Classes), terms, Link]
    _ ≤ .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : sameLinkPairs c c', size c c' q := by
      grw [h_blocks]
      simp only [mul_sum, le_refl]
    _ ≤ .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment) := by
      gcongr
      exact sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le hz
    _ = _ := by rw [mul_comm _ (S.unipotentCovolume ^ 2), ofReal_mul (sq_nonneg _)]

end New.BesselSeriesData
