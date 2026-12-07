module

public import KeyTheorems.PoincareMap.MainTerm.OpenCellMoment
public import KeyTheorems.PoincareMap.Abstract.PositiveType
public import KeyTheorems.PoincareMap.RemainingTerms.SquareExpansion
public import KeyTheorems.PoincareMap.Terms.Cutoffs.SecondMoment
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Bounds for the second moment

Separate the terms in the Bessel subgroup from the remaining terms. Bounding each
part gives an upper bound for the full second moment of the amplitude blocks.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-! ### The second moment over the whole group -/

/-- If `Ω` is disjoint from the reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel
subgroup give `0` over `Ω`, so all terms and the terms off the Bessel subgroup have the same second
moment over `Ω`. -/
lemma secondMoment_univ_eq_secondMoment_compl_besselS [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    {Ω : Set S.ResidueGL} (hΩ : ∀ s ∈ Ω, s ∉ S.reducedImage besselS) :
    secondMoment (S.amplitudeSum .full Set.univ) Ω =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
  classical
  rw [amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS, Set.univ_inter,
    Set.univ_inter]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.add_apply, amplitudeSum_besselS_eq_zero (hΩ s (mem_filter.1 hs).2), add_zero]

open scoped Classical in
/-- At most `M ^ f #R̄₀` elements lie in a coset of the reduction `R̄₀` of the Bessel subgroup by an
integral scalar (`InScalarCoset`), as only the residues of the scalar at the chosen places
matter. -/
lemma card_inScalarCoset_le : #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} ≤
    S.M ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) := by
  -- Multiply in the matrix spaces so that scalar families with zero components are allowed.
  let act (r : (∀ (i : Fin 2) (w : S.chosenPlaces i), ResField w.1) × S.reducedImage besselS)
      (i : Fin 2) (w : S.chosenPlaces i) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.1) :=
    r.1 i w • (r.2.val i w).val
  let toRange (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) : Set.range act :=
    ⟨fun i w ↦ (s.val i w).val, by
      obtain ⟨ζ, t, ht, h_eq⟩ := s.prop
      exact ⟨(fun _ w ↦ NumberFields.reduceAt w.1 ζ, ⟨t, ht⟩), funext₂ fun i w ↦ (h_eq i w).symm⟩⟩
  have h_inj : toRange.Injective := fun s t h ↦
    Subtype.ext (funext₂ fun i w ↦ Units.ext (congrFun₂ (congrArg Subtype.val h) i w))
  have h_surj : (Set.rangeFactorization act).Surjective := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  rw [← Fintype.card_subtype, card_eq_nat_card]
  refine ((Nat.card_le_card_of_injective toRange h_inj).trans
    (Nat.card_le_card_of_surjective _ h_surj)).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_pi, card_resField_eq_levelPrime, prod_const, card_univ,
    S.card_chosenPlaces, Fin.prod_univ_two, mul_pow]

/-- Let the filling `S` be admissible (`HasLevelAndSizeBounds`), which includes the bound
`b^(11kf) 𝒟_id ≤ 𝒟_main`. Then `b^(5kf) 𝒟_id ≤ b^(-6ka) 𝒟_main` for any set `places` of chosen
places above the level prime `p₀` (`chosenPlaces 0`), where `a = #places`. -/
lemma pow_mul_identitySecondMoment_le_mul_mainSecondMoment [S.HasLevelAndSizeBounds]
    (places : Finset (S.chosenPlaces 0)) :
    S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment := by
  have h_places : #places ≤ Core.numInfPlaces E :=
    places.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  have h_exp : 6 * 𝔰.k * #places + 5 * (𝔰.k * Core.numInfPlaces E) ≤
      11 * (𝔰.k * Core.numInfPlaces E) := by
    linarith [Nat.mul_le_mul_left (6 * 𝔰.k) h_places]
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos (pow_pos b_pos _) _), ← mul_assoc, ← pow_mul, ← pow_add]
  exact S.pow_mul_identitySecondMoment_le_mainSecondMoment h_exp

/-- For each chosen place `w` above `p₀`, let `vectors w` be a nonzero vector of the span of the
frame modulo `w`. If its Boolean is `true`, it is taken modulo the conjugate of `w` instead. Let `s`
fix all of them. So `frameIntersectionPlaceNormProd s`, the product of the norms of the places at which `s` meets, is at
least `levelPrime 0 ^ numInfPlaces E`. -/
lemma levelPrime_pow_le_frameIntersectionPlaceNormProd_of_mem_stabilizer
    {vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w} {s : S.ResidueGL}
    (hs : s ∈ S.frameVectorStabilizerAtPlaces univ vectors) : S.levelPrime 0 ^ Core.numInfPlaces E ≤ S.frameIntersectionPlaceNormProd s := by
  classical
  let φ (w : S.chosenPlaces 0) : (Σ j : Fin 2, S.chosenPlaces j) × Bool := (⟨0, w⟩, (vectors w).1)
  have hφ : φ.Injective := fun w w' h ↦ by simpa [φ] using congrArg Prod.fst h
  have h_meet : ∀ p ∈ univ.image φ, S.HasNonzeroFrameIntersectionAt s p :=
    forall_mem_image.2 fun w hw ↦ hasNonzeroFrameIntersectionAt_of_mem_residueFrameVectorStabilizer (mem_frameVectorStabilizerAtPlaces.1 hs w hw)
  refine le_trans ?_ (prod_le_frameIntersectionPlaceNormProd h_meet)
  rw [prod_image hφ.injOn]
  simp [φ, S.card_chosenPlaces]

open scoped Classical in
/-- The second moment over the integral scalar cosets is at most the bound on their size times
any pointwise upper bound `C` for the second moment. -/
lemma sum_secondMoment_inScalarCoset_le
    {C : ℝ} (hC : 0 ≤ C)
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ C) :
    ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s,
        secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      (S.M : ℝ) ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) * C := by
  calc _ ≤ #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} • C :=
        sum_le_card_nsmul _ _ _ fun s _ ↦ h_le s
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_inScalarCoset_le (S := S))) hC

/-- Let the filling `S` be admissible (`HasLevelAndSizeBounds`). Then `8 M ^ f 𝒟_id ≤ b^(-6kf) 𝒟_main`, as
`b^(11kf) 𝒟_id ≤ 𝒟_main`, `8 M ^ f ≤ b (b²³) ^ f` and `23 f + 1 ≤ 5 k f`. -/
lemma eight_mul_M_pow_mul_identitySecondMoment_le [S.HasLevelAndSizeBounds] :
    8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_exp : 23 * Core.numInfPlaces E + 1 ≤ 5 * (𝔰.k * Core.numInfPlaces E) := by
    nlinarith [S.thousand_mul_le_k, NeZero.one_le (n := Core.numInfPlaces E)]
  have hb : 1000 ≤ S.b := S.thousand_le_b
  calc _ ≤ S.b * (S.b ^ 23) ^ Core.numInfPlaces E * S.identitySecondMoment := by
        grw [M_le_b_pow, show (8 : ℝ) ≤ S.b by linarith]
    _ ≤ S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by
      grw [← pow_mul, ← pow_succ', pow_le_pow_right₀ S.one_le_b h_exp]
    _ ≤ _ := pow_mul_identitySecondMoment_le_mul_mainSecondMoment univ

/-- Let the filling `S` be admissible (`HasLevelAndSizeBounds`). The bound `(b^(2f) / p₀^f)^k 𝒟_main` on sums
over links is at most an eighth of `b^(-6kf) 𝒟_main`, as `b¹⁰ ≤ p₀` (`le_levelPrime`). -/
lemma div_levelPrime_pow_mul_mainSecondMoment_le :
    (S.b ^ (2 * Core.numInfPlaces E) / (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k *
        S.mainSecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 8 := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_eight : 8 ≤ S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)) := by
    grw [← S.forty_le_k_mul_numInfPlaces, ← two_le_b]
    norm_num
  calc _ ≤ (S.b ^ (2 * Core.numInfPlaces E) / (S.b ^ 10) ^ Core.numInfPlaces E) ^ 𝔰.k *
        S.mainSecondMoment := by grw [Nat.cast_pow, ← le_levelPrime]
    _ = (S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)))⁻¹ *
        ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment) := by
      rw [card_univ, S.card_chosenPlaces, inv_pow, div_pow]
      field
    _ ≤ _ := by grw [← div_eq_inv_mul, h_eight]

private lemma remainingSecondMomentSqrtError_le_half_inv_four :
    S.remainingSecondMomentSqrtError ≤ (S.b ^ 4)⁻¹ / 2 := by
  have hb : 0 < S.b := S.b_pos
  have h_pow : 4 ≤ S.b ^ 16 :=
    (show 4 ≤ S.b by linarith [S.thousand_le_b]).trans (le_self_pow₀ S.one_le_b (by decide))
  refine S.remainingSecondMomentSqrtError_le.trans ?_
  rw [← div_eq_mul_inv, inv_eq_one_div, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [show S.b ^ 20 = S.b ^ 4 * S.b ^ 16 by rw [← pow_add]]
  nlinarith only [mul_le_mul_of_nonneg_left h_pow (pow_nonneg S.b_pos.le 4)]

open scoped Classical in
/-- At each chosen place above the first level prime take a nonzero frame vector.
If the scalar cosets contribute at most half the bound for the fixer of all these vectors,
the remaining links and their cutoff error fit within the other half. -/
lemma secondMoment_frameStabilizer_univ_le [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    (vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w)
    (h_cosets : ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s,
        secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 2) :
    secondMoment (S.amplitudeSum .full Set.univ) (S.frameVectorStabilizerAtPlaces univ vectors) ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  -- The scalar cosets are small. Off them the expansion of the squares applies, and its sums over
  -- links are small because every `s` in the fixer meets at `f` places above `p₀`.
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment
  have h_id_le_target : 8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤ target :=
    eight_mul_M_pow_mul_identitySecondMoment_le
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  let Ω : Set S.ResidueGL := {s | s ∈ S.frameVectorStabilizerAtPlaces univ vectors ∧ ¬∃ ζ : Ô E, S.InScalarCoset ζ s}
  -- On `Ω` the sums over links give at most `linkBound ≤ b^(-8kf) 𝒟_main`, as `b¹⁰ ≤ p₀`.
  let linkBound : ℝ := (S.b ^ (2 * Core.numInfPlaces E) /
    (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k * S.mainSecondMoment
  have h_links : linkBound ≤ target / 8 := div_levelPrime_pow_mul_mainSecondMoment_le
  have h_id : S.remainingSecondMomentSqrtError ^ 2 * S.identitySecondMoment ≤ target / 8 := by
    have h_inv : S.remainingSecondMomentSqrtError ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by unfold remainingSecondMomentSqrtError; positivity)
      have h_four : (S.b ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb)
      linarith [remainingSecondMomentSqrtError_le_half_inv_four (S := S)]
    grw [h_inv, ← h_id_le_target, ← one_le_pow₀ (Nat.one_le_cast.2 (one_le_two.trans two_le_M))]
    linarith
  have h_rest : ∑ s : S.ResidueGL with s ∈ Ω, β s ≤ target / 2 := by
    have h_avoid : S.AvoidsScalarCosets Ω := fun ζ h_int _ _ s hs h ↦ hs.2 ⟨⟨ζ, h_int⟩, h⟩
    have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
      fun s hs h ↦ hs.2 ⟨1, inScalarCoset_one h⟩
    calc _ = secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
          rw [← secondMoment_eq_sum_secondMoment_singleton,
            secondMoment_univ_eq_secondMoment_compl_besselS h_off]
      _ ≤ (√linkBound + S.remainingSecondMomentSqrtError * √S.identitySecondMoment) ^ 2 := by
        rw [← Real.sqrt_le_left (by unfold remainingSecondMomentSqrtError; positivity)]
        exact sqrt_secondMoment_compl_besselS_le h_avoid (by positivity)
          (linkSecondMoment_le_of_le_frameIntersectionPlaceNormProd
          (pow_ne_zero _ (S.levelPrime_prime_and_ne 0).1.ne_zero)
          fun s hs ↦ levelPrime_pow_le_frameIntersectionPlaceNormProd_of_mem_stabilizer hs.1)
      _ ≤ 2 * (linkBound + S.remainingSecondMomentSqrtError ^ 2 * S.identitySecondMoment) := by
        grw [add_sq_le, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_id_nonneg]
      _ ≤ target / 2 := by linarith [h_links, h_id]
  calc _ = ∑ s : S.ResidueGL with s ∈ S.frameVectorStabilizerAtPlaces univ vectors ∧ ∃ ζ : Ô E, S.InScalarCoset ζ s, β s +
        ∑ s : S.ResidueGL with s ∈ Ω, β s := by
        rw [secondMoment_eq_sum_secondMoment_singleton,
          ← sum_filter_add_sum_filter_not _ fun s : S.ResidueGL ↦ ∃ ζ : Ô E, S.InScalarCoset ζ s,
          filter_filter, filter_filter]
        congr!
    _ ≤ ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s + ∑ s : S.ResidueGL with s ∈ Ω,
      β s := by
      gcongr
      · exact fun s _ _ ↦ secondMoment_nonneg
      · exact And.right
    _ ≤ target := by linarith [h_cosets, h_rest]

/-- Let the filling `S` be admissible (`HasLevelAndSizeBounds`) and assume Weil data on `E`. Over the open
`s` that fix the given nonzero vectors of the span of the frame at a set of `a` chosen places above
`p₀` (`frameVectorStabilizerAtPlaces`) we have `∑ ‖P_s‖² ≤ (1 + 4 b⁻⁴) b^(-6ka) 𝒟_main`. The element `s` is open if at some
chosen place above `p₀` no leading minor of size less than `n = ϱ + 1` of `frameGram`, the matrix of
the products of the frame with its image under `s`, vanishes. -/
lemma secondMoment_frameStabilizer_openCell_le [S.HasLevelAndSizeBounds] [WeilData E]
    (h_bessel_bounds : S.HasBesselLocalBounds)
    (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) :
    secondMoment (S.amplitudeSum .full Set.univ)
        {s : S.ResidueGL | s ∈ S.frameVectorStabilizerAtPlaces places vectors ∧ S.HasNonzeroLeadingFrameMinorsAtSomePlace s} ≤
      (1 + 4 / S.b ^ 4) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment) := by
  -- No open element lies in a scalar coset, so the expansion and the main term apply.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hb₁ : 1 ≤ S.b := S.one_le_b
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment with h_target_def
  have h_id : S.identitySecondMoment ≤ target := (le_mul_of_one_le_left identitySecondMoment_nonneg
    (one_le_pow₀ hb₁)).trans (pow_mul_identitySecondMoment_le_mul_mainSecondMoment places)
  have h_target_nonneg : 0 ≤ target := identitySecondMoment_nonneg.trans h_id
  set Ω : Set S.ResidueGL := {s | s ∈ S.frameVectorStabilizerAtPlaces places vectors ∧ S.HasNonzeroLeadingFrameMinorsAtSomePlace s}
  have h_avoid : S.AvoidsScalarCosets Ω :=
    fun ζ h_int _ _ s hs h_coset ↦ h_coset.not_hasNonzeroLeadingFrameMinorsAtSomePlace hs.2
  have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
    fun s hs h ↦ (inScalarCoset_one h).not_hasNonzeroLeadingFrameMinorsAtSomePlace hs.2
  -- With `x = b⁻⁴` we have `(1 + x)^(1/2) ≤ 1 + x / 2` and `the square-root error is at most `x / 2``.
  have hx₀ : 0 ≤ (S.b ^ 4)⁻¹ := by positivity
  have hx : (S.b ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
  have h_small : S.remainingSecondMomentSqrtError ≤ (S.b ^ 4)⁻¹ / 2 :=
    remainingSecondMomentSqrtError_le_half_inv_four
  have h_bound : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      (1 + (S.b ^ 4)⁻¹) * √target :=
    calc _ ≤ √((1 + (S.b ^ 4)⁻¹) * target) + S.remainingSecondMomentSqrtError * √S.identitySecondMoment := by
          refine sqrt_secondMoment_compl_besselS_le h_avoid (by positivity) ?_
          rw [h_target_def, ← mul_assoc]
          exact linkSecondMoment_openCell_le h_bessel_bounds places vectors
      _ ≤ (1 + (S.b ^ 4)⁻¹ / 2) * √target + (S.b ^ 4)⁻¹ / 2 * √target := by
        grw [Real.sqrt_mul (by positivity), Real.sqrt_one_add_le (by linarith), h_small, h_id]
      _ = (1 + (S.b ^ 4)⁻¹) * √target := by ring
  calc _ ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * target := by
        grw [secondMoment_univ_eq_secondMoment_compl_besselS h_off, (Real.sqrt_le_iff.1 h_bound).2,
          mul_pow, Real.sq_sqrt h_target_nonneg]
    _ ≤ (1 + 4 / S.b ^ 4) * target := by
      gcongr
      rw [div_eq_mul_inv]
      nlinarith

end BesselSeriesData

end PoincareMap
