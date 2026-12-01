module

public import New.PoincareMap.Terms.Setting.FillingLevel.FillingLevelData
public import Lib.General.Algebra.AbsIntegrallyClosedLocalInstances

/-!
# Coset amplitudes and finite entry sets

The translates of the amplitude are summed over a coset. The finite entry sets
bound the possible entries and determine the places where integrality is needed.
-/

@[expose] public section

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums and the set of entries -/

section

variable (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

/-- The sum of the amplitudes of `u γ u'⁻¹`, for the Bessel function named by `side` (full or cut),
over the pairs `(u, u')` of rational points of the unipotent group 𝖴 for which `u γ u'⁻¹` lies over
the block `(c, s, c')`. -/
noncomputable def cosetAmplitude (side : FullOrCut) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU,
    (S.termsOver c s c').indicator (S.amplitude side c c') (x.1.val * γ * x.2.val⁻¹)

/-- The nonzero integers `δ` of `E` with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. The
nonzero leading minors of a term with nonzero cut amplitude are such integers
(`New.Filling.leadingMinor_mem_boundedNonzeroIntegers`). -/
def boundedNonzeroIntegers : Set E :=
  {δ : E | δ ≠ 0 ∧ IsIntegral ℤ δ ∧ ∀ v : InfinitePlace E, ‖Φ v δ‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2)}

/-- The set `S.boundedNonzeroIntegers` is finite. It consists of the nonzero integers `δ` of `E`
with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place of `E`. -/
lemma finite_boundedNonzeroIntegers : S.boundedNonzeroIntegers.Finite := by
  refine (Embeddings.finite_of_norm_le E ℂ √(S.b ^ (270 * 𝔰.n ^ 2))).subset ?_
  rintro δ ⟨-, h_int, h_le⟩
  refine ⟨h_int, fun φ ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [← InfinitePlace.apply, ← mk_Φ (InfinitePlace.mk φ), InfinitePlace.apply]
  exact h_le _

/-- There are finitely many quotients of two elements of `boundedNonzeroIntegers`. -/
lemma finite_quotient_boundedNonzeroIntegers :
    {t : Eˣ | ∃ δ ∈ S.boundedNonzeroIntegers, ∃ δ' ∈ S.boundedNonzeroIntegers, δ / δ' = t}.Finite :=
  Finite.preimage (f := Units.val) Units.val_injective.injOn
    (S.finite_boundedNonzeroIntegers.image2 (fun δ δ' : E ↦ δ / δ') S.finite_boundedNonzeroIntegers)

/-- The finite set 𝒯 of entries: the quotients of two elements of `boundedNonzeroIntegers`. -/
noncomputable def entrySet : Finset Eˣ := S.finite_quotient_boundedNonzeroIntegers.toFinset

/-- A finite adele is integral off T for all sufficiently large finite sets T of finite places. -/
lemma eventually_mem_integralOff (a : 𝔸f E) :
    ∀ᶠ T : Finset (FinPlace E) in Filter.atTop, a ∈ integralOff T := by
  -- It suffices that `T` contain the finitely many places where `a` is not integral.
  have h_fin : {w : FinPlace E | a w ∉ LocInt w}.Finite := a.2
  filter_upwards [eventually_ge_atTop h_fin.toFinset] with T hT
  have h_int (w : FinPlace E) (hw : w ∉ T) : a w ∈ LocInt w :=
    by_contra fun h_not ↦ hw (hT (h_fin.mem_toFinset.2 h_not))
  simpa [integralOff] using h_int

/-- The finite set of places at which an adele has a nonintegral component. -/
noncomputable def nonIntegralPlaces (a : 𝔸f E) : Finset (FinPlace E) :=
  (show {w : FinPlace E | a w ∉ LocInt w}.Finite from a.2).toFinset

private lemma integralOff_of_nonIntegralPlaces_subset {a : 𝔸f E} {T : Finset (FinPlace E)}
    (h : nonIntegralPlaces a ⊆ T) : a ∈ integralOff T := by
  have h_int (w : FinPlace E) (hw : w ∉ T) : a w ∈ LocInt w :=
    by_contra fun hn ↦ hw (h (by simpa [nonIntegralPlaces] using hn))
  simpa [integralOff] using h_int

open scoped Classical in
/-- The union of the denominator places of the entries, the basis and its inverse, and the level
and prime inverses, together with their conjugates. -/
noncomputable def integralOffPlaces (T₀ : Finset Eˣ) : Finset (FinPlace E) :=
  let A := T₀.biUnion fun t ↦ nonIntegralPlaces (t.val : 𝔸f E) ∪ nonIntegralPlaces (t⁻¹.val : 𝔸f E)
  let B := (Finset.univ : Finset (𝔰.BesselIndex × 𝔰.BesselIndex)).biUnion
    fun (i, j) ↦ nonIntegralPlaces (S.latticeBasis i j) ∪ nonIntegralPlaces (S.latticeBasis⁻¹ i j)
  let T := A ∪ B ∪ nonIntegralPlaces S.ideleM⁻¹.val ∪ nonIntegralPlaces (((S.N : E)⁻¹ : E) : 𝔸f E)
  T ∪ T.image star

/-- The chosen set is conjugation-stable, and all the inputs are integral away from it. -/
theorem integralOffPlaces_spec (T₀ : Finset Eˣ) :
    let T := S.integralOffPlaces T₀
    T.StarStable ∧
    (∀ t ∈ T₀, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T) ∧
    Fact (S.ideleM⁻¹.val ∈ integralOff T) ∧
    S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T) ∧
    (S.N : E)⁻¹ ∈ ratIntegralOff T := by
  classical
  have h_conj : (S.integralOffPlaces T₀).StarStable := by
    unfold integralOffPlaces
    refine ⟨fun w hw ↦ ?_⟩
    rcases Finset.mem_union.1 hw with hw | hw
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem star hw)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      rw [star_star]
      exact Finset.mem_union_left _ hv
  refine ⟨h_conj, fun t ht ↦ ⟨?_, ?_⟩, ⟨?_⟩, mem_intGL.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
  all_goals apply integralOff_of_nonIntegralPlaces_subset; intro w hw
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_union_left _ hw⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_union_right _ hw⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, Finset.mem_union_left _ hw⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, Finset.mem_union_right _ hw⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)

end

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

/-- Let `w_p = weylElem 𝔰.ϱ p` be the Weyl element with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / p̄_a` on
the `𝔰.ϱ` hyperbolic pairs of the hermitian space of `S`. At an infinite place `v` with chosen
embedding `Φ v`, its rescaled image `ratToInf` is `w_q`, where `q i` is `Φ v (p i)` times the square
`frameScaleSq v i` of the scale of the `i`-th frame vector, read as a unit by `unitOrOne`. -/
lemma ratToInf_weylElem (p : ℕ → Eˣ) (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) := by
  -- Compare entries column by column; each column has one nonzero entry. Conjugating by the scales
  -- `basisScale` multiplies the entries on the pair of floor `a` by `S.frameScaleSq v a` or by its
  -- inverse, and keeps the others.
  ext i j
  rcases j with a | (a | a) | a
  all_goals
    simp [weylElem, weylOn, BesselIndex.level, basisScale, frameScaleSq, unitOrOne, two_mul,
      pow_add, Nat.add_sub_assoc, Nat.Prime.ne_zero]
    split_ifs with hi
    · simp [field, ← Complex.ofReal_pow, hi, Nat.Prime.ne_zero]
    · simp

/-- At an infinite place `v`, the rescaled image of `w_p σ` is `w_q` times the rescaled image of
`σ`, where `q i` is `Φ v (p i)` times the squared scale `frameScaleSq v i`. -/
lemma ratToInf_weylElem_mul {σ : S.G E} {p : ℕ → Eˣ} (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p * σ) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v := by
  rw [map_mul, Pi.mul_apply, ratToInf_weylElem]

end

end New.Filling
