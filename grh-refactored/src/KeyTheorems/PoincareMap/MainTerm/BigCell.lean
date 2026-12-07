module

public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLevelData
public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LastEntry.ScaledOrbitalIntegrals
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel
public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLocalCharacter
public import NumberTheory.NumberFields.NumberTheory.General.FrequencySums
public import KeyTheorems.PoincareMap.BesselSeriesData.Box.BoxMeasurability
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import KeyTheorems.PoincareMap.BesselSeriesData.BesselLevelStructure
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import NumberTheory.NumberFields.NumberTheory.General.AdelicRepresentatives
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LastEntry.KloostermanSum
public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums
public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLevelComparison
public import KeyTheorems.PoincareMap.Terms.Cells.Terms
public import KeyTheorems.PoincareMap.Terms.Contributing.BesselCharacterAgreement
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Coset amplitudes in the big cell

An open reduction forces the terms into the big cell. Their amplitude sum becomes a finite sum
of coset amplitudes indexed by the nonzero entries.

## Relation to the literature

Source: new. Coset amplitudes of the terms in the big cell, part of the main-term bound, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums and the set of entries -/

section

variable (S : BesselSeriesData E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

/-- The sum of the amplitudes of `u γ u'⁻¹`, for the Bessel function named by `side` (full or cut),
over the pairs `(u, u')` of rational points of the unipotent group 𝖴 for which `u γ u'⁻¹` lies over
the block `(c, s, c')`. -/
noncomputable def cosetAmplitude (side : FullOrCut) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU,
    (S.termsOver c s c').indicator (S.amplitude side c c') (x.1.val * γ * x.2.val⁻¹)

/-- The nonzero integers `δ` of `E` with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. The
nonzero leading minors of a term with nonzero cut amplitude are such integers
(`PoincareMap.BesselSeriesData.leadingMinor_mem_boundedNonzeroIntegers`). -/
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

end PoincareMap.BesselSeriesData

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : BesselSeriesData E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-! ### Terms in the big cell and class sums -/

section

/-- For classes `c`, `c'`, the translate `translateByClassReps c c'` (h_c⁻¹ γ h_c') of
`u⁻¹ * γ * u'` equals the inverse of the translate of `u` by `c, c`, times the translate of `γ` by
`c, c'`, times the translate of `u'` by `c', c'`. -/
lemma translateByClassReps_inv_mul_mul (c c' : S.Classes) (u γ u' : S.G E) :
    S.translateByClassReps c c' (u⁻¹ * γ * u') =
      (S.translateByClassReps c c u)⁻¹ * S.translateByClassReps c c' γ *
        S.translateByClassReps c' c' u' := by
  simp [translateByClassReps, mul_assoc]

/-- If `σ` fixes the vectors `e_a`, `e*_a` of the `ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), so does
its translate `h_c⁻¹ σ h_c'` by class representatives. -/
lemma translateByClassReps_mem_floorGroup {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (c c' : S.Classes) :
    S.translateByClassReps c c' σ ∈ floorGroup 𝔰.ϱ := by
  simp [mem_floorGroup, Sum.forall, apply_eq_one_apply_of_mem_floorGroup hσ,
    coe_translateByClassReps, classBasis, toBesselH,
    besselLatticeBasis, mul_apply, Matrix.one_apply]

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let
`L = h_c⁻¹ σ h_c'` be its translate by the representatives of the classes `c`, `c'`, and let `z` be
the last frame vector, of index `𝔰.top`. Then `L z = orbitPoint 𝔰.top L⁻¹` is the vector
`c.out⁻¹ ω - (t / N) z` in the lattice basis, where `N = π π̄` with `π = S.piN`. Here
`t = h(z, σ z)` is the last diagonal entry of `S.frameProducts σ`, `ω` holds the coordinates of
`σ z` at the basis vectors `𝔰.indexX₀ j` of `X₀`, and `c.out ∈ U(X₀)` is the chosen representative
of `c`. -/
lemma orbitPoint_top_translateByClassReps_inv {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (c c' : S.Classes) :
    orbitPoint 𝔰.top (S.translateByClassReps c c' σ)⁻¹ =
      vectorOfLastEntry S.piN (algebraMap E (𝔸f E) (S.frameProducts σ 𝔰.top 𝔰.top))
        (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) := by
  -- The change of basis on the right fixes `z`, so the column of `σ` at `z` remains.
  have h_fix : (classBasis c').val *ᵥ Pi.single 𝔰.z 1 = Pi.single 𝔰.z 1 := by
    simp [funext_iff, Sum.forall, classBasis, toBesselH, besselLatticeBasis, mul_apply]
  have h_column : orbitPoint 𝔰.top (S.translateByClassReps c c' σ)⁻¹ =
      S.latticeBasis⁻¹.val *ᵥ
        fromBlocks 1 0 0 (fromBlocks (fromBlocks c.out⁻¹.val.val 0 0 1) 0 0 1) *ᵥ
        fun i : 𝔰.BesselIndex ↦ algebraMap E (𝔸f E) (σ.val.val i 𝔰.z) := by
    have h_map : σ.val.val.map (algebraMap E (𝔸f E)) *ᵥ Pi.single 𝔰.z 1 =
        fun i : 𝔰.BesselIndex ↦ algebraMap E (𝔸f E) (σ.val.val i 𝔰.z) := mulVec_single_one _ 𝔰.z
    rw [← h_map, ← h_fix]
    simp [orbitPoint, coe_translateByClassReps, classBasis, toBesselH, ← mulVec_mulVec,
      -mulVec_single]
  rw [h_column, vectorOfLastEntry]
  -- Both sides are the inverse of the lattice basis applied to a vector; compare the vectors.
  congr 1
  simp [funext_iff, Sum.forall, frameGram, splitGram, middleGram, mulVec, ← piN_mul_star,
    ← mul_assoc, ← star_mul, apply_eq_one_apply_of_mem_floorGroup hσ, dotProduct, mul_apply]

/-- The norm equation. Let `σ` be an isometry of the hermitian form `h` over `E`, and let it fix the
vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let `z` be the basis
vector `𝔰.z`, the last frame vector (index `𝔰.top`), with `h(z, z) = -N` for the prime `N = S.N`.
Then `N ω̄ · ω = t t̄ - N²`, where `ω` holds the coordinates of `σ z` in the basis of `X₀` indexed
by `𝔰.κ` and `t = h(z, σ z)` is the last diagonal entry of `S.frameProducts σ`. -/
lemma mul_star_dotProduct_eq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    S.N * star (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) ⬝ᵥ
        (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) =
      S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 := by
  -- With `a` the coordinate of `σ z` at `z`, we have `t = -N a` and
  -- `-N = h(σ z, σ z) = ω̄ · ω - N a ā`.
  let ω : 𝔰.κ → E := fun j ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z
  let a : E := σ.val.val 𝔰.z 𝔰.z
  have h_last : S.frameProducts σ 𝔰.top 𝔰.top = -(S.N * a) := by
    simp [a, frameGram, middleGram, splitGram, mul_apply]
  have h_form : (σ.val.valᴴ * (S.ratMiddle E).splitGram * σ.val.val) 𝔰.z 𝔰.z =
      (S.ratMiddle E).splitGram 𝔰.z 𝔰.z := by rw [mem_U.1 σ.prop]
  have h_norm : star ω ⬝ᵥ ω + -(star a * S.N * a) = -S.N := by
    simpa [apply_eq_one_apply_of_mem_floorGroup hσ, middleGram, splitGram, mul_apply, dotProduct,
      Matrix.one_apply]
      using h_form
  rw [h_last, star_neg, star_mul', star_natCast]
  linear_combination S.N * h_norm

/-- Weyl elements move to the left of the translate: `h_c⁻¹ (w_p σ) h_c' = w_p (h_c⁻¹ σ h_c')`, with
the entries `p` read in the finite adeles on the right. -/
lemma translateByClassReps_weylElem_mul (c c' : S.Classes) (p : ℕ → Eˣ) (σ : S.G E) :
    S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ) =
      weylElem 𝔰.ϱ (Units.map (algebraMap E (𝔸f E)) ∘ p) * S.translateByClassReps c c' σ := by
  -- No `e*_a` has level below `ϱ`.
  have h_level (a : Fin 𝔰.ϱ) : ¬2 * 𝔰.ϱ - a < 𝔰.ϱ := by lia
  -- The Weyl element commutes with the change of basis, entry by entry.
  simp +contextual [Subtype.ext_iff, ← mul_assoc, Units.ext_iff, ← ext_iff, Sum.forall, weylElem,
    weylOn, coe_translateByClassReps, classBasis, toBesselH, besselLatticeBasis,
      fromBlocks_multiply,
    fromCols_mul_fromBlocks, mul_apply, Matrix.one_apply, BesselIndex.level, h_level,
    apply_ite (algebraMap E (𝔸f E))]

end

/-- Let `S` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`. Let `γ` be a term over
`(c, s, c')` (`termsOver`). Suppose that its amplitude for the cut Bessel function W♭, the integral
of `W♭(y) ⊗ W♭(γ⁻¹ y)^*` against the cutoffs of `c`, `c'` over the points `y` at infinity, is
nonzero. Then each nonzero leading minor `δ` of the matrix `S.frameProducts γ = (h(f_j, γ f_l))` of
products of the frame `f` with its image lies in `S.boundedNonzeroIntegers`: it is an integer of `E`
with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. Here `b = S.b` is the size parameter of
`S` and `n = 𝔰.n = ϱ + 1`. -/
lemma leadingMinor_mem_boundedNonzeroIntegers [WeilData E]
    [S.HasLevelAndSizeBounds] {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (h_amp : S.amplitude .cut c c' γ ≠ 0) {l : Fin (𝔰.n + 1)}
    (h_ne : leadingMinor (S.frameProducts γ) l ≠ 0) :
    leadingMinor (S.frameProducts γ) l ∈ S.boundedNonzeroIntegers := by
  refine ⟨h_ne, IsIntegral.det fun _ _ ↦ isIntegral_frameProducts hγ _ _, fun v ↦ ?_⟩
  -- At some point `y` both `W♭(y)` and `W♭(γ⁻¹ y)` are nonzero. Unipotent translates of the two
  -- points lie in the boxes, and they do not change the minors.
  obtain ⟨y, hy⟩ : ∃ y : InfinitePlace E → 𝔰.G₁, S.besselKernel .cut γ y ≠ 0 := by
    by_contra! h_zero
    exact h_amp (by simp [amplitude, h_zero])
  have h_cut {z : InfinitePlace E → 𝔰.G₁} {i : S.BesselCoord} (hz : S.besselFn .cut z i ≠ 0)
      (w : InfinitePlace E) : InCut (z w) S.b :=
    (S.besselSystem w).isCutPair.inCut_of_ne_zero _ fun h_zero ↦
      hz (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [h_zero]))
  obtain ⟨i, hi⟩ : ∃ i : S.BesselCoord × S.BesselCoord, S.besselKernel .cut γ y i ≠ 0 := by
    by_contra! h_zero
    exact hy (PiLp.ext h_zero)
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ S.classUnipotent c, S.ratToInf u * y ∈ S.boxedPoints :=
    exists_classUnipotent_mul_mem_boxedPoints c (h_cut (left_ne_zero_of_mul hi))
  obtain ⟨u', hu', hu'_box⟩ :
      ∃ u' ∈ S.classUnipotent c', S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) ∈ S.boxedPoints :=
    exists_classUnipotent_mul_mem_boxedPoints c' (h_cut (star_ne_zero.1 (right_ne_zero_of_mul hi)))
  have h_near : S.HasBoxOverlap (u * γ * u'⁻¹) :=
    ⟨S.ratToInf u * y, hu_box, by simpa [mul_assoc] using hu'_box⟩
  rw [← leadingMinor_frameGram_besselU_mul (inv_mem hu.1) (inv_mem hu'.1), inv_inv]
  exact h_near.norm_map_leadingMinor_sq_le _ _

/-- Let `S` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`. Let `u`, `u'` be rational
points of the group 𝖴 = `besselU` of block upper unitriangular isometries. Let `σ` fix the vectors
`e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let `p ϱ = h(z, σ z)` be the
last diagonal entry of `S.frameProducts σ`. Write `w_p` for the Weyl element `weylElem 𝔰.ϱ p`. Let
`γ = u⁻¹ (w_p σ) u'` be a term over `(c, s, c')` (`S.termsOver c s c'`): `h_c⁻¹ γ h_c'` lies in `K`
and has reduction `s`. Suppose that its amplitude `S.amplitude .cut c c' γ` for the cut Bessel
function W♭ is nonzero. Then for every `a ≤ ϱ` the entry `p a` lies in 𝒯 = `S.entrySet`, the finite
set of quotients of two elements of `S.boundedNonzeroIntegers`. -/
lemma entry_mem_entrySet [WeilData E]
    [S.HasLevelAndSizeBounds] {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top = p 𝔰.ϱ)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0)
    {a : ℕ} (ha : a ≤ 𝔰.ϱ) : p a ∈ S.entrySet := by
  -- The minors are the products of the first entries, and `p a` is a quotient of two of them.
  have h_prod (l : Fin (𝔰.n + 1)) : ∏ j ∈ Finset.range l, (p j).val ∈ S.boundedNonzeroIntegers := by
    have h_minor : leadingMinor (S.frameProducts (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u')) l =
        ∏ j ∈ Finset.range l, (p j).val :=
      (leadingMinor_frameGram_besselU_mul hu hu' l).trans
        (leadingMinor_weylElem_mul_of_last_entry hσ hθ l)
    rw [← h_minor]
    exact leadingMinor_mem_boundedNonzeroIntegers hγ h_amp
      (by simp [h_minor, Finset.prod_eq_zero_iff])
  refine (Finite.mem_toFinset _).2 ⟨_, h_prod ⟨a + 1, by lia⟩, _, h_prod ⟨a, by lia⟩, ?_⟩
  rw [Finset.prod_range_succ, mul_div_cancel_left₀ _ (by simp [Finset.prod_eq_zero_iff])]

/-- For a star-stable set of places `T`, `integralOff T` is closed under `star`. -/
instance isStarStable_integralOff : IsStarStable (integralOff T) where
  star_mem {a} ha := by
    rw [← sub_adeleOfLocal_mem_iff T] at ha ⊢
    rw [← star_evalPlaces, adeleOfLocal_star, ← star_sub]
    exact star_mem_Ô ha

section

/-- Let `T` be a finite set of finite places, stable under conjugation; integral off `T` means
integral at every finite place outside `T`. Let `u`, `u'` be rational points of the unipotent group
`besselU`. Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs
(`floorGroup 𝔰.ϱ`). Let the inverses of the entries `p a`, `a < ϱ`, be integral off `T`. Suppose
`γ = u⁻¹ (w_p σ) u'` is a term over `(c, s, c')` (`S.termsOver c s c'`): `h_c⁻¹ γ h_c'` lies in `K`
and has reduction `s`. Then the translates `h_c⁻¹ u h_c` and `h_c⁻¹ σ h_c'` (`translateByClassReps`)
are integral off `T`. -/
lemma isIntegralOff_of_mem_termsOver {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c') :
    S.IsIntegralOff T (S.translateByClassReps c c u) ∧
      S.IsIntegralOff T (S.translateByClassReps c c' σ) := by
  obtain ⟨k, -, hk⟩ : ∃ k : S.latticeStabilizer, S.reduction k = s ∧
      k.val = S.translateByClassReps c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') := hγ
  have h_int : S.IsIntegralOff T k.val := (mem_latticeStabilizer_iff.1 k.prop).1
  rw [hk, translateByClassReps_inv_mul_mul, translateByClassReps_weylElem_mul] at h_int
  obtain ⟨h_left, h_mid, -⟩ := big_cell_factors_mem_intGL S.isUnimodular_latticeMiddle.splitGram
    (hu.translateByClassReps_mem_besselU c) (hu'.translateByClassReps_mem_besselU c')
    (translateByClassReps_mem_floorGroup hσ c c') hp h_int
  exact ⟨h_left, h_mid⟩

/-- Suppose the entries `p a`, `a < ϱ`, and their inverses are integral off `T`, and `h_c⁻¹ σ h_c'`
(`translateByClassReps c c' σ`) is integral off `T`. Then so is `h_c⁻¹ (w_p σ) h_c'`, where
`w_p = weylElem 𝔰.ϱ p`. -/
lemma isIntegralOff_weylElem_mul {c c' : S.Classes} {σ : S.G E} {p : ℕ → Eˣ}
    (hp : ∀ a < 𝔰.ϱ, (p a).val ∈ ratIntegralOff T ∧ (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' σ)) :
    S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) := by
  rw [translateByClassReps_weylElem_mul]
  refine mul_mem (weylOn_mem_intGL S.isUnimodular_latticeMiddle.splitGram fun a ha ↦ ?_) h_off
  rw [Ring.inverse_unit]
  exact hp a ha

variable (S T) in
/-- The properties of the element `σ` that names the link `Λ` over `(c, s, c')`: it fixes the
hyperbolic planes, the last diagonal entry `t` of its frame products lies in 𝒯 with `t t̄ - N²`
totally positive, and its translate is integral off `T`. The element `k` is a lift of `s`.
The former name `NamesLink` denoted the representative of the link in the big cell. -/
structure IsBigCellLinkRepresentative (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) (t : Eˣ) (σ : S.G E)
    (k : S.latticeStabilizer) : Prop where
  /-- `σ` fixes the hyperbolic planes. -/
  mem_floorGroup : σ ∈ floorGroup 𝔰.ϱ
  /-- `t` is the last diagonal entry of the frame products of `σ`. -/
  frameProducts_top_top : S.frameProducts σ 𝔰.top 𝔰.top = t
  /-- `t t̄ - N²` is totally positive. -/
  sq_lt_norm_sq (v : InfinitePlace E) : S.N ^ 2 < ‖Φ v t.1‖ ^ 2
  /-- `k` reduces to `s`. -/
  reduction_eq : S.reduction k = s
  /-- `Λ` is the link of `w_1 σ`, which is that of `w_p σ` for every head `p`. -/
  link_eq : Λ = link (weylElem 𝔰.ϱ 1 * σ)
  /-- The last entry lies in 𝒯. -/
  mem_entrySet : t ∈ S.entrySet
  /-- The translate `h_c⁻¹ σ h_c'` is integral off `T`. -/
  isIntegralOff : S.IsIntegralOff T (S.translateByClassReps c c' σ)

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), and
let `θ = h(z, σ z)` be the last diagonal entry of the matrix `S.frameProducts σ` of products of the
frame with its image under `σ`. Let `N = S.N` be the prime with `h(z, z) = -N`. If `θ θ̄ ≠ N²`, then
`N² < |θ|²` at every infinite place `v`, read through its chosen embedding `Φ v`. -/
lemma sq_lt_norm_sq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (v : InfinitePlace E) :
    S.N ^ 2 < ‖Φ v (S.frameProducts σ 𝔰.top 𝔰.top)‖ ^ 2 := by
  let θ : E := S.frameProducts σ 𝔰.top 𝔰.top
  let ω : 𝔰.κ → E := fun j ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z
  -- The difference equals `N ω̄ · ω`, so it is nonnegative, hence positive, at each infinite place.
  have h_norm : S.N * star ω ⬝ᵥ ω = θ * star θ - S.N ^ 2 :=
    mul_star_dotProduct_eq_last_frameProducts hσ
  have h_nonneg : 0 ≤ Φ v (θ * star θ - S.N ^ 2) := by
    rw [← h_norm]
    simp [dotProduct, conj_mul']
    -- The goal is `0 ≤ N ∑ j, ‖ω j‖²` at the place `v`.
    positivity
  have h_pos : 0 < Φ v (θ * star θ - S.N ^ 2) := ((map_ne_zero (Φ v)).2 hθ).lt_of_le' h_nonneg
  simpa [θ, mul_conj', sq] using (Complex.lt_def.1 h_pos).1

/-- For `σ` fixing the `ϱ` hyperbolic pairs, the map `(p, u, u') ↦ u (w_p σ) u'⁻¹` is injective,
where `u`, `u'` are rational points of 𝖴 = `besselU` and `p` is a `ϱ`-tuple with entries in 𝒯 =
`S.entrySet`, completed by the last entry `t` (`padTuple`). -/
lemma injective_bigCellTerm {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (t : Eˣ) :
    Injective fun i : (Fin 𝔰.ϱ → S.entrySet) × (S.ratMiddle E).besselU × (S.ratMiddle E).besselU ↦
      i.2.1.val * (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (i.1 a).val) t) * σ) * i.2.2.val⁻¹ :=
  fun _ _ h ↦ by simpa [Prod.ext_iff, funext_iff, padTuple] using big_cell_unique hσ h

/-- The Weyl element depends only on the entries of its tuple below `ϱ`, so these may be completed
by any last entry `t`. -/
lemma weylElem_padTuple (p : ℕ → Eˣ) (t : Eˣ) :
    (weylElem 𝔰.ϱ p : S.G E) = weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ p a) t) :=
  weylElem_congr fun a ha ↦ by simp [padTuple, ha]

end

/-- Let `S` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`. Let `σ` fix the vectors
`e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), let `t` be the last diagonal
entry of `S.frameProducts σ`, and let `u`, `u'` lie in the unipotent group `besselU`. Let
`γ = u⁻¹ (w_p σ) u'` be a term over `(c, s, c')`, and suppose that its amplitude for the cut Bessel
function W♭, the integral of `W♭(y) ⊗ W♭(γ⁻¹ y)^*` against the cutoffs of `c`, `c'` over the points
`y` at infinity, is nonzero. Then `t` and the entries `p a`, `a < ϱ`, lie in 𝒯 = `S.entrySet`, the
finite set of quotients of two elements of `S.boundedNonzeroIntegers`. -/
lemma head_and_last_mem_entrySet [WeilData E] [S.HasLevelAndSizeBounds] {c c' : S.Classes} {s : S.ResidueGL}
    {u u' σ : S.G E} {p : ℕ → Eˣ} {t : Eˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (ht : S.frameProducts σ 𝔰.top 𝔰.top = t) (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0) :
    (∀ a : Fin 𝔰.ϱ, p a ∈ S.entrySet) ∧ t ∈ S.entrySet := by
  rw [weylElem_padTuple p t] at hγ h_amp
  have h_mem {a : ℕ} (ha : a ≤ 𝔰.ϱ) : padTuple (fun a : Fin 𝔰.ϱ ↦ p a) t a ∈ S.entrySet :=
    entry_mem_entrySet hu hu' hσ (by simp [padTuple, ht]) hγ h_amp ha
  exact ⟨fun a ↦ by simpa [padTuple] using h_mem a.2.le, by simpa [padTuple] using h_mem le_rfl⟩

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let
`θ = h(z, σ z)` be the last diagonal entry of the matrix `S.frameProducts σ` of products of the
frame with its image, and suppose `θ θ̄ ≠ N²` for `N = S.N = -h(z, z)`. Let `u`, `u'` lie in the
group 𝖴 = `besselU` of block upper unitriangular isometries, and take the Weyl element
`w_p = weylElem 𝔰.ϱ p`, with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / p̄_a` for `a < ϱ`. Then
`γ = u (w_p σ) u'⁻¹` lies in `S.termsOfLink Λ` for the link `Λ` (`PoincareMap.link`) of `w_1 σ`: the link of
`γ` is `Λ`, and `termDisc γ = D D̄ - N² D' D̄'` is nonzero, with `D`, `D'` the last two leading
minors of `S.frameProducts γ`. -/
lemma mem_termsOfLink_bigCell {σ : S.G E} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (hΛ : Λ = link (weylElem 𝔰.ϱ 1 * σ)) (p : ℕ → Eˣ) {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    u * (weylElem 𝔰.ϱ p * σ) * u'⁻¹ ∈ S.termsOfLink Λ := by
  -- Both conditions hold for `w_p σ` and are invariant under 𝖴 on either side.
  rw [← inv_inv u]
  constructor
  · rw [termDisc, frameDisc_frameGram_inv_mul_mul_of_mem_besselU (inv_mem hu) (inv_mem hu'),
      frameDisc_weylElem_mul hσ]
    exact mul_ne_zero (by simp [Finset.prod_eq_zero_iff]) hθ
  · rw [link_inv_mul_mul_of_mem_besselU (inv_mem hu) (inv_mem hu'), hΛ,
      link_weylElem_mul_eq_iff hσ hσ]

/-- A sum of amplitudes is a finite sum of orbit sums over 𝖴 × 𝖴, with 𝖴 = `besselU`. Let `S`
satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`, and let the elements of the finite set
𝒯 = `S.entrySet` be units off the set of places `T`. The terms over `(c, s, c')` are the rational
`γ` with `h_c⁻¹ γ h_c'` in the group `K = S.latticeStabilizer` of integral points and of reduction
`s`; let the leading minors `D_0, …, D_ϱ` of their matrices `S.frameProducts γ` be nonzero. Let `A`
be the sum `amplitudeSum` of the amplitudes, for the cut Bessel function, of the terms with
`termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|² ≠ 0` and link `Λ`, and suppose `A ≠ 0`. Then there are `t ∈ 𝒯`,
`σ` and `k ∈ K` with the properties `IsBigCellLinkRepresentative`: `σ` fixes the `ϱ` hyperbolic pairs, `t` is the
last diagonal entry of `S.frameProducts σ`, `t t̄ - N²` is totally positive, `Λ` is the link of
`w_1 σ`, `h_c⁻¹ σ h_c'` is integral off `T`, and `k` reduces to `s`. Moreover `A` is the sum, over
the `ϱ`-tuples `p` in 𝒯 followed by `t` (`padTuple`), of the sums `cosetAmplitude` of the amplitudes
of the terms `u w_p σ u'⁻¹` with `u`, `u'` in 𝖴. -/
lemma exists_amplitudeSum_eq_sum_cosetAmplitude [WeilData E] [S.HasLevelAndSizeBounds] {c c' : S.Classes}
    {s : S.ResidueGL} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (h_entry_units : ∀ t ∈ S.entrySet, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T)
    (h_sum_ne : S.amplitudeSum .cut (S.termsOfLink Λ) c s c' ≠ 0)
    (h_minors : ∀ γ ∈ S.termsOver c s c', ∀ l : Fin 𝔰.n,
      leadingMinor (S.frameProducts γ) l.castSucc ≠ 0) :
    ∃ (t : Eˣ) (σ : S.G E) (k : S.latticeStabilizer), S.IsBigCellLinkRepresentative T c s c' Λ t σ k ∧
      S.amplitudeSum .cut (S.termsOfLink Λ) c s c' = ∑ p : Fin 𝔰.ϱ → S.entrySet,
        S.cosetAmplitude .cut c s c'
          (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t) * σ) := by
  classical
  -- Take a contributing term γ₀ and write γ₀ = u₀⁻¹ w_{p₀} σ u₀' in the big cell. The contributing
  -- terms γ over (c, s, c') with link Λ and `termDisc γ ≠ 0` are among the u w_p σ u'⁻¹ with p in
  -- 𝒯, each occurring once; sum over (u, u') for fixed p.
  obtain ⟨⟨γ₀, ⟨h_disc₀, hΛ⟩, hγ₀⟩, h_amp₀⟩ :
      ∃ γ : ↥(S.termsOfLink Λ ∩ S.termsOver c s c'), S.amplitude .cut c c' γ.1 ≠ 0 := by
    by_contra! h_zero
    exact h_sum_ne (by simp [amplitudeSum, h_zero])
  let δ₀ := bigCellMinorUnits γ₀ (h_minors _ hγ₀)
  let f₀ := bigCellFactors γ₀ δ₀ (Fin.last 𝔰.ϱ)
  let u₀ := f₀.1
  let u₀' := f₀.2.1
  let p₀ := bigCellPivot δ₀
  let σ := f₀.2.2
  obtain ⟨hu₀, hu₀', hσ, h_decomp₀⟩ := bigCellFactors_spec (h_minors γ₀ hγ₀)
  change γ₀ = u₀⁻¹ * (weylElem 𝔰.ϱ p₀ * σ) * u₀' at h_decomp₀
  have hγ₀' := hγ₀
  change S.amplitude .cut c c' γ₀ ≠ 0 at h_amp₀
  rw [h_decomp₀] at hΛ h_disc₀ hγ₀' h_amp₀
  have h_link : Λ = link (weylElem 𝔰.ϱ 1 * σ) := by
    rw [← hΛ, link_inv_mul_mul_of_mem_besselU hu₀ hu₀', link_weylElem_mul_eq_iff hσ hσ]
  -- With θ the last diagonal entry of `S.frameProducts σ`, the number θ θ̄ - N² is a factor of
  -- `termDisc γ₀`, which is nonzero.
  let θ : E := S.frameProducts σ 𝔰.top 𝔰.top
  have hθ_norm : θ * star θ - S.N ^ 2 ≠ 0 := by
    rw [termDisc, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu₀ hu₀',
      frameDisc_weylElem_mul hσ] at h_disc₀
    exact right_ne_zero_of_mul h_disc₀
  have hθ_gt (v : InfinitePlace E) : S.N ^ 2 < ‖Φ v θ‖ ^ 2 :=
    sq_lt_norm_sq_last_frameProducts hσ hθ_norm v
  have hθ_ne : θ ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, (sq_nonneg _).not_gt] using hθ_gt Classical.ofNonempty
  let t : Eˣ := Units.mk0 θ hθ_ne
  let δ (i : (Fin 𝔰.ϱ → S.entrySet) × (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) : S.G E :=
    i.2.1.val * (weylElem 𝔰.ϱ (padTuple (fun a ↦ (i.1 a).val) t) * σ) * i.2.2.val⁻¹
  let a : S.G E → EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    (S.termsOfLink Λ ∩ S.termsOver c s c').indicator (S.amplitude .cut c c')
  -- Every contributing term is a value of δ: it lies in the big cell, and the link fixes σ.
  have hδ_onto (γ : S.G E) (hγ : γ ∈ S.termsOfLink Λ ∩ S.termsOver c s c')
      (h_amp : S.amplitude .cut c c' γ ≠ 0) : γ ∈ range δ := by
    obtain ⟨⟨-, hγ_link⟩, hγ_over⟩ := hγ
    let δγ := bigCellMinorUnits γ (h_minors γ hγ_over)
    let f := bigCellFactors γ δγ (Fin.last 𝔰.ϱ)
    let u := f.1
    let u' := f.2.1
    let p := bigCellPivot δγ
    let τ := f.2.2
    obtain ⟨hu, hu', hτ, h_decomp⟩ := bigCellFactors_spec (h_minors γ hγ_over)
    change γ = u⁻¹ * (weylElem 𝔰.ϱ p * τ) * u' at h_decomp
    have hγ_over' := hγ_over
    rw [h_decomp] at hγ_link hγ_over' h_amp ⊢
    have h_same : τ = σ := (link_weylElem_mul_eq_iff hτ hσ).1
      ((link_inv_mul_mul_of_mem_besselU hu hu').symm.trans (hγ_link.trans h_link))
    rw [h_same] at hγ_over' h_amp ⊢
    obtain ⟨hp, -⟩ := head_and_last_mem_entrySet (t := t) hσ rfl hu hu' hγ_over' h_amp
    refine ⟨(fun a ↦ ⟨p a, hp a⟩, ⟨u, hu⟩⁻¹, ⟨u', hu'⟩⁻¹), ?_⟩
    simp [δ, ← weylElem_padTuple]
  have h_sum : HasSum (a ∘ δ) (S.amplitudeSum .cut (S.termsOfLink Λ) c s c') := by
    have h_zero (γ : S.G E) (hγ : γ ∉ range δ) : a γ = 0 :=
      indicator_apply_eq_zero.2 fun h ↦ not_not.1 (mt (hδ_onto γ h) hγ)
    rw [Injective.hasSum_iff (g := δ) (injective_bigCellTerm hσ t) h_zero]
    exact hasSum_subtype_iff_indicator.1 (summable_amplitude _ c s c').hasSum
  obtain ⟨h_head₀, ht⟩ := head_and_last_mem_entrySet (t := t) hσ rfl hu₀ hu₀' hγ₀' h_amp₀
  have h_off : S.IsIntegralOff T (S.translateByClassReps c c' σ) :=
    (isIntegralOff_of_mem_termsOver hu₀ hu₀' hσ (fun a ↦ (h_entry_units _ (h_head₀ a)).2) hγ₀').2
  obtain ⟨k, hk, -⟩ := hγ₀'
  refine ⟨t, σ, k,
    { mem_floorGroup := hσ, frameProducts_top_top := rfl,
      sq_lt_norm_sq := hθ_gt, reduction_eq := hk,
      link_eq := h_link, mem_entrySet := ht, isIntegralOff := h_off }, ?_⟩
  have h_fiber (p : Fin 𝔰.ϱ → S.entrySet) : ∑' q, (a ∘ δ) (p, q) =
      S.cosetAmplitude .cut c s c' (weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) t) * σ) := by
    refine tsum_congr fun ⟨u, u'⟩ ↦ ?_
    have h_mem : δ (p, u, u') ∈ S.termsOfLink Λ :=
      mem_termsOfLink_bigCell hσ hθ_norm h_link _ u.prop u'.prop
    simp only [a, δ, Function.comp_apply, indicator, mem_inter_iff, h_mem, true_and]
  simp_rw [← h_fiber]
  exact (h_sum.prod_fiberwise fun p ↦ (h_sum.summable.prod_factor p).hasSum).unique
    (hasSum_fintype _)

end PoincareMap.BesselSeriesData

section MainTermEstimate

open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- The leading minors of the frame products (the products of the frame of the middle form over
the lattice with its image under `X`) commute with ring maps. -/
lemma leadingMinor_frameGram_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (l : Fin (𝔰.n + 1)) :
    leadingMinor ((S.latticeMiddle R').frameGram (X.map φ)) l =
      φ (leadingMinor ((S.latticeMiddle R).frameGram X) l) := by
  rw [leadingMinor, leadingMinor, map_det, Shape.Form.frameGram, Shape.Form.frameGram,
    ← S.map_splitGram_latticeMiddle φ, ← Matrix.map_mul, RingHom.mapMatrix_apply, submatrix_map,
    submatrix_map]

/-- The leading minor of the frame Gram matrix of the integral translate of a term. -/
noncomputable def integralFrameMinor (k : S.latticeStabilizer) (l : Fin (𝔰.n + 1)) : Ô E :=
  let integralMatrix := intGL.toMatrix ((S.GFin.subtype.subgroupComap (intGL 𝔰.BesselIndex (Ô E))) k)
  leadingMinor ((S.latticeMiddle (Ô E)).frameGram integralMatrix) l

private lemma integralFrameMinor_map {R : Type} [CommRing R] (φ : Ô E →+* R)
    (k : S.latticeStabilizer) (l : Fin (𝔰.n + 1)) :
    φ (integralFrameMinor k l) =
      leadingMinor ((S.latticeMiddle R).frameGram ((S.integralUnitaryLift k).val.val.map φ)) l :=
  (leadingMinor_frameGram_map φ _ l).symm

/-- A term over a block gives an integral translate in the lattice stabilizer. -/
noncomputable def termIntegralTranslate {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') : S.latticeStabilizer :=
  ⟨S.translateByClassReps c c' γ, by
    obtain ⟨k, -, hk⟩ := hγ
    exact hk ▸ k.prop⟩

/-- If `γ ∈ S.termsOver c s c'`, that is, `h_c⁻¹ γ h_c'` lies in K and has reduction `s`, then for
each `l` the leading minor of order `l` of `S.frameProducts γ` is integral. At every place `w` in
`S.chosenPlaces i` its reduction `reduceAt w` equals the same minor of
`(S.latticeMiddle (ResField w)).frameGram (s i w)`. -/
lemma integralFrameMinor_spec {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (l : Fin (𝔰.n + 1)) :
    (integralFrameMinor (termIntegralTranslate hγ) l).1 =
      algebraMap E (𝔸f E) (leadingMinor (S.frameProducts γ) l) ∧
    ∀ (i : Fin 2) (w : S.chosenPlaces i), reduceAt w.1 (integralFrameMinor (termIntegralTranslate hγ) l) =
        leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s i w).1) l := by
  have h_over := hγ
  obtain ⟨k, h_red, hk⟩ := h_over
  have h_translate : termIntegralTranslate hγ = k := Subtype.ext hk.symm
  rw [h_translate, ← h_red]
  constructor
  · have h_matrix :
        (S.integralUnitaryLift k).val.val.map (Ô E).subtype = k.val.val.val := rfl
    have h_gram : (S.latticeMiddle (𝔸f E)).frameGram k.val.val.val =
        (S.frameProducts γ).map (algebraMap E (𝔸f E)) :=
      (congrArg (fun g : S.GFin ↦ (S.latticeMiddle (𝔸f E)).frameGram g.1.1) hk).trans
        frameGram_translateByClassReps
    rw [← (Ô E).coe_subtype, integralFrameMinor_map, h_matrix, h_gram, leadingMinor, leadingMinor,
      map_det, RingHom.mapMatrix_apply, submatrix_map]
  · intro i w
    rw [integralFrameMinor_map]
    rfl

/-- If `s` is open, that is, at some chosen place above the first prime none of its proper leading
minors of frame products vanishes, then for every term `γ` over a block `(c, s, c')` no proper
leading minor of the frame products of `γ` vanishes: `γ` lies in the big cell. -/
lemma HasNonzeroLeadingFrameMinorsAtSomePlace.leadingMinor_ne_zero {c c' : S.Classes} {s : S.ResidueGL}
    (hs : S.HasNonzeroLeadingFrameMinorsAtSomePlace s) {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (l : Fin 𝔰.n) :
    leadingMinor (S.frameProducts γ) l.castSucc ≠ 0 := by
  obtain ⟨w, hw⟩ := hs
  let δ := integralFrameMinor (termIntegralTranslate hγ) l.castSucc
  obtain ⟨hδ, h_red⟩ := integralFrameMinor_spec hγ l.castSucc
  intro h_zero
  have hδ_zero : δ = 0 := Subtype.ext (hδ.trans (by simp [h_zero]))
  exact hw l (by rw [← h_red, show integralFrameMinor (termIntegralTranslate hγ) l.castSucc = 0
    from hδ_zero, map_zero])

end PoincareMap.BesselSeriesData

end MainTermEstimate
