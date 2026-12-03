module

public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums

/-!
# Second moments of amplitude blocks

The second moment sums squared norms over class pairs and reductions, divided by the squared
unipotent covolume. The link moment also separates the terms by their links.

## Relation to the literature

Source: new. Second moments of the amplitude blocks of the Poincaré map, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open ENNReal Finset

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section

variable {V : Type*} [NormedAddCommGroup V]

open scoped Classical in
/-- The second moment 𝖤(A, Ω) of a family of blocks `A c s c'` in a normed group: ν⁻² times the sum
over classes c, c' and s ∈ Ω of the squared norm of `A c s c'`, with ν = `S.unipotentCovolume`. -/
noncomputable def secondMoment (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) :
    ℝ :=
  ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL with s ∈ Ω,
    ‖A c s c'‖ ^ 2 / S.unipotentCovolume ^ 2

/-- The sum, over classes `c`, `c'`, reductions `s ∈ Ω` and submodules `Λ`, of the squared norm of
the block over `(c, s, c')` of the terms `γ` of `T` with `PoincareMap.link γ = Λ`, for the cut Bessel
function. It takes values in `ℝ≥0∞` and, unlike `PoincareMap.BesselSeriesData.secondMoment`, is not divided by
`ν²`. -/
noncomputable def linkSecondMoment (T : Set (S.G E)) (Ω : Set S.ResidueGL) : ℝ≥0∞ :=
  ∑' (c : S.Classes) (c' : S.Classes) (s : Ω)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)),
    ‖S.amplitudeSum .cut (T ∩ link ⁻¹' {Λ}) c s.val c'‖ₑ ^ 2

/-- The blocks (sums of amplitudes over two classes and a reduction) of a set `T` of rational
elements are the sums of the blocks of `T ∩ Uᶜ` and of `T ∩ U`. -/
lemma amplitudeSum_eq_inter_compl_add_inter [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    (T U : Set (S.G E)) {side : FullOrCut} :
    S.amplitudeSum side T = S.amplitudeSum side (T ∩ Uᶜ) + S.amplitudeSum side (T ∩ U) := by
  funext c s c'
  have h_union : T ∩ S.termsOver c s c' =
      (T ∩ Uᶜ ∩ S.termsOver c s c') ∪ (T ∩ U ∩ S.termsOver c s c') := by grind
  simp only [Pi.add_apply, amplitudeSum, tsum_congr_set_coe _ h_union]
  exact (summable_amplitude ..).tsum_union_disjoint (by grind) (summable_amplitude ..)

lemma secondMoment_nonneg {A : S.Classes → S.ResidueGL → S.Classes → V} {Ω : Set S.ResidueGL} :
    0 ≤ secondMoment A Ω := by
  unfold secondMoment
  positivity

/-- Minkowski's inequality for the second moment: for families `A`, `B` of vectors `A c s c'` in
`V`, indexed by `S.Classes × S.ResidueGL × S.Classes`, `√(secondMoment (A + B) Ω) ≤ √(secondMoment A
Ω) + √(secondMoment B Ω)`. -/
lemma sqrt_secondMoment_add_le {A B : S.Classes → S.ResidueGL → S.Classes → V}
    {Ω : Set S.ResidueGL} :
    √(secondMoment (A + B) Ω) ≤ √(secondMoment A Ω) + √(secondMoment B Ω) := by
  classical
  -- The square root of the second moment is a multiple of the norm in an `ℓ²` space of blocks.
  let vec (A : S.Classes → S.ResidueGL → S.Classes → V) :
      PiLp 2 fun _ : S.Classes × S.Classes × Ω ↦ V :=
    WithLp.toLp 2 fun ⟨c, c', s⟩ ↦ A c s c'
  have h_norm (A : S.Classes → S.ResidueGL → S.Classes → V) :
      √(secondMoment A Ω) = ‖vec A‖ / S.unipotentCovolume := by
    rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq S.unipotentCovolume_pos.le,
      ← Real.sqrt_div' _ (sq_nonneg _)]
    simp [secondMoment, vec, Fintype.sum_prod_type, Finset.sum_div,
      sum_subtype (p := (· ∈ Ω)) (Finset.univ.filter (· ∈ Ω)) (by simp)]
  simp only [h_norm, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (vec A) (vec B)) S.unipotentCovolume_pos.le

end

/-- The second moment of a family of blocks at one element `σ`: `unipotentCovolume⁻²` times the sum
of the squared norms of the blocks over `σ`. -/
lemma secondMoment_singleton {V : Type*} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

/-- The second moment of a family of blocks over a set `Ω` is the sum of its second moments at the
elements of `Ω`. -/
lemma secondMoment_eq_sum_secondMoment_singleton {V : Type*} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

end BesselSeriesData

end PoincareMap
