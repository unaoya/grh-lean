module

public import KeyTheorems.PoincareMap.MainTerm.BigCell
public import KeyTheorems.PoincareMap.MainTerm.Constants
public import KeyTheorems.PoincareMap.MainTerm.FiniteSieve.SieveSystem
public import KeyTheorems.PoincareMap.Terms.Cutoffs.SecondMoment
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.YoungDiagram.Indices.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import New.NumberTheory.Twists.TameCharacters

/-!
# Main-term bound for the second moment over open reductions fixing given vectors

This file proves the main-term estimate of the filling theorem. The subgroup
`PoincareMap.BesselSeriesData.frameVectorStabilizerAtPlaces Sg fixedVectors` consists of the reductions s that fix the given vectors `fixedVectors w` modulo w or
its conjugate, at the chosen places `w ∈ Sg` above the first prime. It shows that every term over an
open reduction lies in the big cell. It then proves Siegel's step and uses it to bound the sum over
the open reductions that fix the vectors at `Sg`.

## Main definitions and results

* `PoincareMap.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`: Siegel's step, which bounds the
  squared norms of finitely many class sums by densities at finite places weighted by the local
  bounds.
* `PoincareMap.BesselSeriesData.sum_norm_sum_cosetAmplitude_sq_le`: the estimate for finitely many distinct classes
  whose reductions fix the vectors at `Sg`. The bound is (1 + b⁻⁴) b^(−6 𝔰.k |Sg|) times the main
  second moment times `unipotentCovolume`².
* `PoincareMap.BesselSeriesData.linkSecondMoment_openCell_le`: the squared norms of the class sums of the cut
  function add up to at most the same bound. The sum runs over all links, pairs of classes and
  reductions s that are open and fix the vectors at `Sg`; only terms with `termDisc γ ≠ 0` enter.

Notions from other files:
* `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the constant
  `scaledSiegelConst`, the second moments, the number of Bessel coordinates and an index.
* `PoincareMap.BesselSeriesData.mainSecondMoment`: The real number `sourceDim`² / (`besselDegree` · mass), with the
  mass `UnitaryGroups.mass` of the genus of the standard lattice of rank dim V.
* `PoincareMap.BesselSeriesData.termsOver` c s c': The terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies
  in the stabiliser K of the lattice and has reduction s.

## Relation to the literature

Source: new. The main-term bound of the Poincaré map estimate, shown for this proof; the references
in the file concern its ingredients.

In the unfolded second moment of the Poincaré series, the summed main terms are dominated by the
quadratic form of a positive kernel of local Bessel (orbital) integrals at a finite set of primes,
with a constant close to one. With the sieve this bounds the main term above. Kloosterman sums as
local orbital integrals, normal forms for Bessel double cosets and Siegel's formula are known in the
literature. Related work: Jacquet–Ye, Germs of Kloosterman integrals for GL(3), 1999; Y. Liu,
Relative trace formulae toward Bessel and Fourier–Jacobi periods, 2014; Siegel, Über die analytische
Theorie der quadratischen Formen, 1935.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

section MainTermEstimate

open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

variable [WeilData E]

/-- Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data, with size
parameter `b = S.b`, and `Sg` a set of chosen places above the first level prime p₀
(`S.chosenPlaces 0`). Take finitely many distinct classes `(c i, S.reduction (n i), c' i, σ i)`
whose last entries `t i` lie in a finite set `T₀` of units off `T`, whose positions are integral off
`T` and whose reductions are in `S.frameVectorStabilizerAtPlaces Sg fixedVectors`. Here `σ i` is in the floor group, its last frame
product is `t i`, and ‖t i‖² > N² at every infinite place; `1 / M`, `1 / N`, the lattice basis and
its inverse are integral off `T`. The double coset sum `S.cosetAmplitude .cut c s c' γ` adds the
amplitudes of the cut Bessel function at `u γ u'⁻¹` over the rational unipotent `u`, `u'` for which
this element lies over `(c, s, c')`. These sums, added over the heads with entries in `T₀`, have
total square norm at most `(1 + b⁻⁴) b^(-6 𝔰.k |Sg|)` times
`mainSecondMoment = sourceDim² / (besselDegree * mass)` times `unipotentCovolume²`. -/
lemma sum_norm_sum_cosetAmplitude_sq_le [S.HasLevelAndSizeBounds]
    (h_bessel_bounds : S.HasBesselLocalBounds) (Sg : Finset (S.chosenPlaces 0))
    (fixedVectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) {ι : Type} [Fintype ι] {c c' : ι → S.Classes}
    {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_fix : ∀ i : ι, S.reduction (n i) ∈ S.frameVectorStabilizerAtPlaces Sg fixedVectors)
    {T₀ : Finset Eˣ} (ht : ∀ i : ι, t i ∈ T₀) {T : Finset (FinPlace E)} [T.StarStable]
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    [hT_M : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
  classical
  -- Siegel's step bounds the sum by the top densities, `sieve` bounds these, and
  -- `sieve_constant_le` evaluates the constant.
  obtain ⟨kPred, hk⟩ : ∃ kPred : ℕ, 𝔰.k = kPred + 1 := ⟨𝔰.k - 1, by grind [S.thousand_mul_le_k]⟩
  -- at `T`: a filling datum `G`, and a group `Y` that contains the components of the `n i` and
  -- whose normalised forms are a system for the sieve, with the density at the last entry as top
  -- form
  obtain ⟨P, G, hG⟩ := S.exists_isFillingData T
  have hY := hG.vectorFixerOnPlaces_spec Sg fixedVectors hT_M.out
  let Y : G.IntermediateGroup := ⟨vectorFixerOnPlaces T Sg fixedVectors, hY.1⟩
  have hY_mem := hY.2.1
  have hY_sys := hG.sieveSystem_vectorFixerOnPlaces Sg fixedVectors
  -- the heads at the infinite place `v` and at `T`, and the weighted sum of the top densities
  let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
    unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b ↦ (p b).val) t a).val)
  let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
    Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t
  let topSum : ℝ := (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
    (∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
      (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re
  have h_siegel : S.frameScaleProductOverBesselCard kPred ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀,
      S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) (t i)) * σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * topSum :=
    hG.mul_sum_norm_sum_cosetAmplitude_sq_le h_bessel_bounds Y hk h_inj hσ h_tail h_large
      (fun i ↦ hY_mem (n i) (hn_fix i)) hT₀ hT_basis hT_N h_off
  have h_sieve : topSum ≤ (∏ i ∈ range 𝔰.n, S.poissonConst i) *
      ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) +
        S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.archimedeanDecayFactor) := by
    have h_top_index : ¬𝔰.n ≤ 𝔰.ϱ := Nat.not_succ_le_self 𝔰.ϱ
    simpa only [ite_eq_right h_top_index] using
      S.re_sum_bandLimit_mul_sieveForm_le T h_bessel_bounds hT₀ hT_M.out hY_sys
        (U := univ.image t) (image_subset_iff.2 fun i _ ↦ ht i)
  have h_coeff : 0 ≤ (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst := by
    unfold scaledSiegelConst siegelConst
    positivity
  have hSg : #Sg ≤ Core.numInfPlaces E := Sg.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  refine le_of_mul_le_mul_left (h_siegel.trans ?_) (frameScaleProductOverBesselCard_sq_pos kPred)
  exact (mul_le_mul_of_nonneg_left h_sieve h_coeff).trans (sieve_constant_le hk hSg)

/-- Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data, `Sg` a set of
chosen places above the first level prime p₀, and `fixedVectors w` a nonzero vector of the span of the frame
modulo `w` or modulo its conjugate. On the left, `linkSecondMoment` sums the squared norms of the
class sums of the cut function over all links, pairs of classes, and reductions `s` that are open
and fix `fixedVectors w` for `w ∈ Sg`. With `X` the isotropic span of `e₁, …, e_ϱ`, the link of a term `γ` is
the module of pairs of classes in `X^⊥/X` of `t` and `γ⁻¹ t`, for `t` orthogonal to `X` and `γ X`;
each class sum runs over the terms of one link. Only terms `γ` with
`termDisc γ = |Δ|² - N² |Δ'|² ≠ 0` enter, where `Δ` is the determinant and `Δ'` the leading minor of
size ϱ of the frame products of `γ`. The bound is `(1 + b⁻⁴) b^(-6 𝔰.k |Sg|)` times
`mainSecondMoment = sourceDim² / (besselDegree * mass)` times `unipotentCovolume²`. Here `b` is the
size parameter of `S`, `𝔰.k` is the rank of X₀, `mass` is the mass of the genus of the standard
Hermitian lattice of rank `𝔰.r`, and `unipotentCovolume` is an explicit number which, if `E`
contains a primitive 5040th root of unity, is the integral of the cutoff `S.classCutoff c` over the
real unipotent group, for every class `c` (`lintegral_classCutoff_eq_unipotentCovolume`).
The name `linkSecondMoment_isOpenElement_le` referred to the open-cell condition on the
residue element. -/
theorem linkSecondMoment_openCell_le [S.HasLevelAndSizeBounds]
    (h_bessel_bounds : S.HasBesselLocalBounds) (Sg : Finset (S.chosenPlaces 0))
    (fixedVectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0}
      {s : S.ResidueGL | s ∈ S.frameVectorStabilizerAtPlaces Sg fixedVectors ∧ S.HasNonzeroLeadingFrameMinorsAtSomePlace s} ≤
      .ofReal ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The left side is a sum of squared norms of blocks. It suffices to bound finite sums `F` of
  -- nonzero blocks; each is a finite sum of double coset sums over the tuples `p` of entries in
  -- `S.entrySet`. These entries are units off the set `T` of places, and the inverses of the level
  -- and of `N` are integral there.
  let T := S.integralOffPlaces S.entrySet
  obtain ⟨hT_star, hT₀, hT_M, hT_basis, hT_N⟩ := S.integralOffPlaces_spec S.entrySet
  let : T.StarStable := hT_star
  simp_rw [linkSecondMoment, ← ENNReal.tsum_prod]
  refine (tsum_subtype_support _).ge.trans (ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_)
  -- a block `j` has two classes, a reduction and a link
  let block (j : F) : S.Classes × S.Classes ×
      {s | s ∈ S.frameVectorStabilizerAtPlaces Sg fixedVectors ∧ S.HasNonzeroLeadingFrameMinorsAtSomePlace s} ×
      Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := j.val.val
  let c (j : F) : S.Classes := (block j).fst
  let c' (j : F) : S.Classes := (block j).snd.fst
  let s (j : F) : S.ResidueGL := (block j).snd.snd.fst
  let Λ (j : F) : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := (block j).snd.snd.snd
  let classSum (j : F) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    S.amplitudeSum .cut (S.termsOfLink (Λ j)) (c j) (s j) (c' j)
  have hs (j : F) : s j ∈ S.frameVectorStabilizerAtPlaces Sg fixedVectors ∧
      S.HasNonzeroLeadingFrameMinorsAtSomePlace (s j) := (block j).snd.snd.fst.prop
  have h_ne (j : F) : classSum j ≠ 0 := by simpa using show ‖classSum j‖ₑ ^ 2 ≠ 0 from j.val.prop
  have h_class (j : F) : ∃ (t : Eˣ) (σ : S.G E) (n : S.latticeStabilizer),
      S.IsBigCellLinkRepresentative T (c j) (s j) (c' j) (Λ j) t σ n ∧
      classSum j = ∑ p : Fin 𝔰.ϱ → S.entrySet, S.cosetAmplitude .cut (c j) (s j) (c' j)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) t) * σ) :=
    exists_amplitudeSum_eq_sum_cosetAmplitude hT₀ (h_ne j)
      fun _ ↦ (hs j).right.leadingMinor_ne_zero
  choose t σ n h_names h_sum using h_class
  have h_red (j : F) : S.reduction (n j) = s j := (h_names j).reduction_eq
  -- distinct blocks give distinct tuples `(c j, c' j, S.reduction (n j), σ j)`: `S.reduction (n j)`
  -- is the reduction of `j` and `σ j` determines its link
  have h_inj : (fun j ↦ (c j, c' j, S.reduction (n j), σ j)).Injective := by
    intro i j h
    obtain ⟨hc, hc', h_s, h_eq⟩ : c i = c j ∧ c' i = c' j ∧ s i = s j ∧ σ i = σ j := by
      simpa [h_red] using h
    have hΛ : Λ i = Λ j := by rw [(h_names i).link_eq, (h_names j).link_eq, h_eq]
    exact Subtype.ext (Subtype.ext (Prod.ext hc (Prod.ext hc' (Prod.ext (Subtype.ext h_s) hΛ))))
  have h_bound : ∑ j : F, ‖classSum j‖ ^ 2 ≤
      (1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
    simpa only [h_sum, ← h_red] using sum_norm_sum_cosetAmplitude_sq_le h_bessel_bounds Sg fixedVectors h_inj
      (fun j ↦ (h_names j).mem_floorGroup)
      (fun j ↦ (h_names j).frameProducts_top_top) (fun j ↦ (h_names j).sq_lt_norm_sq)
      (by simpa only [h_red] using fun j ↦ (hs j).left)
      (fun j ↦ (h_names j).mem_entrySet) hT₀ hT_basis hT_N fun j ↦ (h_names j).isIntegralOff
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h_bound)
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg ‖classSum j‖,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (F.sum_coe_sort _).symm

end PoincareMap.BesselSeriesData

end MainTermEstimate
