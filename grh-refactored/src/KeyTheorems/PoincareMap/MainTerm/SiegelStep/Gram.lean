module

public import KeyTheorems.PoincareMap.BesselSeriesData.BesselLocalBounds
public import KeyTheorems.PoincareMap.MainTerm.SiegelStep

/-!
# The Siegel estimate over heads

Separate the scalar of each real orbital integral from the finite density, then
use the Siegel estimate to sum the squared class sums.

## Relation to the literature

Source: new. The Siegel estimate over heads in the main-term bound, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable [WeilData E] {S : BesselSeriesData E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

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
end PoincareMap.BesselSeriesData

section MainTermEstimate

open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- The normalising constant `r` of the main term, used with `k = 𝔰.k - 1`: the product over the
infinite places of √`openCellConst` and powers of the squared scales `frameScaleSq` of the frame
vectors, divided by the number of Bessel coordinates.
The name `normalizingConst` referred to this factor in the normalization of the main term. -/
noncomputable abbrev frameScaleProductOverBesselCard (S : BesselSeriesData E 𝔰)
    [S.HasLevelAndSizeBounds] (k : ℕ) : ℝ :=
  (∏ v : NumberField.InfinitePlace E,
    √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (k + 2 * a.rev)) /
      Fintype.card S.BesselCoord

/-- Let `P` be a structure of finite place on the product of the completions at `T`, and `G` a
filling datum for it. Let the head have ϱ first entries `p`, units off `T`, and last entry `t` with
‖t‖² > N² at every infinite place; `x v a` is its entry of index `a` under `Φ v` times
`S.frameScaleSq v a = κ_v^(2(ϱ - a)) / N`, the squared scale of the frame vector `a`
(`κ_v = S.realM v`). The first factor on the left is the product over `v` of the scalars of
`normalizedOrbitalIntegral` at `x v`; in it `openCellConst` is a ratio of volumes of compact unitary
groups and `(S.besselSystem v).Index` indexes a basis of the value space of the Bessel functions at
`v`. The second factor `G.headDensity` is a product of powers of the moduli of `p` for `P`. Their
product is `S.frameScaleProductOverBesselCard kPred`, with `kPred = 𝔰.k - 1`, times the square root
of (∏ (‖t‖² -
N²))^(𝔰.k - 1). By the product formula the powers of `p` cancel; the constant collects
√`openCellConst`, the powers of the squared scales and the numbers of indices. -/
lemma gramScalar_mul_headDensity [WeilData E]
    [S.HasLevelAndSizeBounds] {T : Finset (FinPlace E)} [T.StarStable] {P : Floors.IntegralPlace (LocProd T)}
    {G : Floors.PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)} (_hG : S.IsFillingData T G) {kPred : ℕ} (hk : 𝔰.k = kPred + 1)
    {T₀ : Finset Eˣ} (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    {t : Eˣ} (h_large : ∀ v : NumberField.InfinitePlace E, S.N ^ 2 < ‖Φ v t.val‖ ^ 2)
    (p : Fin 𝔰.ϱ → T₀) :
    let x (v : NumberField.InfinitePlace E) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
        √(‖(x v 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / Fintype.card (S.besselSystem v).Index *
        ∏ a ∈ Finset.range 𝔰.ϱ, ‖(x v a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) *
      (G.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t)
        1).toReal =
      S.frameScaleProductOverBesselCard kPred *
        √((∏ v : NumberField.InfinitePlace E, (‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) := by
  intro x
  have h_sqrt : √((∏ v : NumberField.InfinitePlace E, (‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) =
      (∏ v : NumberField.InfinitePlace E, √(‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1) := by
    simp [sqrt_eq_rpow, rpow_pow_comm, finsetProd_rpow, (h_large _).le, prod_nonneg]
  -- The product formula cancels the entries of the head.
  have h_product (a : Fin 𝔰.ϱ) :
      P.modulus (evalPlaces T (p a : Eˣ).val) ^ (2⁻¹ : ℝ) =
        (∏ v : NumberField.InfinitePlace E, ‖Φ v (p a : Eˣ).val‖ₑ)⁻¹ :=
    P.modulus_evalPlaces_rpow_half (hT₀ (p a) (p a).prop)
  have h_scale (v : NumberField.InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≠ 0 :=
    (S.frameScaleSq_pos v a).ne'
  -- In the normalising constant, split off the scale of the last frame vector.
  have h_const : S.frameScaleProductOverBesselCard kPred =
      (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
        ((∏ a : Fin 𝔰.ϱ, S.frameScaleSq v a ^ (kPred + 2 * (a.rev + 1))) *
          S.frameScaleSq v 𝔰.ϱ ^ kPred)) / Fintype.card S.BesselCoord := by
    simp only [frameScaleProductOverBesselCard, Fin.prod_univ_castSucc, Fin.rev_castSucc, Fin.rev_last,
      Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, mul_zero, add_zero]
  rw [h_sqrt, h_const]
  simp [x, frameScaleSq.eq_1 S _ 𝔰.ϱ, div_pow, div_mul_eq_mul_div, div_sub_one, -one_div, hk,
    mul_add, unitOrOne, mul_pow, abs_of_pos, pow_add, padTuple, prod_pow, prod_range, h_scale,
    Floors.PlaceData.headDensity, h_product,
    Finset.prod_comm (t := (univ : Finset (Fin 𝔰.ϱ))), prod_eq_zero_iff, field,
    Nat.Prime.ne_zero, prod_mul_distrib]

/-- Let `S` be an admissible filling, and `σ` a rational element of the floor group (it fixes the
hyperbolic basis vectors `e_a`, `e*_a` for `a < ϱ`) with last frame product `t`. A head is a tuple
`p` of ϱ entries from a finite set `T₀` of units of `E`, followed by `t`; `x v p a` is its entry of
index `a` under the embedding `Φ v`, times the squared scale `S.frameScaleSq v a` of the frame
vector `a` at `v`. The Weyl element `w_p` of the head sends `e_a` to `p_a e*_a` and `e*_a` to
`e_a / p̄_a` for `a < ϱ`. Let `W = S.besselFn .cut` be the product over the infinite places of the
cut Bessel functions W♭, which have bounded support modulo the Bessel subgroup, and let
`leftTranslateCorrelation volume W γ` be the tensor ∫ W(g) ⊗ W(γ⁻¹ g)^* dg. Let `R p q` be the product
over `v` of `bandLimit 𝔰.n`, the top one of the forms on pairs of heads that the Bessel system at
`v` provides for the sieve. Then `R` is the Gram matrix of the orbital integrals at `γ = w_p σ`,
each weighted by the product over `v` of the scalar of `normalizedOrbitalIntegral`, √c_G · (|x_ϱ|² -
1)^((k - 1)/2) · |I|⁻¹ · ∏_{a<ϱ} |x_a|^(k + 1 + 2(ϱ - a - 1)), where `x = x v p`, `k = 𝔰.k`,
`c_G = 𝔰.openCellConst` and `I` is the index set of the Bessel system at `v`. -/
lemma prod_bandLimit_eq_gram [S.HasLevelAndSizeBounds] (h_bessel_bounds : S.HasBesselLocalBounds)
    {T₀ : Finset Eˣ} {σ : S.G E} {t : Eˣ}
    (hσ : σ ∈ Shape.Form.floorGroup 𝔰.ϱ) (h_tail : S.frameProducts σ 𝔰.top 𝔰.top = t) :
    let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    let R : Matrix (Fin 𝔰.ϱ → T₀) (Fin 𝔰.ϱ → T₀) ℂ := fun p q : Fin 𝔰.ϱ → T₀ ↦
      ∏ v : NumberField.InfinitePlace E, (S.besselSystem v).bandLimit 𝔰.n (x v p) (x v q)
    R = Matrix.gram ℂ fun p : Fin 𝔰.ϱ → T₀ ↦
      (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
          √(‖(x v p 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / Fintype.card (S.besselSystem v).Index *
          ∏ a ∈ Finset.range 𝔰.ϱ, ‖(x v p a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) •
        leftTranslateCorrelation volume
          (fun g : NumberField.InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn .cut g))
          (S.ratToInf
            (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t) * σ)) := by
  intro x R
  ext p q
  -- At each infinite place both heads end in the last frame product of `σ`, so the band limit is an
  -- inner product of normalised orbital integrals.
  have h_local (v : NumberField.InfinitePlace E) :
      (S.besselSystem v).bandLimit 𝔰.n (x v p) (x v q) =
        inner ℂ (normalizedOrbitalIntegral (S.ratToInf σ v) ((S.besselSystem v).besselFn .cut)
          (x v p))
          (normalizedOrbitalIntegral (S.ratToInf σ v) ((S.besselSystem v).besselFn .cut)
            (x v q)) := by
    have h_last : realFrameGram (S.ratToInf σ v) 𝔰.top 𝔰.top = x v p 𝔰.ϱ := by
      simp [h_tail, x, frameScaleSq, padTuple, unitOrOne, S.N_prime.ne_zero]
    have h_same : x v q 𝔰.ϱ = x v p 𝔰.ϱ := by simp [x, padTuple]
    exact (h_bessel_bounds v).2 (S.ratToInf σ v)
      (hσ.ratToInf_mem_agreeWithOneOn v) (x v p) (x v q) h_last h_same
  refine (prod_congr rfl fun v _ ↦ h_local v).trans ?_
  -- the scaled orbital integrals of the product vector are the products of the local ones
  simp_rw [normalizedOrbitalIntegral, gram_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    real_smul]
  simp only [inner, besselFn, leftTranslateCorrelation, Pi.mul_apply, Pi.inv_apply, Complex.star_def,
    prod_univ_sum, ratToInf_weylElem_mul, prod_mul_distrib, ← map_prod, sum_prod_type,
    ← integral_fintype_prod_volume_eq_prod, ← ofReal_prod]
  rfl'

variable [WeilData E]

/-- Siegel's step. Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data,
and let `kPred = 𝔰.k - 1`. Let `1 / M`, `1 / N`, the lattice basis and its inverse be integral off
the finite set of places `T`. Let `P` be a structure of finite place on the product of the
completions at `T`, `G` a filling datum for it, and `Y` a group between the congruence group of `G`
and the integral points. Take finitely many distinct classes `(c i, S.reduction (n i), c' i, σ i)`,
with `σ i` in the floor group, last entry `t i` with ‖t i‖² > N² at every infinite place, position
integral off `T` and lift `n i` in `Y` at `T`.

On the left, `S.cosetAmplitude .cut c s c' γ` is the sum of the amplitudes of the cut function at
`u γ u'⁻¹` over the rational unipotent `u`, `u'` for which this element lies over `(c, s, c')`. It
is summed over `γ = w_p σ`, for the Weyl elements `w_p` of the heads with first entries `p` in a
finite set `T₀` of units off `T`. The squared norms of these class sums, times `r²` for the
normalising constant `r`, add up to at most `(1 + b⁻⁶) * S.scaledSiegelConst` times the real part of
a sum over the last entries and the pairs of heads. The summand is the product of the top forms
`bandLimit 𝔰.n` of the Bessel systems at the infinite places with the density `G.lastEntryDensity`
at `T`, divided by `Y.massRatio = vol(Y) vol(K) / fl²`, where `K` is the congruence group of `G` and
`fl = G.unipotentMass`. -/
lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le [S.HasLevelAndSizeBounds] {T : Finset (FinPlace E)}
    [T.StarStable] [Fact (S.ideleM⁻¹.val ∈ integralOff T)] {P : Floors.IntegralPlace (LocProd T)}
    {G : Floors.PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)} (hG : S.IsFillingData T G)
    (h_bessel_bounds : S.HasBesselLocalBounds) (Y : G.IntermediateGroup)
    {kPred : ℕ} (hk : 𝔰.k = kPred + 1) {ι : Type} [Fintype ι] [DecidableEq Eˣ]
    {c c' : ι → S.Classes} {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_mem_Y : ∀ i : ι, S.toPlaces T (n i) ∈ Y.val) {T₀ : Finset Eˣ}
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    let r : ℝ := S.frameScaleProductOverBesselCard kPred
    -- the heads at the infinite place `v` and at `T`
    let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
      Units.map (ratToPlaces T) ∘ padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t
    r ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
          (∏ v : NumberField.InfinitePlace E,
            (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
          (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re := by
  -- Group the classes by their last entry, and apply
  -- `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` to each group. `R t` is the product of
  -- the top kernels at the infinite places, and `ρ t p` that of the scalars in
  -- `normalizedOrbitalIntegral`.
  intro r x y
  let R (t : Eˣ) : Matrix (Fin 𝔰.ϱ → T₀) (Fin 𝔰.ϱ → T₀) ℂ :=
    fun p q ↦ ∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t) (x v q t)
  let ρ (t : Eˣ) (p : Fin 𝔰.ϱ → T₀) : ℝ :=
    ∏ v, √𝔰.openCellConst * √(‖(x v p t 𝔰.ϱ).1‖ ^ 2 - 1) ^ (𝔰.k - 1) /
      card (S.besselSystem v).Index *
      ∏ a ∈ range 𝔰.ϱ, ‖(x v p t a).1‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))
  have h_weight (i : ι) (p : Fin 𝔰.ϱ → T₀) :
      ρ (t i) p * (G.headDensity 𝔰.ϱ (y p (t i)) 1).toReal =
        r * √((∏ v, (‖Φ v (t i).1‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) :=
    gramScalar_mul_headDensity hG hk hT₀ (h_large i) p
  -- the classes with the last entry of `i`
  have h_top (i : ι) :
      ∑ j : {j // t j = t i}, r ^ 2 * ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c j)
          (S.reduction (n j)) (c' j)
          (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) (t i)) * σ j)‖ ^ 2 ≤
        (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * (∑ p, ∑ q, R (t i) p q *
          (G.lastEntryDensity (S.piNAt T) Y (y p (t i)) (y q (t i)) / Y.massRatio.toReal)).re := by
    have h_fiber_tail (j : {j // t j = t i}) : S.frameProducts (σ j) 𝔰.top 𝔰.top = t i := by
      rw [h_tail j, j.2]
    have h_fiber_gram (j : {j // t j = t i}) : R (t i) = .gram ℂ fun p : Fin 𝔰.ϱ → T₀ ↦
        ρ (t i) p • leftTranslateCorrelation volume (fun g ↦ .toLp 2 (S.besselFn .cut g))
          (S.ratToInf
            (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) (t i)) * σ j)) :=
      prod_bandLimit_eq_gram h_bessel_bounds (hσ j) (h_fiber_tail j)
    have h_head (p : Fin 𝔰.ϱ → T₀) (l : ℕ) (hl : l < 𝔰.ϱ) :
        (padTuple (fun a ↦ (p a).1) (t i) l).1 ∈ ratIntegralOff T ∧
          (padTuple (fun a ↦ (p a).1) (t i) l)⁻¹.1 ∈ ratIntegralOff T := by
      simpa only [padTuple, dite_eq_left hl] using hT₀ _ (p ⟨l, hl⟩).2
    exact hG.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity hT_basis hT_N
      (j := {j // t j = t i})
      (c := (c ·)) (c' := (c' ·)) (h_inj.comp Subtype.val_injective) (hσ ·) h_fiber_tail (h_large i)
      (hn_mem_Y ·) (h_off ·) ⟨i, rfl⟩ (fun p ↦ by simp [padTuple]) h_head h_fiber_gram (h_weight i)
  rw [mul_sum, ← sum_fiberwise_of_maps_to fun i ↦ mem_image_of_mem t, re_sum, mul_sum]
  refine sum_le_sum (forall_mem_image.2 fun i _ ↦ ?_)
  rw [sum_subtype (p := fun j : ι ↦ t j = t i) (F := inferInstance) _ (by simp)]
  simpa only [Subtype.prop (p := (t · = t i))] using h_top i

end PoincareMap.BesselSeriesData

end MainTermEstimate
