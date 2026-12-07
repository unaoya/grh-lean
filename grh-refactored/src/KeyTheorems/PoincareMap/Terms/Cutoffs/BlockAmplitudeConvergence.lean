module

public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeMajorants
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Convergence and truncation of block amplitudes

The sum over rational terms of the weighted amplitudes over `(c, s, c')`
converges absolutely. Estimates for the number of terms and the integrals of their
majorants bound the total error from truncating the Bessel functions.

## Main definitions and results

* `classCutoffSumBound` bounds the sum of weighted amplitude majorants.
* `summable_amplitude` gives absolute convergence over a block.
* `hasSum_amplitudeSum_fibre` partitions an amplitude sum over the fibres of an index map.
* `tsum_lintegral_enorm_besselKernel_sub_cut_le` bounds the error after truncation.

## Relation to the literature

Source: new. Convergence and truncation of the block amplitudes of the Poincaré map estimate, shown
for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open NumberField MeasureTheory Measure Complex ENNReal Finset Fintype

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {side : FullOrCut}

variable [S.HasLevelAndSizeBounds]

/-- For 12 n³ + 500 ≤ k < r and f ≥ 1, the exponent 12 n³ r f + 1 + 400 r² f + 2 k f of the
losses in the tail bound plus the saving k³ f is at most the gain 2 r³ f. -/
lemma cut_exponent_le {n r k f : ℕ} (hk : 12 * n ^ 3 + 500 ≤ k) (hr : k + 1 ≤ r) (hf : 1 ≤ f) :
    12 * n ^ 3 * r * f + 1 + 400 * r ^ 2 * f + 2 * k * f + k ^ 3 * f ≤ 2 * (r ^ 3 * f) := by
  have h_count : 12 * n ^ 3 * r ≤ r ^ 2 := by grw [sq, show 12 * n ^ 3 ≤ r by lia]
  have h_dim : 2 * k + 1 ≤ r ^ 2 := by nlinarith
  have h_small : 402 * r ^ 2 ≤ r ^ 3 := by grw [pow_succ' r 2, show 402 ≤ r by lia]
  have h_cube : k ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (by lia) 3
  calc
    _ ≤ (12 * n ^ 3 * r + 400 * r ^ 2 + (2 * k + 1) + k ^ 3) * f := by nlinarith
    _ ≤ 2 * r ^ 3 * f := Nat.mul_le_mul_right f (by lia)
    _ = _ := mul_assoc ..

/-- Let `E` contain a primitive 5040th root of unity, let `S` be admissible and let `T` be a set of
rational elements. Sum, over all classes `d` and all `γ ∈ T` that are terms over `(c, s, d)`
(`termsOver`), the cutoff of `d` at `γ⁻¹ y` times `A` times the product of the scaled lengths of
`γ⁻¹ y` (`scaledBesselLengthProd`) to the power `-(r ^ 3 * f)`. The sum is at most
`A * 2 b ^ (12 n ^ 3 r f)`. Here `b = S.b` is the size parameter of `S`, `f` is the number of
infinite places, `n = ϱ + 1` and `r` is the rank of the hermitian space of `G₁`. -/
lemma tsum_classCutoff_mul_const_mul_inv_pow_le [HasPrimitiveRoot5040 E]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (A : ℝ≥0∞) (y : InfinitePlace E → 𝔰.G₁) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        (A * .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
          (𝔰.r ^ 3 * numInfPlaces E))) ≤
      A * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) := by
  simp only [mul_left_comm _ A, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (tsum_classCutoff_mul_inv_pow_le T c s y) _

/-- Let `S` be admissible and `T` a set of rational elements. At each infinite place `v` let `w v`
be a decay majorant of the Bessel functions (`IsDecayMajorant`); what is used is that `w v` is
measurable and left invariant under the unipotent group `besselU`, and that the constant `a v` times
the integral of `w v` over `𝖴 \ G₁` is at most `b ^ (400 r ^ 2)` times the dimension of the value
space. Let `d` run over all classes and `γ` over the terms of `T` over `(c, s, d)`. Then the sum of
the integrals of `β_c(y) β_d(γ⁻¹ y)` times the product of the `w v` at `y`, the product of the `a v`
and `scaledBesselLengthProd (γ⁻¹ y)` to the power `-(r ^ 3 * f)` is at most `ν * 2 b ^ (12 n ^ 3 r
f) * b ^ (400 r ^ 2 f) * card S.BesselCoord`. Here `β_c = S.classCutoff c`,
`ν = S.unipotentCovolume`, `b` is the size parameter of `S`, `f` is the number of infinite places,
`n = ϱ + 1` and `r` is the rank of `G₁`. -/
lemma tsum_lintegral_classCutoff_mul_majorant_le [HasPrimitiveRoot5040 E]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL)
    {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v)) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
        S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
          ((∏ v : InfinitePlace E, w v (y v)) * ((∏ v : InfinitePlace E, a v) * .ofReal
            ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)))) ≤
      .ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
        (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord) := by
  -- Multiply the sum over the terms by `β_c * ∏ v, w v`, integrate, and unfold over `besselU`.
  let countBound : ℝ≥0∞ := .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E))
  have hw_meas (v : InfinitePlace E) : Measurable (w v) := (hw v).measurable
  have hw_inv (v : InfinitePlace E) : besselU.FixesLeft (w v) :=
    fun u hu ↦ (hw v).fixesLeft u (mem_partialUnitriangularGroup_of_mem_besselU hu)
  have h_size : Measurable S.scaledBesselLengthProd := by
    fun_prop [scaledBesselLengthProd, scaledBesselLength]
  calc
    _ = ∫⁻ y, S.classCutoff c y * (∏ v, w v (y v)) * ∑' (d : S.Classes)
        (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * ((∏ v, a v) *
          .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
            (𝔰.r ^ 3 * numInfPlaces E))) := by
      simp (disch := fun_prop) only [← ENNReal.tsum_mul_left, lintegral_tsum,
        mul_mul_mul_comm _ _ (classCutoff ..)]
    _ ≤ ∫⁻ y, S.classCutoff c y * (∏ v, w v (y v)) * ((∏ v, a v) * countBound) := by
      grw [tsum_classCutoff_mul_const_mul_inv_pow_le]
    _ = .ofReal S.unipotentCovolume * countBound * ∏ v, a v * ∫⁻ y, w v y ∂besselQuotMeasure := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_classCutoff_mul_prod hw_meas hw_inv,
        mul_comm _ countBound, mul_mul_mul_comm, mul_comm (univ.prod _), ← prod_mul_distrib]
    _ ≤ _ := by
      grw [prod_le_prod fun v _ ↦ (hw v).bound_mul_lintegral_le]
      simp [countBound, prod_mul_distrib, Fintype.card_pi]

/-- For admissible `S`, twice the product of `ν`, `2 b ^ (12 n ^ 3 r f)`, `b ^ (400 r ^ 2 f)` and
the number `card S.BesselCoord` of Bessel coordinates, divided by `b ^ (2 r ^ 3 f)`, is at most
`ν b ^ (-k³ f) / 2`. Here `b` is the size parameter of `S`, `f` the number of infinite places,
`ν = S.unipotentCovolume`, `k = 𝔰.k`, `n = ϱ + 1` and `r` is the rank of `G₁`. -/
lemma inv_pow_mul_unipotentCovolume_mul_card_le :
    (ENNReal.ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))))⁻¹ * 2 *
      (.ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
        (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord)) ≤
      .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 1 ≤ S.b := S.one_le_b
  have hk : 12 * 𝔰.n ^ 3 + 500 ≤ 𝔰.k := by
    have h_large : 1000 * (2 * 𝔰.ϱ + 2) ^ 3 ≤ 𝔰.k := S.pow_le_k.trans' (by gcongr; simp)
    rw [show 2 * 𝔰.ϱ + 2 = 2 * 𝔰.n by ring, mul_pow] at h_large
    linarith [Nat.one_le_pow 3 𝔰.n 𝔰.ϱ.succ_pos]
  have h_rank : 𝔰.k + 1 ≤ 𝔰.r := by simp +arith
  have h_pow : S.b * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E) *
      (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * S.b ^ (2 * 𝔰.k * numInfPlaces E) *
        S.b ^ (𝔰.k ^ 3 * numInfPlaces E) ≤ S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) := by
    simp only [← pow_mul, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ hb (cut_exponent_le hk h_rank Fintype.card_pos)
  rw [le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  -- Clear the denominators and cancel `unipotentCovolume`; the constant `8` is at most `b`, and the
  -- number of coordinates is at most `b ^ (2 k f)`.
  simp (disch := positivity) only [toReal_mul, toReal_inv, toReal_pow, toReal_ofReal,
    toReal_ofNat, toReal_natCast, fieldLe]
  change (2 : ℝ) ^ 3 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E) *
      (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * (card S.BesselCoord : ℝ) *
        S.b ^ (𝔰.k ^ 3 * numInfPlaces E) ≤ S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))
  have h_card : (card S.BesselCoord : ℝ) ≤ S.b ^ (2 * 𝔰.k * numInfPlaces E) :=
    HasLevelAndSizeBounds.card_besselCoord_le
  grw [h_card, show (2 : ℝ) ^ 3 ≤ S.b by linarith [S.thousand_le_b]]
  exact h_pow

/-! ### Convergence and the tail bound -/

/-! At each place the Bessel functions lie below an invariant majorant `w v`, bounded by a constant
`a v`, with the power `3 i` of the scaled length to spare, `i = r ^ 3 f`. At `γ⁻¹ y` the power `i`
makes the sum over `γ` converge; at `y` we unfold `classCutoff c` and integrate `w`. The power `2 i`
that is left at both points gains `b ^ (-2 i)` where the cut acts, and this beats all the losses. -/

omit [S.HasLevelAndSizeBounds] in
/-- A power of the product of the scaled lengths is at least `1`, so it may be inserted as a
factor. -/
lemma le_scaledBesselLengthProd_pow_mul (y : InfinitePlace E → 𝔰.G₁) (i : ℕ) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal (S.scaledBesselLengthProd y) ^ i * x :=
  le_mul_of_one_le_left' (one_le_pow₀ (one_le_ofReal.2 (one_le_scaledBesselLengthProd y)))

variable [HasPrimitiveRoot5040 E]

/-- A uniform decay bound obtained from the suprema of the scaled Bessel norms. -/
noncomputable def classCutoffSumBound (S : BesselSeriesData E 𝔰) (side : FullOrCut) : NNReal :=
  ((∏ v : InfinitePlace E, ⨆ y : 𝔰.G₁,
    ENNReal.ofReal (scaledBesselLength y S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E)) *
      ‖(S.besselSystem v).besselFn side y‖ₑ) *
    .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E))).toNNReal

/-- Let the CM field `E` contain a primitive 5040th root of unity, and let the data `S` satisfy the
standing hypotheses `HasLevelAndSizeBounds`. Let `d` run over all classes and `γ` over the elements of `T`
that are terms over `(c, s, d)`. Then the sum of `β_d(γ⁻¹ y) ∏_v ‖W_v((γ⁻¹ y)_v)‖` is at most a
finite constant `C` that does not depend on the point `y` of G_∞, the product of one copy of `G₁`
for each infinite place `v`. -/
theorem classCutoffSumBound_spec {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {side : FullOrCut} [S.HasLevelAndSizeBounds]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∀ y : InfinitePlace E → 𝔰.G₁,
      ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
          S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
            ∏ v : InfinitePlace E,
              ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤
        classCutoffSumBound S side := by
  -- The Bessel functions decay in the scaled lengths, and this decay makes the sum converge.
  let scaledNorm (v : InfinitePlace E) (y : 𝔰.G₁) : ℝ≥0∞ :=
    ENNReal.ofReal (scaledBesselLength y S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E)) *
      ‖(S.besselSystem v).besselFn side y‖ₑ
  let a (v : InfinitePlace E) : ℝ≥0∞ := ⨆ y : 𝔰.G₁, scaledNorm v y
  have ha (v : InfinitePlace E) : a v ≠ ∞ := by
    have hw := (S.besselSystem v).isCutPair.majorant_spec
    exact ne_top_of_le_ne_top hw.bound_ne_top <|
      iSup_le fun y ↦ (hw.pow_mul_enorm_le side y).trans (hw.le_bound y)
  have h_weighted (z : InfinitePlace E → 𝔰.G₁) :
      ENNReal.ofReal (S.scaledBesselLengthProd z) ^ (𝔰.r ^ 3 * numInfPlaces E) *
        (ENNReal.ofReal (S.scaledBesselLengthProd z) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
          ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ) ≤ ∏ v, a v := by
    have h_nonneg (v : InfinitePlace E) : 0 ≤ scaledBesselLength (z v) S.b :=
      zero_le_one.trans (one_le_scaledBesselLength ..)
    calc
      _ = ∏ v, scaledNorm v (z v) := by
        simp only [scaledNorm, scaledBesselLengthProd, ofReal_prod_of_nonneg fun v _ ↦ h_nonneg v,
          ofReal_pow (h_nonneg _), prod_mul_distrib, prod_pow]
        ring
      _ ≤ _ := prod_le_prod fun v _ ↦ le_iSup (scaledNorm v) (z v)
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) := by
    apply (le_scaledBesselLengthProd_pow_mul z _ _).trans
    have h_pos : 0 < S.scaledBesselLengthProd z := one_pos.trans_le (one_le_scaledBesselLengthProd z)
    rw [mul_comm (∏ v, a v), ofReal_pow (inv_pos.2 h_pos).le, ofReal_inv_of_pos h_pos,
      ← ENNReal.inv_pow, ← mul_le_iff_le_inv (pow_ne_zero _ (ofReal_pos.2 h_pos).ne')
        (pow_ne_top ofReal_ne_top)]
    exact h_weighted z
  let bound : ℝ≥0∞ :=
    (∏ v, a v) * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E))
  have h_bound_fin : bound ≠ ∞ := mul_ne_top (prod_ne_top fun v _ ↦ ha v) ofReal_ne_top
  intro y
  change _ ≤ (bound.toNNReal : ℝ≥0∞)
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
          S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * ((∏ v, a v) * .ofReal
            ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
              (𝔰.r ^ 3 * numInfPlaces E))) := by
      grw [h_decay]
    _ ≤ bound := tsum_classCutoff_mul_const_mul_inv_pow_le T c s (∏ v, a v) y
    _ = bound.toNNReal := (coe_toNNReal h_bound_fin).symm

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `S` be admissible, and let `γ` run over the elements of `T` that are terms over `(c, s, d)`,
for all classes `d`. The sum of the integrals `∫ β_c(y) β_d(γ⁻¹ y) ‖W(y) ⊗ W(γ⁻¹ y)^*‖ dy`
(`amplitudeMajorant`) is finite. -/
theorem tsum_amplitudeMajorant_lt_top (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.amplitudeMajorant side c d γ < ∞ := by
  let w (v : InfinitePlace E) := cutDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn
  let a (v : InfinitePlace E) := cutDecayBound S.b (numInfPlaces E) (S.besselSystem v).besselFn
  have hw (v : InfinitePlace E) := (S.besselSystem v).isCutPair.majorant_spec
  have h_majorant (y : InfinitePlace E → 𝔰.G₁) :
      ∏ v, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤ ∏ v, w v (y v) :=
    (le_scaledBesselLengthProd_pow_mul y _ _).trans (pow_mul_prod_enorm_le_majorant hw y)
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
    (le_scaledBesselLengthProd_pow_mul z _ _).trans (pow_mul_prod_enorm_le_bound hw z)
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
          S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
            ((∏ v, w v (y v)) * ((∏ v, a v) * .ofReal
              ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
                (𝔰.r ^ 3 * numInfPlaces E)))) := by
      simp_rw [amplitudeMajorant, enorm_besselKernel]
      grw [h_majorant, h_decay]
    _ ≤ .ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
          (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord) :=
      tsum_lintegral_classCutoff_mul_majorant_le T c s hw
    _ < ∞ := by finiteness

/-- Let `S` be admissible, let `d` run over all classes and `γ` over the elements of `T` that are
terms over `(c, s, d)`. The kernel `besselKernel side γ y` is `W(y) ⊗ W(γ⁻¹ y)^*`. The sum of the
integrals of `β_c(y) β_d(γ⁻¹ y)` times the norm of the difference between this kernel and the one
built from the cut function is at most `ν b ^ (-k³ f) / 2`. Here `ν = S.unipotentCovolume`,
`β_d = S.classCutoff d`, `k + 1` is the size of the middle block of the basis (`k = 𝔰.k`), `f` is
the number of infinite places and `b` is the size parameter of `S`. -/
theorem tsum_lintegral_enorm_besselKernel_sub_cut_le (T : Set (S.G E)) (c : S.Classes)
    (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
      ∫⁻ y : InfinitePlace E → 𝔰.G₁, S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        ‖S.besselKernel side γ y - S.besselKernel .cut γ y‖ₑ ≤
      .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  let w (v : InfinitePlace E) := cutDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn
  let a (v : InfinitePlace E) := cutDecayBound S.b (numInfPlaces E) (S.besselSystem v).besselFn
  have hw (v : InfinitePlace E) := (S.besselSystem v).isCutPair.majorant_spec
  let gain : ℝ≥0∞ := .ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)))
  have hb : 1 ≤ S.b := S.one_le_b
  have h_gain_fin : gain⁻¹ ≠ ∞ := inv_ne_top.2 (by positivity)
  let majorant (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    (∏ v, w v (y v)) * ((∏ v, a v) * .ofReal
      ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)))
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y, S.classCutoff c y *
          S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * (gain⁻¹ * (2 * majorant γ y)) := by
      grw [enorm_besselKernel_sub_cut_le hw]
    _ = gain⁻¹ * 2 * ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
          ∫⁻ y, S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * majorant γ y := by
      simp (disch := finiteness) only [← mul_assoc gain⁻¹, mul_left_comm _ (gain⁻¹ * _),
        lintegral_const_mul', ENNReal.tsum_mul_left]
    _ ≤ _ := (mul_le_mul_right (tsum_lintegral_classCutoff_mul_majorant_le T c s hw) _).trans
      inv_pow_mul_unipotentCovolume_mul_card_le

/-- For admissible `S`, the amplitudes of the elements of `T` over `(c, s, c')` are summable. -/
lemma summable_amplitude (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude side c c' γ := by
  refine .of_enorm (ne_of_lt ?_)
  grw [enorm_amplitude_le]
  exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)

section Fibre

open Set

variable {T : Set (S.G E)}

/-- For a function `f` on the rational elements, the amplitude sum `S.amplitudeSum side T c s c'` is
the sum over `i` of the amplitude sums `S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c'` of the
fibres. -/
lemma hasSum_amplitudeSum_fibre {side : FullOrCut} {ι : Type} (f : S.G E → ι) (c : S.Classes)
    (s : S.ResidueGL) (c' : S.Classes) :
    HasSum (fun i : ι ↦ S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c')
      (S.amplitudeSum side T c s c') := by
  refine ((summable_amplitude ..).hasSum.tsum_fiberwise
    fun γ : ↥(T ∩ S.termsOver c s c') ↦ f γ).congr_fun fun i ↦ ?_
  -- Both sides sum the amplitudes over the same set of terms, written in two ways.
  have h_set : {γ | f γ = i ∧ γ ∈ T ∧ γ ∈ S.termsOver c s c'} =
      T ∩ f ⁻¹' {i} ∩ S.termsOver c s c' := by grind
  simp [amplitudeSum, ← tsum_image, _root_.tsum_subtype, Set.image, h_set]

/-- For a function `f` on the rational elements, the norm of the cut amplitude sum
`S.amplitudeSum .cut T c s c'` is at most the sum over `i` of the norms of the cut amplitude sums of
the fibres `T ∩ f ⁻¹' {i}` at the same `c`, `s`, `c'`. -/
lemma enorm_amplitudeSum_le_tsum_fibre {ι : Type} (f : S.G E → ι) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' i : ι, ‖S.amplitudeSum .cut (T ∩ f ⁻¹' {i}) c s c'‖ₑ := by
  grw [← (hasSum_amplitudeSum_fibre f c s c').tsum_eq, enorm_tsum_le_tsum_enorm]

end Fibre

end PoincareMap.BesselSeriesData
