module

public import New.LowerBound.CarrierForms.FirstFactorKernelBounds
public import New.LowerBound.ComparisonGeometry.LineCoordinateIntegrality

/-!
# The common scale for the first-factor series

Express the conjugated series as a double class sum of products of three definite theta
kernels. Their respective scales and the determinant denominator give an integral and small
Weyl vector.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- Expansion of the conjugate of a multiple of the series Υ = `leftSideSeries ϑ j (u, i) h`, for a
tame character `ϑ`, a matrix `u` modulo ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen
places) and a class with rows `i`. Let g = `D.chosenGroupOrder`, a common multiple of the orders of
the stabilisers. For the phase `c` of modulus one given by `thetaNegSourcePhase` on `E^j` and `V″`,
the conjugate of g² c₂ H c₀ conj(c₁) c Υ is g² times a double class sum over U(E^{3m}) and U(E^m) of conjugates of
products of three theta kernels of definite spaces: `k₀` of (E^m, E^{3m}), the conjugate of `k₁` of
(E^j, V″), and c₂ times the kernel of (W^add, V″) at the polynomial vector
`H • stackedDetProdCoords j i (D.shortRows i)`, formed with a short basis of the class. V″ and W^add
are the spaces on `FirstFactorIndex j` and `AddedIndex j`, and the last two kernels have modulus
ϖ²Q. Here `Ψ x` is the conjugate, at `normNegOne • x` (a chosen element of norm −1, reduced), of the
indicator of the matrix of the inclusion E^j → V″ (`inclMatrix`), and `b'` is the inverse of the
character `firstFactorChar ϑ j` times the power rank V″ of `upsilonU1` (υ on the norm-one ideles).
The scalars `c₀`, `c₁`, `c₂` and the integer `H` are arbitrary. -/
lemma leftSidePhase_spec (bases : D.ShortRowBases) (j : D.LiftIndex) :
    let c := thetaNegSourcePhase (stdSpace D.E (Fin j)) (stdSpace D.E (FirstFactorIndex j))
    ‖c‖ = 1 ∧ ∀ (c₀ c₁ c₂ : ℂ) (H : ℤ)
      (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
      (i : D.RowChoice) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      let Ψ : Matrix (FirstFactorIndex j) (Fin j) (D.twistModulus ϑ 2).ResidueRing → ℂ := fun x ↦
        (conj ∘ Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1)
          ((D.twistModulus ϑ 2).normNegOne • x)
      let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
        (FirstFactorIndex j)
      let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
        c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
          (1, v) w
      let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' (D.twistModulus ϑ 2) Ψ 1
        (1, 1) h
      star ((D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c : ℂ) •
          leftSideSeries (bases := bases) ϑ j (u, i) h) =
        (D.chosenGroupOrder ^ 2 : ℂ) •
          stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
            stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
              star ((k₀ v w * conj k₁) • c₂ •
                modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
                  (firstFactorChar ϑ j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
                  (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
                  (addedDatum ϑ j u) ∘
                (H • stackedDetProdCoords j i (D.shortRows (bases := bases) i))) := by
  -- The first factor of Υ, a kernel of ((E^j)⁻, V″), is a multiple of conj k₁. The other factor is
  -- a double class sum once `carrierCoeff` is expanded. Then conjugate term by term.
  intro c
  obtain ⟨hc, h_neg⟩ :=
    conj_modKernel_eq_mul_modKernel_neg (stdSpace D.E (Fin j))
      (stdSpace D.E (FirstFactorIndex j))
  refine ⟨hc, fun c₀ c₁ c₂ H u i ϑ h ↦ ?_⟩
  intro Ψ b' k₀ k₁
  ext l
  have h_char : b'⁻¹ * WeilData.upsilonU1 ^ card (FirstFactorIndex j) = firstFactorChar ϑ j := by
    rw [← Nat.card_eq_fintype_card, mul_inv, inv_inv, inv_mul_cancel_right]
  have h_first : conj k₁ = conj c₁ * c *
      modKernelStdSpace (stdSpace D.E (Fin j)).neg (WeilData.upsilonU1 ^ j.val)
        (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
        (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1) 1 1 h := by
    rw [map_mul, h_neg, h_char, mul_assoc]
    simp [c, Ψ, Prod.mk_one_one]
  -- `θ w` is the kernel of (W^add, V″) at the coordinate `l` of ζ.
  let θ (w : Gf D.E D.CarrierIndex) : ℂ :=
    modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2) (addedDatum ϑ j u) (stackedDetProdCoords j i (D.shortRows (bases := bases) i) l)
      (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) h
  have h_series : c₂ * H * c₀ * conj c₁ * c * leftSideSeries (bases := bases) ϑ j (u, i) h l =
      stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
        stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
          k₀ v w * conj k₁ * (c₂ * (H * θ w)) := by
    simp only [leftSideSeries, carrierCoeff, classSum_mul, mul_classSum, h_first, k₀, θ]
    ac_rfl
  -- Class sums of vectors are computed coordinate by coordinate.
  have h_coord {n : Type} [Fintype n] [DecidableEq n]
      (F : Gf D.E n → WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      stdClassSum (stdLevel D.E n) F l = stdClassSum (stdLevel D.E n) fun g : Gf D.E n ↦ F g l :=
    map_classSum (Pi.evalAddMonoidHom (fun _ ↦ ℂ) l) F
  have h_scalar : D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c *
      leftSideSeries (bases := bases) ϑ j (u, i) h l =
        D.chosenGroupOrder ^ 2 * (c₂ * H * c₀ * conj c₁ * c * leftSideSeries (bases := bases) ϑ j (u, i) h l) := by
    ring
  rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, h_scalar, h_series]
  simp [h_coord, map_classSum, θ, ← Int.cast_smul_eq_zsmul ℂ H]

/-- The left-side series is scaled by `g² c₂ H c₀ conj(c₁) c`: `g` is the common stabiliser
multiple, `c₀`, `c₁`, `c₂` are the three theta kernel scales, `H` is the determinant denominator,
and `c` is the phase for conjugating the kernel of `E^j` and `V″`. -/
noncomputable def leftSideSeriesScale (j : D.LiftIndex) : ℂ :=
  let c₀ := modKernelScale (Fin D.m) D.CarrierIndex D 0
  let c₁ := modKernelScale (Fin j) (FirstFactorIndex j) D 0
  let c₂ := modKernelScale (AddedIndex j) (FirstFactorIndex j) D (stackedMinorDegree j)
  D.chosenGroupOrder * D.chosenGroupOrder * c₂ * stackedMinorDenominator j * c₀ * conj c₁ *
    thetaNegSourcePhase (stdSpace D.E (Fin j)) (stdSpace D.E (FirstFactorIndex j))

/-- The normalization of the first-factor series is nonzero because the three kernel scales,
the polynomial denominator, and the conjugation phase are nonzero. -/
lemma leftSideSeriesScale_ne_zero (j : D.LiftIndex) : leftSideSeriesScale j ≠ 0 := by
  have h_phase : ‖thetaNegSourcePhase (stdSpace D.E (Fin j)) (stdSpace D.E (FirstFactorIndex j))‖ = 1 :=
    (conj_modKernel_eq_mul_modKernel_neg (stdSpace D.E (Fin j))
      (stdSpace D.E (FirstFactorIndex j))).1
  have h_denom : 0 < stackedMinorDenominator j := (stackedMinorDegreeAndDenominator_spec j).2.1
  have h₀ := (modKernelScale_spec (Fin D.m) D.CarrierIndex D 0).1
  have h₁ := (modKernelScale_spec (Fin j) (FirstFactorIndex j) D 0).1
  have h₂ := (modKernelScale_spec (AddedIndex j) (FirstFactorIndex j) D (stackedMinorDegree j)).1
  simp [leftSideSeriesScale, h_denom.ne', ne, ← norm_pos_iff, h_phase, h₀, h₁, h₂]

/-- The vector `conj (leftSideSeriesScale j • Υ)` has `weylGauge ≤ 1` at primes outside the twist
modulus `Q`. For the trivial twist, every conjugate has squared norm at most
`exp (D.f * D.m * D.b * D.logB ^ 2)`. The same nonzero scale works for every choice and finite
adelic point. -/
lemma leftSideSeriesScale_spec (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (j : D.LiftIndex) :
    leftSideSeriesScale j ≠ 0 ∧ ∀ (i : ChoiceIndex j) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      IsIntegralAndSmall ϑ j h (star (leftSideSeriesScale j • leftSideSeries (bases := bases) ϑ j i h)) := by
  -- Write the vector y as a double class sum of terms conj(k₀ · conj k₁ · k₂), three kernels of
  -- definite pairs, each made integral by a constant from `modKernelScale_spec`;
  -- the last is evaluated on H·`stackedDetProdCoords`. Integrality: move the classes into the
  -- p-integral points and multiply the three bounds. Size: bound each term by duality, count the
  -- classes, via `weylNormSq_stdClassSum_stdClassSum_le`. `q` bounds the total number of
  -- determinants, over the infinite places.
  let q : ℕ := card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  -- The degree n ≤ (10 m + 1) q and the denominator 0 < H ≤ n³ⁿ of ζ: by `h_denom`, each
  -- `H • stackedDetProdCoords j i Y l` is homogeneous of degree n, with coefficients in every
  -- subring of ℂ that contains the conjugates of the entries of `Y`.
  have spec := stackedMinorDegreeAndDenominator_spec j
  set n := stackedMinorDegree j
  set H := stackedMinorDenominator j
  obtain ⟨hn, H_pos, H_le, h_denom⟩ := spec
  grw [h_detCount] at hn
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  -- The constants of the three kernels: by `K₀`, `K₁`, `K₂`, cᵢ times the kernel is integral at
  -- p-integral points and has bounded conjugates.
  let c₀ := modKernelScale (Fin D.m) D.CarrierIndex D 0
  obtain ⟨-, K₀⟩ := modKernelScale_spec (Fin D.m) D.CarrierIndex D 0
  let c₁ := modKernelScale (Fin j) (FirstFactorIndex j) D 0
  obtain ⟨-, K₁⟩ := modKernelScale_spec (Fin j) (FirstFactorIndex j) D 0
  let c₂ := modKernelScale (AddedIndex j) (FirstFactorIndex j) D
    n
  obtain ⟨-, K₂⟩ := modKernelScale_spec (AddedIndex j) (FirstFactorIndex j) D
    n
  let c := thetaNegSourcePhase (stdSpace D.E (Fin j)) (stdSpace D.E (FirstFactorIndex j))
  have h_expand := (leftSidePhase_spec (bases := bases) j).2
  let scale : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c
  change scale ≠ 0 ∧ ∀ i ϑ h, IsIntegralAndSmall ϑ j h (star (scale • leftSideSeries (bases := bases) ϑ j i h))
  constructor
  · exact leftSideSeriesScale_ne_zero j
  intro ⟨u, i⟩ ϑ h
  -- The characters and the data of the kernels; the data are integral away from `ϑ.normQ`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
    (FirstFactorIndex j)
  have hb : (firstFactorChar ϑ j).HasWeight (firstFactorCharExp j + -D.liftWeight j ·)
    (D.liftTamePart ϑ j) :=
    firstFactorChar_hasWeight ϑ j
  have hb' : b'.HasWeight _ (D.liftTamePart ϑ j)⁻¹ := hb.inv.mul_upsilonU1_pow _
  let Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix 𝔪.ResidueRing (inl ∘ inr ∘ inl)) 1) (𝔪.normNegOne • x)
  have hΨ (x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing) :
    Ψ x ∈ Seesaw.integralAway ϑ.normQ := by
    simp [Ψ, apply_ite, Pi.single_apply]
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal := normQ_mul_M_pow_mem_modulus
  -- The kernels: `k₀`, `k₁` with their constants, and `θ w` as a linear map on polynomials.
  let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
    c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v)
      w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' 𝔪 Ψ 1 (1, 1) h
  let θ (w : Gf D.E D.CarrierIndex) : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ]
    ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
      (addedDatum ϑ j u)
  have hy : star (scale • leftSideSeries (bases := bases) ϑ j (u, i) h) =
      (D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w ↦
          stdClassSum (stdLevel D.E (Fin D.m)) fun v ↦
          star ((k₀ v w * conj k₁) • c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows (bases := bases) i))) :=
    h_expand c₀ c₁ c₂ H u i ϑ h
  rw [hy]
  refine ⟨fun p _ _ hp ↦ ?_, fun hQ_empty φ ↦ ?_⟩
  · -- Integrality of each term of the double class sum.
    refine weylGauge_stdClassSum_stdClassSum_le_one h fun w v ↦ ?_
    -- The vector is a complex conjugate, so its factors are read at the place ι = `ιₚ ∘ conj`.
    let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
    have int₀ : ‖ι (k₀ v w)‖ ≤ 1 :=
      let _ : PadicPlace p := ⟨ι⟩
      norm_mul_modKernelStdSpace_twistedChiMPow_le_one K₀ v w
    have int₁ : ‖ιₚ k₁‖ ≤ 1 := norm_mul_modKernelStdSpace_one_le_one K₁ hb' h𝔪 hΨ hp h
    have gauge₂ : weylGauge (untwistedDescentPair j).colsPlus 0 h
        (star (c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows (bases := bases) i)))) ≤ 1 := by
      refine weylGauge_modKernelBilin_stackedDetProdCoords_le_one (bases := bases) (h_bases := h_bases) j i _ c₂ H
        (fun g' hg' h' hh' Y hY l ↦ ?_) w h
      let _ : PadicPlace p := ⟨ι⟩
      exact K₂.norm_le_one hb hb h𝔪 (addedDatum_mem_integralAway j u · ϑ.normQ)
        (isHomogeneous_iff_aeval_smul_X.2 (h_denom i Y l).aeval_smul_X) hp hg' hh'
        ((h_denom i Y l).mem_range _ hY)
    rw [star_smul, weylGauge_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans gauge₂
    simpa [ι] using (mul_le_of_le_one_left (norm_nonneg _) int₀).trans int₁
  · -- Size. With σ = φ ∘ conj, bound the σ-conjugates of the three kernels.
    let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    have h_level : ϑ.normQ = 1 := by simp [hQ_empty]
    rw [h_level, one_mul] at h𝔪
    obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
    have size₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ‖σ (k₀ v w)‖ ≤ rexp D.x₁ := by
      simpa [k₀] using K₀.norm_map_le hm h_carrier (Nat.zero_le _) (twistedChiMPow_hasWeight ϑ j)
        .one
        (𝔪 := unitModulus D.E) (Ψ := 1) (A := 1) (B := 1) Submodule.mem_top (by simp)
        (isHomogeneous_one _ _) σ (by simp) v w
    have size₁ : ‖σ (conj k₁)‖ ≤ rexp D.x₁ := by
      simpa [k₁] using K₁.norm_map_le hj h_first (Nat.zero_le _) .one hb' h𝔪 (Ψ := Ψ) (A := 1)
        (B := 1) (by simp [Ψ, apply_ite, ite_apply, Pi.single_apply]) (isHomogeneous_one _ _)
        (starRingAut.trans σ) (by simp) 1 h
    -- N bounds the datum `addedDatum`, and B the vector H·`stackedDetProdCoords` at small points.
    let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
    let B : ℝ := √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))
    -- By duality it is enough to bound the kernel at every Q that is small at the small points.
    refine weylNormSq_stdClassSum_stdClassSum_le rfl hn hn_le_M H_pos H_le φ fun w v ↦
      sqrt_weylNormSq_comp_le_of_eval_le σ ((k₀ v w * conj k₁) • c₂ • θ w)
        (S := {z | ∀ x, ‖σ (z x)‖ ≤ D.M ^ 4})
        (fun l ↦ isHomogeneous_iff_aeval_smul_X.2 (h_denom i (D.shortRows (bases := bases) i) l).aeval_smul_X)
        (fun z hz ↦ sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le j i
          (D.shortRows (bases := bases) i) h_detCount H σ (fun τ x y ↦
            ((h_bases i.1).2 (.comp σ (Φ τ)) y x).trans (by simpa using D.le_of_hasLogBound)) hz)
        fun Q hQ_hom hQ_le ↦ ?_
    have size₂ : ‖σ (c₂ * θ w Q)‖ ≤ rexp D.x₁ * N * B :=
      K₂.norm_map_le h_added h_first hn_le_M hb hb h𝔪 (norm_map_addedDatum_le j u) hQ_hom σ hQ_le
        _ h
    simpa [mul_assoc] using norm_mul_le_of_le (norm_mul_le_of_le (size₀ v w) size₁) size₂

end New.Data

end
