module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingMapBounds
public import New.LowerBound.ComparisonOperators.GluedFalseLiftPeriods

/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in
`New.LowerBound.ComparisonOperators.OperatorHeight`.

In the code `φ″` is `firstFactor`, `𝖥` is `traceDatumCarrierPeriod`, and `glue_ϑ` is
`glue j ϑ L` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `(FirstFactorIndex D.RowIndex D.m j)` indexes the basis of `V″`, `Exchange.SecondFactorIndex` that of `V°`, and
  `Exchange.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `p` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (FirstFactorIndex)

noncomputable section

namespace ThetaLift.Rows

open LinearMap MeasureTheory

/-- A period map into tuples is injective when the component integrals detect
nonzero forms. Testing against a tuple supported at one component recovers
its integral from the inner product.
Formerly `New.Rows.periodLift_injective` used the standard periods and kernel. -/
theorem injective_of_inner_eq_sum_kernelClassPairing
    {X I J V S : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [StarAddMonoid V]
    [AddCommGroup S] [Module ℂ S]
    (period : S →ₗ[ℂ] PiLp 2 (fun _ : I × J ↦ V))
    (μ : Measure X) (value : S → X → ℂ) (trace : I → X → ℂ)
    (kernel : X → J → V →ₗ[ℂ] ℂ) (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (h_pairing : ∀ (y : S) (ζ : PiLp 2 (fun _ : I × J ↦ V)),
      inner ℂ ζ (period y) = ∑ i, a i * ∫ x, value y x * trace i x *
        kernelClassPairing kernel (fun j ↦ ζ (i, j)) x ∂μ)
    (h_detect : ∀ y, (∀ i (ζ : J → V), ∫ x, value y x * trace i x *
      kernelClassPairing kernel ζ x ∂μ = 0) → y = 0) :
    Function.Injective period := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ h_detect y fun i ζ ↦ ?_
  let η : PiLp 2 (fun _ : I × J ↦ V) := .toLp 2 (Function.uncurry (Pi.single i ζ))
  have hη (k : I) (j : J) : η (k, j) = if k = i then ζ j else 0 := by
    simp [η, Pi.single_apply, ite_apply]
  have h_test := h_pairing y η
  rw [hy, inner_zero_right, Fintype.sum_eq_single i fun k hk ↦ by
    have h_zero : (fun j ↦ η (k, j)) = 0 := by
      funext j
      simp [hη, hk]
    simp [h_zero, kernelClassPairing_zero]] at h_test
  simpa [hη, ha] using h_test.symm

end ThetaLift.Rows

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : (ClassField.Twist D.E (D.M * D.N)))
variable (L : GluingLattices j)
variable (hL : ∀ s, (splittingV j 1).IsGlued s (L s))

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-- The number `c°_i = M ^ l₁ c_𝗀 #J̄¹ c″` of the choice `i`, with `c_𝗀` the scalar of the lattice,
`J̄¹` the group `congruenceGroup` and `c″ = leftSideSeriesScale j`. It does not depend on the twist. -/
def glueFactor (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) : ℂ :=
  D.M ^ (splittingV j 1).denominatorExponent * (glueLattice j 1 L i).weilScalar *
    Nat.card (splittingV j 1).congruenceGroup * leftSideSeriesScale j

variable (bases : (Exchange.ShortRowBases D.m D.piM))
variable {c : (ClassField.Twist D.E (D.M * D.N)) → ℂ}
  (h_series : ∀ (ϑ : (ClassField.Twist D.E (D.M * D.N))) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : G D.E (D.signsW j)),
    c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g)

include hL h_series in
/-- Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ`
with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by
`c ϑ`, the scalar that carries the dependence of the first-factor theta series on the
twist `ϑ`. The result is the sum over the choices `i` of the number `glueFactor j L i` times the
integral over `U(W_j)` modulo rational points of `y`, the function `traceDatumCarrierPeriod j i` and the pairing of
the copy `i` of `ζ` with the theta kernel of `W_j, V°`. -/
lemma twistFactor_mul_inner_adjoint_glue (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    c ϑ * inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y)) =
      ∑ i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)), glueFactor j L i *
        ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * traceDatumCarrierPeriod (bases := bases) j i g *
          kernelClassPairing (secondFactorThetaKernel j) (fun c : (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM) ↦ ζ (i, c)) g
            ∂(D.spaceW j).quotMeasure := by
  classical
  let O := D.descentPair ϑ j
  let z : O.FormW D.paramW := y.val.val
  have h_lift : D.goodLift ϑ j y = O.thetaLift (D.fitsParams_descentPair ϑ j) z :=
    LinearMap.congr_fun (dite_eq_left j.property) y.val
  have h_glued (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
      (D.untwistedModulus 2)) : (splittingV j ϑ).IsGlued i.1 (glueLattice j ϑ L i) := by
    have h := hL i.1
    exact { h with }
  rw [h_lift]
  have h_tamePart : O.tamePart = D.liftTamePart ϑ j := by
    simp only [O, Data.descentPair, Data.liftTamePart]
  have h_first := firstFactorChar_hasWeight (D := D) ϑ j
  rw [← h_tamePart] at h_first
  have h_y_rapid : (z : G D.E O.signs → ℂ) ∈ O.W.RapidAutomorphicForm :=
    (goodForm_mem_rapidOfLevel (a := D.piM) y dvd_rfl).1
  have h_pairing (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
      (D.untwistedModulus 2)) (g : G D.E (D.signsW j)) :
      c ϑ * kernelClassSum O (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
        ((splittingV j ϑ).stackOverGenScalar i.1) (splittingV j ϑ).fixedEmb
        (fun h ↦ star (firstFactor (bases := bases) j ϑ i h)) g =
        leftSideSeriesScale j * traceDatumCarrierPeriod (bases := bases) j i g := by
    let N := FirstFactorIndex D.RowIndex D.m j
    let R := O.chosenModulusSq.ResidueRing
    let X : Matrix (Exchange.CarrierIndex D.m) N R := i.1
    let w := (splittingV j ϑ).stackOverGenScalar X
    let e := (splittingV j ϑ).fixedEmb
    let b := Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j
    have h_rows : Matrix.fromCols 1 0 * w = i.matrix := by
      calc
        _ = (1 : Matrix (Exchange.CarrierIndex D.m) _ R) * X := by
          simpa only [w, DividedSplitting.stackOverGenScalar, Matrix.zero_mul, add_zero]
            using! Matrix.fromCols_mul_fromRows
              (1 : Matrix (Exchange.CarrierIndex D.m) _ R) 0 X (O.genResidue • (1 : Matrix N N R))
        _ = i.matrix := Matrix.one_mul X
    have h_trace := h_series ϑ i g
    rw [thirdExchangeLeftSide_eq_kernelClassSum (bases := bases) ϑ j h_rows] at h_trace
    have h_scaled {v : Gf D.E N → WeylIndex N O.colsPlus → ℂ}
        (hv : c ϑ * kernelClassSum O b w e v g = traceDatumCarrierPeriod (bases := bases) j i g) :
        c ϑ * kernelClassSum O b w e (fun h ↦ star (star (leftSideSeriesScale j • v h))) g =
          leftSideSeriesScale j * traceDatumCarrierPeriod (bases := bases) j i g := by
      simp only [star_star]
      calc
        _ = c ϑ * (leftSideSeriesScale j * kernelClassSum O b w e v g) :=
          congrArg (c ϑ * ·) (kernelClassSum_smul (O := O) b w e (leftSideSeriesScale j) v g)
        _ = leftSideSeriesScale j * (c ϑ * kernelClassSum O b w e v g) :=
          mul_left_comm _ _ _
        _ = _ := congrArg (leftSideSeriesScale j * ·) hv
    simpa only [firstFactor] using! h_scaled h_trace
  have h_integral := (splittingV j ϑ).mul_inner_adjoint_scaledSumOfClassMaps_thetaLift_of_kernelClassSum_eq
    ((D.M : ℝ) ^ (splittingV j 1).denominatorExponent)
    (fun i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
      (D.untwistedModulus 2) ↦ i.1)
    (glueLattice j ϑ L) (fun i ↦ (h_glued i).toHasBlockNormalisation)
    (b' := upsilonU1 ^ (D.m / 2 - j : ℤ))
    (Exchange.firstFactorChar_mul_upsilonU1_zpow_eq_rankTwist (D.liftChar ϑ j) j
      D.k_pos (by rw [Fintype.card_sum (α := D.RowIndex), Fintype.card_fin, D.card_rowIndex])
      D.r_add_one D.m_even)
    h_first (hasWeight_upsilonU1_zpow _) (fun _ _ ↦ rfl)
    (fun c : Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM ↦ c.out)
    (firstFactor (bases := bases) j ϑ) ζ (D.fitsParams_descentPair ϑ j) z
    ((splittingV j ϑ).apply_mul_liftMod_congruenceGroup (l := D.paramW) y.val)
    h_y_rapid (c ϑ) (leftSideSeriesScale j) (traceDatumCarrierPeriod (bases := bases) j)
    h_pairing
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast, mul_assoc] at h_integral
  simp only [glue, glueFactor, kernelClassPairing_apply, secondFactorThetaKernel_apply, mul_assoc]
  convert h_integral using 1 <;> rfl

/-- The map `Θ°` from the good forms on `W_j` to tuples of forms on `V°` whose copy `i` is
`c°_i ∫ y (g) 𝖥_i (g) θ° (g, ·) dg` (`inner_periodLift`). It is defined as `c′_1 glue_1* Θ_{j,1}`,
the left side of the seesaw identity at the trivial twist, with the third exchange coefficient
`c₁` supplied. -/
def periodLift (c₁ : ℂ) : D.GoodForm (D.spaceW j) →ₗ[ℂ] FormTuple j :=
  c₁ • (glue (bases := bases) j 1 L).adjoint ∘ₗ D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j

include hL h_series in
/-- The product of `Θ° y` with a tuple `ζ` is the sum over the choices `i` of `c°_i` times the
integral of `y 𝖥_i` against the pairing of `θ° (g, ·)` with the copy `i` of `ζ`. -/
lemma inner_periodLift (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    inner ℂ ζ (periodLift (bases := bases) j L (c 1) y) = ∑ i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)), glueFactor j L i *
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * traceDatumCarrierPeriod (bases := bases) j i g *
        kernelClassPairing (secondFactorThetaKernel j) (fun c : (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM) ↦ ζ (i, c)) g
          ∂(D.spaceW j).quotMeasure := by
  simpa [periodLift] using twistFactor_mul_inner_adjoint_glue (bases := bases) j 1 L hL h_series y ζ

include hL h_series in
/-- The seesaw identity `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`: the number `c ϑ` times the
composite of the lift `goodLift` with the adjoint of the gluing map `glue` is the map
`periodLift`, which does not depend on the twist. -/
theorem twistFactor_smul_adjoint_glue_comp :
    c ϑ • (glue (bases := bases) j ϑ L).adjoint ∘ₗ D.goodLift ϑ j = periodLift (bases := bases) j L (c 1) := by
  refine ext fun y ↦ ext_inner_left ℂ fun ζ ↦ ?_
  simpa [inner_periodLift (bases := bases) j L hL h_series, inner_smul_right] using
    twistFactor_mul_inner_adjoint_glue (bases := bases) j ϑ L hL h_series y ζ

include hL h_series in
/-- For a good form `y` on `W_j`, the glued form `glue j ϑ L (periodLift j L (c 1) y)` is orthogonal to the
false lifts at every split place off the level: the forms in the image of `e₀` that are killed by
the Hecke polynomial operator and are orthogonal to the lifts. -/
theorem isOrthogonalToFalseLifts_glue_periodLift (y : D.GoodForm (D.spaceW j)) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (glue (bases := bases) j ϑ L (periodLift (bases := bases) j L (c 1) y)) := by
  classical
  intro w hw hS Ξ hΞ
  obtain ⟨⟨hΞ_range, hΞ_ker⟩, hΞ_orth⟩ := hΞ
  have h_gap : 2 * card D.RowIndex + 2 * card (FirstFactorIndex D.RowIndex D.m j) + 3 < card
    (D.RowIndex ⊕ Fin D.t) := by
    rw [D.card_rowIndex_sum_fin, D.card_rowIndex, Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
    have h_column := (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
    have h_row := D.r_add_one
    have h_target := D.t_eq_five_mul_r
    omega
  have h_second : card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ D.t :=
    Exchange.card_secondFactorIndex_le D.card_rowIndex.le (by
      rw [D.card_rowIndex, D.t_eq_five_mul_r]
      omega)
  have h_rank : Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ 4 * D.n D.m := by
    have h_upper := (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m)
    have h_target := D.t_eq_five_mul_r
    omega
  have h_size : (2 * Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)) ^ 2 <
      D.levelPrime 0 :=
    (by gcongr : _ ≤ (2 * (4 * D.n D.m)) ^ 2).trans_lt D.nat_lt_of_hasLogBound
  let O := D.descentPair ϑ j
  let : Module.Finite ℂ (O.PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (signedSpace D.E (D.signsW j))))
  have h_lift : D.singleLift ϑ j = O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  have h_image (y : O.PrincipalFormW D.paramW) :
      O.groupAlgAction D.e₀ (O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) y) ∈
        (D.goodLift ϑ j).range := by
    rw [← h_lift]
    exact ⟨⟨_, _, rfl⟩, (D.singleLift ϑ j).map_asAlgebraHom_apply_of_intertwines
      (D.principalRep (D.spaceW j)) O.formAction (D.singleLift_principalRep ϑ) D.e₀ y⟩
  have h_order (i : O.ChosenIndex) : O.tamePart (O.chosenPlace i) ^ P.q₂ D.towerExp = 1 := by
    have h_mem : D.piM ∈ ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i).asIdeal := by
      obtain ⟨k, w, hw, -⟩ := i
      exact hw
    have h_tame : ϑ.tamePart ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i) = 1 :=
      ϑ.tamePart_eq_one _ fun hw ↦ by
        obtain ⟨-, h_off, -⟩ :=
          ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ.toTameChar D.piM D.piM_mul_star (.inl hw)
        exact h_off h_mem
    exact FinPlace.residueCharOnDivisors_zpow_mul_pow_eq_one j h_tame
  have h_kernel (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
      (D.untwistedModulus 2)) (g : G D.E (D.signsW j)) :
      kernelClassPairing (secondFactorThetaKernel j)
        (fun c : Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM ↦
          (glue (bases := bases) j ϑ L).adjoint Ξ (i, c)) g = 0 := by
    simp only [kernelClassPairing_apply, secondFactorThetaKernel_apply]
    have h_adjoint := (splittingV j ϑ).sum_modKernelStdSpace_adjoint_eq_zero_of_allowedPolynomials
      (D.fitsParams_descentPair ϑ j)
      (ThetaLift.liftTamePart_ne_one_of_mem_Q D.chiMLocal ϑ j D.piM D.piM_mul_star
        (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw))
      D.goodTupleFamilies h_order
      (fun c hc i ↦ (FiniteGL.mem_goodTuples.1 ((D.mem_goodTupleFamilies.1 hc) i.1)).1 i.2)
      hΞ_range h_image hΞ_orth hΞ_ker h_gap
      D.ideal_untwistedModulus_eq_span
      (fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩) Subtype.val_injective (D.card_chosenPlace 0)
      (fun w ↦ D.q_eq_levelPrime w.property.right) h_size
      (principalLevel_le_levelOf_of_dvd (fun ⟨_, _, hw, _⟩ ↦ hw) ⟨_, sq _⟩)
      (fun i' : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
        (D.untwistedModulus 2) ↦ gluingLevel j ϑ i'.1)
      ((D.M : ℝ) ^ (splittingV j ϑ).denominatorExponent) (glueLattice j ϑ L)
      (firstFactor (bases := bases) j ϑ) i (upsilonU1 ^ (D.m / 2 - j : ℤ))
      (Pi.single (inclMatrix _ inl) 1) g
    simp only [Complex.ofReal_pow, Complex.ofReal_natCast] at h_adjoint
    simp only [glue]
    convert h_adjoint using 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rfl
  rw [← adjoint_inner_left, inner_periodLift (bases := bases) j L hL h_series]
  simp [h_kernel]

/-! ## Standard data -/

include hL h_series in
/-- The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. -/
theorem periodLift_injective : Function.Injective (periodLift (bases := bases) j L (c 1)) := by
  let : StarAddMonoid (WeylValueSpace
      (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (untwistedDescentPair j).colsMinus) :=
    inferInstanceAs (StarAddMonoid (WeylIndex
      (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (untwistedDescentPair j).colsMinus → ℂ))
  exact ThetaLift.Rows.injective_of_inner_eq_sum_kernelClassPairing
    (periodLift (bases := bases) j L (c 1)) (D.spaceW j).quotMeasure
    (fun y g ↦ (y : G D.E (D.signsW j) → ℂ) g)
    (traceDatumCarrierPeriod (bases := bases) j) (secondFactorThetaKernel j) (glueFactor j L)
    (fun i ↦ by simp [glueFactor, DividedLattice.weilScalar, NeZero.ne, leftSideSeriesScale_ne_zero])
    (inner_periodLift (bases := bases) j L hL h_series)
    (eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing (bases := bases))

end New.Rows

end
