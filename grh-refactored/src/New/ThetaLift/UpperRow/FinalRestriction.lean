module

public import New.AutomorphicForm.Spaces.Forms
public import New.ThetaLift.UpperRow.ColumnLiftData
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import Representations.UnitaryGroups.Weil.Periods.Grading

/-!
# Restriction at the end of the columns of lifts

The restriction to the last definite space is expressed by a block period.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

section TopStage

open New Space Fintype Matrix Grading MeasureTheory

open AutomorphicForm.Seesaw ThetaLift.Seesaw Weil.Seesaw

namespace UnitaryGroups.Grading

open Space Fintype Matrix MeasureTheory NumberField

variable {E U ι : Type} [Field E] [CMType E] [Fintype U] [DecidableEq U]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} {V : Space E ι s} [V.IsStd]

/-- For a grading with empty string, the restriction period on the Bessel quotient is the
block period for the same space. The reindexing of the definite block comes from the grading. -/
theorem integral_algFormCoeff_inclX_eq_mul_inner
    {N : E} (Y : Grading V N U 0)
    {κ₀ κ : InfinitePlace E → ℕ → ℕ} {e₀ e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → ι → ℤ} (hw : IsHCParam κ₀ e₀ l)
    (t : (WeylIndex (U ⊕ Unit) κ → ℂ) →ₗ[ℂ] ℂ)
    (x : V.Form (FormKernel.ofWeight V κ₀ e₀ hw))
    {ψ : AlgForm (U ⊕ Unit) κ e} {res : AlgForm ι κ₀ e₀}
    {F : UnitaryGroups.G E s → ℂ} {A : Matrix (WeylIndex ι κ₀) (WeylIndex (U ⊕ Unit) κ) ℂ}
    {π : E} (hπ : π ≠ 0) (exponent : InfinitePlace E → ℤ) :
    let basis := (Equiv.sumEmpty U (Fin 0)).symm.trans Y.indexEquiv
    let σ := basis.symm.sumCongr (.refl Unit)
    let c : ℂ := ∏ τ, NumberFields.Φ τ (star π) ^ exponent τ
    ∀ (hσ : (1 : (U ⊕ Unit) → ℤˣ) ∘ σ = Sum.elim s 1),
    SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A →
    (∀ k : UnitaryGroups.G E (1 : U → ℤˣ), F (Y.inclX k) =
      algFormCoeff 1 t ψ (.blockEmb (e := .refl (U ⊕ Unit)) Sum.elim_one_one.symm (k, 1))) →
    (∀ g : Gf E ι, res.val g = (∏ τ, NumberFields.Φ τ (star π) ^ (-exponent τ)) •
      (A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2)) →
    ∫ g : UnitaryGroups.G E s, (F * star x.val) g ∂Y.ratBessel.quotMeasure =
      (blockPeriodCoefficient (σ := σ) e₀ e (by simp) A t (highestVector κ₀ l) *
        card (WeylIndex ι κ₀) * c) * inner ℂ x ((toAlgForm V hw).symm res) := by
  intro basis σ c hσ hA hF h_res
  have hs : s = 1 := IsStd.signs_eq_one V
  have hF' (g : UnitaryGroups.G E s) : F g =
      algFormCoeff 1 t ψ (UnitaryGroups.G.blockEmb hσ (g, 1)) := by
    convert hF (.reindex basis.symm (by rw [hs]; rfl) g)
    · apply V.isEmbedding_ratCoordMatrix.2
      apply Matrix.ext
      intro i j
      obtain ⟨i | i, rfl⟩ := Y.indexEquiv.surjective i
      · obtain ⟨j | j, rfl⟩ := Y.indexEquiv.surjective j
        · simp [basis, gradedBlocks, ↓ratCoordMatrix_inclX, ratCoordMatrix_eq, IsStd.point_eq_one]
        · exact Fin.elim0 j
      · exact Fin.elim0 i
    · exact UnitaryGroups.G.ext_adeleMatrix (by simp [← ext_iff, UnitaryGroups.G.blockEmb, σ])
  have h_noString (i : ι) : (Y.indexEquiv.symm i).isRight = false := by
    cases Y.indexEquiv.symm i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have hΓ : Y.ratBessel = V.Γ :=
    inf_eq_left.2 fun g _ ↦ by simp [mem_besselGroup_iff, h_noString]
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦ zpow_ne_zero _ (by simpa using hπ)
  have h_scale : (∏ τ : InfinitePlace E, NumberFields.Φ τ (star π) ^ (-exponent τ)) = c⁻¹ := by
    simp [c, _root_.zpow_neg, Finset.prod_inv_distrib]
  have h_scaled (g : Gf E ι) : c • res.val g =
      A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2 := by
    rw [h_res, h_scale, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hΓ]
  simp_rw [Pi.mul_apply, Pi.star_apply, hF', mul_comm (algFormCoeff 1 t ψ _)]
  exact integral_algFormCoeff_blockEmb_eq_mul_inner hw hσ hA t ψ x res c h_scaled

end UnitaryGroups.Grading

namespace New.Data
variable {P : Parameters} {D : Data P} {M : ℕ}

/-- The restriction from the algebraic forms on `X_m` to the forms of the lower chain on `Y_m`
is `D.restrictToY` read in automorphic forms. Here `M` is any index equal to `m`. -/
noncomputable def restrictToFormY (hM : D.m = M) :
    AlgForm (D.X M)
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry M) →ₗ[ℂ]
      (D.spaceY M).Form (FormKernel.ofHC (D.paramY M) (D.signsY M)) := by
  subst hM
  exact (toAlgForm _ D.isHCParam_paramY).symm.toLinearMap ∘ₗ D.restrictToY

/-- The coefficient of the top restriction period, including the normalization of the Weyl
inner product and the branching power of the CM generator. -/
noncomputable def topRestrictionCoefficient (hM : D.m = M) :
    ((WeylIndex (D.X M) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) → ℂ :=
  hM ▸ fun t ↦
    blockPeriodCoefficient (D.lastEntry D.m) (D.lastEntry D.m)
      (σ := D.lastIndexEquiv.sumCongr (.refl Unit)) (by simp) (D.branching.map (↑)) t
      (highestVector (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.paramY D.m)) *
      card (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap))) *
      ∏ τ, NumberFields.Φ τ (star ↑D.piN) ^
        (branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ))

/-! ## Standard data -/

/-- Let `M = m`, the number of lifts. For a linear form `t` on the values of forms on `X_m`,
let `C` be `topRestrictionCoefficient hM t`. Let `x` be a form on `Y_m`, `ψ` one on `X_m` and `F` a function
on `G_m = U(Y_m)`, whose signs at infinity are `D.signsY M`. The last grading `D.lastGrading hM`
identifies `Y_m` with the standard definite space on `D.InitIndex M`, the `n_m - 1` basis indices of
`X_m` other than the last, and `inclX` is the resulting map of unitary groups. Suppose that at the
image of `k` under `inclX` the value of `F` is the coefficient `t (ψ (diag (k, 1)))`. Then the
integral of `F` times the conjugate of `x` over `[G_m]` is `C` times `⟨x, res ψ⟩`, where `res` is
`restrictToFormY`. -/
lemma integral_eq_mul_inner_restrictToFormY (hM : D.m = M)
    (t : (WeylIndex (D.X M) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) :
    ∀ (x : (D.spaceY M).Form (FormKernel.ofHC (D.paramY M) (D.signsY M)))
      {ψ : AlgForm (D.X M)
        (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry M)}
      {F : UnitaryGroups.G D.E (D.signsY M) → ℂ}
      (_hF : ∀ k : UnitaryGroups.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
        algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm
          (k, 1))),
      ∫ g : UnitaryGroups.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
        topRestrictionCoefficient hM t * inner ℂ x (restrictToFormY hM ψ) := by
  subst hM
  intro x ψ F hF
  have h_basis :
      (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).symm.trans (D.lastGrading rfl).indexEquiv =
        D.lastIndexEquiv.symm := by simp [lastGrading, ← Equiv.trans_assoc]
  have h_piN : D.piN ≠ 0 := left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _))
  let κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
  let kept := keptColumnsAt D.k D.t D.halfGap
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ +
        keptColumnsAt D.k D.t D.halfGap (Fintype.card (RowStageIndex (D.n 0) D.t D.m D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  have h_branch := SchurModule.branchingMatrix_spec
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt κ kept) D.k (D.lastEntry D.m) (D.lastEntry D.m)
    (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
  have h_period := (D.lastGrading rfl).integral_algFormCoeff_inclX_eq_mul_inner D.isHCParam_paramY t x
    (ψ := ψ) (res := D.restrictToY ψ) (A := D.branching.map (↑)) (π := (D.piN : D.E))
    (by simpa using h_piN) (fun τ ↦ branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ))
    (by simp [D.isStd_spaceY_last.signs_eq_one])
    (by simpa only [h_basis, Equiv.symm_symm, branching] using h_branch.2.2)
    hF (fun g ↦ by simp only [h_basis, Equiv.symm_symm]; rfl)
  simpa only [h_basis, Equiv.symm_symm, topRestrictionCoefficient, restrictToFormY,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h_period

end New.Data

end TopStage

end
