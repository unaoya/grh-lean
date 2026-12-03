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

namespace New.Seesaw
end New.Seesaw

@[expose] public section

noncomputable section

section TopStage

open New Seesaw Space Fintype Matrix Grading MeasureTheory

namespace New.Seesaw
open AutomorphicForm.Seesaw ThetaLift.Seesaw Weil.Seesaw

open NumberField

/-- If `c` times a restricted algebraic form has the values obtained by the branching matrix,
the block period is the Petersson product with the restricted form times the branching
coefficient, the Weyl dimension, and `c`. -/
lemma integral_algFormCoeff_blockEmb_eq_mul_inner
    {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {s : ι → ℤˣ} {V : Space E ι s} [hV : V.IsStd]
    {κ₀ κ : InfinitePlace E → ℕ → ℕ} {e₀ e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → ι → ℤ} (hw : IsHCParam κ₀ e₀ l)
    {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = Sum.elim s 1)
    {A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm X κ e)
    (x : V.Form (FormKernel.ofWeight V κ₀ e₀ hw)) (res : AlgForm ι κ₀ e₀) (c : ℂ)
    (h_res : ∀ g : Gf E ι,
      c • res.val g = A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2) :
    ∫ g : UnitaryGroups.G E s, star (x.val g) * algFormCoeff 1 t ψ (UnitaryGroups.G.blockEmb hσ (g, 1))
        ∂V.quotMeasure =
      (blockPeriodCoefficient (σ := σ) e₀ e (by simp) A t (highestVector κ₀ l) *
        card (WeylIndex ι κ₀) * c) * inner ℂ x ((toAlgForm V hw).symm res) := by
  induction hV
  let xAlg := (toAlgForm (stdSpace E ι) hw) x
  let L := fun g ↦ gramForm (xAlg.val g)
  let v := highestVector κ₀ l
  have h_conj (a : GInf E (1 : ι → ℤˣ)) (g : Gf E ι) :
      star (x.val (a, g)) = L g (conjWeylRep κ₀ e₀ a v) := by
    rw [← star_ofAlgForm rfl, ofAlgForm_toAlgForm]
  have h_index : stdLevelIndex (stdLevel E ι) = 1 := by simp
  have h_left := integral_algFormCoeff_blockEmb_std hσ hA t v ψ (star x.val) 1 L
    (stdLevel E ι) x.2.conj.toIsAutomorphic h_conj
  rw [h_index, Nat.cast_one, div_one] at h_left
  have h_right : inner ℂ x ((toAlgForm (stdSpace E ι) hw).symm res) =
      (card (WeylIndex ι κ₀) : ℂ)⁻¹ *
        classIntegral stdRatPoints (stdLevel E ι) (fun g ↦ L g (res.val g)) := by
    refine (integral_mul_eq_classIntegral hw (stdLevel E ι) x.2.conj.toIsAutomorphic L
      h_conj).trans ?_
    simp
  have h_avg : classIntegral stdRatPoints (stdLevel E ι) (fun g ↦
      L g (A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2)) =
      c * classIntegral stdRatPoints (stdLevel E ι) (fun g ↦ L g (res.val g)) := by
    rw [← classIntegral_const_mul]
    congr with g
    rw [← h_res g, map_smul, smul_eq_mul]
  let C := blockPeriodCoefficient e₀ e hσ A t v
  let dim : ℂ := card (WeylIndex ι κ₀)
  let avg := classIntegral stdRatPoints (stdLevel E ι) (fun g ↦ L g (res.val g))
  have h_card : dim ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  simp only [Pi.star_apply] at h_left
  calc
    _ = C * classIntegral stdRatPoints (stdLevel E ι) (fun g ↦
        L g (A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2)) := h_left
    _ = C * (c * avg) := congrArg (C * ·) h_avg
    _ = (C * dim * c) * (dim⁻¹ * avg) := by field_simp
    _ = _ := congrArg ((C * dim * c) * ·) h_right.symm

end New.Seesaw

namespace New.Data
variable {P : Parameters} {D : Data P} {M : ℕ}

/-- The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain
on `Y_m`: it is `D.restrictToY`, read in automorphic forms. The index `m` is written as any number
`M` equal to it. -/
noncomputable def restrictToFormY (hM : D.m = M) : D.FormX M →ₗ[ℂ] D.FormY M := by
  subst hM
  exact (toAlgForm _ D.isHCParam_paramY).symm.toLinearMap ∘ₗ D.restrictToY

/-- The coefficient of the top restriction period, including the normalization of the Weyl
inner product and the branching power of the CM generator. -/
noncomputable def topRestrictionCoefficient (hM : D.m = M) :
    ((WeylIndex (D.X M) D.columnCount → ℂ) →ₗ[ℂ] ℂ) → ℂ :=
  hM ▸ fun t ↦
    blockPeriodCoefficient (D.lastEntry D.m) (D.lastEntry D.m)
      (σ := D.lastIndexEquiv.sumCongr (.refl Unit)) (by simp) (D.branching.map (↑)) t
      (highestVector D.columnsY (D.paramY D.m)) *
      card (WeylIndex (D.Y D.m) D.columnsY) *
      ∏ τ, NumberFields.Φ τ (star ↑D.piN) ^ D.branchExponent τ

/-- Let `M = m`, the number of lifts. For a linear form `t` on the values of forms on `X_m`,
let `C` be `topRestrictionCoefficient hM t`. Let `x` be a form on `Y_m`, `ψ` one on `X_m` and `F` a function
on `G_m = U(Y_m)`, whose signs at infinity are `D.signsY M`. The last grading `D.lastGrading hM`
identifies `Y_m` with the standard definite space on `D.InitIndex M`, the `n_m - 1` basis indices of
`X_m` other than the last, and `inclX` is the resulting map of unitary groups. Suppose that at the
image of `k` under `inclX` the value of `F` is the coefficient `t (ψ (diag (k, 1)))`. Then the
integral of `F` times the conjugate of `x` over `[G_m]` is `C` times `⟨x, res ψ⟩`, where `res` is
`restrictToFormY`. -/
lemma integral_eq_mul_inner_restrictToFormY (hM : D.m = M)
    (t : (WeylIndex (D.X M) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∀ (x : D.FormY M) {ψ : D.FormX M} {F : UnitaryGroups.G D.E (D.signsY M) → ℂ}
      (_hF : ∀ k : UnitaryGroups.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
        algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm
          (k, 1))),
      ∫ g : UnitaryGroups.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
        topRestrictionCoefficient hM t * inner ℂ x (restrictToFormY hM ψ) := by
  subst hM
  have hs : D.signsY D.m = 1 := D.isStd_spaceY_last.signs_eq_one
  have hw : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := D.isHCParam_paramY
  let σ := D.lastIndexEquiv.sumCongr (.refl Unit)
  let c : ℂ := ∏ τ, NumberFields.Φ τ (star ↑D.piN) ^ D.branchExponent τ
  have hσ : (1 : D.X D.m → ℤˣ) ∘ σ = Sum.elim (D.signsY D.m) 1 := by simp [hs]
  intro x ψ F hF
  -- `Y_m` is standard and its last grading has no isotropic vectors split off: so `hF` describes
  -- `F` at every point, after relabelling along `D.lastIndexEquiv`, and the Bessel subgroup is the
  -- whole group.
  have hF' (g : UnitaryGroups.G D.E (D.signsY D.m)) : F g = algFormCoeff 1 t ψ (UnitaryGroups.G.blockEmb hσ (g, 1)) := by
    convert hF (.reindex D.lastIndexEquiv (by rw [hs]; rfl) g)
    · -- `inclX` of the relabelled point is `g`: they have the same matrix in rational coordinates.
      apply (D.spaceY _).isEmbedding_ratCoordMatrix.2
      -- '↓' rewrites `ratCoordMatrix` of `inclX` before its arguments are unfolded.
      simp [← ext_iff, lastGrading, ↓ratCoordMatrix_inclX, ratCoordMatrix_eq, IsStd.point_eq_one]
    · exact UnitaryGroups.G.ext_adeleMatrix (by simp [← ext_iff, UnitaryGroups.G.blockEmb, σ])
  have hΓ : (lastGrading rfl).ratBessel = (D.spaceY D.m).Γ :=
    inf_eq_left.2 fun g _ ↦ by simp [mem_besselGroup_iff, lastGrading]
  have hc : c ≠ 0 := by simp [c, Finset.prod_ne_zero_iff, zpow_ne_zero]
  have h_scale : (∏ τ : NumberField.InfinitePlace D.E,
      NumberFields.Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) = c⁻¹ := by
    simp [c, _root_.zpow_neg, Finset.prod_inv_distrib]
  have h_res (g : Gf D.E (D.Y D.m)) :
      c • (D.restrictToY ψ).val g =
        (D.branching.map (↑)) *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2 := by
    change c • ((∏ τ : NumberField.InfinitePlace D.E,
      NumberFields.Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) •
        (D.branching.map (↑)) *ᵥ ψ.val (D.borderU g)) = _
    rw [h_scale, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rfl
  rw [hΓ]
  simp_rw [Pi.mul_apply, Pi.star_apply, hF', mul_comm (algFormCoeff 1 t ψ _)]
  exact integral_algFormCoeff_blockEmb_eq_mul_inner hw hσ D.isBranchingMap_branching.spans t ψ x
    (D.restrictToY ψ) c h_res

end New.Data

end TopStage

end
