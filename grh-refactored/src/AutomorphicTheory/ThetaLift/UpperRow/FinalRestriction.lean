module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import Representations.UnitaryGroups.Weil.Periods.Grading

/-! # Periods at the final restriction of a lift chain -/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

open AutomorphicForm.Seesaw Fintype Matrix MeasureTheory

namespace AutomorphicForm.Seesaw

open NumberField

/-- The restriction period coefficient is the block period coefficient times the Weyl dimension
and the scale: `blockPeriodCoefficient e₀ e hσ A t v * card (WeylIndex ι κ₀) * scale`. -/
noncomputable def scaledBlockPeriodCoefficient
    {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    {κ₀ κ : InfinitePlace E → ℕ → ℕ} {σ : ι ⊕ Unit ≃ X}
    (e₀ e : InfinitePlace E → ℤ)
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (v : WeylIndex ι κ₀ → ℂ) (scale : ℂ) : ℂ :=
  blockPeriodCoefficient e₀ e hσ A t v * card (WeylIndex ι κ₀) * scale

end AutomorphicForm.Seesaw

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
    {π : E} (hπ : π ≠ 0) (exponent : InfinitePlace E → ℤ)
    (hσ : (1 : (U ⊕ Unit) → ℤˣ) ∘
      ((Equiv.sumEmpty U (Fin 0)).symm.trans Y.indexEquiv).symm.sumCongr (.refl Unit) = Sum.elim s 1)
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦
      ((Equiv.sumEmpty U (Fin 0)).symm.trans Y.indexEquiv).symm.sumCongr (.refl Unit)) e₀ e A)
    (hF : ∀ k : UnitaryGroups.G E (1 : U → ℤˣ), F (Y.inclX k) =
      algFormCoeff 1 t ψ (.blockEmb (e := .refl (U ⊕ Unit)) Sum.elim_one_one.symm (k, 1)))
    (h_res : ∀ g : Gf E ι, res.val g =
      (∏ τ, NumberFields.Φ τ (star π) ^ (-exponent τ)) •
        (A *ᵥ ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2)) :
    ∫ g : UnitaryGroups.G E s, (F * star x.val) g ∂Y.ratBessel.quotMeasure =
      scaledBlockPeriodCoefficient
        (σ := ((Equiv.sumEmpty U (Fin 0)).symm.trans Y.indexEquiv).symm.sumCongr (.refl Unit))
        e₀ e (by simp)
        A t (highestVector κ₀ l) (∏ τ, NumberFields.Φ τ (star π) ^ exponent τ) *
        inner ℂ x ((toAlgForm V hw).symm res) := by
  let basis := (Equiv.sumEmpty U (Fin 0)).symm.trans Y.indexEquiv
  let c : ℂ := ∏ τ, NumberFields.Φ τ (star π) ^ exponent τ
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
    · exact UnitaryGroups.G.ext_adeleMatrix
        (by simp [← ext_iff, UnitaryGroups.G.blockEmb, basis])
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

end
