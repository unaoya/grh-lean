module

public import New.AutomorphicForm.Spaces.Forms
public import New.ThetaLift.UpperRow.ColumnLiftData
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import Lib.Adelic.AutomorphicForms.BlockPeriods
public import Lib.Weil.Periods.Grading

/-!
# Restriction at the end of the columns of lifts

The restriction to the last definite space is expressed by a block period.
-/

@[expose] public section

noncomputable section

section TopStage

open New Seesaw Space Fintype Matrix Grading MeasureTheory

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
      ∏ τ, New.Φ τ (star ↑D.piN) ^ D.branchExponent τ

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
    ∀ (x : D.FormY M) {ψ : D.FormX M} {F : New.G D.E (D.signsY M) → ℂ}
      (_hF : ∀ k : New.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
        algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm
          (k, 1))),
      ∫ g : New.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
        topRestrictionCoefficient hM t * inner ℂ x (restrictToFormY hM ψ) := by
  subst hM
  have hs : D.signsY D.m = 1 := D.isStd_spaceY_last.signs_eq_one
  have hw : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := D.isHCParam_paramY
  -- The integral over `[G_m]` of an automorphic function made from the highest vector against the
  -- matrix coefficient `h ↦ t (ψ (diag (h, 1)))` is `C` times a mean over the finite points.
  let v := highestVector D.columnsY (D.paramY D.m)
  let σ := D.lastIndexEquiv.sumCongr (.refl Unit)
  let C := blockPeriodCoefficient (D.lastEntry D.m) (D.lastEntry D.m)
    (σ := σ) (by simp) (D.branching.map (↑)) t v
  let c : ℂ := ∏ τ, New.Φ τ (star ↑D.piN) ^ D.branchExponent τ
  intro x ψ F hF
  change _ = (C * card (WeylIndex (D.Y D.m) D.columnsY) * c) * _
  -- `x̄` is the pairing of its algebraic form `xAlg` with the translates of the highest vector.
  let xAlg : AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) := toAlgForm _ hw x
  have h_conj (a : GInf D.E (D.signsY D.m)) (g : Gf D.E (D.Y D.m)) : star (x.1 (a, g)) =
      gramForm (xAlg.1 g) (conjWeylRep D.columnsY (D.lastEntry D.m) a
        (highestVector D.columnsY (D.paramY D.m))) := by
    rw [← star_ofAlgForm hs, ofAlgForm_toAlgForm]
  -- `avg` is the common mean over the finite points of both sides.
  let avg : ℂ := classIntegral stdRatPoints (stdLevel D.E (D.Y D.m)) fun h ↦
    gramForm (xAlg.1 h) (D.branching.map (↑) *ᵥ ψ.1 (D.borderU h))
  -- `Y_m` is standard and its last grading has no isotropic vectors split off: so `hF` describes
  -- `F` at every point, after relabelling along `D.lastIndexEquiv`, and the Bessel subgroup is the
  -- whole group.
  have hF' (g : New.G D.E (D.signsY D.m)) : F g = algFormCoeff 1 t ψ (New.G.blockEmb (s₂ := 1)
      (e := D.lastIndexEquiv.sumCongr (.refl Unit)) (by simp [hs]) (g, 1)) := by
    convert hF (.reindex D.lastIndexEquiv (by rw [hs]; rfl) g)
    · -- `inclX` of the relabelled point is `g`: they have the same matrix in rational coordinates.
      apply (D.spaceY _).isEmbedding_ratCoordMatrix.2
      -- '↓' rewrites `ratCoordMatrix` of `inclX` before its arguments are unfolded.
      simp [← ext_iff, lastGrading, ↓ratCoordMatrix_inclX, ratCoordMatrix_eq, IsStd.point_eq_one]
    · exact New.G.ext_adeleMatrix (by simp [← ext_iff, New.G.blockEmb])
  have hΓ : (lastGrading rfl).ratBessel = (D.spaceY D.m).Γ :=
    inf_eq_left.2 fun g _ ↦ by simp [mem_besselGroup_iff, lastGrading]
  have h_left : ∫ g, F g * star (x.1 g) ∂(D.spaceY D.m).quotMeasure = C * avg := by
    let L := fun g ↦ gramForm (xAlg.1 g)
    have h_period {s : D.Y D.m → ℤˣ} {V : Space D.E (D.Y D.m) s} (hV : V.IsStd)
        (hσ : (1 : D.X D.m → ℤˣ) ∘ σ = Sum.elim s 1) (f : New.G D.E s → ℂ)
        (hf : V.IsAutomorphic f)
        (h_ev : ∀ a g, f (a, g) = L g (conjWeylRep D.columnsY (D.lastEntry D.m) a v)) :
        ∫ g, f g * algFormCoeff 1 t ψ (New.G.blockEmb hσ (g, 1, 1)) ∂V.quotMeasure = C * avg := by
      induction hV
      refine (integral_algFormCoeff_blockEmb_std hσ D.isBranchingMap_branching.spans t v ψ f 1 L
        (stdLevel D.E (D.Y D.m)) hf h_ev).trans ?_
      have h_index : stdLevelIndex (stdLevel D.E (D.Y D.m)) = 1 := by simp
      rw [h_index, Nat.cast_one, div_one]
      rfl
    simp_rw [mul_comm (F _), hF']
    exact h_period D.isStd_spaceY_last (by simp [hs]) _ x.2.conj.toIsAutomorphic h_conj
  -- The inner product is the mean divided by the dimension, and `D.restrictToY` is the branching
  -- map divided by `c`.
  have h_right : inner ℂ x (restrictToFormY rfl ψ) =
      (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ)⁻¹ * (c⁻¹ * avg) := by
    refine (integral_mul_eq_classIntegral hw (stdLevel D.E (D.Y D.m)) x.2.conj.toIsAutomorphic _
      h_conj).trans ?_
    simp [restrictToY, c, avg]
  rw [hΓ, h_right]
  simp only [Pi.mul_apply, Pi.star_apply, h_left]
  have hc : c ≠ 0 := by simp [c, Finset.prod_ne_zero_iff, zpow_ne_zero]
  have h_card : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  field_simp

end New.Data

end TopStage

end
