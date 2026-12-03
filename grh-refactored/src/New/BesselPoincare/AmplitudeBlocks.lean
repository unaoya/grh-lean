module

public import New.BesselPoincare.Map
public import KeyTheorems.PoincareMap.AmplitudeBlocks.Moments

/-!
# Amplitude blocks of the normalized Poincaré map

The normalized map uses the coordinates on the source and the covolume of
the unipotent quotient. Its matrix coefficients give the amplitude blocks
for the residue group indexed by prime and then by place.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New.Data

open Module Submodule Filling BesselSeriesData Fintype

variable {P : Parameters} (D : Data P)

/-- Identifies the residue group grouped by primes with the group indexed by all chosen places. -/
def residueGLMulEquivChosenGL : D.filling.ResidueGL ≃* D.chosenGL :=
  { (Equiv.piCurry _).symm with
    map_mul' := fun _ _ ↦ rfl }

/-- Evaluating the reindexed residue element at `⟨i, w⟩` gives its component `s i w`. -/
lemma residueGLMulEquivChosenGL_apply (s : D.filling.ResidueGL) (i : Fin 2) (w : D.ChosenPlace i) :
    D.residueGLMulEquivChosenGL s ⟨i, w⟩ = s i w := rfl

/-- The action of the finite group `Ḡ` on the forms of principal level, with the chosen places
sorted by the level prime below them. -/
noncomputable def levelRepresentation :
    Representation ℂ D.filling.ResidueGL (D.PrincipalForm (D.spaceY 0)) :=
  .comp (D.principalRep (D.spaceY 0)) D.residueGLMulEquivChosenGL.toMonoidHom

/-- The representation `D.levelRepresentation` sends an element `s` of `D.filling.ResidueGL`, the
finite group with the chosen places sorted by the level prime below them, to the action under
`D.principalRep (D.spaceY 0)` of its uncurried form `Sigma.uncurry s`. -/
lemma levelRepresentation_apply (s : D.filling.ResidueGL) :
    D.levelRepresentation s = D.principalRep (D.spaceY 0) (Sigma.uncurry s) :=
  rfl

/-- The representation `D.levelRepresentation` is unitary. -/
lemma inner_levelRepresentation (s : D.filling.ResidueGL) (x y : D.PrincipalForm (D.spaceY 0)) :
    inner ℂ (D.levelRepresentation s x) (D.levelRepresentation s y) = inner ℂ x y :=
  Space.inner_formRep ..

/-- The factor `(vol J · ν) ^ (-1/2)` that makes the Poincaré map almost an isometry. Here `J` is
the principal level and `ν` the covolume of its unipotent points. -/
noncomputable def poincareScale : ℝ :=
  √(MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier * D.filling.unipotentCovolume)⁻¹

/-- The scale of the Poincaré map is positive, as the principal level has positive volume. -/
lemma poincareScale_pos : 0 < D.poincareScale :=
  Real.sqrt_pos.2 (inv_pos.2
    (mul_pos (measureReal_pos_of_isLevel (K := D.chosenLevel)) D.filling.unipotentCovolume_pos))

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.PrincipalForm (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

/-- **Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map.
Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at
the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates
`i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The
sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`,
where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the
infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function
`W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same
for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent
group. -/
theorem hasAmplitudeBlocks_scaledPoincare :
    D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare := by
  have h_series :
      D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap = D.filling_fits.poincareMap := by
    rw [D.poincare_eq_poincareMap_comp]
    exact LinearMap.ext fun φ ↦
      congrArg D.filling_fits.poincareMap (D.sourceFormCoords.apply_symm_apply φ)
  rw [scaledPoincare, h_series]
  exact hasAmplitudeBlocks_smul_of_inner_eq (measureReal_pos_of_isLevel (K := D.chosenLevel))
    fun _ ⟨c, i⟩ ⟨c', i'⟩ ↦ D.filling_fits.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := D.chosenPlace) _)

end New.Data
