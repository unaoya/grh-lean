module

public import KeyTheorems.PoincareMap.Map
public import KeyTheorems.PoincareMap.AmplitudeBlocks.Moments

/-!
# Amplitude blocks of the normalized Poincaré map

The action on the principal-level forms is through integral lifts of the chosen-place residues.
Taking the Petersson product against the normalized Poincaré basis gives the amplitude blocks.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap.BesselSeriesData

open MeasureTheory

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- The filling data choose distinct places, none conjugate to another chosen place. -/
lemma isConjApart_chosenPlaces (S : BesselSeriesData E 𝔰) :
    IsConjApart (fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E)) where
  injective := S.chosenPlaces_injective
  star_ne i j h := S.star_notMem_chosenPlaces (j := j.1) i.2.2 (h.symm ▸ j.2.2)

/-- The residue group acts on the principal-level forms of the Hermitian space via the integral
lifts at the chosen places of the filling data. -/
noncomputable def principalLevelRepresentation (S : BesselSeriesData E 𝔰)
    (V : Space E 𝔰.BesselIndex ε) (l : NumberField.InfinitePlace E → HCParam ε) :
    Representation ℂ S.ResidueGL (levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel) := by
  let w (p : Σ i : Fin 2, S.chosenPlaces i) : FinPlace E := p.2.val
  let : IsConjApart w := S.isConjApart_chosenPlaces
  exact S.levelRepresentation (levelRep (w := w) (H := ⊥)
    (V.formRep (FormKernel.ofHC l ε)) 1 (MonoidHom.id _) (by simp))

namespace MatchesGradedSpace

variable [HasPrimitiveRoot5040 E] [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
  {S : BesselSeriesData E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
  [S.HasLevelAndSizeBounds]

/-- The Petersson products of the normalized Poincaré map are the full amplitude sums divided by
the unipotent covolume. -/
theorem hasAmplitudeBlocks_scaledPoincare
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    S.HasAmplitudeBlocks (S.principalLevelRepresentation V l) X.scaledPoincare := by
  let w (p : Σ i : Fin 2, S.chosenPlaces i) : FinPlace E := p.2.val
  let : IsConjApart w := S.isConjApart_chosenPlaces
  unfold scaledPoincare
  exact hasAmplitudeBlocks_smul_of_inner_eq
    (measureReal_pos_of_isLevel (K := levelOf w (n := 𝔰.BesselIndex) ⊥))
    fun s ⟨c, i⟩ ⟨c', i'⟩ ↦ X.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := w) (Sigma.uncurry s))

end MatchesGradedSpace

end PoincareMap.BesselSeriesData
