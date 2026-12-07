module

public import KeyTheorems.PoincareMap.Series.FillingLevelIndex
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ClassFrameMass
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ScaledSiegelConst
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent

/-! # Bounds for the scaled Siegel constant at split squarefree level -/

open CyclotomicTower MatrixAlgebra NumberFields

@[expose] public section

namespace PoincareMap.BesselSeriesData

open AutomorphicForm.Seesaw Finset NumberField Real

/-- The split squarefree level gives the bound for `S.scaledSiegelConst` in terms of
`(1 + S.b⁻¹ ^ 9) * S.mainSecondMoment` and the frame normalization. -/
lemma scaledSiegelConst_le_of_splitSquarefree
    {P : Parameters} {s : ℕ} {𝔰 : Shape} (S : BesselSeriesData (P.E s) 𝔰)
    {Q : Finset (FinPlace (P.E s))}
    (hδ : S.deltaE = P.deltaE s)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_split : IsSplitSquarefree Q (S.N : P.E s) S.piN)
    (h_card : Q.card = Core.numInfPlaces (P.E s))
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ)
    (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    S.scaledSiegelConst ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree *
        𝔰.openCellConst ^ Core.numInfPlaces (P.E s) / volÔ (P.E s) ^ 𝔰.n *
        (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2 := by
  have h_bound := S.card_mul_card_classes_mul_prod_le hδ h_source
    (S.relIndex_latticeStabilizer_of_splitSquarefree h_split h_card) h_places h_rank h_budget
  let scale : ℝ := S.besselDegree * 𝔰.openCellConst ^ Core.numInfPlaces (P.E s) /
    volÔ (P.E s) ^ 𝔰.n * (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2
  have h_vol : (0 : ℝ) < volÔ (P.E s) := by
    rw [volÔ_eq]
    positivity [rootDiscr_pos (P.E s)]
  have h_scale : 0 ≤ scale := by
    dsimp [scale]
    positivity [S.besselDegree_pos, 𝔰.openCellConst_pos]
  rw [S.scaledSiegelConst_eq_mul_prod_frameMass hδ]
  exact (mul_le_mul_of_nonneg_right h_bound h_scale).trans_eq (by dsimp [scale]; ring)

end PoincareMap.BesselSeriesData
