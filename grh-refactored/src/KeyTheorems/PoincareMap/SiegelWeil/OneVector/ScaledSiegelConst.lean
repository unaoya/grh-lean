module

public import Foundations.Analysis.General.Analysis.IntervalSums
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.FrameMass
public import KeyTheorems.PoincareMap.Terms.Contributing.ReducedGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# The scaled Siegel constant in terms of local frame masses
-/

open CyclotomicTower MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Finset Real PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-- Express the scaled Siegel constant using the local frame masses and the unipotent
covolume of the filling data. -/
lemma scaledSiegelConst_eq_mul_prod_frameMass {P : Parameters} {s : ℕ} {𝔰 : Shape}
    (S : BesselSeriesData (P.E s) 𝔰) (hδ : S.deltaE = P.deltaE s) :
    S.scaledSiegelConst = Nat.card (S.reducedImage besselH) * Fintype.card S.Classes *
        (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v *
          Fintype.card (S.besselSystem v).Index ^ 2 / (S.besselSystem v).deg) *
      (S.besselDegree * 𝔰.openCellConst ^ Core.numInfPlaces (P.E s) / volÔ (P.E s) ^ 𝔰.n *
        (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2) := by
  have deg_pos : 0 < S.besselDegree := S.besselDegree_pos
  have cell_pos : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have vol_pos : (0 : ℝ) < volÔ (P.E s) := by
    rw [volÔ_eq]
    positivity [rootDiscr_pos (P.E s)]
  have N_pos : (0 : ℝ) < S.N := mod_cast S.N_prime.pos
  have h_covolume : S.unipotentCovolume * S.frameScaleProd =
      S.unipotentOrder / ((S.N : ℝ) ^ 𝔰.k) ^ Core.numInfPlaces (P.E s) /
        volÔ (P.E s) ^ (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) * √√|NumberField.discr (P.E s)| ^ 𝔰.ϱ := by
    have h_order : ((S.M : ℝ) ^ (2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) + 𝔰.ϱ)) ^
        Core.numInfPlaces (P.E s) = S.unipotentOrder := by
      rw [← pow_mul, unipotentOrder, Nat.cast_pow]
      ring_nf
    rw [unipotentCovolume, div_mul_cancel₀ _ S.frameScaleProd_pos.ne', sum_range_add_linear, div_pow]
    erw [h_order]
  have h_siegel : S.siegelConst = (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) *
      (𝔰.openCellConst ^ Core.numInfPlaces (P.E s) * (√√|NumberField.discr (P.E s)| ^ 𝔰.ϱ) ^ 2) /
        ((((S.N : ℝ) ^ 𝔰.k) ^ Core.numInfPlaces (P.E s)) ^ 2 *
          volÔ (P.E s) ^ (𝔰.ϱ + 1 + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)))) := by
    rw [S.prod_frameMass_mul_openCellConst_eq hδ, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  rw [S.prod_frameMass_mul_div_eq, scaledSiegelConst, card_reducedImage_besselS, h_siegel]
  simp only [h_covolume, Shape.n]
  push_cast
  field_simp
  ring

end PoincareMap.BesselSeriesData
