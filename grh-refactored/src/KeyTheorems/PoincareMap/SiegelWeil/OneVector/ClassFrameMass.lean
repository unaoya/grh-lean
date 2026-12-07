module

public import KeyTheorems.PoincareMap.Series.FillingClassMass
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.FrameMass
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Bounds for the class count weighted by the local frame masses
-/

open Analysis CyclotomicTower MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Finset Real PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {P : Parameters} {s : ℕ} {𝔰 : Shape} (S : BesselSeriesData (P.E s) 𝔰)

/-- For the filling data `S`, let `H̄` be the reduced image of `besselH`, `d_v`
and `deg_v` the dimension and the degree of the Bessel system at `v`, `fr_v` the frame mass, `sph_k`
the mass of the sphere in rank `k`, `mass_l` the mass `UnitaryGroups.mass` in rank `l` and
`c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`. Then `|H̄| ^ 2 mass_k ∏ sph_k c_v` is at most
`(1 + b⁻⁹)` times the main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `n_X` is the
number of classes, `k`, `r` are the ranks of `X₀`, `Y₀`, and `b = S.b` is the weight at the
`b`-places. -/
theorem card_sq_mul_mass_mul_prod_le
    (hδ : S.deltaE = P.deltaE s)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_index : ((S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel (P.E s) 𝔰.κ) : ℝ) =
      (S.N ^ 𝔰.k - 1 : ℝ) ^ Core.numInfPlaces (P.E s))
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ) (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) + 2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤
      2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    Nat.card (S.reducedImage besselH) ^ 2 * mass (P.E s) 𝔰.k *
        ∏ v : P.Φ s, unitSphereMass S.deltaE 𝔰.k v * (frameMass S.deltaE S.N 𝔰.k 𝔰.r v * S.N ^ 𝔰.k *
          Fintype.card (S.besselSystem v).Index ^ 2 /
            (unitSphereMass S.deltaE 𝔰.k v * (S.besselSystem v).deg)) ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment := by
  have h_frame := S.prod_frameMass_mul_le hδ h_places h_rank h_budget
  have h_second := S.mainSecondMoment_eq_of_sourceLevel h_source
  rw [h_index] at h_second
  -- The left side is the left side of `prod_frameMass_mul_le` times the number `multiplier`.
  let multiplier : ℝ := S.mainSecondMoment / ((S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) * mass (P.E s) 𝔰.k)
  have N_pos : (0 : ℝ) < S.N := mod_cast S.N_prime.pos
  have deg_pos : 0 < S.besselDegree := S.besselDegree_pos
  have mass_k_pos : 0 < mass (P.E s) 𝔰.k := mass_pos (P.E s) 𝔰.k
  have mass_r_pos : 0 < mass (P.E s) 𝔰.r := mass_pos (P.E s) 𝔰.r
  have pred_pos : (0 : ℝ) < S.N ^ 𝔰.k - 1 :=
    natCast_pow_sub_one_pos_of_two_le S.N_prime.two_le (by omega)
  have multiplier_nonneg : 0 ≤ multiplier := by
    simp only [multiplier, h_second]
    positivity
  rw [S.prod_unitSphereMass_mul_div_eq]
  calc
    _ = (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) * mass (P.E s) 𝔰.r * (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ^ (2 * (Core.numInfPlaces (P.E s))) *
        multiplier := by
      simp only [multiplier, h_second, div_pow, mul_comm 2 (Core.numInfPlaces (P.E s)), pow_mul]
      field_simp
    _ ≤ (1 + S.b⁻¹ ^ 9) * ((S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) * mass (P.E s) 𝔰.k) * multiplier :=
      mul_le_mul_of_nonneg_right h_frame multiplier_nonneg
    _ = (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment := by
      simp only [multiplier]
      field_simp

/-- For the filling data `S`, let `H̄` be the reduced image of `besselH`, `n_X`
the number of classes, `d_v` and `deg_v` the dimension and the degree of the Bessel system at `v`
and `fr_v` the frame mass. Then `|H̄| n_X ∏ fr_v d_v ^ 2 / deg_v` is at most `(1 + b⁻⁹)` times the
main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `mass_r` is the mass `UnitaryGroups.mass` in the
rank `r` of `Y₀`, and `b = S.b` is the weight at the `b`-places. -/
theorem card_mul_card_classes_mul_prod_le
    (hδ : S.deltaE = P.deltaE s)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_index : ((S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel (P.E s) 𝔰.κ) : ℝ) =
      (S.N ^ 𝔰.k - 1 : ℝ) ^ Core.numInfPlaces (P.E s))
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ) (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) + 2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤
      2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    Nat.card (S.reducedImage besselH) * Fintype.card S.Classes *
        ∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v * Fintype.card (S.besselSystem v).Index ^ 2 /
          (S.besselSystem v).deg ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment := by
  -- With `n_X = |H̄| (N ^ k - 1) ^ f mass_k` the left side is at most the left side of
  -- `card_sq_mul_mass_mul_prod_le`, which has `N ^ k` in place of `N ^ k - 1`.
  let H : ℝ := Nat.card (S.reducedImage besselH)
  let Q : ℝ := (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) * Fintype.card S.BesselCoord ^ 2 /
    S.besselDegree
  have frame_pos : 0 < ∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v := prod_pos fun v _ ↦ frameMass_pos (δ := S.deltaE) S.deltaE_ne_zero S.N_prime.pos 𝔰.k 𝔰.r v
  have deg_pos : 0 < S.besselDegree := S.besselDegree_pos
  have mass_k_pos : 0 < mass (P.E s) 𝔰.k := mass_pos (P.E s) 𝔰.k
  have pred_pos : (0 : ℝ) < S.N ^ 𝔰.k - 1 :=
    natCast_pow_sub_one_pos_of_two_le S.N_prime.two_le (by omega)
  have h_classes := S.card_classes_eq_reducedImage_mul_relIndex_mul_mass h_source
  rw [h_index] at h_classes
  rw [S.prod_frameMass_mul_div_eq, h_classes]
  calc
    _ = H ^ 2 * mass (P.E s) 𝔰.k * ((S.N ^ 𝔰.k - 1) ^ (Core.numInfPlaces (P.E s)) * Q) := by ring
    _ ≤ H ^ 2 * mass (P.E s) 𝔰.k * ((S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) * Q) := by
      gcongr
      linarith
    _ ≤ (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment := by
      rw [← S.prod_unitSphereMass_mul_div_eq]
      exact S.card_sq_mul_mass_mul_prod_le hδ h_source h_index h_places h_rank h_budget

end PoincareMap.BesselSeriesData
