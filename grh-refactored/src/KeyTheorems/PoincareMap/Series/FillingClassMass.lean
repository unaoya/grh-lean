module

public import KeyTheorems.PoincareMap.SiegelWeil.Mass
public import KeyTheorems.PoincareMap.Terms.Contributing.ReducedGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# The class count at the filling level

## Relation to the literature

Source: variant of known. The free-level class count uses the mass formula and the splitting of
the level index through the lattice stabiliser.
-/

open MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Fintype Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)

/-- For the preimage of the principal level, the class count is the product of the reduced group
order, the index of the preimage of the lattice stabiliser and the mass of the standard lattice. -/
lemma card_classes_eq_reducedImage_mul_relIndex_mul_mass
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin) :
    (Fintype.card S.Classes : ℝ) =
      Nat.card (S.reducedImage besselH) *
        (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k := by
  have h_card : (Fintype.card S.Classes : ℝ) =
      S.sourceLevel.relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k := by
    rw [card_eq_nat_card, Classes, card_classes_eq_classSum S.classAut_eq_bot,
      classSum_one_of_le IsLevel.le]
    exact congrArg (fun a : ℝ ↦ (S.sourceLevel.relIndex (stdLevel E 𝔰.κ) : ℝ) * a)
      (classSum_stdRatPoints_eq_mass (E := E) (κ := 𝔰.κ))
  have h_image :
      S.sourceLevel.relIndex (S.latticeStabilizer.comap S.inclHFin) =
        Nat.card (S.reducedImage besselH) := by
    rw [h_source]
    exact S.relIndex_comap_principalLevel
  rw [h_card, ← relIndex_mul_relIndex _ _ _
    (h_source.trans_le (comap_mono (map_subtype_le _)))
    (fun x hx ↦ (S.inclHFin_mem_latticeStabilizer_iff.1 hx).1), h_image, Nat.cast_mul]

/-- Express the main second moment using the class count at the filling level. -/
lemma mainSecondMoment_eq_of_sourceLevel
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin) :
    S.mainSecondMoment =
      (Nat.card (S.reducedImage besselH) *
          (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k *
        Fintype.card S.BesselCoord) ^ 2 / (S.besselDegree * mass E 𝔰.r) := by
  rw [mainSecondMoment, sourceDim, Nat.cast_mul,
    S.card_classes_eq_reducedImage_mul_relIndex_mul_mass h_source]

/-- The ratio of the main and identity second moments, expressed through the index of the
preimage of the lattice stabiliser and the size of the reduced unipotent group. -/
lemma mainSecondMoment_div_identitySecondMoment_eq_of_sourceLevel
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin) :
    S.mainSecondMoment / S.identitySecondMoment =
      Fintype.card S.BesselCoord *
          (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k /
        (S.besselDegree * mass E 𝔰.r * S.unipotentOrder) := by
  have h_image : (Nat.card (S.reducedImage besselH) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_dim : (S.sourceDim : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos (card_pos (α := S.Classes)) (card_pos (α := S.BesselCoord))).ne'
  calc
    _ = S.sourceDim / (Nat.card (S.reducedImage besselS) * (S.besselDegree * mass E 𝔰.r)) := by
      rw [mainSecondMoment, identitySecondMoment]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul,
        S.card_classes_eq_reducedImage_mul_relIndex_mul_mass h_source]
      field_simp

end PoincareMap.BesselSeriesData

end
