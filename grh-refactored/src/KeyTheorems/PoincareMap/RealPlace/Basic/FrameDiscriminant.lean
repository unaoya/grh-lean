module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic

/-!
# Invariance of the frame discriminant

The frame discriminant is unchanged under left and right multiplication by the unipotent group
`besselU`.

## Relation to the literature

Source: new. Invariance of the frame discriminant under the Bessel unipotent group, shown for this
proof.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap

open Matrix

variable {𝔰 : Shape}

/-- For `u` and `u'` in the unipotent group `besselU`, the quantity `PoincareMap.frameDisc N`, that is
`|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `D_l`, of the frame Gram matrix is the same for
`u⁻¹ γ u'` as for `γ`. -/
lemma BesselSeriesData.frameDisc_frameGram_inv_mul_mul_of_mem_besselU {F : Type} [CommRing F] [StarRing F]
    {T : 𝔰.Form F} {γ u u' : T.G} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (N : F) :
    frameDisc N (T.frameGram (u⁻¹ * γ * u').val) = frameDisc N (T.frameGram γ) := by
  -- The determinant is the last of the leading minors.
  have h_det : det (T.frameGram (u⁻¹ * γ * u').val) = det (T.frameGram γ) :=
    Filling.leadingMinor_frameGram_besselU_mul hu hu' ⊤
  simp only [frameDisc, h_det, Filling.leadingMinor_frameGram_besselU_mul hu hu']

end PoincareMap
