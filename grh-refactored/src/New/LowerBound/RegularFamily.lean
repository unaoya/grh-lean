module

public import New.LowerBound.RegularFamily.TwistAtOnePrime

/-!
# Families of good twists
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- The primewise inverse-ratio estimates give a height using their sum and unit multiplier. -/
lemma New.Data.HasCoprimeModuliAndInverseRatioBounds.height_le {P : Parameters} {D : Data P}
    {θ : PrimePadicIso → D.MFoldTwist} (h : D.HasCoprimeModuliAndInverseRatioBounds θ D.regularRatioLogBound)
    (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe D.regularRatioLogSumBound
      (fun ι : PrimePadicIso ↦
        let ξ := ((θ ι).powTwist j).toTameChar
        (p.character.lValueNormRatio (ξ.toAutChar ^ (s : ℤ))
          {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z : ℂ)⁻¹) := by
  refine HeightLe.of_le D.sum_regularRatioLogBound_le fun ι ↦ ?_
  simpa only [Data.CriticalPair.ratio] using h.norm_inv_ratio_le ι j p s hp

/-- At every prime and embedding, the members of the family satisfy the specified
local allowances for inverse ratios, projections to all lifts and main-pair pairings. -/
lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist,
      D.HasPrimewiseTwistBounds θ D.regularRatioLogBound D.regularProjectionLogBound D.mainPairProjectionPairingLogBound := by
  have h_twist (ι : PrimePadicIso) :=
    letI : ThePrime ι.1 := ⟨⟩
    exists_mFoldTwist_hasDenominatorsLe D ⟨ι.2⟩
  choose θ h_coprime h_ratio h_denominators using h_twist
  exact ⟨θ,
    { coprime := h_coprime
      norm_inv_ratio_le := h_ratio
      hasDenominatorsLe j ι := h_denominators ι j }⟩
