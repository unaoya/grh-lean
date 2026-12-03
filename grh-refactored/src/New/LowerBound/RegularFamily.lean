module

public import New.LowerBound.RegularFamily.TwistAtOnePrime

/-!
# Families of good twists
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open ProductFormula

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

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
