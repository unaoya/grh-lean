module

public import New.LowerBound.RegularFamily.ProjectionForLifts
public import New.LowerBound.RegularFamily.MainSummands
public import New.LowerBound.RegularFamily.Twisting.TwistingTheorem
public import New.ThetaLift.HeckeValues.CentralAction
public import New.LowerBound.RegularFamily.LocalExponents

/-!
# A good twist at one prime and one embedding

Use a single twist for the representations involved in the two projections
and in the inverse L-value ratios.
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- Let the projection to the space `Z` of lifts have denominator at most `exp β` per dimension of
`Z` and per unit of the rank `r` of the source (`DenominatorLe`). If `β ≤ β'`, then some operator
with determinant of norm at least `exp (-(dim Z · r · β'))` clears this denominator
(`New.Data.ClearsProjection`). -/
lemma New.Selmer.DenominatorLe.clearsProjection {P : Parameters} {D : Data P} {ℓ : ℕ}
    [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {ϑ : D.Twist} {j : ℕ} {β β' : ℝ}
    (h_denom : DenominatorLe ι (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range β) (hββ' : β ≤ β') :
    D.ClearsProjection ι ϑ j β' := by
  obtain ⟨Λ, h_det, h_int⟩ := h_denom
  refine ⟨Λ, ?_, fun y hy h_test ↦ (h_int y hy h_test).left⟩
  calc exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β')))
      ≤ exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (Fintype.card D.RowIndex * β))) := by
        rw [D.card_rowIndex]
        gcongr
    _ ≤ ‖ι Λ.det‖ := h_det

/-- At the specified prime and embedding there is an `m`-fold twist with prime-to-`ℓ` modulus,
the inverse-ratio bound, and the separate bounds for the projection and the main-pair pairing. -/
lemma New.Selmer.exists_mFoldTwist_hasDenominatorsLe {P : Parameters} (D : Data P) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) :
    ∃ τ : D.MFoldTwist, ℓ.Coprime τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (D.regularRatioLogBound ℓ)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe ι.ιℓ (τ.powTwist j) j
        (D.regularProjectionLogBound ℓ) (D.regularDenominatorBound ℓ) := by
  -- There are finitely many main summands: one for each `j` and each eigensystem of good forms on
  -- `W_m`, one for each main pair. The twisting theorem gives a twist for whose powers all of them
  -- have short Selmer groups, and these bound the denominators.
  let systems : Set (FinPlace D.E × ℕ → ℂ) :=
    {q | D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
  have : Finite systems := D.finite_setOf_inf_eigenPart_ne_bot _ _
  have h_summands (a : D.LiftIndex × systems) : ∃ T : GalRep ℓ D.E D.RowIndex,
      AdmissibleMainSummand (D.descentPair TameChar.one a.1) (fun w i ↦ a.2.val (w, i)) T :=
    exists_isMainSummand_descentPair ι a.2.prop a.1
  choose R hR using h_summands
  let R₁ := mainPairSummandRep (D := D) ι
  have hR₁ := mainPairSummandRep_spec (D := D) (ι := ι)
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_selmerLengthLe_inv_ratio_le D ι (R := R) (R₁ := R₁)
    (fun a ↦ ⟨_, (hR a).left⟩) fun b ↦ ⟨_, (hR₁ b).left⟩
  -- the powers of `τ`: auxiliary modulus, short Selmer groups for `R` and `R₁`, small ratios
  have h_aux j := (hτ j).1
  have h_selmer j := (hτ j).2.1
  have h_selmer₁ j := (hτ j).2.2.1
  have h_ratio j := (hτ j).2.2.2
  have h_coprime : ℓ.Coprime τ.normQ := by
    obtain ⟨h_auxiliary, -⟩ := h_aux ⟨1, le_rfl, D.nat_le_of_hasLogBound⟩
    exact (coprime_prod_q_of_isAuxiliary h_auxiliary).left
  have h_lifts (j : D.LiftIndex) : DenominatorLe ι.ιℓ (D.descentPair (τ.powTwist j) j) D.e₀
      (D.goodLift (τ.powTwist j) j).range (clearingBound D ℓ * log ℓ) :=
    denominatorLe_range_goodLift ι j (h_aux j) fun q hq ↦
      ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer j (j, ⟨q, hq⟩)⟩
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  refine ⟨τ, h_coprime, h_ratio, fun j ↦ ?_⟩
  refine ⟨?_, fun p hp Ξ Ξ' hΞ hΞ' ↦ ?_⟩
  · exact (h_lifts j).clearsProjection le_rfl
  · -- main pairs: the denominator for the line of `pairLift` bounds the inner product
    have h_line := denominatorLe_span_pairLift ι hp (h_aux j) (hR₁ ⟨(p, j), hp⟩)
      (h_selmer₁ j ⟨(p, j), hp⟩)
    rw [D.regularDenominatorBound_eq_add]
    exact h_line.norm_inner_starProjection_le _ h_free hΞ hΞ'
