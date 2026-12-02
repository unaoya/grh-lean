module

public import New.GoodTwists.LiftRepresentations.RowsFromEigensystems

/-!
# Main summands of rank-one lifts
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- A descent pair `O` consists of the data of a theta lift from a hermitian space `W` to one of
rank `#n`: a finite set of level places, a character of `U(1)` with its weight and tame part, and
the weight of the forms. Here `W` has rank one (index type `Unit`), and `O.ChosenIndex` indexes the
chosen places of `O`. The label of each chosen place, a polynomial over its residue field, is taken
to be `X - 1`. Then the trivial `ℓ`-adic representation of rank one satisfies `IsRepOfType`: it is
conjugate self-dual with the parameter `1`, meets the local conditions of `IsConjSelfDualOfLevel` at
all finite places (the level is `∅`) with the single jump `0` at each embedding of `E` in `ℂ`, and
inertia at each chosen place acts through the root of the label. -/
lemma New.Selmer.isRepOfType_one {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {n : Type} [Fintype n] [DecidableEq n] (ramifiedPlaces : Set (FinPlace E))
    (O : DescentPair E Unit n) :
    IsRepOfType ramifiedPlaces O (Fintype.card Unit) (fun _ : E →+* ℂ ↦ {0})
      (fun _ : O.ChosenIndex ↦ Polynomial.X - 1) ∅ (1 : GalRep ℓ E Unit) := by
  -- the local clauses are those of the trivial character
  have h_loc (A : ClosurePlace) : IsFiniteTypeAt (1 : GalRep ℓ E Unit) A ∧
      HasJumpsAt (1 : GalRep ℓ E Unit) A (fun _ : E →+* ℂ ↦ {0}) ∧
      ∀ s : Gal(Ω/E), PolyKillsAt (1 : GalRep ℓ E Unit) A s (Polynomial.X - 1) := by
    simpa using
      localConditions_char_of_finite_image_inertia (E := E) (A := A) (μ := 1) (m := Unit)
        continuous_one (by simp)
  have h_kills A := (h_loc A).2.2
  refine
    { continuous := continuous_one
      nondeg := by simp +contextual [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff]
      trace_conj := by simp
      local_conditions v _ A _ :=
        ⟨(h_loc A).1, (h_loc A).2.1, fun _ ↦ isGoodAt_iff.2 ⟨(h_loc A).1, fun s _ ↦ h_kills A s⟩⟩
      labelled i A s a _ := ?_ }
  -- the only root of the label `X - 1` is `1`
  rw [← C_1, aroots_X_sub_C]
  simpa using h_kills A s

/-- The representation for a main pair is the rank-one twist of the trivial representation. -/
noncomputable def New.Selmer.mainPairSummandRep {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}) :
    GalRep ℓ D.E Unit :=
  mainSummandRep ι (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1

/-- A critical pair `(ν, z)` is a main pair for an index `1 ≤ j ≤ m` if `m < z ≤ r`, the tame part
of `ν` is `D.chiMLocal ^ j`, and the weight `-c` of `ν` has `w + r - t ≤ c ≤ w` at each infinite
place, for `w = D.liftWeight j`. Here `m` is the number of lifts, `r = D.r`, `t = D.t`, and
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places. The
data `lValueData` describe the theta lift of `ν`, untwisted, from `U(1)` to `U(2 z)`. Then there is
an `ℓ`-adic representation `T` of rank one that is a main summand (`IsMainSummand`) for this lift
and the constant system `1` of Hecke eigenvalues: `T` satisfies `IsMainSummandLike`, and for every
twist of the lift the Galois representations attached to lifted eigenforms have, up to
normalisation, the trace of the twisted `T` plus a string of characters. -/
lemma New.Selmer.mainPairSummandRep_spec {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {ι : PadicIso ℓ} (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}) :
    AdmissibleMainSummand (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1
      (mainPairSummandRep ι p) := by
  obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := p
  -- the main summand comes from the trivial representation, whose only jump is `0`
  refine mainSummandRep_spec ι (isLiftSetting_mainPair 1 hq) 1 (fun _ ↦ {0}) 1
    (isRepOfType_one (placesAboveM D) _) (by simp) ?_
  -- the shifted jump is that of `isMainSummandWeights_mainPair`
  obtain ⟨h_card, hz_large⟩ : Fintype.card (RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
    hq.hasLiftRank
  have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  have h_shift : ((1 : ℕ) - (2 * q.z - 1 : ℕ) : ℤ) / 2 = 1 - q.z := by omega
  have h_jump (s c z : ℤ) : 0 - (1 - z - s * -c) = z - 1 - s * c := by ring
  simpa only [DescentPair.rankDiff, Fintype.card_unit, h_card, h_weight, h_shift,
    Multiset.map_singleton, h_jump] using isMainSummandWeights_mainPair hq
