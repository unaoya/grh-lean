module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.RegularFamily.DenominatorForLifts
public import KeyTheorems.GoodTwists.LiftRepresentations.RowsFromEigensystems
public import New.LowerBound.RegularFamily.LiftSettings
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.ThetaLift.SingleLifts.LiftHeckePolynomials
public import New.ThetaLift.PairLifts.AlgebraicPart

/-!
# Projection denominators for the good lifts

Apply the operator estimate to the full space of good lifts and to the line of
the lifted form of a main pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

namespace GoodTwists.Selmer

/-- The image of the lift on the range of a sum of allowed tuple idempotents
is spanned by lifts in a single label and eigensystem. Each nonzero
eigensystem in the source also occurs in the specified reference space. -/
theorem range_lift_le_span_hasLiftHeckePolynomial
    {F : Type} [Field F] [CMType F] [WeilData F] [EmbeddedNumberField F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (O : DescentPair F r n) [chosenDecEq : DecidableEq O.ChosenIndex]
    (lift : V →ₗ[ℂ] O.FormV) (ρ : Representation ℂ (O.ChosenGL r) V)
    (eigenPart : (FinPlace F × ℕ → ℂ) → Submodule ℂ V)
    (refGood : Submodule ℂ W) (refEigenPart : (FinPlace F × ℕ → ℂ) → Submodule ℂ W)
    (labels : Finset (∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]))
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (h_sum : ∑ c ∈ labels, tupleIdem r c = e₀)
    (h_equiv : ∀ g y, lift (ρ g y) = O.formAction g (lift y))
    (h_top : ⨆ q, eigenPart q = ⊤)
    (h_pres : ∀ q y, y ∈ eigenPart q → ∀ c ∈ labels, ρ.asAlgebraHom (tupleIdem r c) y ∈ eigenPart q)
    (h_ref : ∀ q, (ρ.asAlgebraHom e₀).range ⊓ eigenPart q ≠ ⊥ → refGood ⊓ refEigenPart q ≠ ⊥)
    (h_poly : ∀ q y, y ∈ eigenPart q → O.HasLiftHeckePolynomial (lift y) (fun w i ↦ q (w, i)))
    {level : LiftLevel F} {ranks : LiftRankBounds} {places : LevelPlaces F}
    {ω θ : (w : FinPlace F) → MulChar (ResField w) ℂ}
    (h_setting : ∀ c ∈ labels, level.IsLiftSetting ranks ω O c places θ) :
    (lift.domRestrict (ρ.asAlgebraHom e₀).range).range ≤ span ℂ
      {y ∈ (lift.domRestrict (ρ.asAlgebraHom e₀).range).range |
        (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c places θ ∧
          (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
        ∃ q, refGood ⊓ refEigenPart q ≠ ⊥ ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))} := by
  classical
  let term (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
      MonoidAlgebra ℂ (O.ChosenGL r) := tupleIdem r c
  have h_idem : OrthogonalIdempotents term := tupleIdem_orthogonal
  change (∑ c ∈ labels, term c) = e₀ at h_sum
  have h_mul c (hc : c ∈ labels) : e₀ * term c = term c := by
    rw [← h_sum, Finset.sum_mul]
    exact (Finset.sum_eq_single_of_mem c hc (fun d _ hd ↦ h_idem.ortho hd)).trans (h_idem.idem c)
  have h_range {U : Type} [AddCommGroup U] [Module ℂ U]
      (f : MonoidAlgebra ℂ (O.ChosenGL r) →ₐ[ℂ] Module.End ℂ U) c (hc : c ∈ labels) :
      (f (term c)).range ≤ (f e₀).range := by
    rw [← h_mul c hc, map_mul]
    exact LinearMap.range_comp_le_range _ _
  let good := (ρ.asAlgebraHom e₀).range
  let candidates : Set O.FormV :=
    {y ∈ (lift.domRestrict good).range |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c places θ ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
      ∃ q, refGood ⊓ refEigenPart q ≠ ⊥ ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))}
  change (lift.domRestrict good).range ≤ span ℂ candidates
  refine lift.range_domRestrict_sum_asAlgebraHom_le ρ O.formAction eigenPart labels term
    h_equiv h_top e₀ h_sum (N := span ℂ candidates) ?_ ?_
  · intro q y hy c hc
    exact ⟨h_range ρ.asAlgebraHom c hc ⟨y, rfl⟩, h_pres q y hy c hc⟩
  · intro q y hy c hc hy_c
    obtain rfl | h_ne := eq_or_ne y 0
    · simp
    have hq : good ⊓ eigenPart q ≠ ⊥ :=
      fun h_bot ↦ h_ne ((Submodule.mem_bot ℂ).1 (h_bot ▸ hy))
    have hy_range : lift y ∈ (lift.domRestrict good).range := ⟨⟨y, hy.1⟩, rfl⟩
    have hc_range : (typeProjection O c).range ≤ (O.groupAlgAction e₀).range :=
      h_range O.formAction.asAlgebraHom c hc
    have hy_candidates : lift y ∈ candidates :=
      ⟨hy_range, ⟨c, hy_c, h_setting c hc, hc_range⟩, q, h_ref q hq, h_poly q y hy.2⟩
    exact subset_span hy_candidates

end GoodTwists.Selmer

/-! ## Standard data -/

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- Multiplying a pair lift by the nonzero vacuum and derivative scales preserves its line. -/
lemma New.Selmer.span_normalizedPairLift_eq_span_pairLift {P : Parameters} {D : Data P}
    {pair : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (H : pair.HasLiftRank n) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :
    (ℂ ∙ CriticalPair.normalizedPairLift H ϑ) = ℂ ∙ (pair.lValueData H ϑ).pairLift := by
  rw [CriticalPair.normalizedPairLift]
  have h_generator : (D.piMBar : ℂ) ≠ 0 := by simp
  exact span_singleton_smul_eq
    (pair.liftNormalization_ne_zero (s := D.towerExp) h_generator (Fintype.card n)).isUnit _

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
open scoped Classical in
/-- **Splitting, pairs of rank `r`.** Let `ϑ` be a twist and `1 ≤ j ≤ m`. The map `D.goodLift ϑ j`
is the theta lift, for the data `D.descentPair ϑ j`, of the good forms on the rank `r` space
`W_j = D.spaceW j`; good forms have principal level at the chosen places and lie in the image of the
idempotent `D.e₀`. Its range, the space of lifts, is spanned by its forms `y` with two properties.
* There is a tuple `c` of labels, one polynomial over the residue field at each chosen place, that
  satisfies `IsLiftSetting`: each label has degree `r`, some label over each level prime is
  primitive, and no twisted label has the root `1`. The form `y` lies in the image of the idempotent
  of `c` (`typeProjection`), which is contained in that of `D.e₀`.
* There is a system `q (w, i)` of Hecke eigenvalues, one for each finite place `w` and number `i` of
  the Hecke operator, that occurs in a good form on `W_m`, such that at the split places outside the
  level the Hecke polynomial of `y` is that of a lift of `q`. -/
theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (ϑ : (ClassField.Twist D.E (D.M * D.N))) :
    (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
      (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
        (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
        y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
        GoodTwists.Selmer.IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t
          (D.descentPair ϑ j) c (D.levelPlaces ϑ) ϑ.tamePart ∧
        (typeProjection (D.descentPair ϑ j) c).range ≤
          ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
      ∃ q : FinPlace D.E × ℕ → ℂ,
        D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
        (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
          q (w, i)} := by
  let jmax : D.LiftIndex := ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  let chosenDecEq : DecidableEq (D.descentPair ϑ j).ChosenIndex :=
    (inferInstance : DecidableEq (Σ i : Fin 2, D.ChosenPlace i))
  refine GoodTwists.Selmer.range_lift_le_span_hasLiftHeckePolynomial
    (F := D.E) (r := D.RowIndex) (n := D.RowIndex ⊕ Fin D.t)
    (V := D.PrincipalForm (D.spaceW j)) (W := D.PrincipalForm (D.spaceW jmax)) (e₀ := D.e₀)
    (level := ⟨D.levelPrime, {w | D.IsChosen w}⟩) (ranks := ⟨D.r, D.t, D.m, D.k⟩)
    (places := D.levelPlaces ϑ) (ω := D.chiMLocal) (θ := ϑ.tamePart)
    (chosenDecEq := chosenDecEq)
    (D.descentPair ϑ j) (D.singleLift ϑ j) (D.principalRep (D.spaceW j))
    (D.eigenPart (D.spaceW j)) (D.GoodForm (D.spaceW jmax)) (D.eigenPart (D.spaceW jmax))
    D.goodTupleFamilies rfl (D.singleLift_principalRep ϑ) (D.iSup_eigenPart_eq_top (D.spaceW j))
    (fun _ _ hy c _ ↦ D.principalRep_mem_eigenPart _ hy (tupleIdem D.RowIndex c)) ?_ ?_ ?_
  · intro q hq h_bot
    exact hq (D.goodForm_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW jmax) h_bot)
  · intro q y hy
    have h_lift : D.singleLift ϑ j =
        (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
      dite_eq_left j.property
    rw [h_lift]
    refine (D.descentPair ϑ j).hasLiftHeckePolynomial_thetaLift (D.fitsParams_descentPair ϑ j) ?_
    intro v hv hv_off
    have h_off :
        v ∉ (Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)).conjClosure := by
      simp_all [descentPair, levelPlaces, LevelPlaces.ofFamilyAndFinset]
    exact D.hasHeckePolynomial_of_mem_eigenPart _ hy ⟨hv, h_off⟩
  · exact fun _ hc ↦ New.Selmer.isLiftSetting_of_goodTupleFamilies ϑ j hc
