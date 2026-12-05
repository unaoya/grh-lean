module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.ThetaLift.Chains.CentralProjection
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Translated projections and the good lift

The good projection and the lower chain at the last residue level give a sum of translated lifts
with bounds on the number and size of the terms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace AutomorphicForm.LevelPlaces.LevelForm

open NumberField

/-- Right translation by a point normalizing the level preserves the class sum of conjugated
squared Gram norms of a level form. -/
lemma classSum_weylNormSq_translate_eq_normSqAt {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {S : LevelPlaces E}
    {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (φ : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) {a : Gf E n}
    (ha : a ∈ Subgroup.normalizer (levelOf S.placeAt H : Set (Gf E n))) :
    classSum stdRatPoints (levelOf S.placeAt H)
      (fun g : Gf E n ↦ weylNormSq (σ ∘ φ (g * a))) = φ.normSqAt σ := by
  let K := levelOf S.placeAt H
  let f (g : Gf E n) : ℝ := weylNormSq (σ ∘ φ g)
  have h_left : stdRatPoints.FixesLeft f := by
    rintro _ ⟨γ, rfl⟩ g
    have h_equivariant : φ (stdEmbFin γ * g) =
        (stdSpace E n).weightRep κ e γ (φ g) := φ.val.2.2 γ g
    have h_gram := congrArg Complex.re (gramForm_map_weightRep (e := e) σ γ (φ g) (φ g))
    simpa [f, h_equivariant, weylNormSq, gramForm_apply] using h_gram
  have h_right : K ≤ rightStabilizer f := by
    intro k hk g
    have h_norm : ‖σ (χ (levelOf.reduction S.placeAt H ⟨k, hk⟩))‖ = 1 :=
      (σ.toRingHom.isOfFinOrder (χ.isOfFinOrder (isMulTorsion_of_finite _))).norm_eq_one
    simp only [f, apply_mul_eq_smul φ hk, weylNormSq_comp_smul, h_norm, one_pow, one_mul]
  have h_conj : K.comap (MulAut.conj a) = K := by
    ext k
    exact (Subgroup.mem_normalizer_iff.1 ha k).symm
  have h_translate := classSum_eq_relIndex_smul (Γ := stdRatPoints) le_rfl a h_conj
    (fun g ↦ apply_doubleCoset_out h_left h_right (g * a))
  simpa only [Subgroup.relIndex_self, Nat.cast_one, one_smul, normSqAt, K, f] using h_translate

open MonoidAlgebra in
/-- For an integral level form, the sum of its integral right translates weighted by
`|G|` times the coefficients of a central idempotent of `ℂ[G]` has Weyl gauge at most one. -/
lemma weylGauge_sum_centralProj_rightTranslate_le_one {E n G : Type}
    [Field E] [CMType E] [Fintype n] [DecidableEq n] [Group G] [Fintype G]
    {S : LevelPlaces E}
    {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] (j : PadicPlace p) {a : ℂ[G]} (ha : IsCentralProj a)
    {φ : S.LevelForm H χ κ e} (hφ : φ ∈ IntegralForm j)
    (k : G → stdLevel E n) (g : Gf E n) :
    weylGauge κ e g (∑ t : G, (Nat.card G * a.coeff t) • φ (g * (k t).val)) ≤ 1 := by
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card G * a.coeff t) := ha.isChar_card_mul_coeff.isIntegral t
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (k t).property)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans (hφ _)

end AutomorphicForm.LevelPlaces.LevelForm

namespace MatrixAlgebra.IsCentralProj

open Finset MonoidAlgebra

/-- The sum of the conjugated coefficient norms of a central idempotent over a subset of the
finite group is at most the order of the group. -/
lemma sum_norm_map_coeff_le_card {G : Type*} [Group G] [Finite G] {e : ℂ[G]}
    (h : IsCentralProj e) (σ : ℂ ≃+* ℂ) (S : Finset G) :
    (∑ t ∈ S, ‖σ (e.coeff t)‖) ≤ Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  calc
    _ ≤ ∑ _t ∈ S, (1 : ℝ) := sum_le_sum fun t _ ↦ by
      simpa using (h.map σ).norm_coeff_le_one t
    _ = (S.card : ℝ) := by simp
    _ ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast S.card_le_univ

end MatrixAlgebra.IsCentralProj

namespace ThetaLift

open NumberField

/-- When a lift intertwines a finite group action with right translation, its value on a scaled
projection of a translate is the coefficient-weighted sum of the translated values. -/
lemma lift_scaledCentralProjection_translate_apply
    {H U E n : Type} [Group H] [Fintype H] [AddCommGroup U] [Module ℂ U]
    [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : LevelPlaces E}
    {K : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {χ : K →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {L : U →ₗ[ℂ] S.LevelForm K χ κ e} {ρ : Representation ℂ H U} {ε : MonoidAlgebra ℂ H}
    {rightTranslate : H → stdLevel E n}
    (h_translate : ∀ (t : H) (y : U) (g : Gf E n),
      L (ρ t y) g = L y (g * (rightTranslate t : Gf E n))) (s : H) (y : U) (g : Gf E n) :
    L (scaledCentralProjection ρ ε (ρ s y)).val g =
      ∑ t : H, (Nat.card H * ε.coeff t) • L y (g * (rightTranslate (t * s) : Gf E n)) := by
  rw [lift_scaledCentralProjection_apply (ε := ε) h_translate (ρ s y) g]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (fun w ↦ (Nat.card H * ε.coeff t) • w) ?_
  calc
    _ = L (ρ t (ρ s y)) g := (h_translate t (ρ s y) g).symm
    _ = L (ρ (t * s) y) g := by rw [map_mul, Module.End.mul_apply]
    _ = _ := h_translate (t * s) y g

end ThetaLift

namespace New.Data

open Finset Real LevelPlaces.LevelForm NumberField

attribute [local instance low] Fintype.ofFinite

/-! ## Standard data -/

/-- Let `𝖦 = D.chosenGL` be the finite group `∏ GL_r(𝔽_w)` over the chosen places `w` above `p₀`,
`p₁`, let `e₀ = D.e₀` be the good idempotent in `ℂ[𝖦]`, and let `ι = lowerChain ϑ` be the composite
of the `m` lifts from `Y₀` to `Y_m` for the tame character `ϑ`. For `s ∈ 𝖦` and a form `z` of
principal level on `Y₀`, evaluate `ι (|𝖦| e₀ s z)` at the last residue level and at `g`. Its value
is the sum over `t ∈ 𝖦` of `|𝖦| e₀(t)` times the value of `ι z` at the translate of `g`
by the lift of `t * s` in the first block. -/
lemma lowerChainAtLevel_goodProjTranslate_apply {P : Parameters} {D : Data P}
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (s : D.chosenGL)
    (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
    lowerChainAtLevel ϑ (D.goodProjTranslate s z).val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) • (lowerChain ϑ z).val
        (g * ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ϑ) D.m (t * s)) := by
  let ρ := D.principalRep (D.spaceY 0)
  let rightTranslate := ThetaLift.liftFirstBlockResidue (R := RowBasisIndex (D.n 0) D.m)
    (T := Fin D.t) (D.levelPlaces ϑ) D.m
  have h_translate (u : D.chosenGL) (y : D.PrincipalForm (D.spaceY 0)) (a : Gf D.E (D.Y D.m)) :
      lowerChainAtLevel ϑ (ρ u y) a = lowerChainAtLevel ϑ y (a * rightTranslate u) :=
    congrArg (fun f ↦ f.val a) <|
      ThetaLift.algForm_firstBlockLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
        (D.levelPlaces ϑ) D.m ρ (lowerChain ϑ)
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
        (fun a y k g hk h_tri h_first ↦ by
          have h := algFormRep_lowerChain ϑ a y k g hk h_tri h_first
          rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply] at h
          exact h) u y
  exact ThetaLift.lift_scaledCentralProjection_translate_apply (ε := D.e₀) h_translate s z g

/-- The conjugated coefficients of the central idempotent each have absolute value at most one. -/
lemma sum_norm_map_e₀_coeff_le_card {P : Parameters} (D : Data P) (σ : ℂ ≃+* ℂ)
    (S : Finset D.chosenGL) :
    (∑ t ∈ S, ‖σ (D.e₀.coeff t)‖) ≤ Nat.card D.chosenGL :=
  D.isCentralProj_e₀.sum_norm_map_coeff_le_card σ S

end New.Data
