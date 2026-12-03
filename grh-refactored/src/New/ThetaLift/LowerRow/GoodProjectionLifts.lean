module

public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Translated projections and the good lift

The good projection and the lower chain at the last residue level give a sum of translated lifts
with bounds on the number and size of the terms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Finset Real LevelPlaces.LevelForm NumberField

attribute [local instance low] Fintype.ofFinite

/-- Let `𝖦 = D.chosenGL` be the finite group `∏ GL_r(𝔽_w)` over the chosen places `w` above `p₀`,
`p₁`, let `e₀ = D.e₀` be the good idempotent in `ℂ[𝖦]`, and let `ι = lowerChain ϑ` be the composite
of the `m` lifts from `Y₀` to `Y_m` for the tame character `ϑ`. For `s ∈ 𝖦` and a form `z` of
principal level on `Y₀`, evaluate `ι (|𝖦| e₀ s z)` at the last residue level and at `g`. Its value
is the sum over `t ∈ 𝖦` of `|𝖦| e₀(t)` times the value of `ι z` at `g * firstBlockLift ϑ (t * s)`. -/
lemma lowerChainAtLevel_goodProjTranslate_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
    lowerChainAtLevel ϑ (D.goodProjTranslate s z).val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) • (lowerChain ϑ z).val
        (g * firstBlockLift ϑ (t * s)) := by
  -- Expand the action of `e₀` as a sum over `𝖦`; the lift turns the action of `t * s` into right
  -- translation by `firstBlockLift ϑ (t * s)` (`lowerChain_principalRep`).
  calc
    _ = (lowerChain ϑ (D.goodProjTranslate s z).val).val g := rfl
    _ = _ := by
      rw [D.coe_goodProjTranslate_apply]
      simp [asAlgebraHom_eq_sum, ← Module.End.mul_apply, sum_mul, ← map_mul,
        lowerChain_principalRep, smul_sum, mul_smul]

/-- If `c • lowerChainAtLevel ϑ z` is integral at `j`, so is `c • lowerChainAtLevel ϑ`
applied to the underlying form of `D.goodProjTranslate s z`.
Here `D.goodProjTranslate s z` is `|𝖦| e₀ s z`, where `𝖦 = D.chosenGL` is the product
of the residue groups and `e₀ = D.e₀` cuts out the good forms. Integrality at the ring
homomorphism `j : ℂ → ℂ_p` means that the coordinates of `φ(g)`, mapped by `j` and moved
by `g⁻¹`, have norm at most `1` for every `g`. -/
lemma goodProjTranslate_mem_integralForm {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    (j : PadicPlace p) {ϑ : D.TameChar} {c : ℂ} {z : ↥(D.PrincipalForm (D.spaceY 0))}
    (h_integral : c • lowerChainAtLevel ϑ z ∈ IntegralForm j) (s : D.chosenGL) :
    c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val ∈ IntegralForm j := by
  -- The value at `g` is a sum of values of `c • lowerChainAtLevel ϑ z` at integral right translates
  -- of `g`, with algebraic integers as coefficients; the gauge is ultrametric.
  intro g
  have h_value : (c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
        c • (lowerChain ϑ z).val (g * firstBlockLift ϑ (t * s)) := by
    calc
      _ = c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val g := rfl
      _ = _ := by
        rw [lowerChainAtLevel_goodProjTranslate_apply, smul_sum]
        simp only [smul_comm c]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card D.chosenGL * D.e₀.coeff t) :=
    D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral _
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (firstBlockLift ϑ (t * s)).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans
    (h_integral _)

section

variable {P : Parameters} (D : Data P)

private lemma lastResidueLevel_one_eq_bot : lastResidueLevel (D := D) TameChar.one = ⊥ := by
  ext g
  rw [mem_lastResidueLevel, Subgroup.mem_bot]
  refine ⟨fun h ↦ funext fun x ↦ ?_, ?_⟩
  · obtain x | x := x
    · exact h.1 x
    · obtain ⟨w, hw⟩ := x
      have hQ : (TameChar.one : D.TameChar).Q = ∅ := rfl
      rw [hQ] at hw
      exact (notMem_empty _ hw).elim
  · rintro rfl
    exact ⟨fun _ ↦ rfl, fun _ ↦ one_mem _⟩

private lemma firstBlockLift_mem_normalizer_lastLevel (s : D.chosenGL) :
    (firstBlockLift TameChar.one s : Gf D.E (D.Y D.m)) ∈
      Subgroup.normalizer (lastLevel (D := D) TameChar.one : Set _) := by
  have h_level : lastLevel (D := D) TameChar.one =
      levelOf (D.levelPlaces TameChar.one).placeAt (lastResidueLevel (D := D) TameChar.one) := rfl
  rw [h_level, lastResidueLevel_one_eq_bot, levelOf]
  let K := stdLevel D.E (D.Y D.m)
  let R := stdLevel.reduceFamily (n := D.Y D.m) (D.levelPlaces TameChar.one).placeAt
  have hk : (⊥ : Subgroup _).comap R = R.ker := rfl
  rw [hk]
  exact Subgroup.le_normalizer_map K.subtype
    (Subgroup.mem_map.2 ⟨firstBlockLift TameChar.one s, by simp [Subgroup.normalizer_eq_top], rfl⟩)

private lemma lowerChainAtLevel_principalRep_apply (s : D.chosenGL)
    (z : D.PrincipalForm (D.spaceY 0)) (g : Gf D.E (D.Y D.m)) :
    lowerChainAtLevel TameChar.one (D.principalRep (D.spaceY 0) s z) g =
      lowerChainAtLevel TameChar.one z (g * firstBlockLift TameChar.one s) :=
  congrArg (fun (φ : AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)) ↦ φ.val g)
    (lowerChain_principalRep TameChar.one s z)

/-- The action on principal forms preserves the squared norm of the trivially twisted lift. -/
lemma normSqAt_lowerChainAtLevel_principalRep (s : D.chosenGL) (σ : ℂ ≃+* ℂ)
    (z : D.PrincipalForm (D.spaceY 0)) :
    (lowerChainAtLevel TameChar.one (D.principalRep (D.spaceY 0) s z)).normSqAt σ =
      (lowerChainAtLevel TameChar.one z).normSqAt σ := by
  let K := lastLevel (D := D) TameChar.one
  let a : Gf D.E (D.Y D.m) := firstBlockLift TameChar.one s
  let φ := lowerChainAtLevel TameChar.one z
  let f (g : Gf D.E (D.Y D.m)) : ℝ := weylNormSq (σ ∘ φ g)
  -- A rational point preserves the Gram norm, and a level element scales by a root of unity.
  have hf_left : stdRatPoints.FixesLeft f := by
    rintro _ ⟨γ, rfl⟩ g
    have h_equivariant : φ (stdEmbFin γ * g) =
        (stdSpace D.E (D.Y D.m)).weightRep D.columnsY (D.lastEntry D.m) γ (φ g) :=
      φ.val.2.2 γ g
    have h_gram := congrArg Complex.re
      (gramForm_map_weightRep (e := D.lastEntry D.m) σ γ (φ g) (φ g))
    simpa [f, h_equivariant, weylNormSq, gramForm_apply] using h_gram
  have hf_right : K ≤ rightStabilizer f := by
    intro k hk g
    have h_norm : ‖σ ((lastLevelChar TameChar.one)
        (levelOf.reduction (D.levelPlaces TameChar.one).placeAt (lastResidueLevel TameChar.one)
          ⟨k, hk⟩))‖ = 1 :=
      (σ.toRingHom.isOfFinOrder ((lastLevelChar TameChar.one).isOfFinOrder
        (isMulTorsion_of_finite _))).norm_eq_one
    simp only [f, apply_mul_eq_smul φ hk, weylNormSq_comp_smul, h_norm, one_pow, one_mul]
  have ha : a ∈ Subgroup.normalizer (K : Set _) := firstBlockLift_mem_normalizer_lastLevel D s
  have h_conj : K.comap (MulAut.conj a) = K := by
    ext k
    exact (Subgroup.mem_normalizer_iff.1 ha k).symm
  have h_sum : classSum stdRatPoints K (fun g ↦ f (g * a)) = classSum stdRatPoints K f := by
    have h_translate := classSum_eq_relIndex_smul (Γ := stdRatPoints) le_rfl a h_conj
      (fun g ↦ apply_doubleCoset_out hf_left hf_right (g * a))
    simpa only [Subgroup.relIndex_self, Nat.cast_one, one_smul] using h_translate
  have h_eq (g : Gf D.E (D.Y D.m)) :
      (lowerChainAtLevel TameChar.one (D.principalRep (D.spaceY 0) s z)) g = φ (g * a) :=
    lowerChainAtLevel_principalRep_apply D s z g
  simpa only [normSqAt, h_eq, K, f, φ] using h_sum

/-- On the trivially twisted lifts, the translate of the scaled good projection increases
the squared norm by at most the fourth power of the order of the chosen finite group. -/
lemma normSqAt_lowerChainAtLevel_goodProjTranslate_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ)
    (z : D.PrincipalForm (D.spaceY 0)) :
    (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤
      (Nat.card D.chosenGL : ℝ) ^ 4 * (D.lowerChainAtLevel TameChar.one z).normSqAt σ := by
  classical
  let c : ℝ := Nat.card D.chosenGL
  let K := lastLevel (D := D) TameChar.one
  let φ := D.lowerChainAtLevel TameChar.one z
  let ψ := D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val
  let v (g : Gf D.E (D.Y D.m)) (t : D.chosenGL) :=
    D.lowerChainAtLevel TameChar.one (D.principalRep (D.spaceY 0) (t * s) z) g
  let w (g : Gf D.E (D.Y D.m)) (t : D.chosenGL) :=
    (Nat.card D.chosenGL * D.e₀.coeff t) • v g t
  have h_card : (Fintype.card D.chosenGL : ℝ) = c := by
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.card_eq_fintype_card (α := D.chosenGL)).symm
  have h_nonneg : 0 ≤ c := Nat.cast_nonneg _
  -- The conjugated central idempotent has coefficients of absolute value at most one.
  have h_term (g : Gf D.E (D.Y D.m)) (t : D.chosenGL) :
      weylNormSq (σ ∘ w g t) ≤ c ^ 2 * weylNormSq (σ ∘ v g t) := by
    have h_coeff : ‖σ (D.e₀.coeff t)‖ ≤ 1 := by
      simpa using (D.isCentralProj_e₀.map σ).norm_coeff_le_one t
    have h_norm : ‖σ (Nat.card D.chosenGL * D.e₀.coeff t)‖ ≤ c := by
      rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left h_coeff h_nonneg).trans_eq (mul_one _)
    simp only [w, weylNormSq_comp_smul]
    gcongr
    exact weylNormSq_nonneg _
  -- Apply the Gram triangle inequality and finite Cauchy–Schwarz at each point.
  have h_point (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ ψ g) ≤ c ^ 3 * ∑ t : D.chosenGL, weylNormSq (σ ∘ v g t) := by
    have h_split : ψ g = ∑ t : D.chosenGL, w g t := by
      rw [lowerChainAtLevel_goodProjTranslate_apply]
      refine sum_congr (Finset.ext fun t ↦ by simp) fun t _ ↦ ?_
      exact congrArg ((Nat.card D.chosenGL * D.e₀.coeff t) • ·)
        (lowerChainAtLevel_principalRep_apply D (t * s) z g).symm
    rw [h_split]
    calc
      _ = √(weylNormSq (σ ∘ ∑ t : D.chosenGL, w g t)) ^ 2 :=
        (Real.sq_sqrt (weylNormSq_nonneg _)).symm
      _ ≤ (∑ t : D.chosenGL, √(weylNormSq (σ ∘ w g t))) ^ 2 := by
        gcongr
        exact sqrt_weylNormSq_sum_le σ univ (w g)
      _ ≤ c * ∑ t : D.chosenGL, weylNormSq (σ ∘ w g t) := by
        simpa only [Real.sq_sqrt (weylNormSq_nonneg _), card_univ, h_card] using
          (sq_sum_le_card_mul_sum_sq (s := (univ : Finset D.chosenGL))
            (f := fun t ↦ √(weylNormSq (σ ∘ w g t))))
      _ ≤ c * ∑ t : D.chosenGL, c ^ 2 * weylNormSq (σ ∘ v g t) := by
        gcongr with t _
        exact h_term g t
      _ = _ := by rw [← mul_sum, ← mul_assoc, ← pow_succ']
  -- Sum with the class weights and use invariance for each translated form.
  calc
    ψ.normSqAt σ ≤ classSum stdRatPoints K (fun g ↦
        c ^ 3 * ∑ t : D.chosenGL, weylNormSq (σ ∘ v g t)) := by
      simp only [normSqAt, classSum, finsum_eq_sum_of_fintype]
      exact sum_le_sum fun i _ ↦
        smul_le_smul_of_nonneg_left (h_point i.out) (by positivity)
    _ = c ^ 3 * ∑ t : D.chosenGL, φ.normSqAt σ := by
      rw [← mul_classSum, classSum_sum]
      congr 1
      exact sum_congr rfl fun t _ ↦ normSqAt_lowerChainAtLevel_principalRep D (t * s) σ z
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, h_card, ← mul_assoc, ← pow_succ]

end

/-- The squared norm of the scaled good projection is bounded by the target class count, the
sum of the absolute values of the projection coefficients, and a pointwise bound on the lift. -/
lemma normSqAt_goodProjTranslate_le_classCount {P : Parameters} {D : Data P} {σ : ℂ ≃+* ℂ}
    {z : ↥(D.PrincipalForm (D.spaceY 0))} {s : D.chosenGL} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain TameChar.one z).val g) ≤ exp B) :
    (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤
      Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) *
        ((Nat.card D.chosenGL : ℝ) * ∑ t : D.chosenGL, ‖σ (D.e₀.coeff t)‖) ^ 2 * exp B := by
  classical
  let C : ℝ := (Nat.card D.chosenGL : ℝ) * ∑ t : D.chosenGL, ‖σ (D.e₀.coeff t)‖
  have h_value (g : Gf D.E (D.Y D.m)) :
      √(weylNormSq (σ ∘ D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val g)) ≤
        C * √(exp B) := by
    let v (t : D.chosenGL) : WeylIndex (D.Y D.m) D.columnsY → ℂ :=
      (lowerChain TameChar.one z).val (g * firstBlockLift TameChar.one (t * s))
    have h_term (t : D.chosenGL) : √(weylNormSq (σ ∘ ((Nat.card D.chosenGL * D.e₀.coeff t) • v t))) ≤
        Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(exp B) := by
      calc
        _ = Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(weylNormSq (σ ∘ v t)) := by
          simp [-Fintype.card_pi, sqrt_sq_eq_abs]
        _ ≤ _ := by gcongr; exact hB _
    let w (t : D.chosenGL) := (Nat.card D.chosenGL * D.e₀.coeff t) • v t
    have h_split : D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val g =
        ∑ t : D.chosenGL, w t := by
      rw [lowerChainAtLevel_goodProjTranslate_apply]
      exact sum_congr (Finset.ext fun t ↦ by simp) fun _ _ ↦ rfl
    rw [h_split]
    calc
      _ ≤ ∑ t : D.chosenGL, √(weylNormSq (σ ∘ w t)) :=
        sqrt_weylNormSq_sum_le σ univ w
      _ ≤ ∑ t : D.chosenGL, Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(exp B) :=
        sum_le_sum fun t _ ↦ h_term t
      _ = C * √(exp B) := by simp only [C, ← sum_mul, ← mul_sum]
  calc
    _ ≤ Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) * (C * √(exp B)) ^ 2 := by
      unfold normSqAt
      exact classSum_le_card_mul_sq h_value
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (exp_nonneg B), ← mul_assoc]
      unfold C
      congr 4
      exact sum_congr (Finset.ext fun t ↦ by simp) fun _ _ ↦ rfl

/-- Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. The map `lowerChain` is
the composite of the `m` lifts from forms of principal level on `Y₀` to algebraic forms on `Y_m`. If
every value of `lowerChain TameChar.one z`, conjugated by `σ`, has squared norm at most `exp B`,
then the lift `φ` of `D.goodProjTranslate s z`, that is of `|𝖦| e₀ s z`, has
`normSqAt φ σ ≤ exp (x ^ 99 + B)`. Here `x = D.x` is the scale, `𝖦 = D.chosenGL` is a finite product
of groups `GL_r` over residue fields and `e₀ = D.e₀` is the central idempotent of `ℂ[𝖦]` that cuts
out the good part. -/
lemma normSqAt_goodProjTranslate_le {P : Parameters} {D : Data P} {σ : ℂ ≃+* ℂ}
    {z : ↥(D.PrincipalForm (D.spaceY 0))} {s : D.chosenGL} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain TameChar.one z).val g) ≤ exp B) :
    (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤
      exp (D.x ^ 99 + B) := by
  classical
  have h_coeff (t : D.chosenGL) : ‖σ (D.e₀.coeff t)‖ ≤ 1 := by
    simpa using (D.isCentralProj_e₀.map σ).norm_coeff_le_one t
  have h_sum : (∑ t : D.chosenGL, ‖σ (D.e₀.coeff t)‖) ≤ Nat.card D.chosenGL := by
    calc
      _ ≤ ∑ _t : D.chosenGL, (1 : ℝ) := sum_le_sum fun t _ ↦ h_coeff t
      _ = _ := by simp [Nat.card_eq_fintype_card]
  -- The level contains the principal level `D.piM * D.piN`, so there are at most `exp (x ^ 30)`
  -- classes.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_class : (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (principalLevel_le_levelOf h_mem) (D.card_Y_le le_rfl)
  have h_scale : exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 ≤ exp (D.x ^ 99) := by
    grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
      le_exp_log D.chosenGroupOrder]
    exact D.le_of_hasLogBound D.lt_of_hasLogBound
  calc
    _ ≤ _ := normSqAt_goodProjTranslate_le_classCount hB
    _ ≤ exp (D.x ^ 30) * ((Nat.card D.chosenGL : ℝ) * Nat.card D.chosenGL) ^ 2 * exp B := by
      gcongr
      exact (sum_congr (Finset.ext fun t ↦ by simp) fun _ _ ↦ rfl).le.trans h_sum
    _ = (exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4) * exp B := by ring
    _ ≤ _ := by rw [exp_add]; gcongr


end New.Data
