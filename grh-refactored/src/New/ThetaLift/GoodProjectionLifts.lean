module

public import New.AutomorphicForm.GoodProjection
public import New.ThetaLift.RowChain
public import New.AutomorphicForm.ClassCounts.ClassNumberBounds

/-!
# Translated projections and the good lift

The good projection and the lower chain at the last residue level give a sum of translated lifts
with bounds on the number and size of the terms.
-/

@[expose] public section

namespace New.Data

open Finset Real LevelPlaces.LevelForm

attribute [local instance low] Fintype.ofFinite

/-- Let `𝖦 = D.chosenGL` be the finite group `∏ GL_r(𝔽_w)` over the chosen places `w` above `p₀`,
`p₁`, let `e₀ = D.e₀` be the good idempotent in `ℂ[𝖦]`, and let `ι = lowerChain ϑ` be the composite
of the `m` lifts from `Y₀` to `Y_m` for the tame character `ϑ`. For `s ∈ 𝖦` and a form `z` of
principal level on `Y₀`, the value at `g` of `ι (|𝖦| e₀ s z)` is the sum over `t ∈ 𝖦` of `|𝖦| e₀(t)`
times the value of `ι z` at `g * firstBlockLift ϑ (t * s)`. -/
lemma lowerChain_goodProjTranslate_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
    (lowerChain ϑ (D.goodProjTranslate s z).val).val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) • (lowerChain ϑ z).val
        (g * firstBlockLift ϑ (t * s)) := by
  -- Expand the action of `e₀` as a sum over `𝖦`; the lift turns the action of `t * s` into right
  -- translation by `firstBlockLift ϑ (t * s)` (`lowerChain_principalRep`).
  simp [asAlgebraHom_eq_sum, ← Module.End.mul_apply, ← map_mul, lowerChain_principalRep, smul_sum,
    mul_smul]

/-- Passage to the good part keeps integrality. Let `j : ℂ → ℂ_l` be a ring homomorphism; a form is
integral at `j` if each value `φ(g)`, mapped by `j` and moved by `g⁻¹`, has coordinates of `l`-adic
absolute value at most `1`. Let `ι = lowerChainAtLevel ϑ` be the composite of the `m` lifts from
`Y₀` to `Y_m` for the tame character `ϑ`, with values in the forms of given level and character.
Let `𝖦 = D.chosenGL` be a finite product of groups `GL_r` over residue fields and `e₀ = D.e₀` the
central idempotent of `ℂ[𝖦]` that cuts out the good part. For `c ∈ ℂ`, `s ∈ 𝖦` and `z` of principal
level on `Y₀`, if `c • ι z` is integral at `j`, so is `c • ι (|𝖦| e₀ s z)`. -/
lemma goodProjTranslate_mem_integralForm {P : Parameters} {D : Data P} {l : ℕ} [Fact l.Prime]
    (j : PadicPlace l) {ϑ : D.TameChar} {c : ℂ} {z : ↥(D.PrincipalForm (D.spaceY 0))}
    (h_integral : c • lowerChainAtLevel ϑ z ∈ IntegralForm j) (s : D.chosenGL) :
    c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val ∈ IntegralForm j := by
  -- The value at `g` is a sum of values of `c • lowerChainAtLevel ϑ z` at integral right translates
  -- of `g`, with algebraic integers as coefficients; the gauge is ultrametric.
  intro g
  have h_value : (c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
        c • (lowerChain ϑ z).val (g * firstBlockLift ϑ (t * s)) := by
    change c • (lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g = _
    simp only [coe_lowerChainAtLevel_apply, lowerChain_goodProjTranslate_apply, smul_sum,
      smul_comm c]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card D.chosenGL * D.e₀.coeff t) :=
    D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral _
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (firstBlockLift ϑ (t * s)).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans
    (h_integral _)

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
  -- The coefficients of the central idempotent `σ e₀` have norm at most `1`, since `|𝖦| σ e₀` is
  -- the character of a representation of dimension at most `|𝖦|`.
  have h_coeff (t : D.chosenGL) : ‖σ (D.e₀.coeff t)‖ ≤ 1 := by
    simpa using (D.isCentralProj_e₀.map σ).norm_coeff_le_one t
  -- So each value is a sum of `|𝖦|` terms, each of norm at most `|𝖦| * √(exp B)`.
  have h_value (g : Gf D.E (D.Y D.m)) :
      √(weylNormSq (σ ∘ D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val g)) ≤
        Nat.card D.chosenGL * (Nat.card D.chosenGL * √(exp B)) := by
    let v (t : D.chosenGL) : WeylIndex (D.Y D.m) D.columnsY → ℂ :=
      (lowerChain TameChar.one z).val (g * firstBlockLift TameChar.one (t * s))
    have h_term (t : D.chosenGL) : √(weylNormSq (σ ∘ ((Nat.card D.chosenGL * D.e₀.coeff t) • v t)))
        ≤ Nat.card D.chosenGL * √(exp B) := by
      calc _ = Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(weylNormSq (σ ∘ v t)) := by
            simp [-Fintype.card_pi, sqrt_sq_eq_abs]
        _ ≤ Nat.card D.chosenGL * √(exp B) := by grw [hB, h_coeff, mul_one]
    rw [coe_lowerChainAtLevel_apply, lowerChain_goodProjTranslate_apply]
    grw [sqrt_weylNormSq_sum_le, sum_le_sum fun t _ ↦ h_term t]
    simp [← Nat.card_eq_fintype_card]
  -- The level contains the principal level `D.piM * D.piN`, so there are at most `exp (x ^ 30)`
  -- classes.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  grw [normSqAt, classSum_le_card_mul_sq h_value,
    D.card_stdClasses_le_exp (principalLevel_le_levelOf h_mem) (D.card_Y_le le_rfl)]
  suffices exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 ≤ exp (D.x ^ 99) by
    simpa [exp_add, ← Nat.card_eq_fintype_card, field, exp_nonneg]
  -- The order of `𝖦` divides `D.chosenGroupOrder`, and
  -- `x ^ 30 + 4 * log D.chosenGroupOrder < x ^ 99`.
  grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
    le_exp_log D.chosenGroupOrder]
  exact D.le_of_hasLogBound D.lt_of_hasLogBound

end New.Data
