module

public import AutomorphicTheory.ThetaLift.DescentPair.PairLiftGaloisEquivariance
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm

/-!
# Conjugation of the pair-lift self-pairing

## Main definitions and results

The squared norm of a normalized lift is the self-pairing of the jet-scaled lift
times the vacuum and generator factors. For an embedding `σ`, the modulus
`‖σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift)‖` is the modulus of the
self-pairing of the lift for `X.conj σ` times a uniform factor and a power of the jet scale.

## Notions from other files

`LValueData.map_pairLift` transports the lift under an embedding.
`CriticalPair.normalizedPairLiftAtLevel` includes the vacuum and generator scales.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange

noncomputable section

section AlgebraicPartConjugates

open Real Fintype Parameters ThetaLift.LValueData NumberField Module

/-- For `σ ∈ Aut(ℂ/K)` the map `star ∘ σ ∘ star` lies in `Aut(ℂ/K)`, and it permutes the infinite
places of `P.E s`, the CM field of index `s` in the tower over `K`, as `σ` does (`placePerm`). -/
noncomputable def CyclotomicTower.Parameters.starConjugateEmbedding {P : Parameters} (σ : Gal(ℂ/K P)) : Gal(ℂ/K P) :=
  { starRingAut * σ.toRingEquiv * starRingAut with
    commutes' := fun x ↦ by simpa using congrArg star (σ.commutes (star x)) }

/-- The conjugate embedding applies complex conjugation before and after `σ`. -/
private lemma CyclotomicTower.Parameters.starConjugateEmbedding_apply
    {P : Parameters} (σ : Gal(ℂ/K P)) (x : ℂ) :
    starConjugateEmbedding σ x = star (σ (star x)) :=
  rfl

/-- Conjugating an embedding by complex conjugation preserves its permutation of infinite places. -/
private lemma CyclotomicTower.Parameters.placePerm_starConjugateEmbedding
    {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    placePerm s (starConjugateEmbedding σ) = placePerm s σ := by
  have h_apply (x : P.E s) :
      starConjugateEmbedding σ (Φ (1 : P.Φ s) x) = σ (Φ (1 : P.Φ s) x) := by
    rw [starConjugateEmbedding_apply]
    simp [← map_star_complex, apply_Phi_eq_Phi_placePerm]
  have h_emb : (starConjugateEmbedding σ : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) =
      (σ : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) := RingHom.ext h_apply
  rw [placePerm, placePerm, h_emb]

/-- Conjugation by `σ` and by `star ∘ σ ∘ star` give the same lift data. The two
embeddings have the same place permutation and agree on the circle-valued character
factors and the roots of unity occurring in the tame part. -/
private lemma _root_.ThetaLift.LValueData.conj_starConjugateEmbedding
    {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] (X : LValueData (P.E s) n) (σ : Gal(ℂ/K P)) :
    X.conj (starConjugateEmbedding σ) = X.conj σ := by
  let σ' := starConjugateEmbedding σ
  have h_star (x : ℂ) : σ' x = star (σ (star x)) := starConjugateEmbedding_apply σ x
  have h_perm : placePerm s σ' = placePerm s σ := placePerm_starConjugateEmbedding s σ
  have h_unit (z : ℂ) (hz : ‖z‖ = 1) (hσz : ‖σ z‖ = 1) : σ' z = σ z := by
    have h_inv : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    have h_invσ : star (σ z) = (σ z)⁻¹ := (Complex.inv_eq_conj hσz).symm
    rw [h_star, h_inv, map_inv₀, star_inv₀, h_invσ, inv_inv]
  have h_data {A B : LValueData (P.E s) n} (hS : A.toLevelPlaces = B.toLevelPlaces)
      (hr : A.rowLength = B.rowLength) (hχ : A.u1Char = B.u1Char)
      (hψ : A.tamePart = B.tamePart) : A = B := by
    cases A
    cases B
    cases hS
    cases hr
    cases hχ
    cases hψ
    rfl
  apply h_data (A := X.conj σ') (B := X.conj σ) rfl
  · simp only [LValueData.conj, h_perm]
  · ext u
    let weight (τ : P.Φ s) : ℤ := -(X.rowLength τ + card n / 2 : ℕ)
    let arch (e : Equiv.Perm (P.Φ s)) : ℂ :=
      ∏ τ, (u : 𝔸 (P.E s)).fst (e τ) ^ weight τ
    let z : ℂ := X.u1Char.val u / arch 1
    have h_formula (η : Gal(ℂ/K P)) :
        ((X.conj η).u1Char.val u : ℂ) = arch (placePerm s η) * η z := rfl
    have h_arch (e : Equiv.Perm (P.Φ s)) : ‖arch e‖ = 1 := by
      simp [arch, norm_prod, norm_unitary_fst]
    have hz : ‖z‖ = 1 := by simp [z, h_arch]
    have hσz : ‖σ z‖ = 1 := by
      have h_norm := Circle.norm_coe ((X.conj σ).u1Char.val u)
      simpa only [h_formula, norm_mul, h_arch, one_mul] using h_norm
    rw [h_formula, h_formula, h_perm, h_unit z hz hσz]
  · funext w
    ext v
    have h_pow : X.tamePart w (v : ResField w) ^ Nat.card (ResField w)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    have hσ_pow : σ (X.tamePart w (v : ResField w)) ^ Nat.card (ResField w)ˣ = 1 := by
      rw [← map_pow, h_pow, map_one]
    have h_card : Nat.card (ResField w)ˣ ≠ 0 := (Nat.card_pos (α := (ResField w)ˣ)).ne'
    have h_norm (z : ℂ) (hz : z ^ Nat.card (ResField w)ˣ = 1) : ‖z‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) h_card).mp
      rw [← norm_pow, hz, norm_one]
    exact h_unit _ (h_norm _ h_pow) (h_norm _ hσ_pow)

/-- The squared norm of the normalized lift equals the self-pairing of the jet-scaled lift
times the vacuum norm and the norm of the level generator to the total row length. -/
lemma ClassField.CriticalPair.norm_normalizedPairLiftAtLevel_sq_eq_mul_inner
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : p.HasLiftRank n) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (generator : ℂ) {M : ℕ} (h_generator : ‖star generator‖ ^ 2 = (M : ℝ)) :
    (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2 : ℂ) =
      (‖P.vacuumScale s ^ card n‖ ^ 2 : ℝ) * M ^ p.rowLengthSum *
        inner ℂ (ClassField.CriticalPair.lValueData H ϑ places h_unramified).jetScaledPairLift
          (ClassField.CriticalPair.lValueData H ϑ places h_unramified).jetScaledPairLift := by
  let A := (ClassField.CriticalPair.lValueData H ϑ places h_unramified).jetScaledPairLift
  change _ = (‖P.vacuumScale s ^ card n‖ ^ 2 : ℝ) * M ^ p.rowLengthSum * inner ℂ A A
  have h_smul : CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator =
      (P.vacuumScale s ^ card n * star generator ^ p.rowLengthSum) • A := by
    dsimp only [A, LValueData.jetScaledPairLift]
    rw [CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul,
      mul_pow, ← mul_assoc, mul_smul]
  have h_norm :
      ‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2 =
        ‖P.vacuumScale s ^ card n‖ ^ 2 * M ^ p.rowLengthSum * ‖A‖ ^ 2 := by
    rw [h_smul, norm_smul, norm_mul, norm_pow (star _), mul_pow, mul_pow, pow_right_comm,
      h_generator]
  rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, h_norm]
  simp

/-- The Galois conjugate of the self-pairing of the jet-scaled lift. The constants come from
`LValueData.map_pairLift` for `σ` and `starConjugateEmbedding σ` and are uniform over the
critical pairs. The two conjugations give the same data and the multiplier ratios cancel. -/
private lemma ThetaLift.LValueData.exists_map_inner_jetScaledPairLift_eq_mul
    {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 (P.E s))) (t' l' : ℂ) (u' : unitary (𝔸 (P.E s))),
      ‖t‖ = (√(P.bigOmega s))⁻¹ ∧ ‖t'‖ = (√(P.bigOmega s))⁻¹ ∧
      l ≠ 0 ∧ l' ≠ 0 ∧
      ∀ (X : LValueData (P.E s) n), X.toLevelPlaces = places → Even (card n) →
        σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift) =
          star (t' ^ (∑ τ : P.Φ s, X.rowLength τ) * (l' * (X.conj σ).descentPair.charV.val u')) *
            (t ^ (∑ τ : P.Φ s, X.rowLength τ) * (l * (X.conj σ).descentPair.charV.val u)) *
              inner ℂ (X.conj σ).pairLift (X.conj σ).pairLift := by
  -- Both `σ` and `σ' = star ∘ σ ∘ star` carry `A` to a constant times `multiplierRatio` times the
  -- lift for the conjugate character `ν` (`LValueData.map_pairLift`).
  set σ' := starConjugateEmbedding σ
  have hσ' (x : ℂ) : σ' x = star (σ (star x)) := starConjugateEmbedding_apply σ x
  have h_perm : placePerm s σ' = placePerm s σ := placePerm_starConjugateEmbedding s σ
  obtain ⟨t, c, u, ht : ‖t‖ = (√(P.bigOmega s))⁻¹, hc : c ≠ 0, h_law⟩ :=
    map_pairLift n places h_no_twist σ
  obtain ⟨t', c', u', ht' : ‖t'‖ = (√(P.bigOmega s))⁻¹, hc' : c' ≠ 0, h_law'⟩ :=
    map_pairLift n places h_no_twist σ'
  refine ⟨t, c, u, t', c', u', ht, ht', hc, hc', fun X h_level h_even ↦ ?_⟩
  obtain ⟨k, hk⟩ := h_even
  have h_rank : card n = 2 * k := by simpa only [two_mul] using hk
  let A := X.jetScaledPairLift
  let Y := X.conj σ
  let J := ∑ τ : P.Φ s, X.rowLength τ
  have hY : X.conj σ' = Y := X.conj_starConjugateEmbedding σ
  let toPair (h : Gf (P.E s) n) : Gf (P.E s) (n × Unit) :=
    (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).2
  have h_map (h : Gf (P.E s) n) (i : WeylIndex n X.descentPair.columnCount) :
      σ (A h i) = t ^ J * (c * Y.descentPair.charV.val u) *
        multiplierRatio σ (toPair h) *
        Y.pairLift h fun τ ↦ i ((placePerm s σ).symm τ) :=
    h_law (X := X) h_level h_rank h i
  have h_map' (h : Gf (P.E s) n) (i : WeylIndex n X.descentPair.columnCount) :
      star (σ (star (A h i))) =
        t' ^ J * (c' * Y.descentPair.charV.val u') * multiplierRatio σ' (toPair h) *
          Y.pairLift h fun τ ↦ i ((placePerm s σ).symm τ) := by
    have h_perm' : placePerm s σ' = placePerm s σ := h_perm
    -- Transport the tableau along the equality of the two permuted weights.
    let value (Z : LValueData (P.E s) n) (e : Equiv.Perm (P.Φ s))
        (h_weight : Z.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e.symm τ)) : ℂ :=
      Z.pairLift h (h_weight.symm ▸ (fun τ ↦ i (e.symm τ) :
        WeylIndex n (fun τ ↦ X.descentPair.columnCount (e.symm τ))))
    have value_congr {Z₁ Z₂ : LValueData (P.E s) n} {e₁ e₂ : Equiv.Perm (P.Φ s)}
        (hZ : Z₁ = Z₂) (he : e₁ = e₂)
        (h₁ : Z₁.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e₁.symm τ))
        (h₂ : Z₂.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e₂.symm τ)) :
        value Z₁ e₁ h₁ = value Z₂ e₂ h₂ := by
      cases hZ
      cases he
      rfl
    have h_value : (X.conj σ').pairLift h (fun τ ↦ i ((placePerm s σ').symm τ)) =
        Y.pairLift h (fun τ ↦ i ((placePerm s σ).symm τ)) :=
      value_congr hY h_perm' rfl rfl
    have h_char : (X.conj σ').descentPair.charV = Y.descentPair.charV :=
      congrArg (fun Z : LValueData (P.E s) n ↦ Z.descentPair.charV) hY
    exact (hσ' _).symm.trans (by
      simpa only [h_value, h_char] using h_law' (X := X) h_level h_rank h i)
  -- The factors `multiplierRatio` for `σ` and `σ'` cancel in the inner product.
  have h_cancel (h : Gf (P.E s) n) :
      multiplierRatio σ (toPair h) * star (multiplierRatio σ' (toPair h)) = 1 := by
    simpa [hσ', multiplierRatio, div_mul_div_comm, div_eq_one_iff_eq, finMultiplier_ne_zero] using
      map_finMultiplier_mul_conj σ (toPair h)
  exact LevelPlaces.map_inner_self_eq σ A h_map h_map' h_cancel

/-- The absolute value of the conjugate self-pairing of the jet-scaled lift is the squared norm
of the conjugate lift times a common factor and the inverse power of the quadratic jet scale. -/
lemma ThetaLift.LValueData.exists_norm_map_inner_jetScaledPairLift_eq_mul
    {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (X : LValueData (P.E s) n), X.toLevelPlaces = places → Even (card n) →
        ‖σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift)‖ =
          (√(P.bigOmega s))⁻¹ ^ (2 * ∑ τ : P.Φ s, X.rowLength τ) * a *
            ‖inner ℂ (X.conj σ).pairLift (X.conj σ).pairLift‖ := by
  obtain ⟨t, l, u, t', l', u', ht, ht', hl, hl', h_inner⟩ :=
    exists_map_inner_jetScaledPairLift_eq_mul n places h_no_twist σ
  refine ⟨‖l'‖ * ‖l‖, by positivity, fun X h_level h_even ↦ ?_⟩
  simp only [h_inner X h_level h_even, norm_mul, norm_star, norm_pow, ht, ht', Circle.norm_coe]
  ring

end AlgebraicPartConjugates

end
