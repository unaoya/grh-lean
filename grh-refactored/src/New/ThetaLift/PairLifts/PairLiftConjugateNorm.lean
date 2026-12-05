module

public import AutomorphicTheory.ThetaLift.DescentPair.PairLiftGaloisEquivariance
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import New.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import New.NumberTheory.Sizes.JetSizeBound

/-!
# Galois conjugates of the squared norm of a pair lift

`ClassField.CriticalPair.log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq` estimates the
absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm of the lift for the trivial
twist. A conjugate of the squared norm is a multiple of the squared norm of the lift for the
conjugate character, and this is an `L`-value times explicit factors.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

section AlgebraicPartConjugates

open Real Fintype New Parameters ThetaLift.LValueData NumberField Module

/-- For `σ ∈ Aut(ℂ/K)` the map `star ∘ σ ∘ star` lies in `Aut(ℂ/K)`, and it permutes the infinite
places of `P.E s`, the CM field of index `s` in the tower over `K`, as `σ` does (`placePerm`). -/
noncomputable def CyclotomicTower.Parameters.starConjugateEmbedding {P : Parameters} (σ : Gal(ℂ/K P)) : Gal(ℂ/K P) :=
  { starRingAut * σ.toRingEquiv * starRingAut with
    commutes' := fun x ↦ by simpa using congrArg star (σ.commutes (star x)) }

/-- Conjugating an embedding by complex conjugation preserves its permutation of infinite places. -/
lemma CyclotomicTower.Parameters.starConjugateEmbedding_spec {P : Parameters} (s : ℕ)
    (σ : Gal(ℂ/K P)) :
    let σ' := CyclotomicTower.Parameters.starConjugateEmbedding σ
    (∀ x : ℂ, σ' x = star (σ (star x))) ∧ placePerm s σ' = placePerm s σ := by
  have h_comm (x : K P) : star (σ (star (x : ℂ))) = x := by
    simpa using congrArg star (σ.commutes (star x))
  let σ' : Gal(ℂ/K P) := { starRingAut * σ.toRingEquiv * starRingAut with commutes' := h_comm }
  have h_emb : (σ' : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) = (σ : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) :=
    RingHom.ext fun x ↦ by simp [σ', ← map_star_complex, apply_Phi_eq_Phi_placePerm]
  change (∀ x : ℂ, σ' x = star (σ (star x))) ∧ placePerm s σ' = placePerm s σ
  exact ⟨fun _ ↦ rfl, by rw [placePerm, placePerm, h_emb]⟩

/-- Conjugation by `σ` and by `star ∘ σ ∘ star` give the same lift data. The two
embeddings have the same place permutation and agree on the circle-valued character
factors and the roots of unity occurring in the tame part. -/
lemma _root_.ThetaLift.LValueData.conj_starConjugateEmbedding {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] (X : LValueData (P.E s) n) (σ : Gal(ℂ/K P)) :
    X.conj (starConjugateEmbedding σ) = X.conj σ := by
  let σ' := starConjugateEmbedding σ
  obtain ⟨h_star, h_perm : placePerm s σ' = placePerm s σ⟩ := starConjugateEmbedding_spec s σ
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
protected lemma ClassField.CriticalPair.norm_normalizedPairLiftAtLevel_sq_eq_mul_inner
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : p.HasLiftRank n) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (generator : ℂ) {M : ℕ} (h_generator : ‖star generator‖ ^ 2 = (M : ℝ)) :
    let A := (ClassField.CriticalPair.lValueData H ϑ places h_unramified).jetScaledPairLift
    (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2 : ℂ) =
      (‖P.vacuumScale s ^ card n‖ ^ 2 : ℝ) * M ^ p.rowLengthSum * inner ℂ A A := by
  intro A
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
lemma ThetaLift.LValueData.exists_map_inner_jetScaledPairLift_eq_mul
    {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 (P.E s))) (t' l' : ℂ) (u' : unitary (𝔸 (P.E s))),
      ‖t‖ = (√(P.bigOmega s))⁻¹ ∧ ‖t'‖ = (√(P.bigOmega s))⁻¹ ∧
      l ≠ 0 ∧ l' ≠ 0 ∧
      ∀ (X : LValueData (P.E s) n) (k : ℕ), X.toLevelPlaces = places → card n = 2 * k →
        let A := X.jetScaledPairLift
        let Y := X.conj σ
        let J := ∑ τ : P.Φ s, X.rowLength τ
        σ (inner ℂ A A) =
          star (t' ^ J * (l' * Y.descentPair.charV.val u')) *
            (t ^ J * (l * Y.descentPair.charV.val u)) * inner ℂ Y.pairLift Y.pairLift := by
  -- Both `σ` and `σ' = star ∘ σ ∘ star` carry `A` to a constant times `multiplierRatio` times the
  -- lift for the conjugate character `ν` (`LValueData.map_pairLift`).
  have spec := starConjugateEmbedding_spec s σ
  set σ' := starConjugateEmbedding σ
  obtain ⟨hσ', h_perm⟩ := spec
  obtain ⟨t, c, u, ht : ‖t‖ = (√(P.bigOmega s))⁻¹, hc : c ≠ 0, h_law⟩ :=
    map_pairLift n places h_no_twist σ
  obtain ⟨t', c', u', ht' : ‖t'‖ = (√(P.bigOmega s))⁻¹, hc' : c' ≠ 0, h_law'⟩ :=
    map_pairLift n places h_no_twist σ'
  refine ⟨t, c, u, t', c', u', ht, ht', hc, hc', fun X k h_level h_rank ↦ ?_⟩
  intro A Y J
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
      ∀ (X : LValueData (P.E s) n) (k : ℕ), X.toLevelPlaces = places → card n = 2 * k →
        let A := X.jetScaledPairLift
        let Y := X.conj σ
        let J := ∑ τ : P.Φ s, X.rowLength τ
        ‖σ (inner ℂ A A)‖ =
          (√(P.bigOmega s))⁻¹ ^ (2 * J) * a * ‖inner ℂ Y.pairLift Y.pairLift‖ := by
  obtain ⟨t, l, u, t', l', u', ht, ht', hl, hl', h_inner⟩ :=
    exists_map_inner_jetScaledPairLift_eq_mul n places h_no_twist σ
  refine ⟨‖l'‖ * ‖l‖, by positivity, fun X k h_level h_rank ↦ ?_⟩
  simp only [h_inner X k h_level h_rank, norm_mul, norm_star, norm_pow, ht, ht', Circle.norm_coe]
  ring

/-- The logarithmic error in the squared norm of the pair lift. It is the logarithm of the Weyl
dimension plus the logarithm of the absolute partial Hecke L-value at `k`. -/
noncomputable def pairLiftLogError {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (Y : LValueData E n) (k : ℕ) : ℝ :=
  log (Fintype.card (WeylIndex n Y.descentPair.columnCount)) + log ‖Y.u1Char⁻¹.L Y.places k‖

/-- The Euler-product bound for the logarithm of a Hecke (L)-value at the integer (k). -/
def New.pairLiftEulerLogBound (E : Type) [Field E] [NumberField E] (k : ℕ) : ℝ :=
  2 * (finrank ℚ E : ℝ) * (2 : ℝ) ^ (2 - (k : ℝ))

/-- The partial (L)-value is nonzero for (k ge 2). Its logarithm bounds the error from below,
and for a zero weight the Weyl dimension is one, giving the corresponding upper bound. -/
lemma New.pairLiftLogError_spec {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (Y : ThetaLift.LValueData E n) {k : ℕ} (hk : 2 ≤ k) :
    Y.u1Char⁻¹.L Y.places k ≠ 0 ∧
      -pairLiftEulerLogBound E k ≤ pairLiftLogError Y k ∧
        ((∀ τ : InfinitePlace E, Y.rowLength τ = 0) →
          pairLiftLogError Y k ≤ pairLiftEulerLogBound E k) := by
  let ℓ : ℂ := Y.u1Char⁻¹.L Y.places k
  let d : ℕ := card (WeylIndex n Y.descentPair.columnCount)
  have hd_pos : 0 < d := NeZero.pos _
  obtain ⟨hℓ_ne : ℓ ≠ 0, h_log⟩ :=
    eulerProd_ne_zero_and_abs_log_norm_le Y.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le
      (σ := (k : ℝ)) (by exact_mod_cast hk) le_rfl
  obtain ⟨h_log_ge, h_log_le⟩ :
      -pairLiftEulerLogBound E k ≤ log ‖ℓ‖ ∧ log ‖ℓ‖ ≤ pairLiftEulerLogBound E k :=
    abs_le.1 h_log
  refine ⟨hℓ_ne, ?_, fun h_zero ↦ ?_⟩
  · change -pairLiftEulerLogBound E k ≤ log d + log ‖ℓ‖
    linarith [log_natCast_nonneg d]
  · have hd_le : d ≤ 1 := card_le_one_iff.2 fun _ _ ↦
      linearIndependent_nablaBasis (R := ℂ).injective (by simp [Exchange.nablaBasis_eq_one, h_zero])
    change log d + log ‖ℓ‖ ≤ _
    simpa [hd_le.antisymm hd_pos] using h_log_le

/-- The constant term in the logarithm of the squared norm of the pair lift. -/
noncomputable def New.pairLiftLogConstant {E : Type} [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] (S : LevelPlaces E) : ℝ :=
  log ‖pairLiftVolumeFactor E n‖ + log (∏ i : S.ChosenIndex, ((S.chosenPlace i).q - 1) : ℕ)

/-- The squared norm of a pair lift of rank `2 * k` with `2 ≤ k` and no twist places is nonzero.
Its logarithm is the constant for the rank and level places, plus the Weyl and (L)-value error
and the sum of the logarithms of the row-length factorials. -/
lemma New.pairLiftLogConstant_spec {E : Type} [Field E] [CMType E] [WeilData E] (n : Type)
    [Fintype n] [DecidableEq n] (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex) :
    ∀ (Y : LValueData E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      inner ℂ Y.pairLift Y.pairLift ≠ 0 ∧
        log ‖inner ℂ Y.pairLift Y.pairLift‖ =
          pairLiftLogConstant n S + pairLiftLogError Y k +
            ∑ τ : InfinitePlace E, log (Y.rowLength τ).factorial := by
  let C := pairLiftVolumeFactor E n
  let unitsCard : ℕ := ∏ i : S.ChosenIndex, ((S.chosenPlace i).q - 1)
  rintro Y k rfl h_card hk
  let ℓ : ℂ := Y.u1Char⁻¹.L Y.places k
  let d : ℕ := card (WeylIndex n Y.descentPair.columnCount)
  have h_unitsCard_pos : 0 < unitsCard := by simp [unitsCard]
  have hd_pos : 0 < d := NeZero.pos _
  have hℓ_ne : ℓ ≠ 0 := (pairLiftLogError_spec Y hk).1
  obtain ⟨hC_ne, h_inner⟩ : C ≠ 0 ∧ inner ℂ Y.pairLift Y.pairLift =
      C * unitsCard * hookNumber Y.descentPair.columnCount (rankAt fun _ ↦ n) * d * ℓ *
        (∏ i : Y.TwistIndex, (Y.twistPlace i).q : ℕ) ^ (card n - 1) :=
    Y.inner_pairLift_self_eq_L h_card.symm hk
  have h_norm : ‖inner ℂ Y.pairLift Y.pairLift‖ =
      ‖C‖ * unitsCard * (∏ τ : InfinitePlace E, (Y.rowLength τ).factorial : ℝ) * d * ‖ℓ‖ := by
    rw [h_inner, hookNumber_eq_prod_factorial, prod_empty fun i ↦ (Y.twistPlace i).q]
    simp
  refine ⟨norm_pos_iff.1 (by rw [h_norm]; positivity), ?_⟩
  change log _ = (log ‖C‖ + log unitsCard) + (log d + log ‖ℓ‖) + _
  rw [h_norm, ← log_prod (fun _ _ ↦ by positivity)]
  simp (disch := positivity) only [log_mul]
  ring

/-- The logarithmic contribution of a derivative of order `j` at level `M`. -/
noncomputable def CyclotomicTower.Parameters.jetLogSize (P : Parameters) (s M j : ℕ) : ℝ :=
  log j.factorial + j * log (M / P.bigOmega s)

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

local notation "Pair" => ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper

/-- The additive term common to the logarithms for one embedding, rank and level. -/
private lemma exists_common_log_norm_term_atLevel
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (generator : 𝓞 P.K) {M : ℕ} [NeZero M]
    (h_generator : generator * star generator = (M : 𝓞 P.K)) (σ : Gal(ℂ/K P)) :
    ∃ c : ℝ, ∀ (p : Pair) (H : p.HasLiftRank n)
      (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1),
      let X := ClassField.CriticalPair.lValueData H ϑ places h_unramified
      log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2)‖ =
        c + pairLiftLogError (X.conj σ) p.z +
          ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) := by
  obtain ⟨a, ha_pos : 0 < a, h_conj⟩ :=
    LValueData.exists_norm_map_inner_jetScaledPairLift_eq_mul n places h_no_twist σ
  let c := pairLiftLogConstant n places
  have h_size := pairLiftLogConstant_spec n places h_no_twist
  let vacuumFactor : ℝ := ‖σ (‖P.vacuumScale s ^ card n‖ ^ 2 : ℝ)‖
  have h_vacuumFactor_pos : 0 < vacuumFactor := by simp [vacuumFactor]
  refine ⟨log vacuumFactor + log a + c, fun p H h_unramified ↦ ?_⟩
  intro X
  let Y := X.conj σ
  have h_deg (τ : P.Φ s) : Y.rowLength (placePerm s σ τ) = p.negWeight τ - p.z := by
    simp [Y, X, LValueData.conj]
  let N : ℝ := ‖inner ℂ Y.pairLift Y.pairLift‖
  have h_inner : ‖σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift)‖ =
      (√(P.bigOmega s))⁻¹ ^ (2 * p.rowLengthSum) * a * N := h_conj X p.z rfl H.1
  let r := pairLiftLogError Y p.z
  obtain ⟨h_ne, h_log : log N = c + r + ∑ τ : P.Φ s, log (Y.rowLength τ).factorial⟩ :=
    h_size Y p.z rfl H.1 H.2
  have hN_pos : 0 < N := norm_pos_iff.2 h_ne
  have h_norm_pi : ‖star (generator : ℂ)‖ ^ 2 = (M : ℝ) :=
    norm_embedding_sq_of_mul_star_eq_natCast (ComplexEmbedding.conjugate P.K.val.toRingHom)
      (a := (generator : P.K)) (by simpa using congrArg (algebraMap (𝓞 P.K) P.K) h_generator)
  have h_norm :
      ‖σ (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2)‖ =
        vacuumFactor * M ^ p.rowLengthSum *
          ((√(P.bigOmega s))⁻¹ ^ (2 * p.rowLengthSum) * a * N) := by
    rw [ClassField.CriticalPair.norm_normalizedPairLiftAtLevel_sq_eq_mul_inner
      H ϑ places h_unramified _ h_norm_pi, map_mul, norm_mul, h_inner]
    simp [vacuumFactor, N]
  have h_fact : ∑ τ : P.Φ s, log (Y.rowLength τ).factorial = ∑ τ : P.Φ s,
    log (p.negWeight τ - p.z).factorial := by
    simp only [← h_deg, Equiv.sum_comp (placePerm s σ) fun τ ↦ log (Y.rowLength τ).factorial]
  have hΩ_pos : 0 < P.bigOmega s := bigOmega_pos
  have hM_pos : 0 < M := NeZero.pos _
  have h_jet : ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) = ∑ τ : P.Φ s,
    log (p.negWeight τ - p.z).factorial +
      p.rowLengthSum * (log M - log (P.bigOmega s)) := by
    simp [jetLogSize, Finset.sum_add_distrib, Finset.sum_mul, log_div, hΩ_pos.ne', hM_pos.ne']
  rw [h_norm, h_jet]
  simp (disch := positivity) only [log_mul, log_pow, log_inv, log_sqrt, h_log, h_fact]
  push_cast
  ring

/-- In the logarithmic difference of normalized lifts of the same rank and level, the common
rank- and level-dependent term cancels. -/
protected lemma ClassField.CriticalPair.log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (generator : 𝓞 P.K) {M : ℕ} [NeZero M]
    (h_generator : generator * star generator = (M : 𝓞 P.K)) (σ : Gal(ℂ/K P)) (p q : Pair)
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n)
    (h_p : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (h_q : ∀ w ∉ places.places, q.tamePart w * ϑ.tamePart w = 1) :
    let Xp := ClassField.CriticalPair.lValueData hp ϑ places h_p
    let Xq := ClassField.CriticalPair.lValueData hq ϑ places h_q
    log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hp ϑ places h_p generator‖ ^ 2)‖ -
        log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hq ϑ places h_q generator‖ ^ 2)‖ =
      (pairLiftLogError (Xp.conj σ) p.z - pairLiftLogError (Xq.conj σ) q.z) +
      ((∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z)) -
        ∑ τ : P.Φ s, P.jetLogSize s M (q.negWeight τ - q.z)) := by
  obtain ⟨c, h⟩ :=
    exists_common_log_norm_term_atLevel places h_no_twist ϑ generator h_generator σ (n := n)
  rw [h p hp h_p, h q hq h_q]
  ring

end AlgebraicPartConjugates

end
