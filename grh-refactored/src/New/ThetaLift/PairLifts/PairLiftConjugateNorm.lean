module

public import New.ThetaLift.PairLifts.PairLiftGaloisEquivariance
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import New.NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm
public import New.NumberTheory.Fields.FieldSizes.JetSizeBound
public import Lib.GLn.SchurModule.SchurOrthogonality

/-!
# Galois conjugates of the squared norm of a pair lift

`New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` estimates the
absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm of the lift for the trivial
twist. A conjugate of the squared norm is a multiple of the squared norm of the lift for the
conjugate character, and this is an `L`-value times explicit factors.
-/

@[expose] public section

noncomputable section

section AlgebraicPartConjugates

open Real Fintype New Parameters LValueData NumberField Module

/-- For `σ ∈ Aut(ℂ/K)` the map `star ∘ σ ∘ star` lies in `Aut(ℂ/K)`, and it permutes the infinite
places of `P.E s`, the CM field of index `s` in the tower over `K`, as `σ` does (`placePerm`). -/
noncomputable def New.Parameters.starConjugateEmbedding {P : Parameters} (σ : Gal(ℂ/K P)) : Gal(ℂ/K P) :=
  { starRingAut * σ.toRingEquiv * starRingAut with
    commutes' := fun x ↦ by simpa using congrArg star (σ.commutes (star x)) }

/-- Conjugating an embedding by complex conjugation preserves its permutation of infinite places. -/
lemma New.Parameters.starConjugateEmbedding_spec {P : Parameters} (s : ℕ)
    (σ : Gal(ℂ/K P)) :
    let σ' := New.Parameters.starConjugateEmbedding σ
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
lemma New.LValueData.conj_starConjugateEmbedding {P : Parameters} {s : ℕ} {n : Type}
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

/-- Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`,
let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. Let `A` be
`jetScale ^ J` times the lift of `ν ϑ` to `U(n)` without scaling. The normalised lift
`φ = normalizedPairLift H ϑ` is `vacuumScale ^ card n * (star piMBar) ^ J` times `A`, where `piMBar` is an
integer of `K` of norm `M = D.M`. Hence `‖φ‖² = ‖vacuumScale ^ card n‖² * M ^ J * ⟪A, A⟫`. -/
lemma New.Data.CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    let A : (lValueData H ϑ).descentPair.FormV :=
      (lValueData H ϑ).jetScaledPairLift
    (‖normalizedPairLift H ϑ‖ ^ 2 : ℂ) =
      (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) * D.M ^ p.rowLengthSum * inner ℂ A A := by
  intro A
  have h_smul :
      normalizedPairLift H ϑ = (P.vacuumScale D.towerExp ^ card n * star (D.piMBar : ℂ) ^ p.rowLengthSum) •
        A := by
    dsimp only [A, LValueData.jetScaledPairLift]
    rw [normalizedPairLift, mul_pow, ← mul_assoc, mul_smul]
  have h_norm : ‖normalizedPairLift H ϑ‖ ^ 2 =
      ‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 * D.M ^ p.rowLengthSum * ‖A‖ ^ 2 := by
    have h_pi : ‖star (D.piMBar : ℂ)‖ ^ 2 = D.M := D.norm_map_star_piMBar_sq 1
    rw [h_smul, norm_smul, norm_mul, norm_pow (star _), mul_pow, mul_pow, pow_right_comm, h_pi]
  rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, h_norm]
  simp

/-- The Galois conjugate of the self-pairing of the jet-scaled lift. The constants come from
`LValueData.map_pairLift` for `σ` and `starConjugateEmbedding σ` and are uniform over the
critical pairs. The two conjugations give the same data and the multiplier ratios cancel. -/
lemma New.Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul {P : Parameters}
    (D : Data P) (n : Type) [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 D.E)) (t' l' : ℂ) (u' : unitary (𝔸 D.E)),
      ‖t‖ = (√(P.bigOmega D.towerExp))⁻¹ ∧ ‖t'‖ = (√(P.bigOmega D.towerExp))⁻¹ ∧
      l ≠ 0 ∧ l' ≠ 0 ∧ ∀ (p : D.CriticalPair) (H : p.HasLiftRank n),
        let X := lValueData H TameChar.one
        let A := X.jetScaledPairLift
        let Y := X.conj σ
        σ (inner ℂ A A) =
          star (t' ^ p.rowLengthSum * (l' * Y.descentPair.charV.val u')) *
            (t ^ p.rowLengthSum * (l * Y.descentPair.charV.val u)) *
            inner ℂ Y.pairLift Y.pairLift := by
  -- Both `σ` and `σ' = star ∘ σ ∘ star` carry `A` to a constant times `multiplierRatio` times the
  -- lift for the conjugate character `ν` (`LValueData.map_pairLift`).
  have spec := starConjugateEmbedding_spec D.towerExp σ
  set σ' := starConjugateEmbedding σ
  obtain ⟨hσ', h_perm⟩ := spec
  obtain ⟨t, c, u, ht : ‖t‖ = (√(P.bigOmega D.towerExp))⁻¹, hc : c ≠ 0, h_law⟩ :=
    map_pairLift n (D.levelPlaces .one) ⟨nofun⟩ σ
  obtain ⟨t', c', u', ht' : ‖t'‖ = (√(P.bigOmega D.towerExp))⁻¹, hc' : c' ≠ 0, h_law'⟩ :=
    map_pairLift n (D.levelPlaces .one) ⟨nofun⟩ σ'
  refine ⟨t, c, u, t', c', u', ht, ht', hc, hc', fun p H ↦ ?_⟩
  intro X A Y
  have hY : X.conj σ' = Y := X.conj_starConjugateEmbedding σ
  let toPair (h : Gf D.E n) : Gf D.E (n × Unit) :=
    (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).2
  have h_map (h : Gf D.E n) (i : WeylIndex n X.descentPair.columnCount) :
      σ (A h i) = t ^ p.rowLengthSum * (c * Y.descentPair.charV.val u) *
        multiplierRatio σ (toPair h) *
        Y.pairLift h fun τ ↦ i ((placePerm D.towerExp σ).symm τ) :=
    h_law (X := X) rfl H.1 h i
  have h_map' (h : Gf D.E n) (i : WeylIndex n X.descentPair.columnCount) :
      star (σ (star (A h i))) =
        t' ^ p.rowLengthSum * (c' * Y.descentPair.charV.val u') * multiplierRatio σ' (toPair h) *
          Y.pairLift h fun τ ↦ i ((placePerm D.towerExp σ).symm τ) := by
    have h_perm' : placePerm D.towerExp σ' = placePerm D.towerExp σ := h_perm
    -- Transport the tableau along the equality of the two permuted weights.
    let value (Z : LValueData D.E n) (e : Equiv.Perm D.Φ)
        (h_weight : Z.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e.symm τ)) : ℂ :=
      Z.pairLift h (h_weight.symm ▸ (fun τ ↦ i (e.symm τ) :
        WeylIndex n (fun τ ↦ X.descentPair.columnCount (e.symm τ))))
    have value_congr {Z₁ Z₂ : LValueData D.E n} {e₁ e₂ : Equiv.Perm D.Φ}
        (hZ : Z₁ = Z₂) (he : e₁ = e₂)
        (h₁ : Z₁.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e₁.symm τ))
        (h₂ : Z₂.descentPair.columnCount = fun τ ↦ X.descentPair.columnCount (e₂.symm τ)) :
        value Z₁ e₁ h₁ = value Z₂ e₂ h₂ := by
      cases hZ
      cases he
      rfl
    have h_value : (X.conj σ').pairLift h (fun τ ↦ i ((placePerm D.towerExp σ').symm τ)) =
        Y.pairLift h (fun τ ↦ i ((placePerm D.towerExp σ).symm τ)) :=
      value_congr hY h_perm' rfl rfl
    have h_char : (X.conj σ').descentPair.charV = Y.descentPair.charV :=
      congrArg (fun Z : LValueData D.E n ↦ Z.descentPair.charV) hY
    exact (hσ' _).symm.trans (by simpa only [h_value, h_char] using h_law' (X := X) rfl H.1 h i)
  -- The factors `multiplierRatio` for `σ` and `σ'` cancel in the inner product.
  have h_cancel (h : Gf D.E n) :
      multiplierRatio σ (toPair h) * star (multiplierRatio σ' (toPair h)) = 1 := by
    simpa [hσ', multiplierRatio, div_mul_div_comm, div_eq_one_iff_eq, finMultiplier_ne_zero] using
      map_finMultiplier_mul_conj σ (toPair h)
  exact LevelPlaces.map_inner_self_eq σ A h_map h_map' h_cancel

/-- Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the
parameters `P`. There is a constant `a > 0` with the following property. Let `p = (ν, z)` be a pair
with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`, and let
`J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. Let `A` be `jetScale ^ J` times the lift for the
data `X` of `p` at the trivial twist. Then `‖σ ⟪A, A⟫‖` is `Ω ^ (-J) * a` times the squared norm of
the lift for `X.conj σ`. Here `Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1,
χ_K)) 2π / rd_E`, with Euler's constant `γ` and the root discriminant `rd_E` of `D.E`.
The proof uses `starConjugateEmbedding`. -/
lemma New.Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul {P : Parameters} (D : Data P)
    (n : Type) [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (p : D.CriticalPair) (H : p.HasLiftRank n),
      let X := lValueData H TameChar.one
      let A := X.jetScaledPairLift
      let Y := X.conj σ
      ‖σ (inner ℂ A A)‖ = (√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a *
        ‖inner ℂ Y.pairLift Y.pairLift‖ := by
  obtain ⟨t, l, u, t', l', u', ht, ht', hl, hl', h_inner⟩ :=
    exists_map_inner_jetScaledPairLift_eq_mul D n σ
  refine ⟨‖l'‖ * ‖l‖, by positivity, fun p H ↦ ?_⟩
  simp only [h_inner p H, norm_mul, norm_star, norm_pow, ht, ht', Circle.norm_coe]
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
    [Fintype n] [DecidableEq n] (Y : New.LValueData E n) {k : ℕ} (hk : 2 ≤ k) :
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

/-- The volume factor in the squared norm of an unnormalized pair lift from `U(1)` to `U(n)`.
It is the product of the two quotient volumes on the standard spaces, divided by the Euler product
of `placeSign` evaluated at `card n / 2`. -/
noncomputable def New.pairLiftVolumeFactor (E : Type) [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] : ℂ :=
  (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ /
    eulerProd (K := E) placeSign (card n / 2 : ℕ)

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

/-- The additive term common to the logarithms for one embedding, rank and level. -/
private lemma New.Data.CriticalPair.exists_common_log_norm_term {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ c : ℝ, ∀ (p : D.CriticalPair) (H : p.HasLiftRank n),
      log ‖σ (‖normalizedPairLift H TameChar.one‖ ^ 2)‖ =
        c + pairLiftLogError ((lValueData H TameChar.one).conj σ) p.z +
          ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z) := by
  -- `‖φ‖²` is an explicit multiple of `⟪A, A⟫`, whose conjugate is a multiple of the squared norm
  -- of the lift for conjugate data `Y`.
  obtain ⟨a, ha_pos : 0 < a, h_conj⟩ := exists_norm_map_inner_jetScaledPairLift_eq_mul D n σ
  let c := pairLiftLogConstant n (D.levelPlaces .one)
  have h_size := pairLiftLogConstant_spec n (D.levelPlaces .one) ⟨nofun⟩
  let vacuumFactor : ℝ := ‖σ (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ)‖
  have h_vacuumFactor_pos : 0 < vacuumFactor := by simp [vacuumFactor]
  refine ⟨log vacuumFactor + log a + c, fun p H ↦ ?_⟩
  let X := lValueData H TameChar.one
  let Y := X.conj σ
  have h_deg (τ : D.Φ) : Y.rowLength (placePerm D.towerExp σ τ) = p.negWeight τ - p.z := by
    simp [Y, X, LValueData.conj]
  let N : ℝ := ‖inner ℂ Y.pairLift Y.pairLift‖
  have h_inner : ‖σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift)‖ =
      (√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a * N := h_conj p H
  let r := pairLiftLogError Y p.z
  obtain ⟨h_ne, h_log : log N = c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial⟩ :=
    h_size Y p.z rfl H.1 H.2
  have hN_pos : 0 < N := norm_pos_iff.2 h_ne
  have h_norm : ‖σ (‖normalizedPairLift H .one‖ ^ 2)‖ =
      vacuumFactor * D.M ^ p.rowLengthSum *
        ((√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a * N) := by
    rw [norm_normalizedPairLift_sq_eq_mul_inner, map_mul, norm_mul, h_inner]
    simp [vacuumFactor, N]
  have h_fact : ∑ τ : D.Φ, log (Y.rowLength τ).factorial = ∑ τ : D.Φ,
    log (p.negWeight τ - p.z).factorial := by
    simp only [← h_deg, Equiv.sum_comp (placePerm D.towerExp σ) fun τ ↦
      log (Y.rowLength τ).factorial]
  have hΩ_pos : 0 < P.bigOmega D.towerExp := bigOmega_pos
  have hM_pos : 0 < D.M := NeZero.pos _
  have h_jet : ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z) = ∑ τ : D.Φ,
    log (p.negWeight τ - p.z).factorial +
      p.rowLengthSum * (log D.M - log (P.bigOmega D.towerExp)) := by
    simp [jetSize, Finset.sum_add_distrib, Finset.sum_mul, log_div, hΩ_pos.ne', hM_pos.ne']
  rw [h_norm, h_jet]
  simp (disch := positivity) only [log_mul, log_pow, log_inv, log_sqrt, h_log, h_fact]
  push_cast
  ring

/-- The logarithmic difference of normalized untwisted lifts of the same rank. The common
rank-dependent term in `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`
cancels in the difference. -/
lemma New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq
    {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) (p q : D.CriticalPair)
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) :
    log ‖σ (‖normalizedPairLift hp TameChar.one‖ ^ 2)‖ -
        log ‖σ (‖normalizedPairLift hq TameChar.one‖ ^ 2)‖ =
      (pairLiftLogError ((lValueData hp TameChar.one).conj σ) p.z -
        pairLiftLogError ((lValueData hq TameChar.one).conj σ) q.z) +
      ((∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z)) -
        ∑ τ : D.Φ, D.jetSize (q.negWeight τ - q.z)) := by
  obtain ⟨c, h⟩ := exists_common_log_norm_term D n σ
  rw [h p hp, h q hq]
  ring

end AlgebraicPartConjugates

end
