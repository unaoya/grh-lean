module

public import KeyTheorems.GoodTwists.LocalLoss.CrystallineCocycles

/-!
# Kummer chart letters for a CM field

A letter is the value of a primitive residue-field root of unity under a coefficient
embedding. For an unramified chart, two equal letters give the same complex embedding
of the CM field. The letters record the distinguished infinite places and their CM
signs, with a Frobenius spacing condition read on the prime-to-`p` part of a root of
unity.

## Relation to the literature

Source: new. Letters of Kummer charts for a CM field, used in the local bounds of this proof.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Selmer Period Lift CoeffRing Module Nat NeZero NumberField Data Finset

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- A relation between two letters determines the action on roots of unity: if `ζ` in `O` is a
primitive `N`-th root of unity and `g' ζ = (g ζ) ^ n`, then `g' g⁻¹` raises every `N`-th root of
unity to the power `n`. -/
lemma GoodTwists.Selmer.smul_eq_pow_of_coefficientEmbedding_eq_pow {p N n : ℕ} [ThePrime p] [NeZero N]
    {O : CoeffRing p} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ N) {g g' : Gp p}
    (h_pow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ n) :
    ∀ z : PadicAlgCl p, z ^ N = 1 → (g' * g⁻¹) • z = z ^ n := by
  have h_prim : IsPrimitiveRoot (g ζ) N :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).map_of_injective g.injective
  have h_smul : (g' * g⁻¹) • g ζ = g ζ ^ n := by simpa [coefficientEmbedding, ← map_pow] using h_pow
  exact cyclotomicCharMod_eq_iff.mp (cyclotomicCharMod_eq_of_isPrimitiveRoot h_prim h_smul)

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- Let `𝒥.toGp : Γ → G_p` be an open embedding onto the elements of `G_p = Gal(ℚ̄_p / ℚ_p)` that
fix `e E`. Let `k` be a Kummer chart of `Γ` (a subring `W(𝔽_{p^f})⟦z⟧` of `A_inf` adapted to `Γ`)
that is unramified, with `f = k.f`, and let `ζ` in `O` be a primitive `(p ^ f - 1)`-th root of
unity. If `g ζ = g' ζ`, where `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O ⊆ ℚ̄_p`
into `ℂ_p`, then `g` and `g'` give the same complex embedding of `E`. -/
lemma GoodTwists.Selmer.complexEmbeddingOf_eq_of_coefficientEmbedding_eq {E : Type} [Field E]
    {p : ℕ} [ThePrime p] [PadicIso p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : E →+* PadicAlgCl p} (h_group : IsCompletionGroup e 𝒥.toGp) {k : KummerChart ⟨Γ⟩}
    (h_un : k.IsUnramified) {O : CoeffRing p} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (p ^ k.f.val - 1))
    {g g' : Gp p} (h_eq : coefficientEmbedding O g ζ = coefficientEmbedding O g' ζ) :
    complexEmbeddingOf e g = complexEmbeddingOf e g' := by
  -- The element `g g'⁻¹` fixes the constants `W(𝔽_{p^f})` of the chart (`FixesLambda`) and the
  -- image `theta k.z = -p` of its variable, so it lies in the image of `Γ`.
  have h_roots : ∀ z : PadicAlgCl p, z ^ (p ^ k.f.val - 1) = 1 → (g * g'⁻¹) • z = z ^ 1 :=
    smul_eq_pow_of_coefficientEmbedding_eq_pow hζ (h_eq.trans (pow_one _).symm)
  have h_const : FixesLambda k.f (g * g'⁻¹) :=
    (fixes_roots_iff_fixesLambda _).mp (by simpa using h_roots)
  have h_z : (g * g'⁻¹) • theta k.z = theta k.z := by
    obtain ⟨hE : k.E = k.z + p, -⟩ := h_un
    rw [← sub_eq_iff_eq_add.mpr hE]
    simp [k.theta_E]
  have h_mem : g * g'⁻¹ ∈ 𝒥.toGp.range := k.chart_isChartOf _ ⟨h_const, h_z⟩
  exact h_group.complexEmbeddingOf_eq_iff.mpr h_mem

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- If a Frobenius `F` for `p ^ f` (`IsFrob (intQpBar p) (p ^ f) F`) fixes a primitive `N`-th root
of unity `z`, then `z ^ p ^ v` is an `(p ^ f - 1)`-th root of unity. Here `v = N.factorization p` is
the `p`-adic valuation of `N`, so `z ^ p ^ v` has order prime to `p`. -/
lemma GoodTwists.Selmer.pow_ordProj_pow_sub_one_eq_one {p N : ℕ} [hp : ThePrime p] [NeZero N] {f : ℕ+}
    {F : Gp p} (hF : IsFrob (intQpBar p) (p ^ f.val) F) {z : PadicAlgCl p}
    (hz : IsPrimitiveRoot z N) (h_fix : F z = z) :
    (z ^ p ^ N.factorization p) ^ (p ^ f.val - 1) = 1 := by
  set ξ : PadicAlgCl p := z ^ p ^ N.factorization p with hξ
  have h_prim : IsPrimitiveRoot ξ (N / p ^ N.factorization p) :=
    hz.pow_of_dvd (NeZero.ne _) (ordProj_dvd N p)
  have h_frob : F ξ = ξ ^ p ^ f.val :=
    apply_eq_pow_of_isFrob hF (not_dvd_ordCompl hp.out (NeZero.ne N)) h_prim.pow_eq_one
  have h_mul : ξ ^ (p ^ f.val - 1) * ξ = ξ := by
    rw [pow_sub_one_mul (NeZero.ne _), ← h_frob, hξ, map_pow, h_fix]
  exact (mul_eq_right₀ (pow_ne_zero _ (hz.ne_zero (NeZero.ne N)))).1 h_mul

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- For an embedding of a CM field into `ℚ̄_p`, the letters of a Kummer chart record membership
in a specified set of infinite places and the corresponding CM sign. When inertia fixes the
field, the letters distinguish its complex embeddings. At the other primes the sign on the
specified set is constant. Its spacing is measured by the action on the prime-to-`p` part of
a primitive root of unity in the field. -/
lemma GoodTwists.Selmer.eventually_exists_lettersReadThick {E : Type} [Field E] [CMType E] {p : ℕ}
    [ThePrime p] [PadicIso p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : E →+* PadicAlgCl p} (h_group : IsCompletionGroup e 𝒥.toGp)
    {conductor threshold halfGap rootOrder : ℕ} [NeZero rootOrder]
    {thick : Set (InfinitePlace E)} {ξ : E} (hξ : IsPrimitiveRoot ξ rootOrder)
    (h_degree : Nat.card (E →+* ℂ) ≤ halfGap)
    (h_inertia : ¬p ∣ conductor → inertiaGroup (Gp p) (intQpBar p) ≤ 𝒥.toGp.range)
    (h_small : p ∣ conductor → p ≤ threshold) (h_seven : ¬p ∣ conductor → 7 ≤ p)
    (h_sign_const : p ∣ conductor → ∀ {g g' : Gp p},
      InfinitePlace.mk (complexEmbeddingOf e g) ∈ thick →
      InfinitePlace.mk (complexEmbeddingOf e g') ∈ thick →
      cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g'))
    (h_sparse : p ≤ threshold → ∀ {a b : ℕ},
      a ∈ Icc 1 (p.log (halfGap ^ 3)) → b ∈ Icc 1 (p.log (halfGap ^ 3)) →
      ∀ {g₀ g₁ g₂ : Gp p}, InfinitePlace.mk (complexEmbeddingOf e g₀) ∈ thick →
      InfinitePlace.mk (complexEmbeddingOf e g₂) ∈ thick →
      (g₂ * g₀⁻¹) (e ξ ^ p ^ rootOrder.factorization p) =
        (e ξ ^ p ^ rootOrder.factorization p) ^ p ^ (a + b) →
      (g₂ * g₁⁻¹) (e ξ ^ p ^ rootOrder.factorization p) =
        (e ξ ^ p ^ rootOrder.factorization p) ^ p ^ b →
      InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ thick) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
        LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding O g ζ)
          (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ thick)
          (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) threshold halfGap T s := by
  classical
  -- The letter of `g` is `g ζ`, with `ζ` a primitive `(p^f - 1)`-th root of unity. If `p` is prime
  -- to the conductor, the chart is unramified and the letter determines the embedding of `g`.
  -- Otherwise `p` is small and all b-place embeddings have the same sign.
  obtain ⟨k, -, h_index : k.e * k.f = 𝒥.toGp.range.index,
      h_unram : inertiaGroup (Gp p) (intQpBar p) ≤ 𝒥.toGp.range → k.IsUnramified,
      F, hF_mem : F ∈ 𝒥.toGp.range, hF : IsFrob (intQpBar p) (p ^ k.f.val) F⟩ :=
    exists_kummerChart Γ
  have h_un (h_cond : ¬p ∣ conductor) : k.IsUnramified := h_unram (h_inertia h_cond)
  have hξ_prime_to_p : (e ξ ^ p ^ rootOrder.factorization p) ^ (p ^ k.f.val - 1) = 1 :=
    pow_ordProj_pow_sub_one_eq_one hF (hξ.map_of_injective e.injective) ((h_group.2 F).1 hF_mem ξ)
  filter_upwards [eventually_exists_isPrimitiveRoot (p ^ k.f.val - 1)] with O ⟨ζ, hζ⟩
  have h_root : ζ ^ Nat.card (k.Letter (Γ := ⟨Γ⟩)) = 1 := by
    simp [KummerChart.Letter, Nat.card_units, card_flatFq, hζ.pow_eq_one]
  let letter (g : Gp p) : ℂ_[p] := coefficientEmbedding O g ζ
  have h_emb (h_cond : ¬p ∣ conductor) (g g' : Gp p)
      (h_letter : letter g = letter g') :
      complexEmbeddingOf e g = complexEmbeddingOf e g' :=
    complexEmbeddingOf_eq_of_coefficientEmbedding_eq h_group (h_un h_cond) hζ h_letter
  -- A letter is a b-place letter if it is the letter of a `g` at a b-place. The sign of a letter
  -- `z` is positive when it is read at a positive embedding.
  let reads (z : ℂ_[p]) (g : Gp p) : Prop :=
    if p ∣ conductor then .mk (complexEmbeddingOf e g) ∈ thick else letter g = z
  refine ⟨k, ⟨ζ, h_root⟩, fun z ↦ ∃ g : Gp p,
    .mk (complexEmbeddingOf e g) ∈ thick ∧ letter g = z,
    fun z ↦ if ∃ g, reads z g ∧ cmSign (complexEmbeddingOf e g) = 1 then 1 else -1,
    ⟨h_index, ?_, fun g hg ↦ ?_, fun g hg ↦ ?_, ?_, ?_⟩⟩
  · -- The index `e f` counts the embeddings in an orbit, so it is at most the degree of `E`.
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, h_index, h_group.index_eq_card_range,
      Finite.card_subtype_le, h_degree]
  · -- The letters read whether `g` is a b-place: a `g` that is not a b-place has `Q < p`, so its
    -- letter determines its embedding.
    refine ⟨fun h_thick ↦ ⟨g, h_thick, rfl⟩, fun ⟨g', h_thick, h_letter⟩ ↦ ?_⟩
    obtain h_thick' | hℓ := hg
    · exact h_thick'
    · rwa [← h_emb (fun h ↦ hℓ.not_ge (h_small h)) g' g h_letter]
  · have h_self : reads (letter g) g := by
      by_cases h_cond : p ∣ conductor
      · simpa [reads, h_cond] using hg.resolve_right (h_small h_cond).not_gt
      · simp [reads, h_cond]
    have h_sign (g' : Gp p) (hr : reads (letter g) g') :
        cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
      by_cases h_cond : p ∣ conductor
      · exact h_sign_const h_cond (by simpa [reads, h_cond] using h_self)
          (by simpa [reads, h_cond] using hr)
      · exact congrArg cmSign (h_emb h_cond g' g (by simpa [reads, h_cond] using hr)).symm
    split_ifs with h_pos
    · obtain ⟨g', hr, hs⟩ := h_pos
      exact (h_sign g' hr).trans hs
    · exact (Int.units_eq_one_or _).resolve_left fun hp ↦ h_pos ⟨g, h_self, hp⟩
  · -- The chart is unramified, or all letters have one sign.
    by_cases h_cond : p ∣ conductor
    · -- Here `reads z` does not depend on `z`.
      exact .inr ⟨h_small h_cond, by simp [reads, h_cond]⟩
    · exact .inl ⟨h_un h_cond, h_seven h_cond⟩
  · -- Transfer the two steps of the orbit to the prime-to-`p` part of the specified root.
    rintro hℓ z a ha b hb ⟨g₀, h_mem₀, rfl⟩ ⟨g₁, h_mem₁, hg₁⟩ ⟨g₂, h_mem₂, hg₂⟩
    have hg₂₁ : letter g₂ = letter g₁ ^ p ^ b := by rw [hg₂, hg₁, pow_add, pow_mul]
    exact h_sparse hℓ ha hb h_mem₀ h_mem₂
      (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂ _ hξ_prime_to_p)
      (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂₁ _ hξ_prime_to_p) h_mem₁
