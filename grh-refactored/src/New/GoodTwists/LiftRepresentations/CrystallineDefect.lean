module

public import New.GoodTwists.LocalLoss.CrystallineCocycles
public import New.GoodTwists.LiftRepresentations.MainSummandWeights
public import New.GoodTwists.LiftRepresentations.LevelAndWeights
public import New.Setting.Sizes.Magnitudes

/-!
# The defect of the dual of a summand at a place above p

At a place above `p`, bound the normalised defect of the Tate dual of a summand in a
tame or crystalline class. The completion group is identified inside the Galois group
over `ℚ_p`. The bounds use the tame inertia polynomials or, in the crystalline case,
the separated windows of Hodge–Tate jumps.

## Main definitions and results

* `New.Selmer.IsSummandClass`: The lattices `L i` are the summands at a place above `p`, and `F`,
  `K`, `U` are the data of a class `New.Lift.InClass F K U` adapted to them. The summand `L none` is
  the main summand, of rank `r` and with jumps `J g` at `coefficientEmbedding O g`; the summand
  `L (some c)` has the single jump `c < t`.
* `New.Selmer.normLength_dualDefect_le_of_isSummandClass`: the defect is at most the index
  of the completion group times the rank and the specified allowance per basis vector.
  The allowance for a character is divided by the upper bound on the string length.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_p-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_p (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.
* `New.Selmer.CrystallineSizes`: the size conditions of the crystalline bound on its eight
  parameters.

## Relation to the literature

See `New.GoodTwists.Denominators.RibetElement` for related work. See `Lib.PadicHodge.BlochKato` for
sources.
-/

@[expose] public section

section OnePlaceDefect

open New Selmer Period Lift CoeffRing Module Nat NeZero NumberField Data Finset

/-- The signed far jumps are within `maxString` of `start + 2 * maxString`.
This puts the jumps and their Tate duals into opposite far windows. The low window
includes the jumps of the cyclotomic string and their Tate duals. -/
lemma New.Selmer.fitsWindows_and_image_neg_sub_one (sign : ℤˣ)
    {t maxString halfGap start : ℕ} {J : Multiset ℤ} {U : Finset ℤ}
    (ht : t ≤ maxString) (h_pos : 0 < maxString) (h_small : 3 * maxString ≤ halfGap)
    (hJ : ∀ u ∈ J, u.natAbs ≤ halfGap ^ 2 ∨
      |sign * u + (start + 2 * maxString : ℕ)| ≤ maxString)
    (hU : ∀ u ∈ U, u ∈ J ∨ ∃ c < t, u = (c : ℕ)) :
    FitsWindows (halfGap ^ 2 + 1) (-sign) start (4 * maxString) U ∧
      FitsWindows (halfGap ^ 2 + 1) sign start (4 * maxString)
        (U.image fun u : ℤ ↦ -u - 1) := by
  -- A member of `U` is low, or its signed value lies within `maxString` of the far window centre.
  have h_range (u : ℤ) (hu : u ∈ U) :
      u.natAbs ≤ halfGap ^ 2 ∨
      ((sign : ℤ) = 1 ∧ start + maxString ≤ -u ∧ -u ≤ start + 3 * maxString) ∨
      ((sign : ℤ) = -1 ∧ start + maxString ≤ u ∧ u ≤ start + 3 * maxString) := by
    obtain huJ | ⟨c, hc, rfl⟩ := hU u hu
    · obtain h_low | h_high := hJ u huJ
      · exact .inl h_low
      have hσ : (sign : ℤ) = 1 ∨ (sign : ℤ) = -1 := Int.isUnit_iff.1 sign.isUnit
      rw [abs_le] at h_high
      lia
    · rw [sq]
      have h_sq : halfGap ≤ halfGap * halfGap := halfGap.le_mul_self
      omega
  refine ⟨fun u hu ↦ ?_, forall_mem_image.2 fun u hu ↦ ?_⟩
  · specialize h_range u hu
    rw [Units.val_neg]
    omega
  · specialize h_range u hu
    omega

/-- If `2 ≤ h²`, the members `a` of `J` whose dual jump `-a - 1` lies in `[-h² - 1, h² + 1]` are
at most as many as those with `|a| ≤ 2 h²`, both counted with multiplicity. -/
lemma New.Selmer.sum_count_neg_sub_one_le {h : ℕ} (hh : 2 ≤ h ^ 2) (J : Multiset ℤ) :
    ∑ u ∈ Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1), Multiset.count (-u - 1) J ≤
      J.countP (·.natAbs ≤ 2 * h ^ 2) := by
  induction J using Multiset.induction with
  | empty => simp
  | cons a J ih =>
    -- The new member `a` is counted on the left at `u = -a - 1` only.
    have h_iff (u : ℤ) : -u - 1 = a ↔ u = -a - 1 := by omega
    simp only [Multiset.count_cons, Multiset.countP_cons, sum_add_distrib, h_iff, sum_ite_eq',
      mem_Icc]
    lia

/-- A relation between two letters determines the action on roots of unity: if `ζ` in `O` is a
primitive `N`-th root of unity and `g' ζ = (g ζ) ^ n`, then `g' g⁻¹` raises every `N`-th root of
unity to the power `n`. -/
lemma New.Selmer.smul_eq_pow_of_coefficientEmbedding_eq_pow {p N n : ℕ} [ThePrime p] [NeZero N]
    {O : CoeffRing p} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ N) {g g' : Gp p}
    (h_pow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ n) :
    ∀ z : PadicAlgCl p, z ^ N = 1 → (g' * g⁻¹) • z = z ^ n := by
  have h_prim : IsPrimitiveRoot (g ζ) N :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).map_of_injective g.injective
  have h_smul : (g' * g⁻¹) • g ζ = g ζ ^ n := by simpa [coefficientEmbedding, ← map_pow] using h_pow
  exact cyclotomicCharMod_eq_iff.mp (cyclotomicCharMod_eq_of_isPrimitiveRoot h_prim h_smul)

/-- Let `𝒥.toGp : Γ → G_p` be an open embedding onto the elements of `G_p = Gal(ℚ̄_p / ℚ_p)` that
fix `e E`. Let `k` be a Kummer chart of `Γ` (a subring `W(𝔽_{p^f})⟦z⟧` of `A_inf` adapted to `Γ`)
that is unramified, with `f = k.f`, and let `ζ` in `O` be a primitive `(p ^ f - 1)`-th root of
unity. If `g ζ = g' ζ`, where `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O ⊆ ℚ̄_p`
into `ℂ_p`, then `g` and `g'` give the same complex embedding of `E`. -/
lemma New.Selmer.complexEmbeddingOf_eq_of_coefficientEmbedding_eq {E : Type} [Field E]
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

/-- If a Frobenius `F` for `p ^ f` (`IsFrob (intQpBar p) (p ^ f) F`) fixes a primitive `N`-th root
of unity `z`, then `z ^ p ^ v` is an `(p ^ f - 1)`-th root of unity. Here `v = N.factorization p` is
the `p`-adic valuation of `N`, so `z ^ p ^ v` has order prime to `p`. -/
lemma New.Selmer.pow_ordProj_pow_sub_one_eq_one {p N : ℕ} [hp : ThePrime p] [NeZero N] {f : ℕ+}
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

/-- For an embedding of a CM field into `ℚ̄_p`, the letters of a Kummer chart record membership
in a specified set of infinite places and the corresponding CM sign. When inertia fixes the
field, the letters distinguish its complex embeddings. At the other primes the sign on the
specified set is constant. Its spacing is measured by the action on the prime-to-`p` part of
a primitive root of unity in the field. -/
lemma New.Selmer.eventually_exists_lettersReadThick {E : Type} [Field E] [CMType E] {p : ℕ}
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

/-- If the lift weights are separated from zero by more than the allowed width, every jump
of the main summand has absolute value at least half the half-gap. -/
lemma New.Selmer.IsMainSummandWeights.le_two_mul_natAbs {E : Type} [Field E] [CMType E]
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E} {r t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight r t J)
    (h_far : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      weights.halfGap / 2 + ranks.t < weights.weight i (InfinitePlace.mk σ))
    {σ : E →+* ℂ} {u : ℤ} (hu : u ∈ J σ) : weights.halfGap ≤ 2 * u.natAbs := by
  obtain ⟨i, hi, h_mem⟩ := hJ.exists_weightIndex
  obtain ⟨h_low, -⟩ | h_high := h_mem σ u hu
  · omega
  · have h_lt := lt_natAbs_of_abs_add_liftWeight_le (h_far i hi σ) h_high
    omega

/-- The lattices `L i` are the summands at a place above `p`, and `F`, `K`, `U` are the data of a
class `New.Lift.InClass F K U` adapted to them. The summand `L none` is the main summand, of rank
`r` and with jumps `J g` at `coefficientEmbedding O g`; the summand `L (some c)` has the single jump
`c < t`. -/
structure New.Selmer.IsSummandClass (levelPrime : Fin 2 → ℕ) (maxRank maxString : ℕ) {p : ℕ} [ThePrime p] {Γ : Type}
    [Group Γ] [𝒥 : OverGp Γ p] {O : CoeffRing p} (r : ℕ) (J : Gp p → Multiset ℤ) {t : ℕ}
    (L : Option (Fin t) → GalLattice O Γ) (F : Filter Γ) (K : Γ → Polynomial O → Prop)
    (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) : Prop where
  /-- The class is tame, with `p` one of the primes `levelPrime n`, or crystalline with no
  condition on inertia. -/
  tame_or_crystalline :
    (∃ n : Fin 2, p = levelPrime n ∧
      ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType p maxRank ((maxRank + maxString) * maxRank) (K s)) ∨
    (F = ⊤ ∧ K = ⊥)
  /-- For each `u ∈ U γ`, some summand `L i` has nonzero jump `u` at `γ`. -/
  jump_spec (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) (hu : u ∈ U γ) :
    ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0
  /-- The main summand has the jumps `J`. -/
  hasJumps_none (g : Gp p) : HasJumps (L none).ρ (coefficientEmbedding O g) (J g)
  /-- The summand `L (some c)` has the single jump `c`. -/
  hasJumps_some (c : Fin t) (g : Gp p) : HasJumps (L (some c)).ρ (coefficientEmbedding O g)
    {(c : ℤ)}
  /-- The main summand has rank `r`. -/
  finrank_none : finrank O (L none) = r

/-- The Tate dual of a crystalline main summand has few low jumps. Its weight condition
bounds the multiplicities, and separation of the high weights bounds the negative jumps. -/
lemma New.Selmer.hasFewLowJumps_tateDual_of_isMainSummandWeights
    {E : Type} [Field E] [CMType E] {ranks : LiftRankBounds} {weights : LiftWeightSchedule E}
    {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p] {O : CoeffRing p}
    {L : GalLattice O Γ} (hL : IsPotentiallyCrystalline L.ρ) {r t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight r t J)
    (h_far : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      weights.halfGap / 2 + ranks.t < weights.weight i (InfinitePlace.mk σ))
    (hk : 0 < ranks.k) (h_sq : 2 ≤ weights.halfGap ^ 2)
    {σ : (O →ₐ[ℤ_[p]] ℂ_[p]) → E →+* ℂ}
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump L.ρ γ u = Multiset.count u (J (σ γ)))
    {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    (hU : ∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ))
    (hU' : ∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], ∀ u ∈ U' γ, jump L.tateDual.ρ γ u ≠ 0) :
    HasFewLowJumps L.tateDual weights.halfGap (r * ranks.m / ranks.k) (weights.halfGap ^ 2 + 1) U U' := by
  refine ⟨fun γ u hu_neg h_mem ↦ ?_, fun γ ↦ ?_⟩
  · obtain hu | hu := h_mem
    · -- A negative member of `U γ` is a jump of the main summand.
      have h_main : u ∈ J (σ γ) := (hU γ u hu).resolve_right fun ⟨_, _, hc⟩ ↦ by omega
      have h_size : weights.halfGap ≤ 2 * u.natAbs := hJ.le_two_mul_natAbs h_far h_main
      omega
    · have h_main : -u - 1 ∈ J (σ γ) := by simpa [jump_tateDual hL, h_jumps] using hU' γ u hu
      have h_size : weights.halfGap ≤ 2 * (-u - 1).natAbs := hJ.le_two_mul_natAbs h_far h_main
      omega
  · suffices (∑ u ∈ Finset.Icc (-1 + -(weights.halfGap : ℤ) ^ 2) ((weights.halfGap : ℤ) ^ 2 + 1),
        Multiset.count (-u - 1) (J (σ γ))) * ranks.k ≤ r * ranks.m by
      simpa [jump_tateDual hL, h_jumps, le_div_iff_mul_le hk] using this
    grw [sum_count_neg_sub_one_le h_sq, hJ.card_small_le]

/-- The Tate dual of a potentially crystalline lattice with the single jump `c` has
only the jump `-c - 1`. -/
lemma New.Selmer.subset_Icc_of_jump_eq_single {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [OverGp Γ p] {O : CoeffRing p} {L : GalLattice O Γ}
    (hL : IsPotentiallyCrystalline L.ρ) {c radius : ℕ} (hc : c + 1 ≤ radius)
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump L.ρ γ u = Multiset.count u {(c : ℤ)})
    {γ : O →ₐ[ℤ_[p]] ℂ_[p]} {U : Finset ℤ} (hU : ∀ u ∈ U, jump L.tateDual.ρ γ u ≠ 0) :
    U ⊆ Finset.Icc (-(radius : ℤ)) 0 := by
  intro u hu
  have hu_eq : -u - 1 = c := by simpa [jump_tateDual hL, h_jumps] using hU u hu
  exact mem_Icc.2 ⟨by omega, by omega⟩

/-- For opposite jump windows and sufficiently large residue characteristic,
the tame cup-product exponent bounds the normalised defect of the dual. -/
lemma New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    (h_open : Topology.IsOpenEmbedding 𝒥.toGp) (h_surj : Function.Surjective 𝒥.toGp)
    {O : CoeffRing p} {L : GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
    {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {maxRank degree η width start : ℕ}
    {sign : ℤˣ} {loss : NNReal}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (h_tame : ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType p maxRank degree (K s))
    (hU : ∀ γ, FitsWindows η (-sign) start width (U γ))
    (hU' : ∀ γ, FitsWindows η sign start width (U' γ))
    (h_large : start + 6 * (width + η) + maxRank ^ 2 * (degree + 1) ^ 2 + 2 < p)
    (h_loss : 2 * ((3 * (maxRank ^ 2 * (degree + 1) ^ 2) + 150 * (η + width + 1) : ℕ) : NNReal) ≤ loss) :
    O.normLength (dualDefect (InClass F K U) L) ≤
      𝒥.toGp.range.index * ↑(finrank O L * loss) :=
  normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline
    (by gcongr) (hasCupExponent_of_isTameType (Γ := ⟨Γ⟩) h_open h_surj hL h_tame hU hU' h_large)

/-- Two far windows, with centres separated by the base weights of two sets of infinite
places and a common shift for each lift. -/
structure New.Selmer.LiftJumpWindows (E : Type) [Field E] where
  highPlaces : Finset (InfinitePlace E)
  otherBase : ℕ
  highBase : ℕ
  shift : ℕ → ℕ

/-- The lower endpoint of the positive far window for a lift and an embedding.
The former name `farWindowStart` referred to the same endpoint for the standard family. -/
noncomputable def New.Selmer.LiftJumpWindows.start {E : Type} [Field E]
    (windows : LiftJumpWindows E) (i : ℕ) (σ : E →+* ℂ) : ℕ :=
  ite (InfinitePlace.mk σ ∈ windows.highPlaces)
    (h := Classical.dec (InfinitePlace.mk σ ∈ windows.highPlaces))
    windows.highBase windows.otherBase + windows.shift i

/-- The prescribed windows bound the local defect of the Tate dual of each summand.
In the tame case the bound comes from a cup-product exponent, and in the crystalline case
it comes from the separated letters and the bound on the number of low jumps. -/
lemma New.Selmer.normLength_dualDefect_le_of_isSummandClass {E : Type} [Field E] [CMType E]
    {p : ℕ} [ThePrime p] [PadicIso p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : E →+* PadicAlgCl p} (h_group : IsCompletionGroup e 𝒥.toGp)
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E}
    {r t : ℕ} {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight r t J)
    (windows : LiftJumpWindows E)
    (h_weight : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      weights.weight i (InfinitePlace.mk σ) = windows.start i σ + 2 * ranks.t)
    (h_far : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      weights.halfGap / 2 + ranks.t < weights.weight i (InfinitePlace.mk σ))
    (h_pos : 0 < ranks.t) (hk : 0 < ranks.k) (h_small : 3 * ranks.t ≤ weights.halfGap)
    (h_sq : 2 ≤ weights.halfGap ^ 2)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    (h_letters : ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
        LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding O g ζ)
          (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ windows.highPlaces)
          (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (ranks.k * ranks.t) weights.halfGap T s)
    {levelPrime : Fin 2 → ℕ}
    (h_split : ∀ n : Fin 2, p = levelPrime n → Function.Surjective 𝒥.toGp)
    (h_large : ∀ n : Fin 2, p = levelPrime n → ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < levelPrime n)
    {defect : NNReal}
    (h_tame_loss : ∀ n : Fin 2, p = levelPrime n → ∀ {x : ℕ}, 0 < x → x ≤ ranks.t →
      2 * ((3 * (ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2) +
        150 * (weights.halfGap ^ 2 + 1 + 4 * ranks.t + 1) : ℕ) : NNReal) ≤ defect / x)
    (h_crystal_loss : ∀ (ρ : ℕ) {x : ℕ}, 0 < x → x ≤ ranks.t →
      ((10 ^ 5 * (ρ * (2 * crystallineLoss weights.halfGap windows.highBase p /
        (ranks.k * ranks.t) * ranks.m) + ρ * ranks.m / (ranks.k * x) *
          crystallineLoss weights.halfGap windows.highBase p) : ℕ) : NNReal) ≤ ρ * (defect / x)) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ},
      IsSummandClass levelPrime ranks.r ranks.t r (fun g : Gp p ↦ J (complexEmbeddingOf e g)) L F K U →
      ∀ c : Option (Fin t), InClass F K U (L c) →
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index * ↑(finrank O (L c) * (defect / (if c = none then 1 else ranks.t : ℕ))) := by
  filter_upwards [h_letters] with
    O h_chart L F K U ⟨h_type, h_jump, h_main, h_char, h_rank⟩ c h_in
  subst h_rank
  set x : ℕ := if c = none then 1 else ranks.t
  obtain ⟨i, hi, h_mem⟩ := hJ.exists_weightIndex
  obtain ⟨hx_le, hx_pos⟩ : x ≤ ranks.t ∧ 0 < x := by dsimp [x]; split <;> omega
  -- Every coefficient embedding is given by an element of `G_p`.
  choose lift h_lift using
    (coefficientEmbedding_surjective : ∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], ∃ g : Gp p,
      coefficientEmbedding O g = γ)
  let σ (γ : O →ₐ[ℤ_[p]] ℂ_[p]) : E →+* ℂ := complexEmbeddingOf e (lift γ)
  have h_count (b : Option (Fin t)) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) :
      jump (L b).ρ γ u = Multiset.count u (b.elim (J (σ γ)) fun c : Fin t ↦ {↑c}) := by
    cases b with
    | none => simpa only [h_lift, Option.elim_none] using h_main (lift γ) u
    | some c => simpa only [h_lift, Option.elim_some] using h_char c (lift γ) u
  -- A jump of the class is a jump of the main summand or of one of the characters.
  have hU : ∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ) := by
    intro γ u hu
    obtain ⟨b, hb⟩ := h_jump γ u hu
    rw [h_count] at hb
    cases b with
    | none => exact .inl (by simpa using hb)
    | some c => exact .inr ⟨c, c.isLt, by simpa using hb⟩
  -- The jumps of the class and of its dual lie in opposite windows.
  have h_win (γ : O →ₐ[ℤ_[p]] ℂ_[p]) :
      FitsWindows (weights.halfGap ^ 2 + 1) (-cmSign (σ γ)) (windows.start i (σ γ)) (4 * ranks.t)
          (U γ) ∧
        FitsWindows (weights.halfGap ^ 2 + 1) (cmSign (σ γ)) (windows.start i (σ γ)) (4 * ranks.t)
          ((U γ).image fun u : ℤ ↦ -u - 1) := by
    have h_weight_at := h_weight i hi (σ γ)
    refine fitsWindows_and_image_neg_sub_one (cmSign (σ γ)) hJ.t_le h_pos
      h_small (fun u hu ↦ ?_) (hU γ)
    obtain ⟨-, hu_low⟩ | hu_high := h_mem (σ γ) u hu
    · exact .inl (hu_low.trans h_low)
    · exact .inr (by simpa only [h_weight_at] using hu_high)
  have h_dual : InClass F (fun s : Γ ↦ K s⁻¹)
      (fun γ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U γ).image fun u : ℤ ↦ -u - 1) (L c).tateDual := h_in.dual
  obtain ⟨n, rfl, h_tame⟩ | ⟨rfl, rfl⟩ := h_type
  · -- For a tame level prime the completion group is all of `Gp p`.
    have h_full := h_split n rfl
    have h_emb (g : Gp (levelPrime n)) : complexEmbeddingOf e g = complexEmbeddingOf e 1 :=
      h_group.complexEmbeddingOf_eq_iff.2 (h_full g)
    simp only [σ, h_emb] at h_win
    simpa only [finrank_linearMap_self] using
      normLength_dualDefect_le_defectBound_of_isTameType h_group.1 h_full h_dual h_tame
        (fun γ ↦ (h_win γ).1) (fun γ ↦ (h_win γ).2)
        (h_large n rfl i hi (complexEmbeddingOf e 1)) (h_tame_loss n rfl hx_pos hx_le)
  -- Crystalline case: `normLength_dualDefect_le_of_crystallineSizes` with the size conditions,
  -- and at most `μ = rank · m / (k x)` low jumps.
  obtain ⟨k, ζ, T, s, h_reads⟩ := h_chart
  -- The class of the dual is kept with its true jumps only.
  let U' (γ : O →ₐ[ℤ_[p]] ℂ_[p]) : Finset ℤ :=
    ((U γ).image fun u : ℤ ↦ -u - 1).filter (jump (L c).tateDual.ρ γ · ≠ 0)
  have hU' (γ : O →ₐ[ℤ_[p]] ℂ_[p]) : ∀ u ∈ U' γ, jump (L c).tateDual.ρ γ u ≠ 0 :=
    fun _ hu ↦ (mem_filter.1 hu).2
  have h_dual' : InClass ⊤ ⊥ U' (L c).tateDual := h_dual.imp_right (by simp +contextual [U'])
  have h_reads' : LettersReadThick k (fun γ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ γ ζ)
      (fun γ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ InfinitePlace.mk (σ γ) ∈ windows.highPlaces)
      (fun γ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ cmSign (σ γ)) (ranks.k * ranks.t) weights.halfGap T s :=
    { h_reads with
      thick_iff := fun γ hγ ↦ by simpa only [h_lift] using h_reads.thick_iff (lift γ) hγ
      sign_eq := fun γ hγ ↦ by simpa only [h_lift] using h_reads.sign_eq (lift γ) hγ }
  refine normLength_dualDefect_le_of_crystallineSizes (Γ := ⟨Γ⟩) (ranks.k * ranks.t) ranks.m weights.halfGap
    (finrank O (L c) * ranks.m / (ranks.k * x)) (h_sizes i hi)
    (fun γ ↦ by simpa only [LiftJumpWindows.start] using (h_win γ).1)
    (fun γ u hu ↦ by
      simpa only [LiftJumpWindows.start] using (h_win γ).2 u (filter_subset _ _ hu))
    h_dual' ?_ ?_ h_group.1 k ζ h_reads'
  · cases c with
    | none =>
      -- The main summand: the negative jumps are at most `-h₂ / 2`, and few jumps are low.
      refine .inl ?_
      simpa [x] using hasFewLowJumps_tateDual_of_isMainSummandWeights h_in.isPotentiallyCrystalline
        (ranks := ranks) (weights := weights) hJ h_far hk h_sq (h_count none) hU hU'
    | some c =>
      -- A character: the only jump is `-c - 1`, which is low and negative.
      have hc : (c : ℕ) + 1 ≤ weights.halfGap ^ 2 + 1 := by
        have hct := c.2.trans_le hJ.t_le
        have h_half_sq : weights.halfGap ≤ weights.halfGap ^ 2 := by
          simpa only [pow_two] using weights.halfGap.le_mul_self
        omega
      exact .inr fun γ ↦ subset_Icc_of_jump_eq_single h_in.isPotentiallyCrystalline
        hc (h_count (some c)) (hU' γ)
  · simpa only [finrank_linearMap_self] using
      h_crystal_loss (finrank O (L c)) hx_pos hx_le

end OnePlaceDefect
