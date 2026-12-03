module

public import KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect
public import New.LowerBound.RegularFamily.HighWeightPlaces
public import New.LowerBound.RegularFamily.LocalExponents

/-! # Crystalline local estimates at the admissible weights -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

open New Selmer Period Lift CoeffRing Module Nat NeZero NumberField Data Finset

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- The high-weight places and root of unity of admissible data meet the hypotheses for
reading membership and signs from the Kummer letters. -/
lemma New.Selmer.eventually_exists_lettersReadThick_of_admissibleData {P : Parameters} {D : Data P} {p : ℕ}
    [hp : ThePrime p] [PadicIso p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl p} (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
        LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding O g ζ)
          (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
          (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (D.k * D.t) D.halfGap T s := by
  refine eventually_exists_lettersReadThick h_group (conductor := D.cyclotomicConductor)
    P.isPrimitiveRoot_zeta ?_ ?_ ?_ ?_ (fun h {g g'} hg hg' ↦ cmSign_eq_of_mem_bPlaces hg hg' h) ?_
  · simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound
  · intro h_cond g hg
    exact (h_group.2 g).mpr
      (fixes_emb_of_fixes_rootsOfUnity (apply_eq_self_of_mem_inertiaGroup h_cond hg))
  · intro h_cond
    exact (le_of_dvd one_le (hp.out.dvd_of_dvd_pow (h_cond.trans P.q₁_mul_d_dvd_q₂))).trans
      D.nat_le_of_hasLogBound
  · refine fun h_cond ↦ le_of_not_ge fun h_le ↦ h_cond ?_
    have h_dvd : p ∣ P.q₀ := (hp.out.dvd_primorial_iff.mpr h_le).trans (.trans (by cbv) P.dvd_q₀)
    exact (h_dvd.mul_right _).mul_right _
  · intro hℓ a b ha hb g₀ g₁ g₂ h_mem₀ h_mem₂ h_act₀ h_act₁
    have h_log : p.log (D.halfGap ^ 3) ≤ D.towerExp * 12 := by
      have h_size : D.halfGap ^ 3 ≤ (2 ^ D.towerExp) ^ 12 := D.nat_le_of_hasLogBound
      simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_size
    obtain ⟨hb_pos, hb_lt, h_short⟩ : 0 < b ∧ b < a + b ∧ a + b ≤ 27 * D.towerExp := by
      rw [mem_Icc] at ha hb
      omega
    exact notMem_bPlaces_of_short_arc h_mem₀ h_mem₂ h_act₀ h_act₁ hℓ hb_pos hb_lt
      (h_short.trans_lt (mul_lt_l₀ D.towerExp))

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- Let `j : Γ → Gp p` identify `Γ` with the completion group of an embedding `e` of `D.E`
(`IsCompletionGroup e j`). If `p ≡ 1` modulo `D.cyclotomicConductor`, then all of `Gp p` fixes the
image of `E`, so `j` is onto. -/
lemma New.Selmer.mem_range_of_modEq_one {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {e : D.E →+* PadicAlgCl p} {j : Γ →* Gp p}
    (hj : IsCompletionGroup e j) (hℓ : p ≡ 1 [MOD D.cyclotomicConductor]) (g : Gp p) :
    g ∈ j.range := by
  refine (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦ ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, g z = z ^ p ^ a :=
    exists_apply_eq_pow (P.not_dvd_q₁_mul_d_of_modEq_one hℓ) hz g
  simp [ha, pow_eq_pow_of_modEq (hℓ.pow a) hz]

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- Let `p = D.levelPrime n` be one of the two level primes of the data `D`, let `r = D.r` be the
rank, `t = D.t = 5 r` and `0 < x ≤ t`. The number `3 r² ((r + t) r + 1)² + 150 (h₂² + 4 t + 2)` is
the exponent of `p` that `PadicHodge.Lift.hasCupExponent_of_isTameType` gives at the sizes of the data.
Twice this number is at most `defectBound D p / x`, with
`defectBound D p = 10⁶ (m / k) (b v_p(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b p` is the `p`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The term `10⁶ (m / k) b v_p(M) / x` suffices. -/
lemma New.Selmer.two_mul_tame_exponent_le_defectBound {P : Parameters} (D : Data P) (n : Fin 2)
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    2 * ((3 * (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2) +
      150 * (D.halfGap ^ 2 + 1 + 4 * D.t + 1) : ℕ) : NNReal) ≤
      defectBound D (D.levelPrime n) / x := by
  have h_val : 1 ≤ padicValNat (D.levelPrime n) D.M :=
    one_le_padicValNat_of_dvd out (by fin_cases n <;> simp [M])
  calc _ ≤ (10 ^ 6 * (D.m / D.k * (D.natB * 1)) / D.t : NNReal) := by
         -- A comparison of sizes, read off the logarithmic scales of the data.
         rify
         exact D.le_of_hasLogBound
    _ ≤ defectBound D (D.levelPrime n) / x := by
      grw [defectBound, ← h_val, ← le_self_add, hx_le]
      simp

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- Let `t = D.t = 5 D.r` and `0 < x ≤ t`. Then
`10⁵ (ρ ⌊2 λ / (k t)⌋ m + ⌊ρ m / (k x)⌋ λ) ≤ ρ · defectBound D p / x`, with
`defectBound D p = 10⁶ (m / k) (b v_p(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b p` is the `p`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The left side is the bound of
`GoodTwists.Selmer.normLength_dualDefect_le_of_crystallineSizes` for a lattice of rank `ρ`, with `Q = k t`
and `μ = ⌊ρ m / (k x)⌋`. -/
lemma New.Selmer.crystalline_bound_le_defectBound {P : Parameters} (D : Data P) (p ρ : ℕ) {x : ℕ}
    (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    ((10 ^ 5 * (ρ * (2 * crystallineLoss D.halfGap D.natB p / (D.k * D.t) * D.m) +
      ρ * D.m / (D.k * x) * crystallineLoss D.halfGap D.natB p) : ℕ) : NNReal) ≤
      ρ * (defectBound D p / x) := by
  have hk_pos : 0 < D.k := D.k_pos
  set v : ℕ := crystallineLoss D.halfGap D.natB p with hv
  have h_div : ((2 * v / (D.k * D.t) : ℕ) : NNReal) ≤ 2 * v / (D.k * x) := by
    grw [cast_div_le, ← hx_le]
    simp
  have h_low : ((ρ * D.m / (D.k * x) : ℕ) : NNReal) ≤ ρ * D.m / (D.k * x) :=
    cast_div_le.trans_eq (by simp)
  calc _ ≤ (10 ^ 5 * (ρ * (2 * v / (D.k * x) * D.m) + ρ * D.m / (D.k * x) * v) : NNReal) := by
         push_cast
         gcongr
         norm_num
    _ = 3 * 10 ^ 5 * ρ * D.m * v / (D.k * x) := by
      field_simp
      ring
    _ ≤ 10 ^ 6 * ρ * D.m * (D.natB * padicValNat p D.M + v) / (D.k * x) := by
      grw [← le_add_self]
      gcongr
      norm_num
    _ = ρ * (defectBound D p / x) := by
      rw [defectBound, ← hv]
      field_simp

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- The data satisfy the size conditions `CrystallineSizes` with `Q = D.k * D.t`, `m = D.m`,
`h = D.halfGap`, `G = D.offWeight`, `b = D.natB`, `η = h² + 1`, `W = 4 D.t` and the shift
`δ = i D.gap + h - 2 D.t`, for `i ≤ D.m`; each condition is a comparison of logarithmic scales. -/
lemma New.Selmer.crystallineSizes_data {P : Parameters} (D : Data P) {i : ℕ} (hi : i ≤ D.m) :
    CrystallineSizes (D.k * D.t) D.m D.halfGap D.offWeight D.natB
      (i * D.gap + D.halfGap - 2 * D.t) (D.halfGap ^ 2 + 1) (4 * D.t) := by
  have h_shift : i * D.gap + D.halfGap - 2 * D.t < D.halfGap ^ 2 + 1 := by
    grw [sub_le, hi]
    exact D.nat_lt_of_hasLogBound
  exact ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound, D.lt_of_hasLogBound, h_shift, D.nat_le_of_hasLogBound⟩

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- The bound of `GoodTwists.Selmer.normLength_dualDefect_le_of_isSummandClass`, with the clauses of
`GoodTwists.Selmer.IsSummandClass` as separate hypotheses. Let `𝒥.toGp : Γ → G_p` be an open embedding onto
the elements of `G_p = Gal(ℚ̄_p / ℚ_p)` that fix `e E`, where `E = D.E`. Let the multisets `J σ`,
for the complex embeddings `σ` of `E`, be the weights of a main summand (`IsMainSummandWeights`):
`1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has `h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies
within `D.t` of `∓ w_i(σ)` for one lift weight `w_i = D.liftWeight i` with `i ≤ m`, at most
`r m / k` members have `|u| ≤ 2 h₂²`, and at most `r` members of `J σ` and `J σ̄` together are
negative. Let the coefficient ring `O` be large. The class `InClass F K U` of lattices (given by
admissibility along `F`, polynomial conditions `K s` on inertia and allowed Hodge–Tate jumps `U γ`)
is crystalline without condition on inertia, or tame: `p` is one of the two level primes
`D.levelPrime n`, and for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on
polynomials holds for `X ^ e' - 1`, with `e'` the least common multiple of the `p ^ a - 1` for
`1 ≤ a ≤ D.r`, and for a monic polynomial over `ℤ_p` of degree at most `(D.r + D.t) D.r`
(`IsTameType`). Each member of `U γ` is a jump of a summand `L i`. At the embedding
`coefficientEmbedding O g : a ↦ g a` of `O`, the main summand `L none`, of rank `r`, has the jumps
`J σ` for the complex embedding `σ = complexEmbeddingOf e g` given by `g`, and `L (some c)` has the
single jump `c`. If `L c` lies in the class, the defect of its Tate dual, the length of the
crystalline cocycles modulo those orthogonal, under cup products, to the crystalline cocycles of the
lattices in the class, normalised so that `O / p` has length `1`, is at most
`[G_p : Γ] · rank (L c) · defectBound D p / x`, where `x = 1` for the main summand and `x = D.t`
otherwise. Here `defectBound D p = 10⁶ (m / k) (b v_p(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b p` is the `p`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.summand_defect_le_at_place {P : Parameters} {p : ℕ} {Γ : Type} {D : Data P}
    [hp : ThePrime p] [PadicIso p] [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl p} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_weights : IsMainSummandWeights D.r D.t D.m D.k D.halfGap D.liftWeight r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
        (_h_class : IsSummandClass D.levelPrime D.r D.t r (fun g ↦ J (complexEmbeddingOf e g))
          L F K U)
        (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D p / (if c = none then 1 else D.t : ℕ))) := by
  let windows : LiftJumpWindows D.E :=
    ⟨D.bPlaces, D.offWeight, D.natB, fun i ↦ i * D.gap + D.halfGap - 2 * D.t⟩
  have h_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have h_sq : 2 ≤ D.halfGap ^ 2 := by nlinarith [D.t_odd.pos]
  have h_weight (i : ℕ) (_ : i ≤ D.m) (σ : D.E →+* ℂ) :
      D.liftWeight i (.mk σ) = windows.start i σ + 2 * D.t := by
    simp only [liftWeight_eq, weight_eq_ite, windows, LiftJumpWindows.start]
    split_ifs <;> omega
  have h_far (i : ℕ) (_ : i ≤ D.m) (σ : D.E →+* ℂ) :
      D.halfGap / 2 + D.t < D.liftWeight i (InfinitePlace.mk σ) := by
    have hw : D.halfGap ≤ D.liftWeight i (InfinitePlace.mk σ) := by grind
    have ht := D.t_odd.pos
    omega
  have h_large (n : Fin 2) (i : ℕ) (hi : i ≤ D.m) (σ : D.E →+* ℂ) :
      windows.start i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
        D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
    dsimp only [windows, LiftJumpWindows.start]
    grw [sub_le, hi]
    split_ifs <;> exact D.nat_lt_of_hasLogBound
  have h_low : 2 * D.m * (2 * D.halfGap) ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  filter_upwards [normLength_dualDefect_le_of_isSummandClass h_group
    (ranks := ⟨D.r, D.t, D.m, D.k⟩) (weights := ⟨D.halfGap, D.liftWeight⟩)
    h_weights windows h_weight h_far D.t_odd.pos D.k_pos h_small h_sq h_low
    (fun _ hi ↦ crystallineSizes_data D hi) (eventually_exists_lettersReadThick_of_admissibleData (D := D) h_group)
    (levelPrime := D.levelPrime)
    (fun n hn ↦ mem_range_of_modEq_one h_group (by simpa only [hn] using D.levelPrime_modEq_one n))
    (fun n _ ↦ h_large n)
    (defect := defectBound D p)
    (fun n hn _ hx hx_le ↦ by
      simpa only [hn] using two_mul_tame_exponent_le_defectBound D n hx hx_le)
    (crystalline_bound_le_defectBound D p)] with O h_bound
  exact h_bound
