module

public import New.UpperBound.ProjectedPoincareMinors
public import KeyTheorems.HeckeColength.Setting.LargeDegreeBounds
public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates
import NumberTheory.ProductFormula.TwistedLattice.LocalMinorBounds
public import AutomorphicTheory.AutomorphicForm.General.IntegralTranslateSums
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
import New.UpperBound.Divisibility.ExceptionalPrimes.MarkOperator

/-! # Source colengths and target minor bounds for Theorem A(b) -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AutomorphicForm

open Finset in
/-- Bound the Up colength exponent by the level loss times the dimension. The weight
on each distinguished place contributes to every glued pair, while the total degree
bounds the colength cost of one Up step. -/
lemma upColengthExponent_le_of_pairWeights
    {Φ : Type} [Fintype Φ] (bPlaces : Finset Φ)
    (pairWeight : ℕ → Φ → ℕ) (pairs a k degree dim : ℕ)
    (b x logB levelLoss : ℝ)
    (h_k : 0 < k)
    (h_pair : ∀ i < pairs, ∀ τ ∈ bPlaces, b ≤ (pairWeight i τ : ℝ))
    (h_count : (Fintype.card Φ : ℝ) ≤ #bPlaces * logB ^ 2)
    (h_a : (a : ℝ) = x * b) (h_b : 0 ≤ b) (h_x : 0 ≤ x)
    (h_size : x * logB ^ 2 * ((pairs : ℝ) + 1) ≤ k * pairs)
    (h_degree : k * degree ≤ dim * (Fintype.card Φ * a))
    (h_loss : (∑ i ∈ range pairs, ∑ τ : Φ, (pairWeight i τ : ℝ)) ≤ levelLoss) :
    ((degree * (pairs + 1) : ℕ) : ℝ) ≤ levelLoss * dim := by
  classical
  have h_weights (i : ℕ) (hi : i < pairs) :
      (#bPlaces : ℝ) * b ≤ ∑ τ : Φ, (pairWeight i τ : ℝ) := by
    calc
      _ = ∑ _τ ∈ bPlaces, b := by simp
      _ ≤ ∑ τ ∈ bPlaces, (pairWeight i τ : ℝ) :=
        sum_le_sum fun τ hτ ↦ h_pair i hi τ hτ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have h_glued : (pairs : ℝ) * (#bPlaces * b) ≤ levelLoss := by
    calc
      _ = ∑ _i ∈ range pairs, ((#bPlaces : ℝ) * b) := by simp
      _ ≤ ∑ i ∈ range pairs, ∑ τ : Φ, (pairWeight i τ : ℝ) :=
        sum_le_sum fun i hi ↦ h_weights i (mem_range.1 hi)
      _ ≤ _ := h_loss
  have h_scale :
      (Fintype.card Φ : ℝ) * a * (pairs + 1) ≤ k * ((pairs : ℝ) * (#bPlaces * b)) := calc
    _ ≤ (#bPlaces * logB ^ 2) * (x * b) * ((pairs : ℝ) + 1) := by
      rw [h_a]
      gcongr
    _ = (x * logB ^ 2 * ((pairs : ℝ) + 1)) * (#bPlaces * b) := by ring
    _ ≤ (k * (pairs : ℝ)) * (#bPlaces * b) :=
      mul_le_mul_of_nonneg_right h_size (by positivity)
    _ = _ := by ring
  have h_degree_real : (k : ℝ) * degree ≤ dim * (Fintype.card Φ * a) := by
    exact_mod_cast h_degree
  apply le_of_mul_le_mul_left (a := (k : ℝ)) _ (Nat.cast_pos.2 h_k)
  push_cast
  calc
    _ = ((k : ℝ) * degree) * (pairs + 1) := by ring
    _ ≤ dim * ((Fintype.card Φ : ℝ) * a) * (pairs + 1) := by gcongr
    _ = dim * ((Fintype.card Φ : ℝ) * a * (pairs + 1)) := by ring
    _ ≤ dim * (k * ((pairs : ℝ) * (#bPlaces * b))) := by gcongr
    _ ≤ dim * (k * levelLoss) := by gcongr
    _ = _ := by ring

end AutomorphicForm

namespace AutomorphicForm

open NumberField

/-- At a free level, evaluation at integral class representatives gives
coordinates whose integral vectors map back onto the lattice of integral forms. -/
theorem exists_classCoordinates_integralFormAt_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K] (ι : PrimePadicIso)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) :
    let S := levelSpace (algFormRep κ e) K 1
    let I := StdClasses K × WeylIndex n κ
    letI := ι.place
    ∃ (ev : S ≃ₗ[ℂ] (I → ℂ)) (F : (I → ι.integers) →ₗ[ι.integers] S),
      (∀ x, ev (F x) = fun i ↦ (x i : ℂ)) ∧
      F.range = (IntegralFormAt S 1).comap (S.subtype.restrictScalars ι.integers) := by
  intro S I
  let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  obtain ⟨r, hr, h_int⟩ := exists_reps_integralAbove (K := K) (ι.prime : ℕ)
  let ev : S ≃ₗ[ℂ] (I → ℂ) :=
    freeLevelEquiv stdEmbFin ((stdSpace E n).weightRep κ e) 1 h_free hr ≪≫ₗ
      (LinearEquiv.curry ℂ ℂ _ _).symm
  let F : (I → ι.integers) →ₗ[ι.integers] S :=
    ev.symm.toLinearMap.restrictScalars _ ∘ₗ (Algebra.linearMap ι.integers ℂ).compLeft _
  have hF (x : I → ι.integers) : ev (F x) = fun i ↦ (x i : ℂ) :=
    ev.apply_symm_apply _
  have h_values (φ : S) : φ.val ∈ IntegralFormAt S 1 ↔
      ∀ i : I, ‖ι.iso (ev φ i)‖ ≤ 1 := by
    have h_norm := mem_integralFormAt_one_iff_norm_values_le_one ι φ.prop hr h_int
    exact ⟨fun h i ↦ h_norm.1 h i.1 i.2, fun h ↦ h_norm.2 fun c j ↦ h (c, j)⟩
  refine ⟨ev, F, hF, le_antisymm ?_ ?_⟩
  · rintro φ ⟨x, rfl⟩
    apply (h_values _).2
    rw [hF]
    exact fun i ↦ (ι.norm_place _).symm.trans_le (x i).2
  · intro φ hφ
    let x : I → ι.integers := fun i ↦ ⟨ev φ i, (ι.norm_place _).trans_le ((h_values φ).1 hφ i)⟩
    exact ⟨x, ev.injective (hF x)⟩

end AutomorphicForm

namespace CyclotomicTower.Parameters

open HeckeColength Finset ComplexConjugate NumberField

open scoped Classical in
/-- In the places of class one, the places above a split place or its conjugate
form a Frobenius cycle. The cycle also records the orientation and embedding
toward the chosen place. -/
theorem exists_frobeniusCycle_of_inducedPlace_mem_class_one
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {l : FinPlace (P.E s)} (classOf : P.Φ s →* (ZMod P.q₀)ˣ)
    (places : Finset (P.Φ s)) (h_class : ∀ σ : P.Φ s, classOf σ = 1 ↔ σ ∈ places)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_even : 2 ∣ orderOf (P.placeOfInt s (-p)))
    (h_mem : (p : 𝓞 (P.E s)) ∈ l.asIdeal) (h_split : l.IsSplit)
    (h_place : l ∈ places.image (inducedPlace (p := p))) :
    let e := orderOf (classOf (P.placeOfInt s (-p)))
    let N := orderOf (P.placeOfInt s (-p) ^ e)
    ∃ (T : FrobeniusCycle N (l.valuationSubringAtPrime (P.E s)) embValRing)
      (t : ZMod N ↪ P.Φ s),
      T.p = p ∧ T.frobExp = e ∧ orderOf (P.placeOfInt s (-p)) = e * N ∧
      (∀ σ : P.Φ s, σ ∈ Set.range t ↔ σ ∈ places ∧
        (inducedPlace σ = l ∨ inducedPlace σ = star l)) ∧
      (∀ i, T.isEven i = decide (inducedPlace (t i) = l)) ∧
      ∀ (i : ZMod N) (x : l.valuationSubringAtPrime (P.E s)),
        T.embedding i x =
          (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd (P.E s))) x := by
  intro e N
  obtain ⟨τ, hτ, hτl⟩ := Finset.mem_image.1 h_place
  have hN : orderOf (P.placeOfInt s (-p)) = e * N := by
    have h_dvd : e ∣ orderOf (P.placeOfInt s (-p)) := orderOf_map_dvd classOf _
    dsimp only [N]
    rw [orderOf_pow_of_dvd h_odd.pos.ne' h_dvd, Nat.mul_div_cancel' h_dvd]
  let t : ZMod N → P.Φ s := cyclicPlaceOrbit (P.placeOfInt s (-p) ^ e) τ
  obtain ⟨ht_inj, ht_succ, ht_range⟩ : t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = P.placeOfInt s (-p ^ e) * t i) ∧
      ∀ σ : P.Φ s, σ ∈ Set.range t ↔
        σ ∈ places ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l) := by
    simpa only [h_class, hτl] using
      cyclicPlaceOrbit_eq_class_one_fiber classOf h_inert h_odd ((h_class τ).2 hτ)
  have ht_ind (i : ZMod N) : inducedPlace (t i) = l ∨ inducedPlace (t i) = star l :=
    ((ht_range _).1 ⟨i, rfl⟩).2
  let T := frobeniusCycleOfPlaceOrbit h_inert h_mem h_split h_odd h_even hN ht_succ ht_ind
  have h_even_at (i : ZMod N) : T.isEven i = decide (inducedPlace (t i) = l) := rfl
  have h_embedding (i : ZMod N) : T.embedding i = integralEmbeddingToward (t i) (ht_ind i) := rfl
  refine ⟨T, ⟨t, ht_inj⟩, rfl, rfl, hN, ht_range, h_even_at, ?_⟩
  intro i x
  simp only [h_embedding, h_even_at, Function.Embedding.coeFn_mk, decide_eq_true_eq,
    coe_integralEmbeddingToward, embeddingToward]

end CyclotomicTower.Parameters

namespace HeckeColength.FrobeniusCycle

/-- The logarithmic bounds on the prime and the degree give the two
finite-field size inequalities needed for the cycle. -/
lemma isLargeDegree_of_logBounds
    {N : ℕ} [NeZero N] {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]
    (T : FrobeniusCycle N W R) {k degree m f r R₀ : ℕ} {L B b : ℝ}
    (h_frob_pos : 0 < T.frobExp) (h_frob_le : T.frobExp ≤ r) (h_block : 2 * r ≤ k)
    (h_proportion_pos : 0 < (1 / (m ^ 2 * f) : ℝ)) (h_proportion_le : (1 / (m ^ 2 * f) : ℝ) ≤ 1)
    (h_degree_upper : (degree : ℝ) ^ 4 ≤ Real.exp (B * 5)) (h_B : B * 5 ≤ m)
    (h_prime : 3 ≤ T.p) (h_cycle : m ≤ T.frobExp * N)
    (h_L : 0 < L) (h_prime_upper : (T.p : ℝ) < Real.exp L) (h_r : r ≤ R₀)
    (h_scale : Real.exp L ^ (3 * R₀ ^ 2) ≤ Real.sqrt b)
    (h_degree_lower : ((N : ℝ) * k * (T.frobExp * N * L) / (1 / (m ^ 2 * f))) ^ 5 *
      Real.sqrt b ≤ degree) :
    T.IsLargeDegree k degree r (1 / (m ^ 2 * f)) := by
  let : Fact T.p.Prime := ⟨T.prime⟩
  exact
    { block_pos := h_frob_pos.trans_le h_frob_le
      two_mul_block_le := h_block
      proportion_pos := h_proportion_pos
      proportion_le_one := h_proportion_le
      degree_pow_le :=
        Analysis.degree_pow_four_le_pow_pow h_degree_upper h_B h_prime h_cycle
      le_degree :=
        Analysis.mul_log_pow_five_mul_pow_le_degree h_L h_prime_upper h_frob_le h_r h_scale
          h_degree_lower }

end HeckeColength.FrobeniusCycle

namespace AutomorphicForm

open NumberField

/-- Evaluation at integral representatives gives the integral lattice at base
point one after pullback to any space of forms. The lattice has colength norm one
in these coordinates. -/
theorem exists_pullback_coordinateLattice_integralFormAt_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ι : PrimePadicIso)
    (f : V →ₗ[ℂ] levelSpace (algFormRep κ e) K 1) :
    let S := levelSpace (algFormRep κ e) K 1
    letI := ι.place
    let M := ((IntegralFormAt S 1).comap (S.subtype.restrictScalars ι.integers)).comap
      (f.restrictScalars ι.integers)
    ∃ c : V →ₗ[ℂ] (StdClasses K × WeylIndex n κ) → ℂ,
      coordinateLattice ι c = M ∧ colengthNorm ι c M = 1 := by
  intro S
  let : PadicPlace ι.prime := ι.place
  obtain ⟨ev, h_ev⟩ := exists_coordinateLattice_eq_integralFormAt_one (κ := κ) (e := e) (K := K) ι
  refine ⟨ev.comp f, ?_, ?_⟩
  · rw [coordinateLattice_comp, h_ev]
  · refine colengthNorm_eq_one_of_le_coordinateLattice ι _ _ ?_
    rw [coordinateLattice_comp, h_ev]

end AutomorphicForm

namespace ThetaFunction

/-- Each local collision contributes a nonnegative term to the collision sum. -/
lemma collisionSum_nonneg
    {Φ : Type*} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (d p : ℕ) [Fact d.Prime] (a : ℝ) (aPlaces ev : Finset Φ) (partner : ℕ → Φ)
    (ha : 0 ≤ a) : 0 ≤ collisionSum d p a aPlaces ev partner := by
  unfold collisionSum
  exact Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by split <;> positivity

end ThetaFunction

namespace CyclotomicTower.Parameters

/-- A bound on the tower degree and a logarithmic bound on the base-field
constant give a bound on the number of infinite places. -/
lemma card_infinitePlace_le_mul_sq_of_towerDeg
    (P : Parameters) (s : ℕ) {c L : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c)
    (h_deg : (towerDeg s : ℝ) ≤ c * L)
    (h_const : P.constantBound ≤ Real.log L) :
    (Fintype.card (P.Φ s) : ℝ) ≤ c * L ^ 2 := by
  have h_totient : (P.q₀.totient : ℝ) ≤ L :=
    (New.Data.le_constantBound (P := P)).2.2.2.trans
      (h_const.trans ((Real.log_le_sub_one_of_pos hL).trans (sub_le_self _ zero_le_one)))
  have h_card : Fintype.card (P.Φ s) = towerDeg s * P.q₀.totient := P.numInfPlaces_E s
  have h_card_real : (Fintype.card (P.Φ s) : ℝ) = (towerDeg s : ℝ) * P.q₀.totient := by
    exact_mod_cast h_card
  calc
    _ = (towerDeg s : ℝ) * P.q₀.totient := h_card_real
    _ ≤ (c * L) * L := mul_le_mul h_deg h_totient (Nat.cast_nonneg _) (mul_nonneg hc hL.le)
    _ = _ := by ring

end CyclotomicTower.Parameters

/-! ## Standard data -/

namespace New.Data

open Finset

section MarkedOperator

open HeckeColength Columns Parameters RingHom Module Real IsLocalization AtPrime NumberField

/-- Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural
number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `(columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))`
and level `D.levelX 0`; it is `p ^ A` times the Hecke operator of index `r` at `l`, where
`A = D.heckeScalingExponent l` is `D.a` times the number of a-places inducing `l` and
`r = p.clog D.m` is least with `m ≤ p ^ r`. It maps the module of integral source forms (gauge
at most `1`) to itself, and it is onto modulo `p ^ j₀` up to an index dividing `p ^ i` for some
natural `i ≤ (12 A / (m p) + j₀ / (m ^ 2 f)) * dim`, the divisions being those of real numbers. Here
`m = D.m` and `f = D.f` are the numerical parameters of `D`, and `dim` is the complex dimension of
`D.SourceForm`. -/
private lemma markedOperatorColength {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j₀ : ℕ)
    {l : FinPlace D.E} (hl : l ∈ Λ) :
    IsOntoUpToColength (p : embValRing) D.IntegralSourceForm j₀
      (scaledSplitHeckeAtLevel (p := p)
        (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1)
          (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0))
        (D.levelX 0) IsLevel.le (maxCompactAt_le_of_prime_not_dvd_congruenceNorms
          (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
          (hΛ.not_dvd_M_mul_N).2.2 (hΛ.natCast_mem_asIdeal hl) le_rfl)
        (hΛ.isSplit hl) (p.clog D.m) (D.heckeScalingExponent l))
      ((12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * j₀) *
        finrank ℂ D.SourceForm) := by
  classical
  -- The a-places that induce `l` or `star l` form one orbit `t` under the place named by `-p ^ o₀`.
  -- Apply the bound for the edge Hecke operator to the Frobenius cycle of this orbit.
  let classOf := P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  let e := orderOf (classOf (D.placeOfInt (-p)))
  have h_odd : Odd e := hΛ.isExceptional.odd_o₀
  have h_inert := hΛ.isExceptional.chiK_eq_neg_one
  obtain ⟨hp_lt, h_nonsplit⟩ := hΛ.isSmallNonsplit
  let N := orderOf (D.placeOfInt (-p) ^ e)
  have : NeZero N := .of_pos (orderOf_pos _)
  have h_class (σ : D.Φ) : classOf σ = 1 ↔ σ ∈ D.aPlaces := by
    simp [classOf, Data.aPlaces]
  obtain ⟨T, t, hT_p, hT_o₀, hN, ht_range, hT_even, hι⟩ :=
    CyclotomicTower.Parameters.exists_frobeniusCycle_of_inducedPlace_mem_class_one
      classOf D.aPlaces h_class h_inert h_odd
      (D.m_even.two_dvd.trans hΛ.isExceptional.m_dvd_orderOf)
      (hΛ.natCast_mem_asIdeal hl) (hΛ.isSplit hl) (hΛ.subset_inducedPlaces hl)
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using not_isUnit_natCast_embValRing
  have h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} := by
    rw [heckeScalingExponent, T.card_filter_place_eq_card_isEven
      D.aPlaces (inducedPlace (p := p)) l t t.injective ht_range hT_even]
  have hfrobExp_pos : 0 < T.frobExp := h_odd.pos.trans_eq hT_o₀.symm
  have hfrobExp_le : T.frobExp ≤ T.p.clog D.m := by
    have h_order_le : e ≤ p.clog D.m := hΛ.isExceptional.o₀_le_ceilLogLifts
    simpa only [hT_o₀, hT_p] using h_order_le
  have h_large : T.IsLargeDegree D.k D.a (p.clog D.m) (1 / (D.m ^ 2 * D.f)) := by
    have hm : D.m ≤ T.frobExp * N :=
      (Nat.le_of_dvd (orderOf_pos _) hΛ.isExceptional.m_dvd_orderOf).trans_eq (by rw [hN, hT_o₀])
    have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one Fact.out h_nonsplit
    rw [← hT_p] at h_five hp_lt
    let : Fact T.p.Prime := ⟨T.prime⟩
    have he_upper : D.HasLogUpper T.frobExp (log D.logX₁) :=
      D.hasLogUpper_of_le (A := D.ceilLogLifts T.p) hfrobExp_le
    have hN_upper : D.HasLogUpper N (11 * D.logX + (log D.logB / 5 + P.constantBound)) :=
      D.hasLogUpper_of_le (orderOf_le_card_univ : N ≤ Fintype.card D.Φ)
    have h_clog : D.ceilLogLifts T.p ≤ l₀ D.towerExp :=
      Nat.clog_le_of_le_two_pow T.prime.two_le
        ((Nat.le_self_pow (by norm_num) _).trans D.m_pow_le_two_pow_l₀)
    have h_large_at_cycle :=
      T.isLargeDegree_of_logBounds (k := D.k) (degree := D.a) (m := D.m) (f := D.f)
        (L := D.logX₁) (B := D.logB) (b := D.b)
        hfrobExp_pos hfrobExp_le
        (D.nat_le_of_hasLogBound : 2 * D.ceilLogLifts T.p ≤ D.k)
        (one_div_pos.2 (HasLogBound.pos D) : 0 < (1 / (D.m ^ 2 * D.f) : ℝ))
        D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound
        (by omega : 3 ≤ T.p) hm (HasLogBound.pos D) hp_lt h_clog
        D.x₁_pow_le_sqrt_b D.le_of_hasLogBound
    simpa only [hT_p] using h_large_at_cycle
  have h_cost : 3 * divisorConstant N T.P D.k D.a (p.clog D.m) ≤
      12 * D.heckeScalingExponent l / (D.m * p) := by
    simpa only [hT_p, h_exponent] using
      T.three_mul_divisorConstant_le (m := D.m) (k := D.k) (degree := D.a)
        (HasLogBound.pos D) (HasLogBound.pos D)
        (by simpa only [hT_p, Data.ceilLogLifts] using
          (D.le_of_hasLogBound : ((D.ceilLogLifts p : ℝ) ^ 2 * D.m) ≤ D.k))
        hfrobExp_pos hfrobExp_le
  -- The constant of the Frobenius cycle is at most the stated one.
  obtain ⟨h_stable, i, hi, h_index⟩ :
      IsOntoUpToColength (p : embValRing) D.IntegralSourceForm j₀
        (scaledSplitHeckeAtLevel (p := p)
          (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1)
            (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0))
          (D.levelX 0) IsLevel.le (maxCompactAt_le_of_prime_not_dvd_congruenceNorms
            (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
            D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
            (hΛ.not_dvd_M_mul_N).2.2 (hΛ.natCast_mem_asIdeal hl) le_rfl)
          (hΛ.isSplit hl) (p.clog D.m) (D.heckeScalingExponent l))
        ((3 * divisorConstant N T.P D.k D.a (p.clog D.m) + 1 / (D.m ^ 2 * D.f) * j₀) *
          finrank ℂ D.SourceForm) := by
    simpa only [hT_p, Data.ceilLogLifts] using
      Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle hΛ hl
      l.valuationSubringAtPrime_eq_valuationSubring T h_nonunit hT_p (.ofInjective t t.injective)
      ht_range hι h_exponent h_large j₀
  exact ⟨h_stable, i, hi.trans (by grw [h_cost]), h_index⟩

end MarkedOperator

variable {P : Parameters} (D : Data P)

open LevelPlaces.LevelForm in
/-- If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target
minor norm by `p ^ (#t * ProductFormula.primeSourceColength κ p - n * gainExponent p)`. The coordinates
evaluate the lifted form at class representatives integral above `p`. At each twist the same
representatives work for all embeddings over `p`, including conjugate embeddings. -/
theorem exists_targetMinorCoordinates_projectedPoincare
    {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ (ι : PrimePadicIso) i, ∃ s ∈ t,
      y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (letI := ι.place
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) : Set _)) :
    ∃ (κ : PrimePadicIso → ℝ≥0∞)
      (coords : ∀ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (_ : Nat.Primes),
        D.targetLattice.Space ϑ →ₗ[ℂ] (ValueIndex
          (blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
            (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap))) → ℂ),
      (∀ p, ProductFormula.primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm) ∧
      ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
        coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι ∧
        (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
          ((ι.prime : ℕ) : ℝ) ^
            (t.card * ProductFormula.primeSourceColength κ ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  have h_exists (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) :
      ∃ c : Nat.Primes → D.targetLattice.Space ϑ →ₗ[ℂ] (ValueIndex
          (blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
            (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap))) → ℂ,
        ∀ ι : PrimePadicIso, coordinateLattice ι (c ι.prime) = D.targetLattice.lattice ϑ ι :=
    AutomorphicForm.LevelPlaces.exists_primeValueCoords
      (S := D.levelPlaces ϑ.toTameChar)
      (H := blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m))
      (χ := blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber D.m) Fin.succ
        (fun x l ↦
          let j := (l : ℕ) + 1
          ThetaLift.liftTamePart D.chiMLocal (ϑ.toTameChar.pow j) j
            ((D.levelPlaces ϑ.toTameChar).placeAt x)))
      (κ := (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap))) (e := D.lastEntry D.m)
  choose coords h_coords using h_exists
  let ramifiedLattice (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
    letI := ι.place
    D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  let A (ι : PrimePadicIso) : Submodule ι.integers D.RamifiedSourceForm :=
    letI := ι.place
    (D.localSourceModule ι.prime).comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  have h_source (ι : PrimePadicIso) :
      ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (StdClasses (D.levelX 0) × WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))) → ℂ,
        coordinateLattice ι cs ≤ A ι ∧
        colengthNorm ι cs (ramifiedLattice ι) ≤
          ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
    classical
    by_cases hN : (ι.prime : ℕ) = D.N
    · rcases ι with ⟨⟨p, hp⟩, iso⟩
      dsimp only at hN
      subst p
      let ι : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
      let : PadicPlace D.N := ι.place
      let : AutomorphicForm.IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
        P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N
          (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
      let places := P.conjugateInducedPlaces D.towerExp D.N
      let δ : Gf D.E (D.X 0) := IsSplitLevel.levelDiagonalPoint (N := D.N) places (D.InitIndex 0) places
      let diag : Gf D.E (D.X 0) :=
        IsSplitLevel.levelDiagonalPoint (N := D.N) places (D.InitIndex 0) D.piNPlaces
      let dual : Gf D.E (D.X 0) :=
        IsSplitLevel.dualLevelDiagonalPoint (N := D.N) places (D.InitIndex 0) D.piNPlaces
      choose γ _ h_diagPoint using D.exists_mul_dualPointN_mem_integralAbove
      let r (c : StdClasses (D.levelX 0)) : Gf D.E (D.X 0) := stdEmbFin (γ c.out) * c.out
      have h_reps (g : Gf D.E (D.X 0)) : ∃ (c : StdClasses (D.levelX 0))
          (δ : U (stdSpace D.E (D.X 0)).J) (k : D.levelX 0), g = stdEmbFin δ * r c * k := by
        obtain ⟨c, δ, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin (D.levelX 0) Quotient.out_eq g
        exact ⟨c, δ * (γ c.out)⁻¹, k, by simp [r, mul_assoc]⟩
      have h_level (k : D.levelX 0) :
          diag⁻¹ * k.val * diag ∈ integralAbove (D.X 0) D.N := by
        obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
        exact IsSplitLevel.mem_integralAbove_of_inclGL_eq ha
      have h_adapted (c : StdClasses (D.levelX 0)) :
          δ⁻¹ * (r c * diag) ∈ integralAbove (D.X 0) D.N := by
        simpa [δ, r, mul_assoc] using h_diagPoint c.out
      obtain ⟨ev, h_ev⟩ := AutomorphicForm.exists_coordinateLattice_eq_integralFormAt_of_last_diagonal
        (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
        (e := D.lastEntry 0) ι diag δ r h_reps h_level h_adapted
        (by ext τ; simp [lastEntry, lastWeightEntryAt]) (by
          intro τ
          have h_place : placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) := by
            simp [inducedPlace, placeOfEmb_comp_star]
          have h_mem : placeOfEmb (weightEmbedding ιₚ τ) ∈ places :=
            h_place.symm ▸ P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N τ
          simpa only [δ, ite_eq_left h_mem] using IsSplitLevel.map_adeleExtension_levelDiagonalPoint
            places (D.InitIndex 0) places (weightEmbedding ιₚ τ) h_mem)
      have h_not : D.N ∉ D.smallNonsplitPrimes := by
        intro hm
        exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
          (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
      let l := D.upIntegralExponent
      have hl : (l : ℝ) ≤ D.allowedLoss D.N * Module.finrank ℂ D.SourceForm := by
        simp only [allowedLoss, New.primeLossByKind, h_not, ↓reduceDIte, ite_true, l, upIntegralExponent]
        have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
        have h_x : 0 ≤ D.x := (HasLogBound.pos D).le
        have h_count : (Fintype.card D.Φ : ℝ) ≤ #D.bPlaces * D.logB ^ 2 := by
          have h_nonneg : 0 ≤ P.constantBound :=
            (by norm_num : (0 : ℝ) ≤ 64).trans (le_constantBound (P := P)).1
          exact P.card_infinitePlace_le_mul_sq_of_towerDeg D.towerExp (HasLogBound.pos D)
            (Nat.cast_nonneg _) D.towerDeg_le_card_bPlaces_mul (by linarith [D.constantBound_le])
        have h_pairs : (D.ϱ + 1 + 1 : ℝ) ≤ 2 * (D.ϱ + 1) := by
          linarith [(Nat.cast_nonneg D.ϱ : (0 : ℝ) ≤ D.ϱ)]
        have h_rank : 2 * D.x * D.logB ^ 2 ≤ (D.k : ℝ) := D.le_of_hasLogBound
        have h_size : D.x * D.logB ^ 2 * (D.ϱ + 1 + 1) ≤ (D.k : ℝ) * (D.ϱ + 1) := calc
          _ ≤ D.x * D.logB ^ 2 * (2 * (D.ϱ + 1)) := by
            gcongr
          _ = (2 * D.x * D.logB ^ 2) * (D.ϱ + 1) := by ring
          _ ≤ _ := by gcongr
        refine AutomorphicForm.upColengthExponent_le_of_pairWeights D.bPlaces
          (fun i τ ↦ if star (inducedPlace τ) ∈ D.piNPlaces then D.liftWeight (2 * i + 1) τ
            else D.liftWeight (2 * i + 2) τ)
          (D.ϱ + 1) D.a D.k (D.sumDegreeOf (.inr ())) (Module.finrank ℂ D.SourceForm)
          D.b D.x D.logB D.levelPrimeLoss D.k_pos
          (fun i _ τ hτ ↦ by
            have h_weight : (D.weight τ : ℝ) = D.b := by simp [D.weight_eq, hτ, D.cast_natB]
            rw [← h_weight]
            exact Nat.cast_le.2 (by
              split <;> simp [Data.liftWeight, SchurModule.liftWeightAt, SchurModule.shiftedWeightAt]))
          h_count D.cast_a (HasLogBound.pos D).le h_x (by push_cast; exact h_size)
          (D.mul_sumDegreeOf_le (.inr ())) ?_
        calc
          _ = (D.gluedLiftExponent : ℝ) := by
            simp only [gluedLiftExponent, gluedPairLiftWeightSum, Nat.cast_sum, Nat.cast_ite]
          _ ≤ D.levelPrimeLossAt := by
            exact le_add_of_nonneg_right (by unfold New.directLiftExponentSum; positivity)
          _ ≤ D.levelPrimeLoss := D.levelPrimeLossAt_le
      let T : Module.End ℂ (D.FormX 0) := IsSplitLevel.upOperator (D.formRepAtN 0)
      have h_limit : ((D.sumDegreeOf (.inr ()) * (D.ϱ + 1 + 1) : ℕ) : ℝ) ≤
          D.allowedLoss D.N * Module.finrank ℂ D.SourceForm := hl
      obtain ⟨cs, h_coords, h_colength⟩ := ProductFormula.exists_coordinateLattice_endPow_of_colengthDvd
        ι D.SourceForm D.RamifiedSourceForm.subtype (IntegralFormAt D.SourceForm 1)
        (IntegralFormAt D.SourceForm dual) (IntegralFormAt D.SourceForm diag)
        T (D.ϱ + 1) (D.sumDegreeOf (.inr ())) (fun _ hv ↦ D.upOperator_mem_sourceForm hv)
        ev h_ev D.colengthDvd_integralFormAt_diagPointN D.integralFormAt_one_le
        (fun _ hv ↦ D.upOperator_mem_integralFormAt hv) h_limit
      refine ⟨cs, ?_, h_colength⟩
      dsimp only [A]
      rw [h_coords]
      simp only [localSourceModule, localSourceModuleAt, h_not, dite_false, dite_true]
      rfl
    by_cases hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime
    · let : PadicPlace ι.prime := ι.place
      let p : ℕ := ι.prime
      let O := ι.integers
      let M := D.IntegralSourceForm
      let marks :=
        letI := D.cyclotomicPlaceOrder
        D.aPlaces.firstConjugateImage (inducedPlace (p := p))
      let hΛ : D.IsFullMark marks := D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm.1).1 hm.2
      let operators (l : marks) : Module.End O D.SourceForm :=
        scaledSplitHeckeAtLevel (p := p)
          (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1)
            (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0))
          (D.levelX 0) IsLevel.le (maxCompactAt_le_of_prime_not_dvd_congruenceNorms
            (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
            D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
            (hΛ.toIsMarked.not_dvd_M_mul_N).2.2 (hΛ.toIsMarked.natCast_mem_asIdeal l.2) le_rfl)
          (hΛ.toIsMarked.isSplit l.2) (p.clog D.m) (D.heckeScalingExponent l.val)
      let Y : Module.End O D.SourceForm :=
        (marks.attach.toList.map operators).prod ^ D.m
      let a : O := (p : O) ^ D.collisionExponent p
      let S : Submodule O D.SourceForm := M.map Y ⊔ a • M
      have hm' : p ∈ D.smallNonsplitPrimes := hm.1
      have he' : D.IsExceptional p := hm.2
      have h_local : D.localSourceModule ι.prime = S := by
        simp only [localSourceModule, localSourceModuleAt, hm.1, hm.2, dite_true]
        rfl
      obtain ⟨ev, F, h_ev, h_range⟩ := AutomorphicForm.exists_classCoordinates_integralFormAt_one
        (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
        (e := D.lastEntry 0) (K := D.levelX 0) ι D.classAut_levelX_zero_eq_bot
      let cost (l : FinPlace D.E) : ℝ :=
        12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p
      have h_estimate : (D.m : ℝ) *
          (∑ l ∈ marks.attach, cost l * Module.finrank ℂ D.SourceForm) ≤
            D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
        rw [marks.sum_attach (fun l ↦ cost l * Module.finrank ℂ D.SourceForm),
          ← sum_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        simp only [allowedLoss, New.primeLossByKind, hm', he', dite_true, ite_true]
        exact D.markedColengthLoss_le_exceptionalPrimeLoss hΛ.isSmallNonsplit he'
      obtain ⟨cs, h_coords, h_colength⟩ := ProductFormula.exists_coordinateLattice_markedProduct_pow
        ι marks M ev.toLinearMap F ev.injective h_ev h_range D.RamifiedSourceForm.subtype
        operators (fun l ↦ cost l * Module.finrank ℂ D.SourceForm) D.m (D.collisionExponent p)
        (fun l ↦ markedOperatorColength hΛ.toIsMarked _ l.prop) h_estimate
      refine ⟨cs, ?_, h_colength⟩
      dsimp only [A]
      rw [h_local]
      exact h_coords
    let : PadicPlace ι.prime := ι.place
    obtain ⟨cs, h_coords, h_norm⟩ := AutomorphicForm.exists_pullback_coordinateLattice_integralFormAt_one
      (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (e := D.lastEntry 0) (K := D.levelX 0) ι D.RamifiedSourceForm.subtype
    have h_local := D.localSourceModule_eq_integralSourceForm ι.prime hN hm
    refine ⟨cs, fun φ hφ ↦ ?_, ?_⟩
    · simpa only [A, h_local] using h_coords.le hφ
    have h_norm' : colengthNorm ι cs (ramifiedLattice ι) = 1 := h_norm
    rw [h_norm', ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
    apply mul_nonneg _ (Nat.cast_nonneg _)
    by_cases h_small : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
    · let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      have h_exceptional : ¬D.IsExceptional ι.prime := fun he ↦ hm ⟨h_small, he⟩
      simp only [allowedLoss, New.primeLossByKind, h_small, h_exceptional, dite_true, ite_false, ordinaryPrimeLoss]
      refine add_nonneg ?_ (diagramComparisonLossSum_nonneg P.d ι.prime D.m
        (fun j ↦ D.n (j + 1)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-((ι.prime : ℕ) : ℤ) ^ e))) ∅
        (x₁ := D.x₁) (ε := D.x ^ 60) (by positivity))
      exact mul_nonneg (Nat.cast_nonneg _)
        (ThetaFunction.collisionSum_nonneg P.d ι.prime D.a D.aPlaces ∅
          (fun e ↦ D.placeOfInt (-((ι.prime : ℕ) : ℤ) ^ e)) (Nat.cast_nonneg _))
    · simp [allowedLoss, New.primeLossByKind, h_small, hN]
  obtain ⟨κ, h_bound, h_minor⟩ := D.targetLattice.exists_primeSourceColength_and_coordinateMinor_le
    ramifiedLattice A (fun p ↦ D.allowedLoss p * Module.finrank ℂ D.SourceForm)
    (fun p ↦ D.gainExponent p) t (D.projectedPoincareAt g₀ t₀ scale) (y := y) hy h_source coords
    (fun ι ϑ ↦ h_coords ϑ ι)
    (by
      intro ι ϑ hϑ s _ φ hφ
      let : PadicPlace ι.prime := ι.place
      let f := D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)
      obtain ⟨Ψ, hΨ, h_scale_eq⟩ := h_scale ϑ.toTameChar
      have h_seesaw : D.lowerChain ϑ.toTameChar f = compositeLift ϑ.toTameChar Ψ φ.val := by
        simp [f, scaledInclusion, h_scale_eq]
      have h_module : φ.val ∈ D.localSourceModule ι.prime := hφ
      have h_gauge := localSourceModule_gauge (D := D) (p := ι.prime) ϑ.toTameChar Ψ
        hΨ hϑ φ.val h_module φ.prop
      rw [← h_seesaw] at h_gauge
      rw [D.projectedPoincareAt_apply]
      let : Fintype D.chosenGL := Fintype.ofFinite _
      let lift (t : D.chosenGL) :=
        ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ϑ.toTameChar) D.m (t * s)
      exact AutomorphicForm.LevelPlaces.zpow_smul_mem_integralForm_of_sum_rightTranslations ι.place
        h_gauge ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
        Finset.univ (fun t : D.chosenGL ↦ Nat.card D.chosenGL * D.e₀.coeff t)
        (fun t ↦ (lift t).val)
        (fun t _ ↦ norm_le_one_of_isIntegral _ (D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral t))
        (fun t _ ↦ stdLevel_le_localLevel (lift t).2)
        (lowerChainAtLevel_goodProjTranslate_apply ϑ.toTameChar s f))
  exact ⟨κ, coords, h_bound, fun ι ϑ hϑ ↦ ⟨h_coords ϑ ι, h_minor ι ϑ hϑ⟩⟩

end New.Data

end
