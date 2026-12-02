module

public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import Lib.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces
public import New.NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm
public import New.ThetaLift.Chain.ChainValuation
public import New.AutomorphicForm.MarkedHeckeOperators
public import New.ThetaLift.RankTwistSpaceCharacter
public import New.UpperBound.Divisibility.GainComparison
public import New.ThetaLift.Chain.SchurJetGauge

/-!
# Divisibility of one lift at a neighboring point
-/

@[expose] public section

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for
each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`,
less the divisibility bound for the set `placesInducing Λ`.
The former name `liftLoss` referred to the valuation loss in the neighbouring lattice. -/
noncomputable def neighborLiftGaugeExponent (Λ : Finset (FinPlace D.E)) (j : ℕ) : ℝ :=
  D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
    lowColumnCount D.columnCount (D.n (j + 1)) σ - D.divisibilityBound p j (placesInducing Λ)

open scoped Classical in
/-- Sets `J l` of row indices at the primes of `Λ`, read at the infinite places: `τ` gets the set
of its induced prime if that lies in `Λ`, and the set of the conjugate prime otherwise. -/
noncomputable def markedIndices {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) : Finset n' :=
  if inducedPlace τ ∈ Λ then J (inducedPlace τ) else J (star (inducedPlace τ))

open scoped Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided when the lift is evaluated
at the neighbor given by `J`: it is `1` on the marked indices at the places inducing a prime of `Λ`,
`-1` on those at the places inducing its conjugate, and `0` elsewhere. -/
noncomputable def neighborExponent {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (b : n') : ℤ :=
  (if τ ∈ placesInducing Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0) -
    if τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in
/-- The charge of a box with index `b` in a column of height `h` at `τ`. It is `1` at a place
inducing a prime of `Λ` if `h = 1` and `b` is not marked, and at a place inducing the conjugate of a
prime of `Λ`, for any `h`, if `b` is marked; otherwise it is `0`. -/
noncomputable def neighborCharge {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (h : ℕ) (b : n') : ℕ :=
  if τ ∈ placesInducing Λ ∧ h = 1 ∧ b ∉ markedIndices Λ J τ ∨
      τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in
/-- The diagonal matrix over the completion at `l` with entry `p` at the indices in `J l` and `1` at
the others. -/
noncomputable def neighborDiagonal (p : ℕ) [Fact p.Prime] {n' : Type} [Fintype n'] [DecidableEq n']
    (Λ : Finset (FinPlace D.E)) (J : FinPlace D.E → Finset n') (l : Λ) : GL n' (LocField l.val) :=
  diagGL fun b : n' ↦ if b ∈ J l then .mk0 p NeZero.out else 1

open scoped Classical in
/-- Let `T` be a filling by indices in `X_{j+1}` of the Young diagrams with `D.columnCount τ h`
columns of height `h` at each infinite place `τ` of `E`; `(T τ).1 h c b` is the index in box `b` of
column `c` of height `h`. Let `I` be a set of at most `r` indices. Count the boxes at `τ` whose
index lies in `I`, and those in columns of height one whose index does not. There are at most
`D.a + r * lowColumnCount D.columnCount (D.n (j + 1)) τ` of them if `τ ∈ D.aPlaces` (the places with `D.a` columns of height
one), and `r * lowColumnCount D.columnCount (D.n (j + 1)) τ` elsewhere. -/
lemma sum_card_boxes_le {j r : ℕ} (T : WeylIndex (D.X (j + 1)) D.columnCount) (τ : D.Φ)
    {I : Finset (D.X (j + 1))} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * lowColumnCount D.columnCount (D.n (j + 1)) τ := by
  have h_height (h : Fin (Fintype.card (D.X (j + 1)))) : ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if h.1 = 1 then D.columnCount τ h else 0) +
        r * if h.1 = 1 then 0 else D.columnCount τ h := by
    have h_col (c : Fin (D.columnCount τ h)) : #{b : Fin h | (T τ).1 h c b ∈ I} ≤ r :=
      (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
        hI
    split_ifs with h_one
    · simp [h_one, card_filter_add_card_filter_not]
    · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
  have h_one_lt : 1 < D.n (j + 1) := by grind [n]
  have h_top : (if τ ∈ D.aPlaces then D.a else 0) =
      ∑ h ∈ range (D.n (j + 1)), if h = 1 then D.columnCount τ h else 0 := by
    simp [columnCount, h_one_lt]
  grw [sum_le_sum fun h _ ↦ h_height h]
  simp only [h_top, lowColumnCount, mul_sum, ← card_X, sum_range, sum_add_distrib, le_refl]

/-- Let `J l` be a set of indices for each prime `l`, and let `τ' = -p ^ e τ` be the partner of the
infinite place `τ` for an exponent `e` in `partnerExponents P.d p`. Suppose that the prime induced
by `τ` lies in `Λ`, or that `h = 1` and the prime induced by `τ'` lies in `Λ`. Then the index `b` is
charged in a column of height one at `τ` or in a column of height `h` at `τ'`. -/
lemma IsMarked.neighborCharge_ne_zero_or_partner (hΛ : D.IsMarked Λ) {ι : Type}
    (J : FinPlace D.E → Finset ι) (e : ℕ) (he : e ∈ partnerExponents P.d p) (τ : D.Φ) (h : ℕ)
    (b : ι)
    (h_inducing : τ ∈ placesInducing Λ ∨ h = 1 ∧ P.partner D.towerExp p e τ ∈ placesInducing Λ) :
    neighborCharge Λ J τ 1 b ≠ 0 ∨ neighborCharge Λ J (P.partner D.towerExp p e τ) h b ≠ 0 := by
  have h_inert : chiK P.d p = -1 := hΛ.isExceptional.1
  have h_odd : Odd e := by rwa [partnerExponents_of_inert h_inert] at he
  have h_conj : inducedPlace (P.partner D.towerExp p e τ) = star (inducedPlace τ) :=
    D.inducedPlace_neg_pow_mul_of_odd h_inert h_odd τ
  have h_same (hτ : τ ∈ placesInducing Λ ∨ τ ∈ placesInducingConj Λ) :
      markedIndices Λ J (P.partner D.towerExp p e τ) = markedIndices Λ J τ := by
    simp only [mem_filter, mem_univ, true_and] at hτ
    grind [markedIndices, hΛ.star_notMem, star_star]
  have h_unmarked {σ : D.Φ} (hσ : σ ∈ placesInducing Λ) (hb : b ∉ markedIndices Λ J σ) :
      neighborCharge Λ J σ 1 b ≠ 0 :=
    (ite_eq_left (.inl ⟨hσ, rfl, hb⟩)).trans_ne one_ne_zero
  have h_marked {σ : D.Φ} (hσ : σ ∈ placesInducingConj Λ) (hb : b ∈ markedIndices Λ J σ) (h' : ℕ) :
      neighborCharge Λ J σ h' b ≠ 0 :=
    (ite_eq_left (.inr ⟨hσ, hb⟩)).trans_ne one_ne_zero
  -- The other place induces the conjugate prime and has the same marked indices. An index that is
  -- not marked is charged at the place inducing a prime of `Λ`, a marked one at the place inducing
  -- its conjugate.
  obtain hτ | ⟨rfl, h_partner⟩ := h_inducing
  · have h_partner : P.partner D.towerExp p e τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducingConj_iff h_odd τ).2 hτ
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inr (h_marked h_partner (by rwa [h_same (.inl hτ)]) h)
    · exact .inl (h_unmarked hτ hb)
  · have hτ : τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducing_iff h_odd τ).1 h_partner
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inl (h_marked hτ hb 1)
    · exact .inr (h_unmarked h_partner (by rwa [h_same (.inr hτ)]))

/-- The first `i` indices in the supplied numbering for a neighbouring lattice.
The former name `neighborPrefix` referred to the use of the initial indices for a neighbouring lattice. -/
def initialIndices {ι : Type} [Fintype ι] (order : ι ≃ Fin (Fintype.card ι))
    (i : ℕ) (hi : i ≤ Fintype.card ι) : Finset ι :=
  univ.map ((Fin.castLEEmb hi).trans order.symm.toEmbedding)

/-- Mapping the indices of `Fin i` through the numbering produces exactly `i` elements. -/
@[simp]
lemma card_initialIndices {ι : Type} [Fintype ι] (order : ι ≃ Fin (Fintype.card ι))
    (i : ℕ) (hi : i ≤ Fintype.card ι) : #(initialIndices order i hi) = i := by
  simp [initialIndices]

/-- Suppose that each component `g l` lies in the double coset `basicDoubleCoset ι l i` of
`diag(ϖ 1_i, 1)` under the group `localIntGL` of integral invertible matrices, for some `i ≤ 𝔯`.
Then `g` is, up to integral invertible factors on both sides, the diagonal `neighborDiagonal p Λ J`
for some sets `J l` of at most `𝔯` indices. -/
lemma IsMarked.exists_eq_mul_neighborDiagonal_mul (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {g : (l : Λ) → GL ι (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset ι l.val i) :
    ∃ (J : FinPlace D.E → Finset ι) (a b : (l : Λ) → GL ι (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧
      (∀ l : Λ, a l ∈ localIntGL ι l.val) ∧
      (∀ l : Λ, b l ∈ localIntGL ι l.val) ∧
      g = a * neighborDiagonal p Λ J * b := by
  classical
  let i (l : Λ) := Nat.find (hg l)
  have hi (l : Λ) := (Nat.find_spec (hg l)).1
  have hg' (l : Λ) : g l ∈ basicDoubleCoset ι l.val (i l) := (Nat.find_spec (hg l)).2
  have h_card (l : Λ) : i l ≤ Fintype.card ι := le_card_of_mem_basicDoubleCoset (hg' l)
  refine Trunc.induction_on (Fintype.truncEquivFin ι) fun order ↦ ?_
  let J (l : FinPlace D.E) : Finset ι :=
    if hl : l ∈ Λ then initialIndices order (i ⟨l, hl⟩) (h_card ⟨l, hl⟩) else ∅
  have hJ (l : FinPlace D.E) (hl : l ∈ Λ) : #(J l) = i ⟨l, hl⟩ := by
    simp [J, hl]
  have h_coset (l : Λ) :
      g l ∈ DoubleCoset.doubleCoset (neighborDiagonal p Λ J l) (localIntGL ι l.val)
        (localIntGL ι l.val) := by
    have h_unif : Valued.v (Units.mk0 (p : LocField l.val) NeZero.out).val = WithZero.exp (-1) := by
      simp [← v_algebraMap_eq_valuation, ← hΛ.valuation_natCast_eq_exp_neg_one l.2]
    rw [neighborDiagonal, ← basicDoubleCoset_eq (diagGL_mem_basicDoubleCoset h_unif (J l)).1,
      hJ l l.2]
    exact hg' l
  have h_decomp (l : Λ) :
      ∃ a ∈ localIntGL ι l.val, ∃ b ∈ localIntGL ι l.val,
        g l = a * neighborDiagonal p Λ J l * b :=
    DoubleCoset.mem_doubleCoset.1 (h_coset l)
  choose a ha b hb h_eq using h_decomp
  exact ⟨J, a, b, fun l hl ↦ (hJ l hl).trans_le (hi _), ha, hb, funext h_eq⟩

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`. The element
`ofSplitPlaces _ (neighborDiagonal p Λ J)` of the finite adelic unitary group is diagonal with `p`
on `J l` at each `l ∈ Λ`, `p⁻¹` on `J l` at the conjugate of `l`, and `1` elsewhere. For an infinite
place `τ`, read it in `ℂ_[p]` through the extension `adeleExtension` to the finite adeles of the
embedding `weightEmbedding ιₚ τ : x ↦ ιₚ (τ x̄)`, which takes the component at the conjugate of the
prime induced by `τ`. The result is diagonal with entries `p ^ (-neighborExponent Λ J τ b)`. -/
lemma IsMarked.map_ofSplitPlaces_neighborDiagonal (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (J : FinPlace D.E → Finset ι) (τ : D.Φ) :
    (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b) := by
  classical
  have h_place (w : FinPlace D.E) (f : LocField w →+* ℂ_[p]) :
      (Gf.atPlace w (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J))).val.map f =
        .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ ((if w ∈ Λ ∧ b ∈ J w then 1 else 0) -
          if star w ∈ Λ ∧ b ∈ J (star w) then 1 else 0 : ℤ) := by
    by_cases hw : w ∈ Λ
    · simp [neighborDiagonal, apply_ite, hw, hΛ.star_notMem w hw, atPlace_ofSplitPlaces _ _ ⟨w, hw⟩]
    · by_cases hw' : star w ∈ Λ
      · simp [neighborDiagonal, apply_ite, hw, hw', ← map_inv, atPlace_star (star_star w),
          atPlace_ofSplitPlaces _ _ ⟨star w, hw'⟩]
      · simp [hw, hw', mem_supportedOn.1 (ofSplitPlaces_mem_supportedOn _ _)]
  -- The map read at `τ` factors through the completion at the place of `weightEmbedding ιₚ τ`.
  refine (h_place (placeOfEmb (weightEmbedding ιₚ τ))
    (placeOfEmbExtension (weightEmbedding ιₚ τ))).trans ?_
  rw [show placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) from placeOfEmb_comp_star _,
    star_star]
  congr! 2 with b
  simp only [neighborExponent, markedIndices, mem_filter, mem_univ, true_and]
  grind [hΛ.star_notMem, star_star]

/-- Let `Λ` be a marked set of primes (`D.IsMarked Λ`). For any `J` and `j`, the sum over places `τ`
of `∑ b, neighborExponent Λ J τ b` times `D.lastEntry (j + 1) τ` is `0`: the weights on `X_{j+1}`
balance a prime of `Λ` against its conjugate. -/
lemma IsMarked.sum_neighborExponent_mul_lastEntry_eq_zero (hΛ : D.IsMarked Λ) {ι : Type}
    [Fintype ι] (J : FinPlace D.E → Finset ι) (j : ℕ) :
    ∑ τ : D.Φ, (∑ b : ι, neighborExponent Λ J τ b : ℝ) * D.lastEntry (j + 1) τ = 0 := by
  classical
  rw [← hΛ.sum_inducedPlace_sub_star_eq_zero (j + 1) fun c w ↦ #(J w) * ((D.n j / 2 : ℤ) - c)]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h_mem : inducedPlace τ ∈ Λ
  · simp [lastEntry, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem]
  · by_cases h_star_mem : star (inducedPlace τ) ∈ Λ <;>
      simp [lastEntry, neighborExponent, markedIndices, h_mem, h_star_mem]

/-- Let `Λ` be a marked set of primes, let `J l` be sets of at most `r` indices in `X_{j+1}` at the
primes `l` of `Λ`, and let `T` be a filling of the diagrams `D.columnCount`. Summed over the boxes
of `T`, the exponents `neighborExponent` plus the charges `neighborCharge` are at most
`∑ l ∈ Λ, heckeScalingExponent l` plus `r` times the number of low columns at the places inducing a
prime of `Λ`. -/
lemma IsMarked.sum_neighborExponent_add_neighborCharge_le (hΛ : D.IsMarked Λ) {j r : ℕ}
    {J : FinPlace D.E → Finset (D.X (j + 1))} (hJ : ∀ l ∈ Λ, #(J l) ≤ r)
    (T : WeylIndex (D.X (j + 1)) D.columnCount) :
    ∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
      ((neighborExponent Λ J τ ((T τ).1 h c b) : ℝ) +
        neighborCharge Λ J τ h.1 ((T τ).1 h c b)) ≤
    ∑ l ∈ Λ, heckeScalingExponent l + r * ∑ τ ∈ placesInducing Λ, lowColumnCount D.columnCount (D.n (j + 1)) τ := by
  classical
  let cost (τ : D.Φ) (h : ℕ) (b : D.X (j + 1)) : ℝ :=
    neighborExponent Λ J τ b + neighborCharge Λ J τ h b
  -- At a place inducing a prime of `Λ` a box of a long row costs `1`, whether its index is marked
  -- or it is charged, and a low column costs at most `r`. At a place inducing the conjugate of a
  -- prime of `Λ` the entries `p` pay for the charges.
  have h_inducing (τ : D.Φ) (hτ : τ ∈ placesInducing Λ) : ∑ h, ∑ c, ∑ b,
      cost τ h.1 ((T τ).1 h c b) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * lowColumnCount D.columnCount (D.n (j + 1)) τ := by
    have h_mem : inducedPlace τ ∈ Λ := by simpa using hτ
    have h_box (h : ℕ) (b : D.X (j + 1)) : cost τ h b =
        (if b ∈ J (inducedPlace τ) then 1 else 0) +
          if h = 1 ∧ b ∉ J (inducedPlace τ) then 1 else 0 := by
      simp [cost, neighborCharge, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem]
    -- So the cost counts the boxes that `sum_card_boxes_le` bounds.
    simpa [h_box, sum_add_distrib] using
      (Nat.cast_le (α := ℝ)).2 (sum_card_boxes_le T τ (hJ _ h_mem))
  have h_other (τ : D.Φ) (hτ : τ ∉ placesInducing Λ) (h : ℕ) (b : D.X (j + 1)) :
      cost τ h b = 0 := by
    simp only [cost, neighborCharge, neighborExponent, hτ, false_and, false_or, ite_false]
    split_ifs <;> simp
  calc ∑ τ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b)
      = ∑ τ ∈ placesInducing Λ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b) :=
        (sum_subset (subset_univ _) fun τ _ hτ ↦ by simp [h_other τ hτ]).symm
    _ ≤ ∑ τ ∈ placesInducing Λ,
          ((if τ ∈ D.aPlaces then D.a else 0) + r * lowColumnCount D.columnCount (D.n (j + 1)) τ : ℝ) :=
        sum_le_sum h_inducing
    _ = _ := by simp [sum_heckeScalingExponent, sum_add_distrib, mul_sum, inter_comm, mul_comm]

/-- **One lift, evaluated at a neighbor.** Let `Λ` be a marked set of primes of the CM field
`E = D.E` above `p`, and let `ϑ` be a twist. The finite adelic unitary groups of the definite spaces
`X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`. Let `φ` be a standard datum of level
one: a `p`-integral combination of translates of the integral vacuum by points integral above `p`.
Let the component of `g` at each `l ∈ Λ` lie in the double coset `basicDoubleCoset` of
`diag(ϖ 1_i, 1)` for some `i ≤ 𝔯`, with `𝔯 = D.ceilLogLifts p`, the least exponent with `m ≤ p ^ 𝔯`
for `m = D.m` the number of lifts. Then the kernel of the datum `ω (1, g) φ` multiplies `p`-adic
gauges of weight vectors by at most `p ^ (∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent Λ j)`
(`Kernel.raises`). Here `heckeScalingExponent l` is `D.a` times the number of places in `D.aPlaces`
that induce `l`, and `neighborLiftGaugeExponent Λ j` is `𝔯` times the number of columns of height below `n_{j+1}` and
different from one at the places inducing a prime of `Λ`, less `D.divisibilityBound`. -/
lemma IsMarked.ω_ofSplitPlaces_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) {j : ℕ}
    {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1)
    {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) φ ∈
      (D.liftKernel ϑ j).raises 1 1 (p ^ (∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent Λ j)) := by
  -- Up to integral elements `g` is diagonal, so it suffices to bound the jets weighted by its
  -- entries. The count with charges bounds the jets, and the rest is counted by boxes.
  classical
  have hp_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
  obtain ⟨J, u, v, hJ, hu, hv, rfl⟩ : ∃ (J : FinPlace D.E → Finset (D.X (j + 1)))
      (u v : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧ (∀ l : Λ, u l ∈ localIntGL (D.X (j + 1)) l.val) ∧
      (∀ l : Λ, v l ∈ localIntGL (D.X (j + 1)) l.val) ∧ g = u * neighborDiagonal p Λ J * v :=
    hΛ.exists_eq_mul_neighborDiagonal_mul hg
  have hu_int : ofSplitPlaces hΛ.star_notMem u ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  have hv_int : ofSplitPlaces hΛ.star_notMem v ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  rw [map_mul, map_mul]
  refine omega_mem_raises_of_schurJet_le hφ hu_int hv_int
    (hΛ.map_ofSplitPlaces_neighborDiagonal J) fun f hf rowFilling colFilling ↦ ?_
  -- The count of the jets, with the long rows at the places inducing a prime of `Λ` removed.
  let charge : D.Φ → ℕ → D.X (j + 1) → ℕ := neighborCharge Λ J
  have h_jet : ‖ιₚ (schurJet D.columnCount
      ((D.homX j).jetSeries (star (D.piMBar : ℂ) * P.jetScale D.towerExp) f) rowFilling
          colFilling)‖ ≤
      p ^ ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) := by
    simp_rw [divisibilityBound, ← card_X]
    exact norm_schurJet_jetSeries_le_of_charges_factorialLoss hΛ.isSmallNonsplit.2 (isLiftWeight_columnCount j).1
      hf norm_star_piMBar_le_one _ _ (hΛ.neighborCharge_ne_zero_or_partner J) rowFilling colFilling
  -- The boxes with their exponents and charges are counted by the long rows and low columns.
  have h_cost : (∑ τ, ∑ h, ∑ c, ∑ b, ((neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) +
        charge τ h.1 ((rowFilling τ).1 h c b))) ≤
      ∑ l ∈ Λ, heckeScalingExponent l + D.ceilLogLifts p * ∑ τ ∈ placesInducing Λ,
        lowColumnCount D.columnCount (D.n (j + 1)) τ :=
    hΛ.sum_neighborExponent_add_neighborCharge_le hJ rowFilling
  -- Write the weight of the entry as a power of `p`; the determinants cancel by the balance.
  have h_norm (e : ℤ) : ‖(p : ℂ_[p]) ^ (-e)‖ = (p : ℝ) ^ (e : ℝ) := by simp [norm_p_eq_inv]
  have h_weight : diagonalWeight (D.lastEntry (j + 1))
        (fun τ b ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b)) rowFilling =
      (p : ℝ) ^ ∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) := by
    simp_rw [diagonalWeight, h_norm, ← rpow_sum_of_pos hp_pos, ← rpow_intCast,
      ← rpow_mul hp_pos.le, ← rpow_add hp_pos, ← rpow_sum_of_pos hp_pos,
      sum_add_distrib, hΛ.sum_neighborExponent_mul_lastEntry_eq_zero J j, zero_add]
  -- The exponents add up to the cost bounded in `h_cost`, less the divisibility bound.
  have h_exponent : (∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ)) +
      ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) ≤
      (∑ l ∈ Λ, heckeScalingExponent l : ℕ) + neighborLiftGaugeExponent Λ j := by
    simp only [sum_add_distrib] at h_cost
    push_cast [neighborLiftGaugeExponent] at h_cost ⊢
    linarith
  grw [h_weight, h_jet, ← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exponent

end New.Data

end
