module

public import New.AutomorphicForm.SourceForms.Integrality
public import Lib.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces
public import New.NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm
public import New.ThetaLift.UpperRow.ChainValuation
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter
public import New.UpperBound.Divisibility.GainComparison
public import New.ThetaLift.Kernels.SchurJetGauge

/-!
# Divisibility of one lift at a neighboring point
-/

@[expose] public section

namespace New

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- The finite place induced by the CM embedding at an infinite place. -/
noncomputable def inducedPlaceAt {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : FinPlace (P.E s) :=
  placeOfEmb (ιₚ.comp (New.Φ τ))


/-- Marked primes are disjoint from their conjugates, have uniformizer `p`, and partner infinite
places induce conjugate primes. -/
def IsConjugateNeighborSupport {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (Λ : Finset (FinPlace (P.E s))) : Prop :=
  (∀ l ∈ Λ, star l ∉ Λ) ∧
  (∀ l ∈ Λ, l.valuation (P.E s) p = WithZero.exp (-1)) ∧
  (∀ j ∈ partnerExponents P.d p, ∀ τ : P.Φ s,
    inducedPlaceAt (p := p) (P.partner s p j τ) = star (inducedPlaceAt (p := p) τ))

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace (P.E s))}

open scoped Classical in
noncomputable abbrev placesInducingAt (Λ : Finset (FinPlace (P.E s))) : Finset (P.Φ s) :=
  univ.filter (fun τ ↦ inducedPlaceAt (p := p) τ ∈ Λ)

open scoped Classical in
noncomputable abbrev placesInducingConjAt (Λ : Finset (FinPlace (P.E s))) : Finset (P.Φ s) :=
  univ.filter (fun τ ↦ star (inducedPlaceAt (p := p) τ) ∈ Λ)

open scoped Classical in
/-- Sets `J l` of row indices at the primes of `Λ`, read at the infinite places: `τ` gets the set
of its induced prime if that lies in `Λ`, and the set of the conjugate prime otherwise. -/
noncomputable def markedIndices {n' : Type} (Λ : Finset (FinPlace (P.E s)))
    (J : FinPlace (P.E s) → Finset n') (τ : P.Φ s) : Finset n' :=
  if inducedPlaceAt (p := p) τ ∈ Λ then J (inducedPlaceAt (p := p) τ) else J (star (inducedPlaceAt (p := p) τ))

open scoped Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided when the lift is evaluated
at the neighbor given by `J`: it is `1` on the marked indices at the places inducing a prime of `Λ`,
`-1` on those at the places inducing its conjugate, and `0` elsewhere. -/
noncomputable def neighborExponent {n' : Type} (Λ : Finset (FinPlace (P.E s)))
    (J : FinPlace (P.E s) → Finset n') (τ : P.Φ s) (b : n') : ℤ :=
  (if τ ∈ placesInducingAt (p := p) Λ ∧ b ∈ markedIndices (p := p) Λ J τ then 1 else 0) -
    if τ ∈ placesInducingConjAt (p := p) Λ ∧ b ∈ markedIndices (p := p) Λ J τ then 1 else 0

open scoped Classical in
/-- The charge of a box with index `b` in a column of height `h` at `τ`. It is `1` at a place
inducing a prime of `Λ` if `h = 1` and `b` is not marked, and at a place inducing the conjugate of a
prime of `Λ`, for any `h`, if `b` is marked; otherwise it is `0`. -/
noncomputable def neighborCharge {n' : Type} (Λ : Finset (FinPlace (P.E s)))
    (J : FinPlace (P.E s) → Finset n') (τ : P.Φ s) (h : ℕ) (b : n') : ℕ :=
  if τ ∈ placesInducingAt (p := p) Λ ∧ h = 1 ∧ b ∉ markedIndices (p := p) Λ J τ ∨
      τ ∈ placesInducingConjAt (p := p) Λ ∧ b ∈ markedIndices (p := p) Λ J τ then 1 else 0

open scoped Classical in
/-- The diagonal matrix over the completion at `l` with entry `p` at the indices in `J l` and `1` at
the others. -/
noncomputable def neighborDiagonal (p : ℕ) [Fact p.Prime] {n' : Type} [Fintype n'] [DecidableEq n']
    (Λ : Finset (FinPlace (P.E s))) (J : FinPlace (P.E s) → Finset n') (l : Λ) : GL n' (LocField l.val) :=
  diagGL fun b : n' ↦ if b ∈ J l then .mk0 p NeZero.out else 1

open scoped Classical in
/-- In each column of height one there is exactly one box. In a low column, at most `r` boxes
carry indices in a set of size at most `r`, by column injectivity. -/
lemma sum_card_boxes_le {n' : Type} [Fintype n'] {κ : P.Φ s → ℕ → ℕ} {r : ℕ} (T : WeylIndex n' κ) (τ : P.Φ s)
    {I : Finset (n')} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card n'), ∑ c : Fin (κ τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      heightOneColumns κ (Fintype.card n') τ + r * lowColumnCount κ (Fintype.card n') τ := by
  have h_height (h : Fin (Fintype.card n')) : ∑ c : Fin (κ τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if h.1 = 1 then κ τ h else 0) +
        r * if h.1 = 1 then 0 else κ τ h := by
    have h_col (c : Fin (κ τ h)) : #{b : Fin h | (T τ).1 h c b ∈ I} ≤ r :=
      (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
        hI
    split_ifs with h_one
    · simp [h_one, card_filter_add_card_filter_not]
    · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
  grw [sum_le_sum fun h _ ↦ h_height h]
  simp only [heightOneColumns, lowColumnCount, mul_sum, sum_range, sum_add_distrib, le_refl]

/-- Let `J l` be a set of indices for each prime `l`, and let `τ' = -p ^ e τ` be the partner of the
infinite place `τ` for an exponent `e` in `partnerExponents P.d p`. Suppose that the prime induced
by `τ` lies in `Λ`, or that `h = 1` and the prime induced by `τ'` lies in `Λ`. Then the index `b` is
charged in a column of height one at `τ` or in a column of height `h` at `τ'`. -/
private lemma neighborCharge_ne_zero_or_partner (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type}
    (J : FinPlace (P.E s) → Finset ι) (e : ℕ) (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) (h : ℕ)
    (b : ι)
    (h_inducing : τ ∈ placesInducingAt (p := p) Λ ∨ h = 1 ∧ P.partner s p e τ ∈ placesInducingAt (p := p) Λ) :
    neighborCharge (p := p) Λ J τ 1 b ≠ 0 ∨ neighborCharge (p := p) Λ J (P.partner s p e τ) h b ≠ 0 := by
  have h_conj := hΛ.2.2 e he τ
  have h_same (hτ : τ ∈ placesInducingAt (p := p) Λ ∨ τ ∈ placesInducingConjAt (p := p) Λ) :
      markedIndices (p := p) Λ J (P.partner s p e τ) = markedIndices (p := p) Λ J τ := by
    simp only [mem_filter, mem_univ, true_and] at hτ
    grind [markedIndices, hΛ.1, star_star]
  have h_unmarked {σ : P.Φ s} (hσ : σ ∈ placesInducingAt (p := p) Λ) (hb : b ∉ markedIndices (p := p) Λ J σ) :
      neighborCharge (p := p) Λ J σ 1 b ≠ 0 :=
    (ite_eq_left (.inl ⟨hσ, rfl, hb⟩)).trans_ne one_ne_zero
  have h_marked {σ : P.Φ s} (hσ : σ ∈ placesInducingConjAt (p := p) Λ) (hb : b ∈ markedIndices (p := p) Λ J σ) (h' : ℕ) :
      neighborCharge (p := p) Λ J σ h' b ≠ 0 :=
    (ite_eq_left (.inr ⟨hσ, hb⟩)).trans_ne one_ne_zero
  -- The other place induces the conjugate prime and has the same marked indices. An index that is
  -- not marked is charged at the place inducing a prime of `Λ`, a marked one at the place inducing
  -- its conjugate.
  obtain hτ | ⟨rfl, h_partner⟩ := h_inducing
  · have h_partner : P.partner s p e τ ∈ placesInducingConjAt (p := p) Λ := by simpa [h_conj] using hτ
    by_cases hb : b ∈ markedIndices (p := p) Λ J τ
    · exact .inr (h_marked h_partner (by rwa [h_same (.inl hτ)]) h)
    · exact .inl (h_unmarked hτ hb)
  · have hτ : τ ∈ placesInducingConjAt (p := p) Λ := by simpa [h_conj] using h_partner
    by_cases hb : b ∈ markedIndices (p := p) Λ J τ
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
lemma exists_eq_mul_neighborDiagonal_mul {r : ℕ} (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {g : (l : Λ) → GL ι (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ r, g l ∈ basicDoubleCoset ι l.val i) :
    ∃ (J : FinPlace (P.E s) → Finset ι) (a b : (l : Λ) → GL ι (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ r) ∧
      (∀ l : Λ, a l ∈ localIntGL ι l.val) ∧
      (∀ l : Λ, b l ∈ localIntGL ι l.val) ∧
      g = a * neighborDiagonal p Λ J * b := by
  classical
  let i (l : Λ) := Nat.find (hg l)
  have hi (l : Λ) := (Nat.find_spec (hg l)).1
  have hg' (l : Λ) : g l ∈ basicDoubleCoset ι l.val (i l) := (Nat.find_spec (hg l)).2
  have h_card (l : Λ) : i l ≤ Fintype.card ι := le_card_of_mem_basicDoubleCoset (hg' l)
  refine Trunc.induction_on (Fintype.truncEquivFin ι) fun order ↦ ?_
  let J (l : FinPlace (P.E s)) : Finset ι :=
    if hl : l ∈ Λ then initialIndices order (i ⟨l, hl⟩) (h_card ⟨l, hl⟩) else ∅
  have hJ (l : FinPlace (P.E s)) (hl : l ∈ Λ) : #(J l) = i ⟨l, hl⟩ := by
    simp [J, hl]
  have h_coset (l : Λ) :
      g l ∈ DoubleCoset.doubleCoset (neighborDiagonal p Λ J l) (localIntGL ι l.val)
        (localIntGL ι l.val) := by
    have h_unif : Valued.v (Units.mk0 (p : LocField l.val) NeZero.out).val = WithZero.exp (-1) := by
      simp [← v_algebraMap_eq_valuation, ← hΛ.2.1 l l.2]
    rw [neighborDiagonal, ← basicDoubleCoset_eq (diagGL_mem_basicDoubleCoset h_unif (J l)).1,
      hJ l l.2]
    exact hg' l
  have h_decomp (l : Λ) :
      ∃ a ∈ localIntGL ι l.val, ∃ b ∈ localIntGL ι l.val,
        g l = a * neighborDiagonal p Λ J l * b :=
    DoubleCoset.mem_doubleCoset.1 (h_coset l)
  choose a ha b hb h_eq using h_decomp
  exact ⟨J, a, b, fun l hl ↦ (hJ l hl).trans_le (hi _), ha, hb, funext h_eq⟩

/-- Let `Λ` be a marked set of primes of `E = (P.E s)` above `p`. The element
`ofSplitPlaces _ (neighborDiagonal p Λ J)` of the finite adelic unitary group is diagonal with `p`
on `J l` at each `l ∈ Λ`, `p⁻¹` on `J l` at the conjugate of `l`, and `1` elsewhere. For an infinite
place `τ`, read it in `ℂ_[p]` through the extension `adeleExtension` to the finite adeles of the
embedding `weightEmbedding ιₚ τ : x ↦ ιₚ (τ x̄)`, which takes the component at the conjugate of the
prime induced by `τ`. The result is diagonal with entries `p ^ (-neighborExponent (p := p) Λ J τ b)`. -/
lemma map_ofSplitPlaces_neighborDiagonal (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (J : FinPlace (P.E s) → Finset ι) (τ : P.Φ s) :
    (ofSplitPlaces hΛ.1 (neighborDiagonal p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-neighborExponent (p := p) Λ J τ b) := by
  classical
  have h_place (w : FinPlace (P.E s)) (f : LocField w →+* ℂ_[p]) :
      (Gf.atPlace w (ofSplitPlaces hΛ.1 (neighborDiagonal p Λ J))).val.map f =
        .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ ((if w ∈ Λ ∧ b ∈ J w then 1 else 0) -
          if star w ∈ Λ ∧ b ∈ J (star w) then 1 else 0 : ℤ) := by
    by_cases hw : w ∈ Λ
    · simp [neighborDiagonal, apply_ite, hw, hΛ.1 w hw, atPlace_ofSplitPlaces _ _ ⟨w, hw⟩]
    · by_cases hw' : star w ∈ Λ
      · simp [neighborDiagonal, apply_ite, hw, hw', ← map_inv, atPlace_star (star_star w),
          atPlace_ofSplitPlaces _ _ ⟨star w, hw'⟩]
      · simp [hw, hw', mem_supportedOn.1 (ofSplitPlaces_mem_supportedOn _ _)]
  -- The map read at `τ` factors through the completion at the place of `weightEmbedding ιₚ τ`.
  refine (h_place (placeOfEmb (weightEmbedding ιₚ τ))
    (placeOfEmbExtension (weightEmbedding ιₚ τ))).trans ?_
  rw [show placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlaceAt (p := p) τ) from placeOfEmb_comp_star _,
    star_star]
  congr! 2 with b
  simp only [neighborExponent, markedIndices, mem_filter, mem_univ, true_and]
  grind [hΛ.1, star_star]

open scoped Classical in
private lemma sum_mul_neighborExponent_eq_zero
    (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
    (J : FinPlace (P.E s) → Finset ι) (ea : P.Φ s → ℤ)
    (hbalance : ∀ l ∈ Λ,
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlaceAt (p := p) τ = l), ea τ) =
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlaceAt (p := p) τ = star l), ea τ)) :
    ∑ τ : P.Φ s, (∑ b : ι, neighborExponent (p := p) Λ J τ b : ℝ) * ea τ = 0 := by
  classical
  let f (τ : P.Φ s) := inducedPlaceAt (p := p) τ
  have h_fiber (g : P.Φ s → FinPlace (P.E s)) :
      ∑ τ, (if g τ ∈ Λ then (#(J (g τ)) : ℝ) * ea τ else 0) =
        ∑ l ∈ Λ, (#(J l) : ℝ) * ∑ τ ∈ univ.filter (fun τ ↦ g τ = l), (ea τ : ℝ) := by
    simp only [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    simp [eq_comm]
  have h_eq (τ : P.Φ s) :
      (∑ b : ι, neighborExponent (p := p) Λ J τ b : ℝ) * ea τ =
        (if f τ ∈ Λ then (#(J (f τ)) : ℝ) * ea τ else 0) -
        (if star (f τ) ∈ Λ then (#(J (star (f τ))) : ℝ) * ea τ else 0) := by
    by_cases h : f τ ∈ Λ
    · have hstar := hΛ.1 _ h
      simp [neighborExponent, markedIndices, placesInducingAt, placesInducingConjAt, f, h, hstar]
    · by_cases hstar : star (f τ) ∈ Λ <;>
        simp [neighborExponent, markedIndices, placesInducingAt, placesInducingConjAt, f, h, hstar]
  simp_rw [h_eq, sum_sub_distrib, h_fiber]
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun l hl ↦ ?_
  congr 1
  have h_eq : (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ f τ = l), ea τ) =
      ∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ star (f τ) = l), ea τ := by
    simpa [f, star_eq_iff_star_eq (r := inducedPlaceAt (p := p) _), eq_comm (a := star l)] using hbalance l hl
  exact_mod_cast h_eq

private lemma sum_neighborExponent_add_neighborCharge_le
    (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : P.Φ s → ℕ → ℕ} {r : ℕ}
    {J : FinPlace (P.E s) → Finset ι} (hJ : ∀ l ∈ Λ, #(J l) ≤ r)
    (T : WeylIndex ι κ) :
    ∑ τ : P.Φ s, ∑ h : Fin (Fintype.card ι), ∑ c : Fin (κ τ h), ∑ b : Fin h,
      ((neighborExponent (p := p) Λ J τ ((T τ).1 h c b) : ℝ) +
        neighborCharge (p := p) Λ J τ h.1 ((T τ).1 h c b)) ≤
    ∑ τ ∈ placesInducingAt (p := p) Λ,
      (heightOneColumns κ (Fintype.card ι) τ + r * lowColumnCount κ (Fintype.card ι) τ : ℝ) := by
  classical
  let cost (τ : P.Φ s) (h : ℕ) (b : ι) : ℝ :=
    neighborExponent (p := p) Λ J τ b + neighborCharge (p := p) Λ J τ h b
  have h_inducing (τ : P.Φ s) (hτ : τ ∈ placesInducingAt (p := p) Λ) :
      ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b) ≤
        (heightOneColumns κ (Fintype.card ι) τ + r * lowColumnCount κ (Fintype.card ι) τ : ℝ) := by
    have h_mem : inducedPlaceAt (p := p) τ ∈ Λ := by simpa using hτ
    have h_box (h : ℕ) (b : ι) : cost τ h b =
        (if b ∈ J (inducedPlaceAt (p := p) τ) then 1 else 0) +
          if h = 1 ∧ b ∉ J (inducedPlaceAt (p := p) τ) then 1 else 0 := by
      simp [cost, neighborCharge, neighborExponent, markedIndices, h_mem, hΛ.1 _ h_mem]
    simpa [h_box, sum_add_distrib] using
      (Nat.cast_le (α := ℝ)).2 (sum_card_boxes_le T τ (hJ _ h_mem))
  have h_other (τ : P.Φ s) (hτ : τ ∉ placesInducingAt (p := p) Λ) (h : ℕ) (b : ι) :
      cost τ h b = 0 := by
    simp only [cost, neighborCharge, neighborExponent, hτ, false_and, false_or, ite_false]
    split_ifs <;> simp
  calc ∑ τ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b)
      = ∑ τ ∈ placesInducingAt (p := p) Λ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b) :=
        (sum_subset (subset_univ _) fun τ _ hτ ↦ by simp [h_other τ hτ]).symm
    _ ≤ _ := sum_le_sum h_inducing

open scoped Classical in
/-- Evaluating the standard theta kernel at neighboring lattices costs the marked height-one
boxes and at most `r` boxes in each other marked column, less the diagram divisibility. -/
theorem omega_ofSplitPlaces_mem_raises_of_neighbors
    {P : Parameters} {s p r : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ}
    {K : Subgroup (Gf (P.E s) n)} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (hκ : IsLiftWeight n n' κ eb e) (hinert : chiK P.d p = -1)
    (Λ : Finset (FinPlace (P.E s)))
    (hsupport : IsConjugateNeighborSupport (p := p) Λ)
    (hbalance : ∀ l ∈ Λ,
      (∑ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ inducedPlaceAt (p := p) τ = l), ea τ) =
      (∑ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ inducedPlaceAt (p := p) τ = star l), ea τ))
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    {φ : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hφ : φ.val ∈ standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (g : (l : Λ) → GL n' (LocField l.val))
    (hg : ∀ l : Λ, ∃ i ≤ r, g l ∈ basicDoubleCoset n' l.val i) :
    let N := Fintype.card n'
    let S := placesInducingAt (p := p) Λ
    let ker := thetaKernel hκ (c * P.jetScale s) ha hb K
    ker.ω (1, ofSplitPlaces hsupport.1 g) φ ∈ ker.raises 1 1
      ((p : ℝ) ^ ((∑ τ ∈ S,
          (heightOneColumns κ N τ + r * lowColumnCount κ N τ : ℕ)) -
        diagramDivisibilityAt P.d p (P.partner s p) κ N S)) := by
  -- Up to integral elements `g` is diagonal, so it suffices to bound the jets weighted by its
  -- entries. The count with charges bounds the jets, and the rest is counted by boxes.
  classical
  dsimp only
  let S := placesInducingAt (p := p) Λ
  have hp_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
  obtain ⟨J, u, v, hJ, hu, hv, rfl⟩ : ∃ (J : FinPlace (P.E s) → Finset n')
      (u v : (l : Λ) → GL n' (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ r) ∧ (∀ l : Λ, u l ∈ localIntGL n' l.val) ∧
      (∀ l : Λ, v l ∈ localIntGL n' l.val) ∧ g = u * neighborDiagonal p Λ J * v :=
    exists_eq_mul_neighborDiagonal_mul hsupport hg
  have hu_int : ofSplitPlaces hsupport.1 u ∈ integralAbove n' p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  have hv_int : ofSplitPlaces hsupport.1 v ∈ integralAbove n' p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  rw [map_mul, map_mul]
  refine omega_mem_raises_of_schurJet_le (P := P) (s := s) (ha := ha) (hb := hb)
    (hκ := hκ) hφ hu_int hv_int
    (map_ofSplitPlaces_neighborDiagonal hsupport J) fun f hf rowFilling colFilling ↦ ?_
  -- The count of the jets, with the long rows at the places inducing a prime of `Λ` removed.
  let charge : P.Φ s → ℕ → n' → ℕ := neighborCharge (p := p) Λ J
  have h_jet : ‖ιₚ (schurJet κ
      (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeries (c * P.jetScale s) f) rowFilling
          colFilling)‖ ≤
      p ^ ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        diagramDivisibilityAt P.d p (P.partner s p) κ (Fintype.card n') S) := by
    unfold diagramDivisibilityAt
    exact norm_schurJet_jetSeries_le_of_charges_factorialLoss (by simp [hinert]) hκ.1
      hf hc _ _ (neighborCharge_ne_zero_or_partner hsupport J) rowFilling colFilling
  -- The boxes with their exponents and charges are counted by the long rows and low columns.
  have h_cost : (∑ τ, ∑ h, ∑ c, ∑ b, ((neighborExponent (p := p) Λ J τ ((rowFilling τ).1 h c b) : ℝ) +
        charge τ h.1 ((rowFilling τ).1 h c b))) ≤
      ∑ τ ∈ S, (heightOneColumns κ (Fintype.card n') τ + r * lowColumnCount κ (Fintype.card n') τ : ℝ) :=
    sum_neighborExponent_add_neighborCharge_le hsupport hJ rowFilling
  -- Write the weight of the entry as a power of `p`; the determinants cancel by the balance.
  have h_norm (e : ℤ) : ‖(p : ℂ_[p]) ^ (-e)‖ = (p : ℝ) ^ (e : ℝ) := by simp [norm_p_eq_inv]
  have h_weight : diagonalWeight (ea)
        (fun τ b ↦ (p : ℂ_[p]) ^ (-neighborExponent (p := p) Λ J τ b)) rowFilling =
      (p : ℝ) ^ ∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent (p := p) Λ J τ ((rowFilling τ).1 h c b) : ℝ) := by
    simp_rw [diagonalWeight, h_norm, ← rpow_sum_of_pos hp_pos, ← rpow_intCast,
      ← rpow_mul hp_pos.le, ← rpow_add hp_pos, ← rpow_sum_of_pos hp_pos,
      sum_add_distrib, sum_mul_neighborExponent_eq_zero hsupport J ea hbalance, zero_add]
  -- The exponents add up to the cost bounded in `h_cost`, less the divisibility bound.
  have h_exponent : (∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent (p := p) Λ J τ ((rowFilling τ).1 h c b) : ℝ)) +
      ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        diagramDivisibilityAt P.d p (P.partner s p) κ (Fintype.card n') S) ≤
      (↑(∑ τ ∈ S, (heightOneColumns κ (Fintype.card n') τ + r * lowColumnCount κ (Fintype.card n') τ)) : ℝ) - diagramDivisibilityAt P.d p (P.partner s p) κ (Fintype.card n') S := by
    push_cast at h_cost ⊢
    simp only [sum_add_distrib] at h_cost ⊢
    linarith
  grw [h_weight, h_jet, ← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exponent

end New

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
  classical
  have hsupport : IsConjugateNeighborSupport (p := p) Λ :=
    ⟨hΛ.star_notMem, fun l hl ↦ hΛ.valuation_natCast_eq_exp_neg_one hl, fun i hi τ ↦ by
      have h_odd : Odd i := by rwa [partnerExponents_of_inert hΛ.isExceptional.1] at hi
      exact D.inducedPlace_neg_pow_mul_of_odd hΛ.isExceptional.1 h_odd τ⟩
  have hbalance (l : FinPlace D.E) (hl : l ∈ Λ) :
      (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlaceAt (p := p) τ = l), D.lastEntry (j + 1) τ) =
      (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlaceAt (p := p) τ = star l), D.lastEntry (j + 1) τ) := by
    refine sum_equiv (.mulLeft (D.placeOfInt (-p))) (fun τ ↦ ?_) fun τ hτ ↦ ?_
    · simp only [mem_filter, mem_univ, true_and]
      change inducedPlace τ = l ↔ inducedPlace (D.placeOfInt (-p) * τ) = star l
      simp [hΛ.inducedPlace_placeOfInt_neg_mul]
    have h_eq : inducedPlace τ = l := (mem_filter.1 hτ).2
    have h_mem : inducedPlace τ ∈ Λ := h_eq ▸ hl
    have h_weight : (D.weight τ : ℝ) = D.weight (D.placeOfInt (-p) * τ) := by
      simp [hΛ.cast_weight_eq, hΛ.inducedPlace_placeOfInt_neg_mul, h_mem]
    simp [lastEntry, liftWeight_eq, Nat.cast_injective h_weight]
  have h_weight :
      (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
        D.lastEntry (j + 1) := by grind [lastEntry, card_X]
  have ha := ((D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist
    (n := D.X j)).of_weight_eq h_weight
  have hb := (D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist
    (n := D.X (j + 1))
  have h := omega_ofSplitPlaces_mem_raises_of_neighbors
    (P := P) (s := D.towerExp) (r := D.ceilLogLifts p) (K := D.levelX j)
    (c := star (D.piMBar : ℂ)) ha hb (D.isLiftWeight_columnCount j) hΛ.isExceptional.1 Λ hsupport hbalance
    norm_star_piMBar_le_one hφ g hg
  have h_div :
      diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (Fintype.card (D.X (j + 1)))
        (placesInducing Λ) = D.divisibilityBound p j (placesInducing Λ) := by
    rw [card_X]
    rfl
  have h_height (τ : D.Φ) :
      (heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) = if τ ∈ D.aPlaces then (D.a : ℝ) else 0 := by
    simpa [eraseHeightOne_empty] using (heightOneColumns_eraseHeightOne (D := D) j ∅ τ)
  have h_count :
      (↑(∑ τ ∈ placesInducing Λ,
          (heightOneColumns D.columnCount (Fintype.card (D.X (j + 1))) τ +
            D.ceilLogLifts p * lowColumnCount D.columnCount (Fintype.card (D.X (j + 1))) τ)) : ℝ) =
        (∑ l ∈ Λ, heckeScalingExponent l : ℕ) + D.ceilLogLifts p *
          (↑(∑ τ ∈ placesInducing Λ, lowColumnCount D.columnCount (D.n (j + 1)) τ) : ℝ) := by
    rw [card_X, sum_heckeScalingExponent]
    push_cast
    simp [h_height, sum_add_distrib, mul_sum, inter_comm, mul_comm]
  have h_set : placesInducingAt (p := p) Λ = placesInducing Λ :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h_exponent :
      (↑(∑ τ ∈ placesInducingAt (p := p) Λ,
          (heightOneColumns D.columnCount (Fintype.card (D.X (j + 1))) τ +
            D.ceilLogLifts p * lowColumnCount D.columnCount (Fintype.card (D.X (j + 1))) τ)) : ℝ) -
        diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (Fintype.card (D.X (j + 1)))
          (placesInducingAt (p := p) Λ) =
        (∑ l ∈ Λ, heckeScalingExponent l : ℕ) + neighborLiftGaugeExponent Λ j := by
    rw [h_set, h_count, h_div, neighborLiftGaugeExponent, add_sub_assoc]
  dsimp only at h
  rw [h_exponent] at h
  exact h

end New.Data

end
