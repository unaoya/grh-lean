module

public import Representations.SchurModule.YoungDiagram.General.SourceBoxCounts
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

/-!
# Divisibility of one lift at a neighboring point
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange


namespace ThetaLift

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- At the given infinite places, the low columns contribute `orderBound` each,
and the diagram divisibility is deducted from the loss exponent. -/
noncomputable def neighborLiftGaugeExponent {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p : ℕ) [Fact d.Prime]
    (S : Finset (NumberField.InfinitePlace E)) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → NumberField.InfinitePlace E → NumberField.InfinitePlace E) (rank orderBound : ℕ) : ℝ :=
  orderBound * ∑ τ ∈ S, lowColumnCount κ rank τ -
    diagramDivisibilityAt d p pr κ rank S

/-- Marked primes are disjoint from their conjugates, have uniformizer `p`, and partner infinite
places induce conjugate primes. -/
def IsConjugateNeighborSupport {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (Λ : Finset (FinPlace (P.E s))) : Prop :=
  (∀ l ∈ Λ, star l ∉ Λ) ∧
  (∀ l ∈ Λ, l.valuation (P.E s) p = WithZero.exp (-1)) ∧
  (∀ j ∈ partnerExponents P.d p, ∀ τ : P.Φ s,
    inducedPlace (p := p) (P.partner s p j τ) = star (inducedPlace (p := p) τ))

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace (P.E s))}

open scoped Classical in
/-- The infinite places `τ : P.Φ s` for which `inducedPlace (p := p) τ ∈ Λ`. -/
noncomputable abbrev placesInducingAt (Λ : Finset (FinPlace (P.E s))) : Finset (P.Φ s) :=
  univ.filter (fun τ ↦ inducedPlace (p := p) τ ∈ Λ)

open scoped Classical in
/-- The infinite places `τ : P.Φ s` for which `star (inducedPlace (p := p) τ) ∈ Λ`. -/
noncomputable abbrev placesInducingConjAt (Λ : Finset (FinPlace (P.E s))) : Finset (P.Φ s) :=
  univ.filter (fun τ ↦ star (inducedPlace (p := p) τ) ∈ Λ)

open scoped Classical in
/-- Sets `J l` of row indices at the primes of `Λ`, read at the infinite places: `τ` gets the set
of its induced prime if that lies in `Λ`, and the set of the conjugate prime otherwise. -/
noncomputable def markedIndices {n' : Type} (Λ : Finset (FinPlace (P.E s)))
    (J : FinPlace (P.E s) → Finset n') (τ : P.Φ s) : Finset n' :=
  if inducedPlace (p := p) τ ∈ Λ then J (inducedPlace (p := p) τ) else J (star (inducedPlace (p := p) τ))

open scoped Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided at the neighbor given
by `J`. When `Λ` is disjoint from its conjugate, the exponent is `1` on the marked indices at
places inducing a prime in `Λ`, `-1` on the marked indices at places inducing a conjugate prime,
and `0` elsewhere. -/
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

/-- The first `i` indices in the supplied numbering for a neighbouring lattice. -/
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
private lemma exists_eq_mul_neighborDiagonal_mul {r : ℕ} (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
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
private lemma map_ofSplitPlaces_neighborDiagonal (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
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
  rw [placeOfEmb_comp_star, star_star]
  congr! 2 with b
  simp only [neighborExponent, markedIndices, mem_filter, mem_univ, true_and, inducedPlace]
  grind [hΛ.1, star_star]

open scoped Classical in
private lemma sum_mul_neighborExponent_eq_zero
    (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
    (J : FinPlace (P.E s) → Finset ι) (ea : P.Φ s → ℤ)
    (hbalance : ∀ l ∈ Λ,
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = l), ea τ) =
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = star l), ea τ)) :
    ∑ τ : P.Φ s, (∑ b : ι, neighborExponent (p := p) Λ J τ b : ℝ) * ea τ = 0 := by
  classical
  let f (τ : P.Φ s) := inducedPlace (p := p) τ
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
    simpa [f, star_eq_iff_star_eq (r := inducedPlace (p := p) _), eq_comm (a := star l)] using hbalance l hl
  exact_mod_cast h_eq

private lemma sum_neighborExponent_add_neighborCharge_le
    (hΛ : IsConjugateNeighborSupport (p := p) Λ) {ι : Type} [Fintype ι]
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
    have h_mem : inducedPlace (p := p) τ ∈ Λ := by simpa using hτ
    have h_box (h : ℕ) (b : ι) : cost τ h b =
        (if b ∈ J (inducedPlace (p := p) τ) then 1 else 0) +
          if h = 1 ∧ b ∉ J (inducedPlace (p := p) τ) then 1 else 0 := by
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
      (∑ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = l), ea τ) =
      (∑ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = star l), ea τ))
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    {φ : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hφ : φ.val ∈ standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (g : (l : Λ) → GL n' (LocField l.val))
    (hg : ∀ l : Λ, ∃ i ≤ r, g l ∈ basicDoubleCoset n' l.val i) :
    let N := Fintype.card n'
    let S := placesInducingAt (p := p) Λ
    let ker := P.normalizedThetaKernel hκ c ha hb K
    ker.ω (1, ofSplitPlaces hsupport.1 g) φ ∈ ker.raises 1 1
      ((p : ℝ) ^ ((∑ τ ∈ S, (heightOneColumns κ N τ : ℝ)) +
        neighborLiftGaugeExponent (E := P.E s) P.d p S κ (P.partner s p) N r)) := by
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
  have h_jet : ‖ιₚ (P.normalizedSchurJet κ c f rowFilling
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
      (∑ τ ∈ S, (heightOneColumns κ (Fintype.card n') τ : ℝ)) +
        neighborLiftGaugeExponent (E := P.E s) P.d p S κ (P.partner s p) (Fintype.card n') r := by
    rw [neighborLiftGaugeExponent]
    push_cast at h_cost ⊢
    rw [mul_sum]
    simp only [sum_add_distrib] at h_cost ⊢
    linarith
  rw [h_weight]
  refine (mul_le_mul_of_nonneg_left h_jet (by positivity)).trans ?_
  rw [← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exponent

end ThetaLift

end
