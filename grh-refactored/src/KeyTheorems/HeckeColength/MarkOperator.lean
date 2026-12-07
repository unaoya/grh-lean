module

public import Foundations.Analysis.General.Analysis.PrimePowerBounds
public import KeyTheorems.HeckeColength.SourceForms.HeckeEdgeCoordinates
public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces
import KeyTheorems.HeckeColength.Setting.LargeDegreeBounds

/-!
# The colength loss attached to a marked Frobenius cycle

The places inducing a marked prime correspond to the even letters of a Frobenius cycle.
The two inverse-power terms in its elementary divisor estimate then give a bound in
terms of the degree at those letters and the number of lifts.

## Relation to the literature

Source: undetermined.

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

open Analysis

@[expose] public section

open HeckeColength

namespace HeckeColength

open Finset

/-- Count the points over one place through an injective orbit parametrizing the two fibers. -/
private lemma card_filter_place_eq_card_filter_orbit
    {I J B : Type*} [Fintype I] [DecidableEq B] [Star B]
    (S : Finset J) (place : J → B) (v : B) (s : I → J)
    (h_inj : Function.Injective s)
    (h_range : ∀ x, x ∈ Set.range s ↔ x ∈ S ∧ (place x = v ∨ place x = star v)) :
    #{x ∈ S | place x = v} = #{i : I | place (s i) = v} := by
  classical
  have h_image : {x ∈ S | place x = v} = image s {i | place (s i) = v} := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, h_place⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range s := (h_range x).2 ⟨hx, .inl h_place⟩
      exact ⟨i, h_place, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((h_range (s i)).1 ⟨i, rfl⟩).1, hi⟩
  rw [h_image, card_image_of_injective _ h_inj]

end HeckeColength

open AutomorphicForm ClassField CyclotomicTower MatrixAlgebra NumberFields ProductFormula SchurModule UnitaryGroups

namespace CyclotomicTower.Parameters

open HeckeColength Finset ComplexConjugate NumberField

open scoped Classical in
/-- The class-one places inducing a split marked place are half the places in the orbit over
the marked place and its conjugate. -/
lemma card_filter_inducedPlace_add_self_eq_orderOf {P : Parameters} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] {l : FinPlace (P.E s)}
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (places : Finset (P.Φ s))
    (h_class : ∀ σ, classOf σ = 1 ↔ σ ∈ places)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_split : l.IsSplit) (h_place : l ∈ places.image (inducedPlace (p := p))) :
    let e := orderOf (classOf (P.placeOfInt s (-p)));
    #{σ ∈ places | inducedPlace (p := p) σ = l} +
      #{σ ∈ places | inducedPlace (p := p) σ = l} = orderOf (P.placeOfInt s (-p) ^ e) := by
  classical
  intro e
  let N := orderOf (P.placeOfInt s (-p) ^ e)
  have : NeZero N := ⟨(orderOf_pos _).ne'⟩
  obtain ⟨τ, hτ, hτl⟩ := Finset.mem_image.1 h_place
  let t : ZMod N → P.Φ s := cyclicPlaceOrbit (P.placeOfInt s (-p) ^ e) τ
  obtain ⟨ht_inj, ht_succ, ht_range⟩ : t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = P.placeOfInt s (-p ^ e) * t i) ∧
      ∀ σ : P.Φ s, σ ∈ Set.range t ↔ σ ∈ places ∧
        (inducedPlace σ = l ∨ inducedPlace σ = star l) := by
    simpa only [h_class, hτl] using
      cyclicPlaceOrbit_eq_class_one_fiber classOf h_inert h_odd ((h_class τ).2 hτ)
  let evenAt (i : ZMod N) : Bool := decide (inducedPlace (p := p) (t i) = l)
  have h_next (i : ZMod N) : evenAt (i + 1) = !evenAt i := by
    have hi := ((ht_range (t i)).1 ⟨i, rfl⟩).2
    dsimp only [evenAt]
    rw [ht_succ, inducedPlace_neg_pow_mul_of_odd h_inert h_odd]
    obtain h | h := hi <;> simp [h, h_split]
  have h_shift : #({i | evenAt i} : Finset (ZMod N))ᶜ = #{i | evenAt i} :=
    card_equiv (.addRight 1) (by simp [h_next])
  rw [card_filter_place_eq_card_filter_orbit places (inducedPlace (p := p)) l t ht_inj ht_range]
  have h_card : #{i | evenAt i} + #{i | evenAt i} = N := by
    simpa only [h_shift, ZMod.card] using card_add_card_compl {i | evenAt i}
  simpa only [evenAt, decide_eq_true_eq] using h_card


open scoped Classical in
/-- In the places of class one, the places above a split place or its conjugate
form a Frobenius cycle. The cycle also records the orientation and embedding
toward the chosen place. -/
private theorem exists_frobeniusCycle_of_inducedPlace_mem_class_one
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

namespace HeckeColength.Columns

open HeckeColength HeckeColength.Columns Finset Parameters RingHom Module Real IsLocalization AtPrime NumberField

open scoped Classical in
/-- The local colength bound, together with the numerical data for a uniform estimate. -/
private lemma markedOperatorColength_and_cycleSize
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf (P.E s) n)} [IsLevel K]
    (number : n ≃ Fin k) (h_rank : 1 < Fintype.card n) (columns : P.Φ s → ℕ → ℕ)
    (A : Finset (P.Φ s)) {Λ : Finset (FinPlace (P.E s))}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ A (inducedPlace (p := p)))
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (h_class : ∀ τ, classOf τ = 1 ↔ τ ∈ A)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_order_le : orderOf (classOf (P.placeOfInt s (-p))) ≤ p.clog m)
    (h_order_dvd : m ∣ orderOf (P.placeOfInt s (-p)))
    (hm_even : Even m)
    (h_row : ∀ τ ∈ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = if h = 1 then a else 0)
    (h_empty : ∀ τ ∉ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = 0)
    (h_free : ∀ g : Gf (P.E s) n, classAut stdRatPoints K g = ⊥)
    {l : FinPlace (P.E s)} (hl : l ∈ Λ) (h_level : maxCompactAt n l ≤ K) {θ : ℝ}
    (h_size : ∀ {N : ℕ} [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) embValRing),
      T.p = p → 0 < T.frobExp → T.frobExp ≤ T.p.clog m →
      N ≤ Fintype.card (P.Φ s) → m ≤ T.frobExp * N → T.IsLargeDegree k a (p.clog m) θ)
    (j₀ : ℕ) :
    let S := levelSpace (algFormRep columns 0) K 1
    let M := (IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)
    let scale := A.scaledFiberCard (inducedPlace (p := p)) a l
    let e := orderOf (classOf (P.placeOfInt s (-p)))
    let N := orderOf (P.placeOfInt s (-p) ^ e)
    IsOntoUpToColength (p : embValRing) M j₀
      (scaledSplitHeckeAtLevel (p := p) (algFormRep columns 0) K IsLevel.le h_level
        (FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)) (p.clog m) scale)
      ((elementaryDivisorConstant N (p ^ e) k a (p.clog m) e + θ * j₀) * Module.finrank ℂ S)
    ∧ ((N * (k ^ 2 * (e * N)) : ℕ) : ℝ) ≤ divisorConstant N (p ^ e) k a (p.clog m)
    ∧ ∃ ℓ : ℕ, ℓ + ℓ = N ∧ scale = a * ℓ := by
  classical
  intro S M scale e N
  have : NeZero N := .of_pos (orderOf_pos _)
  have h_induced := h_geometry.subset_image hl
  have h_above := Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace h_induced
  have h_split := FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)
  obtain ⟨T, t, hT_p, hT_o₀, hN, ht_range, hT_even, hι⟩ :=
    CyclotomicTower.Parameters.exists_frobeniusCycle_of_inducedPlace_mem_class_one
      classOf A h_class h_inert h_odd (hm_even.two_dvd.trans h_order_dvd) h_above h_split h_induced
  revert T
  rw [l.valuationSubringAtPrime_eq_valuationSubring]
  intro T hT_p hT_o₀ hT_even hι
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using AdmissibleData.not_isUnit_natCast_embValRing
  have h_exponent : scale = a * #{i : ZMod N | T.isEven i} := by
    dsimp only [scale]
    rw [Finset.scaledFiberCard_apply, card_filter_place_eq_card_filter_orbit
      A (inducedPlace (p := p)) l t t.injective ht_range]
    simp only [hT_even, decide_eq_true_eq]
    rfl
  have h_pos : 0 < T.frobExp := h_odd.pos.trans_eq hT_o₀.symm
  have h_order : T.frobExp ≤ T.p.clog m := by
    simpa only [hT_o₀, hT_p] using h_order_le
  have h_mN : m ≤ T.frobExp * N :=
    (Nat.le_of_dvd (orderOf_pos _) h_order_dvd).trans_eq (by rw [hN, hT_o₀])
  have h_large := h_size T hT_p h_pos h_order (orderOf_le_card_univ : N ≤ Fintype.card (P.Φ s)) h_mN
  let period := Equiv.ofInjective t t.injective
  have h_away (τ : P.Φ s) (hτ : τ ∈ A) (h_not : τ ∉ Set.range t) :
      let v := placeOfEmb (weightEmbedding ιₚ τ)
      v ≠ l ∧ star v ≠ l := by
    have h_place : placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) := by
      simp [inducedPlace, placeOfEmb_comp_star]
    have h_ne : inducedPlace τ ≠ l ∧ inducedPlace τ ≠ star l :=
      not_or.mp fun h ↦ h_not ((ht_range τ).2 ⟨hτ, h⟩)
    dsimp only
    rw [h_place, star_star]
    exact ⟨fun h ↦ h_ne.2 (by simpa only [star_star] using congrArg star h), h_ne.1⟩
  have h_colength :=
    Columns.isOntoUpToColength_scaledSplitHeckeAtLevel_of_oneRowCycle h_split h_above
      (Parameters.valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image h_induced h_inert)
      h_level h_free number h_rank A period
      (fun i ↦ h_row (period i) ((ht_range _).1 ⟨i, rfl⟩).1) h_empty h_away
      T h_nonunit hT_p hι h_large j₀

  refine ⟨?_, ?_, _, T.card_isEven_add_self, h_exponent⟩
  · rw [← h_exponent] at h_colength
    simpa only [FrobeniusCycle.P, hT_p, hT_o₀] using h_colength
  · simpa only [FrobeniusCycle.P, FrobeniusCycle.multinomialExponent, hT_p, hT_o₀,
      Nat.cast_mul] using h_large.mul_multinomialExponent_le_divisorConstant

open scoped Classical in
/-- At a marked place, the colength of the scaled Hecke operator up to `p ^ j₀` is bounded
by the elementary-divisor cost and the allowance for the extra generators, times the source
dimension. The length `N` of the orbit is the order of the `e`-th power of the place class. -/
lemma isOntoUpToColength_scaledSplitHeckeAtLevel_of_mark
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf (P.E s) n)} [IsLevel K]
    (number : n ≃ Fin k) (h_rank : 1 < Fintype.card n) (columns : P.Φ s → ℕ → ℕ)
    (A : Finset (P.Φ s)) {Λ : Finset (FinPlace (P.E s))}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ A (inducedPlace (p := p)))
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (h_class : ∀ τ, classOf τ = 1 ↔ τ ∈ A)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_order_le : orderOf (classOf (P.placeOfInt s (-p))) ≤ p.clog m)
    (h_order_dvd : m ∣ orderOf (P.placeOfInt s (-p)))
    (hm_even : Even m)
    (h_row : ∀ τ ∈ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = if h = 1 then a else 0)
    (h_empty : ∀ τ ∉ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = 0)
    (h_free : ∀ g : Gf (P.E s) n, classAut stdRatPoints K g = ⊥)
    {l : FinPlace (P.E s)} (hl : l ∈ Λ) (h_level : maxCompactAt n l ≤ K) {θ : ℝ}
    (h_size : ∀ {N : ℕ} [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) embValRing),
      T.p = p → 0 < T.frobExp → T.frobExp ≤ T.p.clog m →
      N ≤ Fintype.card (P.Φ s) → m ≤ T.frobExp * N → T.IsLargeDegree k a (p.clog m) θ)
    (j₀ : ℕ) :
    let S := levelSpace (algFormRep columns 0) K 1
    let M := (IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)
    let scale := A.scaledFiberCard (inducedPlace (p := p)) a l
    let e := orderOf (classOf (P.placeOfInt s (-p)))
    let N := orderOf (P.placeOfInt s (-p) ^ e)
    IsOntoUpToColength (p : embValRing) M j₀
      (scaledSplitHeckeAtLevel (p := p) (algFormRep columns 0) K IsLevel.le h_level
        (FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)) (p.clog m) scale)
      ((elementaryDivisorConstant N (p ^ e) k a (p.clog m) e + θ * j₀) * Module.finrank ℂ S) := by
  exact (markedOperatorColength_and_cycleSize number h_rank columns A h_geometry classOf h_class
    h_inert h_odd h_order_le h_order_dvd hm_even h_row h_empty h_free hl h_level h_size j₀).1

open scoped Classical in
/-- For a marked place `l`, the scaled Hecke operator has colength at most
`(12 * A.scaledFiberCard inducedPlace a l / (m * p) + θ * j₀) * finrank ℂ S`
up to `p ^ j₀`, where `S` is the source at the specified level. -/
lemma markedOperatorColength_of_conjugateDisjointImage
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf (P.E s) n)} [IsLevel K]
    (number : n ≃ Fin k) (h_rank : 1 < Fintype.card n) (columns : P.Φ s → ℕ → ℕ)
    (A : Finset (P.Φ s)) {Λ : Finset (FinPlace (P.E s))}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ A (inducedPlace (p := p)))
    (classOf : P.Φ s →* (ZMod P.q₀)ˣ) (h_class : ∀ τ, classOf τ = 1 ↔ τ ∈ A)
    (h_inert : chiK P.d p = -1) (h_odd : Odd (orderOf (classOf (P.placeOfInt s (-p)))))
    (h_order_le : orderOf (classOf (P.placeOfInt s (-p))) ≤ p.clog m)
    (h_order_dvd : m ∣ orderOf (P.placeOfInt s (-p)))
    (hm_even : Even m) (hm : (0 : ℝ) < m) (hk : (0 : ℝ) < k)
    (h_budget : ((p.clog m : ℝ) ^ 2 * m) ≤ k)
    (h_row : ∀ τ ∈ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = if h = 1 then a else 0)
    (h_empty : ∀ τ ∉ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → columns τ h = 0)
    (h_free : ∀ g : Gf (P.E s) n, classAut stdRatPoints K g = ⊥)
    {l : FinPlace (P.E s)} (hl : l ∈ Λ) (h_level : maxCompactAt n l ≤ K) {θ : ℝ}
    (h_size : ∀ {N : ℕ} [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) embValRing),
      T.p = p → 0 < T.frobExp → T.frobExp ≤ T.p.clog m →
      N ≤ Fintype.card (P.Φ s) → m ≤ T.frobExp * N → T.IsLargeDegree k a (p.clog m) θ)
    (j₀ : ℕ) :
    let S := levelSpace (algFormRep columns 0) K 1
    let M := (IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)
    let scale := A.scaledFiberCard (inducedPlace (p := p)) a l
    IsOntoUpToColength (p : embValRing) M j₀
      (scaledSplitHeckeAtLevel (p := p) (algFormRep columns 0) K IsLevel.le h_level
        (FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)) (p.clog m) scale)
      ((12 * scale / (m * p) + θ * j₀) * Module.finrank ℂ S) := by
  intro S M scale
  let e := orderOf (classOf (P.placeOfInt s (-p)))
  let N := orderOf (P.placeOfInt s (-p) ^ e)
  obtain ⟨h_colength, h_multinomial, ℓ, hℓ, h_scale⟩ :=
    markedOperatorColength_and_cycleSize number h_rank columns A h_geometry classOf h_class
    h_inert h_odd h_order_le h_order_dvd hm_even h_row h_empty h_free hl h_level h_size j₀
  change scale = a * ℓ at h_scale
  have h_depth : 3 * divisorConstant N (p ^ e) k a (p.clog m) ≤ 12 * scale / (m * p) := by
    rw [h_scale]
    simpa only [divisorConstant] using
      Analysis.three_mul_card_mul_inverse_powers_le (p := p) (e := e) (N := N)
        (degree := a) hm hk h_budget h_odd.pos h_order_le hℓ
  have h_cost : elementaryDivisorConstant N (p ^ e) k a (p.clog m) e ≤
      12 * scale / (m * p) := by
    unfold elementaryDivisorConstant
    linarith
  obtain ⟨h_stable, i, hi, h_index⟩ := h_colength
  exact ⟨h_stable, i, hi.trans
    (mul_le_mul_of_nonneg_right (add_le_add h_cost le_rfl) (Nat.cast_nonneg _)), h_index⟩

end HeckeColength.Columns

end
