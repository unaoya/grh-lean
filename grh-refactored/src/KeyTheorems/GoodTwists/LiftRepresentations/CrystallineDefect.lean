module

public import KeyTheorems.GoodTwists.LiftRepresentations.CrystallineLetters
public import KeyTheorems.GoodTwists.LiftRepresentations.MainSummandWeights
public import KeyTheorems.GoodTwists.LiftRepresentations.LevelAndWeights

/-!
# The defect of the dual of a summand at a place above p

At a place above `p`, bound the normalised defect of the Tate dual of a summand in a
tame or crystalline class. The completion group is identified inside the Galois group
over `ℚ_p`. The bounds use the tame inertia polynomials or, in the crystalline case,
the separated windows of Hodge–Tate jumps.

## Main definitions and results

* `GoodTwists.Selmer.IsSummandClass`: The lattices `L i` are the summands at a place above `p`, and `F`,
  `K`, `U` are the data of a class `PadicHodge.Lift.InClass F K U` adapted to them. The summand `L none` is
  the main summand, of rank `r` and with jumps `J g` at `coefficientEmbedding O g`; the summand
  `L (some c)` has the single jump `c < t`.
* `GoodTwists.Selmer.normLength_dualDefect_le_of_isSummandClass`: the defect is at most the index
  of the completion group times the rank and the specified allowance per basis vector.
  The allowance for a character is divided by the upper bound on the string length.

Notions from other files:
* `PadicHodge.Lift.GalLattice`: A finite free O-module with a compatible ℤ_p-module structure, together
  with an O-linear representation of the group Γ on it.
* `PadicHodge.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `PadicHodge.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_p (zero
  if infinite) of the space `PadicHodge.Period.hodgeTateMaps`.
* `GoodTwists.Selmer.CrystallineSizes`: the size conditions of the crystalline bound on its eight
  parameters.

## Proof structure

The integer windows give the Tate-dual jump bounds. `CrystallineLetters` constructs
the chart reading the places and signs. At a tame level prime the completion group
is all of `Gp p` and the bound comes from the tame cup exponent. The crystalline
case uses the chart together with the count of jumps in the central window.

## Relation to the literature

Source: new. The bound on the defect of the dual of a summand at a place above p, shown for this
proof; sources of the inputs are in Lib.PadicHodge.BlochKato.

See `KeyTheorems.GoodTwists.Denominators.RibetElement` for related work. See `GaloisRepresentations.PadicHodge.BlochKato` for
sources.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

section OnePlaceDefect

open Selmer Period Lift CoeffRing Module Nat NeZero NumberField Finset

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The signed far jumps are within `maxString` of `start + 2 * maxString`.
This puts the jumps and their Tate duals into opposite far windows. The low window
includes the jumps of the cyclotomic string and their Tate duals. -/
lemma GoodTwists.Selmer.fitsWindows_and_image_neg_sub_one (sign : ℤˣ)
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

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- If `2 ≤ h²`, the members `a` of `J` whose dual jump `-a - 1` lies in `[-h² - 1, h² + 1]` are
at most as many as those with `|a| ≤ 2 h²`, both counted with multiplicity. -/
lemma GoodTwists.Selmer.sum_count_neg_sub_one_le {h : ℕ} (hh : 2 ≤ h ^ 2) (J : Multiset ℤ) :
    ∑ u ∈ Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1), Multiset.count (-u - 1) J ≤
      J.countP (·.natAbs ≤ 2 * h ^ 2) := by
  let I := Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1)
  let dual (a : ℤ) := -a - 1
  have hdual (a : ℤ) : dual (dual a) = a := by dsimp [dual]; omega
  have hcount (u : ℤ) : (J.map dual).count u = J.count (dual u) := by
    simpa only [hdual] using Multiset.count_map_eq_count' dual J (Function.Involutive.injective hdual) (dual u)
  change ∑ u ∈ I, J.count (dual u) ≤ _
  calc
    _ = ((J.map dual).filter (· ∈ I)).card := by
      rw [← Multiset.sum_count_eq_card (fun u hu ↦ (Multiset.mem_filter.mp hu).2)]
      exact sum_congr rfl fun u hu ↦ by rw [Multiset.count_filter_of_pos hu, hcount]
    _ = J.countP (fun a ↦ dual a ∈ I) := by
      simp only [← Multiset.countP_eq_card_filter, Multiset.countP_map]
    _ ≤ _ := by
      simp only [Multiset.countP_eq_card_filter]
      apply Multiset.card_le_card
      refine Multiset.monotone_filter_right _ fun a ha ↦ ?_
      simp only [I, Finset.mem_Icc, dual] at ha
      have hh' : (2 : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hh
      have h_abs : (a.natAbs : ℤ) ≤ 2 * (h : ℤ) ^ 2 := by omega
      exact_mod_cast h_abs

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- If the lift weights are separated from zero by more than the allowed width, every jump
of the main summand has absolute value at least half the half-gap. -/
lemma GoodTwists.Selmer.IsMainSummandWeights.le_two_mul_natAbs {E : Type} [Field E] [CMType E]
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

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The lattices `L i` are the summands at a place above `p`, and `F`, `K`, `U` are the data of a
class `PadicHodge.Lift.InClass F K U` adapted to them. The summand `L none` is the main summand, of rank
`r` and with jumps `J g` at `coefficientEmbedding O g`; the summand `L (some c)` has the single jump
`c < t`. -/
structure GoodTwists.Selmer.IsSummandClass (levelPrime : Fin 2 → ℕ) (maxRank maxString : ℕ) {p : ℕ} [ThePrime p] {Γ : Type}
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

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The Tate dual of a crystalline main summand has few low jumps. Its weight condition
bounds the multiplicities, and separation of the high weights bounds the negative jumps. -/
lemma GoodTwists.Selmer.hasFewLowJumps_tateDual_of_isMainSummandWeights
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

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The Tate dual of a potentially crystalline lattice with the single jump `c` has
only the jump `-c - 1`. -/
lemma GoodTwists.Selmer.subset_Icc_of_jump_eq_single {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [OverGp Γ p] {O : CoeffRing p} {L : GalLattice O Γ}
    (hL : IsPotentiallyCrystalline L.ρ) {c radius : ℕ} (hc : c + 1 ≤ radius)
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump L.ρ γ u = Multiset.count u {(c : ℤ)})
    {γ : O →ₐ[ℤ_[p]] ℂ_[p]} {U : Finset ℤ} (hU : ∀ u ∈ U, jump L.tateDual.ρ γ u ≠ 0) :
    U ⊆ Finset.Icc (-(radius : ℤ)) 0 := by
  intro u hu
  have hu_eq : -u - 1 = c := by simpa [jump_tateDual hL, h_jumps] using hU u hu
  exact mem_Icc.2 ⟨by omega, by omega⟩

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- For opposite jump windows and sufficiently large residue characteristic,
the tame cup-product exponent bounds the normalised defect of the dual. -/
lemma GoodTwists.Selmer.normLength_dualDefect_le_defectBound_of_isTameType {p : ℕ} [ThePrime p]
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
    (h_loss : 2 * (PadicHodge.Lift.tameCupExponent maxRank degree η width : NNReal) ≤ loss) :
    O.normLength (dualDefect (InClass F K U) L) ≤
      𝒥.toGp.range.index * ↑(finrank O L * loss) :=
  normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline
    (by gcongr) (hasCupExponent_of_isTameType (Γ := ⟨Γ⟩) h_open h_surj hL h_tame hU hU' h_large)

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- Two far windows, with centres separated by the base weights of two sets of infinite
places and a common shift for each lift. -/
structure GoodTwists.Selmer.LiftJumpWindows (E : Type) [Field E] where
  /-- The infinite places whose windows use `highBase`. -/
  highPlaces : Finset (InfinitePlace E)
  /-- The unshifted lower endpoint of the positive window outside `highPlaces`. -/
  otherBase : ℕ
  /-- The unshifted lower endpoint of the positive window at a place in `highPlaces`. -/
  highBase : ℕ
  /-- The additive displacement of the positive window at each lift index. -/
  shift : ℕ → ℕ

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The lower endpoint of the positive far window for a lift and an embedding.
The former name `farWindowStart` referred to the same endpoint for the standard family. -/
noncomputable def GoodTwists.Selmer.LiftJumpWindows.start {E : Type} [Field E]
    (windows : LiftJumpWindows E) (i : ℕ) (σ : E →+* ℂ) : ℕ :=
  ite (InfinitePlace.mk σ ∈ windows.highPlaces)
    (h := Classical.dec (InfinitePlace.mk σ ∈ windows.highPlaces))
    windows.highBase windows.otherBase + windows.shift i

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer in
/-- The prescribed windows bound the local defect of the Tate dual of each summand.
In the tame case the bound comes from a cup-product exponent, and in the crystalline case
it comes from the separated letters and the bound on the number of low jumps. -/
lemma GoodTwists.Selmer.normLength_dualDefect_le_of_isSummandClass {E : Type} [Field E] [CMType E]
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
      2 * (PadicHodge.Lift.tameCupExponent ranks.r ((ranks.r + ranks.t) * ranks.r)
        (weights.halfGap ^ 2 + 1) (4 * ranks.t) : NNReal) ≤ defect / x)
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
