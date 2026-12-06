module

public import KeyTheorems.GoodTwists.RegularFamily.Twisting.ClassSums
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.MainSummands
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import KeyTheorems.GoodTwists.Selmer.DivisibleTwists
public import KeyTheorems.GoodTwists.Selmer.StickelbergerSystems
public import NumberTheory.NumberFields.ClassField.Places.LargeResidueField

/-! # Simultaneous twists for Selmer lengths and Stickelberger values -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer
open GoodTwists.Selmer

open Filter Real

open scoped NNReal ENNReal

section Lemmas

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

/-- If the image of a complex number `x` under `ιℓ : ℂ ≃ ℚ̄_p` has `p`-adic valuation at most `c`,
then the image of `x⁻¹` has norm at most `p ^ c`. -/
lemma norm_inv_le_exp_of_ellVal_le {p : ℕ} [ThePrime p] {ι : PadicIso p} {x : ℂ} {c : ℝ≥0}
    (h_val : ellVal (ιℓ x : PadicAlgCl p) ≤ c) :
    ‖(ιℓ x⁻¹ : PadicAlgCl p)‖ ≤ exp (c * log p) := by
  have hℓ : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have h_norm : (p : ℝ) ^ (-(c : ℝ)) ≤ ‖(ιℓ x : PadicAlgCl p)‖ := ellVal_le_iff.1 h_val
  rw [rpow_neg hℓ.le] at h_norm
  rw [map_inv₀, norm_inv, mul_comm, ← rpow_def_of_pos hℓ]
  exact inv_le_of_inv_le₀ (rpow_pos_of_pos hℓ c) h_norm

/-- Choose one coefficient ring with a large enough residue field for all the
lattices in a finite family, at torsion level two above their common error bound. -/
lemma _root_.GoodTwists.Selmer.exists_torsionLevel_of_eventually_selmerData
    {p : ℕ} [ThePrime p] {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep p E (r i)}
    {bad : Finset (FinPlace E)} {ramified : Set (FinPlace E)} {g₀ : Gal(Ω/E)} {rankBound c : ℕ}
    (h_rank : ∀ i : I, Fintype.card (r i) ≤ rankBound)
    (h_large : ∀ᶠ O : CoeffRing p in atTop, ∀ i : I,
      ∃ T : SelmerDatum p bad g₀ O (r i), IsLatticeIn (R i) T.ρ ∧
        ↑T.places = placesDividing E p ∪ ramified ∧ T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤ c) :
    ∃ (O : CoeffRing p) (T : ∀ i : I, SelmerDatum p bad g₀ O (r i)),
      (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
      (∀ i : I, ((T i).places : Set (FinPlace E)) = placesDividing E p ∪ ramified) ∧
      (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  obtain ⟨O, h_card, h_data⟩ :=
    ((frequently_lt_card_residueField p (2 * rankBound * (c + 2))).and_eventually h_large).exists
  choose T h_lattice h_places h_crys hβ_le using h_data
  have hβ_lt (i : I) : O.normLength (T i).β + 1 < (c + 2 : ℕ) := by
    grw [hβ_le i]
    exact_mod_cast (c + 1).lt_succ_self
  have h_room (i : I) :
      2 * Fintype.card (r i) * IsDiscreteValuationRing.addVal O (p ^ (c + 2)) + 1 ≤
        (2 * rankBound * (c + 2) : ℕ) * IsDiscreteValuationRing.addVal O p + 1 := by
    rw [IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast Nat.mul_le_mul_right (c + 2) (Nat.mul_le_mul_left 2 (h_rank i))
  exact ⟨O, T, h_lattice, h_places, h_crys, hβ_le, hβ_lt, fun i ↦ (h_room i).trans_lt h_card⟩

end Lemmas

/-- For a tame character `τ` and `j : ℕ`, `(τ.pow j).invAvatar`, the `p`-adic Galois character
attached to the inverse of `τ ^ j`, is the `j`-th power of `τ.invAvatar`. -/
lemma _root_.ClassField.TameChar.invAvatar_pow {p : ℕ} [ThePrime p] [PadicIso p]
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {level : ℕ}
    (τ : ClassField.TameChar E level) (j : ℕ) :
    (τ.pow j).invAvatar = (τ.invAvatar : Gal(Ω/E) →* PadicAlgCl p) ^ j := by
  ext g
  -- Both sides are computed on Artin symbols, which exhaust the abelianised Galois group.
  obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/E) g
  simp [invAvatar_eq_of_artinMap_eq hx]

/-- Let `τ` be a character of `U(1)(𝔸)` of weight `0` for the CM field `E` whose tame part, a
character `τ.tamePart w` of the residue field at each finite place `w`, is supported on `τ.Q`. Let
`τ.invAvatar` be the `p`-adic Galois character that class field theory and the fixed isomorphism
`ℂ ≃ ℚ̄_p` attach to the base change of `τ⁻¹` to `E`. If it is non-trivial at an element `g` of an
inertia group above a place `w` of `τ.Q`, then the tame part of `τ` at `w` is non-trivial. -/
lemma _root_.ClassField.TameChar.tamePart_ne_one_of_invAvatar_ne_one {p : ℕ} [ThePrime p] [PadicIso p]
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {level : ℕ}
    (τ : ClassField.TameChar E level) {w : FinPlace E}
    (hw : w ∈ τ.Q) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove ({w} : Set (FinPlace E)))
    (h_ne : (τ.invAvatar : Gal(Ω/E) →* PadicAlgCl p) g ≠ 1) : τ.tamePart w ≠ 1 := by
  intro h_triv
  obtain ⟨w', hw', A, hA, hgA⟩ := hg
  obtain rfl : w' = w := hw'
  have h_unr : CharUnramifiedAt τ.toAutChar.baseChange.finPart w' :=
    τ.hasWeight.charUnramifiedAt h_triv (τ.tamePart_eq_one (star w') (τ.star_notMem w' hw))
  apply h_ne
  refine hA.of_artinAt_units hgA (P := fun g' ↦ τ.invAvatar g' = 1) (fun x hx g' h_art ↦ ?_)
  have h_global : artinMap Gal(Ω/E) (locIdele w' x) = g' := by
    rw [artinMap_locIdele, h_art]
  simp [invAvatar_eq_of_artinMap_eq h_global, h_unr x hx]

end New.Selmer

namespace GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer
open scoped NNReal ENNReal

/-- One tame character with `p.Coprime τ.normQ` gives simultaneous bounds on the
divisible Selmer lengths and the evaluations of a finite family of Stickelberger systems.
All its powers in the specified range ramify at every place of the same auxiliary modulus. -/
theorem exists_mFoldTwist_of_selmerData
    {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E] [WeilData E]
    {p level m : ℕ} [ThePrime p] [PadicIso p] [NeZero level]
    {I K : Type} [Finite I] [Finite K] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)]
    {R : ∀ i : I, GalRep p E (r i)} {ramified : Set (FinPlace E)}
    {g₀ : Gal(Ω/E)} {O : CoeffRing p}
    {c : ℕ} {ε : ℝ≥0} {B : ℝ≥0∞}
    (valuation : K → ClassField.Twist E level → ℝ≥0∞)
    (hm : 1 ≤ m) (hε : 0 < ε) :
    let bad := badPlaces E (p * level)
    ∀ (T : ∀ i : I, SelmerDatum p bad g₀ O (r i)),
      (hS₀ : placesDividing E p ⊆ bad) →
      (hg₀ : g₀ ∈ inertiaAbove (bad \ placesDividing E p)) →
      (h_lattice : ∀ i, IsLatticeIn (R i) (T i).ρ) →
      (h_places : ∀ i, ((T i).places : Set (FinPlace E)) = placesDividing E p ∪ ramified) →
      (h_crys : ∀ i, (T i).localRelations = crysRelations (T i).ρ) →
      (hβ_le : ∀ i, O.normLength (T i).β ≤ c) →
      (h_level : IsTorsionLevel T (c + 2)) →
      (h_systems : ∀ k : K, ∃ Y : StickelbergerSystem p bad g₀,
        ∀ ξ : ClassField.Twist E level, IsAuxiliary bad ξ.Q →
          IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar →
          ∀ b : ℝ≥0∞, ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + b →
            valuation k ξ ≤ B + b) →
      ∃ τ : ClassField.MFoldTwist E level m, p.Coprime τ.normQ ∧ ∀ j : Set.Icc 1 m,
        let ξ := τ.powTwist j
        IsAuxTwist bad ξ.Q ξ.invAvatar ε ∧
        (∀ i : I, ∃ (γ : Gal(Ω/E)) (ζ : intQpBar p),
          HasDivisibleSelmerLengthLe ramified ξ.invAvatar (R i) ξ.Q γ ζ (c + ε)) ∧
        ∀ k : K, valuation k ξ ≤ B + ε := by
  intro bad T hS₀ hg₀ h_lattice h_places h_crys hβ_le h_level h_systems
  have h_one : 1 ∈ Set.Icc 1 m := ⟨le_rfl, hm⟩
  choose Y hY using h_systems
  obtain ⟨Q, ψ, g, hQ, hψ⟩ : ∃ (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl p)
      (g : Q → Gal(Ω/E)),
      IsAuxiliary bad Q ∧ ∀ j ∈ Set.Icc 1 m, IsSmallTwist T Y ε Q (ψ ^ j) g :=
    exists_anticyclotomic_twist T Y hS₀ hg₀ h_level hm hε
  obtain ⟨h_coeff_coprime, h_level_coprime⟩ := coprime_prod_q_of_isAuxiliary hQ
  -- `ψ` is the avatar of the inverse of a tame character `τ`, an `m`-fold twist because
  -- `ψ, …, ψ ^ m` ramify at all primes of `Q`.
  have hψ_U1 : IsFromU1 (placesDividing E p) Q ψ := by simpa using (hψ 1 h_one).isFromU1
  obtain ⟨τ, rfl, rfl⟩ : ∃ τ : (ClassField.TameChar E level), τ.Q = Q ∧ ψ = τ.invAvatar :=
    exists_tameChar_invAvatar_eq (fun w hw ↦ (hQ w hw).2.2.1)
      h_level_coprime hψ_U1
  have h_pow : ∀ j ∈ Set.Icc 1 m, IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar g := by
    simpa only [ClassField.TameChar.invAvatar_pow] using hψ
  have h_ram : ∀ j ∈ Set.Icc 1 m, ∀ w ∈ τ.Q, τ.tamePart w ^ j ≠ 1 := by
    intro j hj w hw
    obtain ⟨hg, h_ne⟩ := (h_pow j hj).ramification_spec ⟨w, hw⟩
    exact ClassField.TameChar.tamePart_ne_one_of_invAvatar_ne_one (τ.pow j) hw hg h_ne
  let τ' : (ClassField.MFoldTwist E level m) :=
    { toTameChar := τ, tamePart_ne_one := by simpa using h_ram 1 h_one, pow_ne_one := h_ram }
  refine ⟨τ', h_coeff_coprime, fun j ↦ ?_⟩
  obtain ⟨j, hj⟩ := j
  have h_small : IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar g := h_pow j hj
  refine ⟨?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · exact h_small.isAuxTwist hS₀ hQ
  · have h_length : (T i).TwistedLengthLe τ.Q (τ.pow j).invAvatar (c + ε) :=
      (h_small.length_le i).mono (add_le_add (hβ_le i) le_rfl)
    exact ⟨(T i).γ, O.toIntQpBar (T i).ζ, h_length.hasDivisibleSelmerLengthLe (h_lattice i)
      (h_places i) (h_crys i) hQ h_small.isFromU1⟩
  · exact hY k (τ'.powTwist ⟨j, hj⟩) hQ h_small.isFromU1 ε (h_small.ellVal_value_le k)

open Filter in
open NumberField in
/-- A finite family of main summands at a split level has crystalline Selmer
data over a common coefficient ring and with one torsion-level bound. -/
lemma exists_selmerData_isTorsionLevel_of_splitLevel
    {P : Parameters} {s p : ℕ} [ThePrime p] [PadicIso p]
    {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep p (P.E s) (r i)}
    {level : LiftLevel (P.E s)} {groupOrder : ℕ} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule (P.E s)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (P.E s →+* ℂ) → Multiset ℤ),
      IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
        level groupOrder ranks weights t J (R i))
    -- The split level and its residue group order.
    {a : 𝓞 (P.E s)}
    (h_splitNorm : P.IsSplitPrimeProductNorm s level.levelPrime a)
    (h_order : groupOrder = residueLinearGroupOrder
      (FinPlace.ofAbovePrimeDividing a level.levelPrime)
      (ranks.r * ranks.t)) (ht : 0 < ranks.t)
    -- Allowed ramification and the place of the distinguished tame generator.
    {bad : Finset (FinPlace (P.E s))}
    (h_bad : ↑(placesDividing (P.E s) p) ∪ placesAbovePrimes (P.E s) level.levelPrime ⊆ ↑bad)
    {w : FinPlace (P.E s)} (hw : w ∈ level.chosenPlaces)
    (hwℓ : w ∈ placesAbovePrimes (P.E s) level.levelPrime \ placesDividing (P.E s) p) :
    let c : ℕ := (4 * Core.numInfPlaces (P.E s) + 3) * ranks.r * padicValNat p groupOrder
    ∃ (O : CoeffRing p) (T : ∀ i : I, SelmerDatum p bad w.isPlaceOver_placeOver.tameGenerator O (r i)),
      (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
      (∀ i : I, ((T i).places : Set (FinPlace (P.E s))) =
        placesDividing (P.E s) p ∪ placesAbovePrimes (P.E s) level.levelPrime) ∧
      (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  intro c
  choose t J h_main using hR
  refine GoodTwists.Selmer.exists_torsionLevel_of_eventually_selmerData (rankBound := ranks.r)
    (fun i ↦ (h_main i).rank_mem.2) (eventually_all.2 fun i ↦ ?_)
  filter_upwards [(h_main i).eventually_exists_selmerDatum_of_splitLevel
    h_splitNorm h_order ht h_bad hw hwℓ] with O h_data
  obtain ⟨T, h_lattice, h_places, h_crys, hβ⟩ := h_data
  refine ⟨T, h_lattice, h_places, h_crys, hβ.trans ?_⟩
  grw [(h_main i).rank_mem.2]
  simp [c]

end GoodTwists.Selmer
