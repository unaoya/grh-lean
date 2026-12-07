module

public import KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces
public import KeyTheorems.GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie

/-!
# Ribet operators on the spaces of lifts

Bound the valuation of a common Ribet element and use it to make the relevant
form integral. The Hecke polynomial also gives an operator that kills the weak lifts.

## Relation to the literature

Source: new. Bounds on a common Ribet element and the operators on the spaces of lifts, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- The valuation budget is `sel + 2 * stringLength * ram + rank * localDefect + error`. -/
noncomputable def liftValuationBound (rank stringLength : ℕ)
    (ram sel localDefect error : ENNReal) : ENNReal :=
  sel + 2 * stringLength * ram + rank * localDefect + error

/-- A continuous representation of a compact group over `ℚ̄_p` keeps a lattice, so its
characteristic polynomials have integral coefficients. -/
lemma norm_charpoly_coeff_le_one_of_continuous {p : ℕ} [ThePrime p] {G n : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n]
    {ρ : G →* GL n (PadicAlgCl p)} (hρ : Continuous ρ) (g : G) (i : ℕ) :
    ‖(ρ g).val.charpoly.coeff i‖ ≤ 1 := by
  obtain ⟨O, u, hu⟩ : ∃ (O : CoeffRing p) (u : G →* Matrix n n O), IsLatticeIn ρ u :=
    (eventually_exists_isLatticeIn hρ).exists
  simp [hu.charpoly_eq_map]

/-- If the characteristic polynomial has integral coefficients, `det (1 - M)` is integral. -/
lemma detOneSub_mem_intQpBar {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl p)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1) :
    (1 - M).det ∈ intQpBar p := by
  have h_eval : (1 - M).det = M.charpoly.eval 1 := by rw [Matrix.eval_charpoly, map_one]
  rw [h_eval, Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (h_int i) (pow_mem (one_mem _) i)

/-- The integral value of `det (1 - M)`. -/
noncomputable def integralDetOneSub {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl p)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1) :
    EllAdicIntegers :=
  ⟨(1 - M).det, detOneSub_mem_intQpBar M h_int⟩

/-- The integral determinant is nonzero when `1` is outside the spectrum. -/
lemma integralDetOneSub_spec {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl p)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1)
    (h_reg : ¬M.charpoly.IsRoot 1) :
    algebraMap EllAdicIntegers (PadicAlgCl p) (integralDetOneSub M h_int) = (1 - M).det ∧
      integralDetOneSub M h_int ≠ 0 := by
  have h_value : algebraMap EllAdicIntegers (PadicAlgCl p) (integralDetOneSub M h_int) =
      (1 - M).det := rfl
  refine ⟨h_value, fun h_zero ↦ h_reg ?_⟩
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, map_one, ← h_value, h_zero, map_zero]

/-- For each supplied `elt k`, set `value k` to the integral value of
`det (1 - u (index k) (elt k))`. These values are nonzero, and the product of the factors
`value k - det (1 - u x (elt k))` vanishes at every `x` in the range of `index`. -/
lemma integralDetOneSub_product_spec {p : ℕ} [ThePrime p] {K Y G n : Type} [Fintype K]
    [Fintype n] [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl p))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1)
    (index : K → Y) (elt : K → G) (h_elt : ∀ k, ¬(u (index k) (elt k)).charpoly.IsRoot 1) :
    let value (k : K) := integralDetOneSub (u (index k) (elt k)) (h_int (index k) (elt k))
    (∀ k : K, value k ≠ 0) ∧ ∀ x ∈ Set.range index,
      ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl p) (value k) - (1 - u x (elt k)).det) = 0 := by
  have h_spec (k : K) := integralDetOneSub_spec (u (index k) (elt k)) (h_int (index k) (elt k)) (h_elt k)
  refine ⟨fun k ↦ (h_spec k).2, ?_⟩
  rintro x ⟨k, rfl⟩
  exact Finset.prod_eq_zero (i := k) (by simp) (sub_eq_zero.2 (h_spec k).1)

/-- Let `u x g` be matrices over `ℚ̄_p` with integral characteristic polynomials, `x` in a finite
type. There are finitely many elements `elt k` and nonzero elements `value k` of the valuation ring
of `ℚ̄_p` such that the product of the `value k - det (1 - u x (elt k))` vanishes at every `x` for
which some `u x g` does not have the eigenvalue `1`. -/
lemma exists_prod_sub_det_one_sub_eq_zero {p : ℕ} [ThePrime p] {Y G n : Type} [Finite Y] [Fintype n]
    [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl p))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1) :
    ∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers),
      (∀ k : K, value k ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ k : K,
          (algebraMap EllAdicIntegers (PadicAlgCl p) (value k) - (1 - u x (elt k)).det) = 0 := by
  -- One factor for each such `x`.
  let Reg : Type := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  have h_reg (x : Reg) : ∃ g : G, ¬(u x.val g).charpoly.IsRoot 1 := x.prop
  choose elt h_elt using h_reg
  let value (x : Reg) := integralDetOneSub (u x.val (elt x)) (h_int x.val (elt x))
  let : Fintype Reg := Fintype.ofFinite Reg
  have h_spec := integralDetOneSub_product_spec u h_int (fun x : Reg ↦ x.val) elt h_elt
  exact ⟨Reg, inferInstance, elt, value, h_spec.1, fun x hx ↦ h_spec.2 x ⟨⟨x, hx⟩, rfl⟩⟩

/-- A nonzero `p`-adic integer divides the indicated positive power of `p`. -/
lemma primePowDivisibilityBound_spec {p : ℕ} [ThePrime p] {b : EllAdicIntegers} (hb : b.val ≠ 0) :
    b ∣ (p : EllAdicIntegers) ^ (primePowDivisibilityBound b.val + 1) := by
  have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl p) a := rfl
  exact dvd_iff_ellVal_le.mpr ((ellVal_le_primePowDivisibilityBound hb).trans (by simp [coe_eq]))

/-- The character `normalizingAvatar O` is unramified away from `p`, so it is trivial at the tame
generator of a place `A` over `w ∤ p`. -/
lemma normalizingAvatar_tameGenerator {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair E r n)
    {w : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : ↑p ∉ w.asIdeal) :
    (normalizingAvatar O hA.tameGenerator : PadicAlgCl p) = 1 := by
  rw [normalizingAvatar_eq_of_isFrob_inv hA hw 0 (inv_mem hA.tameGenerator.prop), pow_zero]

/-- The family of lifted systems has a common Ribet element for the specified trace ideal.
For its coefficient `d` at the base system, `ellVal (groupOrder ^ 2 * d)` is at most
`liftValuationBound` with the given Selmer length, ramification, local defect and triangle error. -/
lemma exists_isCommonRibetElement_ellVal_le {E : Type} [Field E] [CMType E]
    [CMFieldWithRoot5040 E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {level : LiftLevel E} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule E} {groupOrder : ℕ}
    {ω θ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω O c L θ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    {bad Q : Finset (FinPlace E)} (h_bad : level.placesAboveLevel ⊆ bad)
    {levelPlaceCount : ℕ}
    (h_count : ∀ T : Finset (FinPlace E), (T : Set (FinPlace E)) ⊆ level.placesAboveLevel →
      T.card ≤ levelPlaceCount)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {ram : ENNReal} (hψ : IsAuxTwist bad Q ψ ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν : ℕ} {w : J → FinPlace E} {tame φ : J → Gal(Ω/E)}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : Gal(Ω/E)}
    {separation budget : ℕ} (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent separation budget)
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ e < O.rankDiff, ∀ ν : ℕ,
      Module.length A (shaOdd p E A e ν) ≤ IsDiscreteValuationRing.addVal A oddBound)
    {Y : Type} [Finite Y] {sys : Y → Isotypic (stdSpace E n) (O.columnCount, O.detExp)}
    {wt : (E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType level.placesAboveLevel O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure Q ∪ (Set.range w).conjClosure) (normalisedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((normalisedRep O (sys x).galRep g).val - ψ g • 1) *
        ((normalisedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice level ranks weights groupOrder O ψ Q sel (sys x₀) x)
    {localDefect : NNReal}
    (h_local : ∀ {jumps : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E r},
      IsConjSelfDualWithInertiaBounds level.placesAboveLevel level groupOrder ranks weights O.rankDiff jumps R →
      ∀ ϵ : Sigma (SummandCoordIndex r (t := O.rankDiff)) ≃ n,
        HasLiftLocalDefectBound (fun x ↦ normalisedRep O (sys x).galRep) R ϵ x₀.val localDefect)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl p))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl p))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : Gal(Ω/E)) ↦ (normalisedRep O (sys x).galRep g).val)
      (p ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) :
    ∃ d : PadicAlgCl p,
      IsCommonRibetElement 𝒥
        (fun (g : Gal(Ω/E)) (x : Y) ↦ (1 - (normalisedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := p) (groupOrder ^ 2 * d) ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect (ribetError O.rankDiff levelPlaceCount (padicValNat p oddBound)
            (padicValNat p groupOrder) separation budget) := by
  let : Fintype Y := Fintype.ofFinite Y
  simp only [IsLiftWithTwistedLattice] at h_lift
  choose jumps R hR h_trace γ y h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  have ϵ : Sigma (SummandCoordIndex r (t := O.rankDiff)) ≃ n :=
    equivOfCardEq (by simp! [O.rank_lt.le])
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc h_norm h_choice h_groupOrder h_bad h_count hψ h_tri
      h_oddBound h_odd_length h_isRepOfType h_quad (fun x ↦ (hR x).span_eq_top)
      h_trace h_lattice h𝒥 he x₀
      (fun g hg ↦ (hR x₀).eq_one_of_mem_inertiaAbove g (by simpa using hg))
      ϵ (h_local (hR x₀) ϵ) (h_selmer x₀ rfl) h_sel_ne_top
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := p) (groupOrder ^ 2 * d)
      ≤ ellVal ((groupOrder : PadicAlgCl p) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat p groupOrder := by
        rw [ellVal_pow, ellVal_natCast h_groupOrder.pos.ne', add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect (ribetError O.rankDiff levelPlaceCount (padicValNat p oddBound)
            (padicValNat p groupOrder) separation budget) := hd_le

/-- Given a family of lifts with bounded twisted Selmer length, choose a Taylor–Wiles level
and a diagonal operator with eigenvalues `s x`. At the base system,
`ellVal (groupOrder ^ 2 * s x)` is bounded by `liftValuationBound`. Under the stated conditions
on the base-level forms, `groupOrder • groupOrder • B.diagOp s y` belongs to `EllIntegralForm`. -/
lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForm {E : Type} [Field E] [CMType E]
    [CMFieldWithRoot5040 E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair E r n} {level : LiftLevel E} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule E} {groupOrder : ℕ}
    {ω θ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω O c L θ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    {bad Q : Finset (FinPlace E)} (h_bad : level.placesAboveLevel ⊆ bad)
    {levelPlaceCount : ℕ}
    (h_count : ∀ T : Finset (FinPlace E), (T : Set (FinPlace E)) ⊆ level.placesAboveLevel →
      T.card ≤ levelPlaceCount)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {ram : ENNReal} (hψ : IsAuxTwist bad Q ψ ram)
    {N halfGap h : ℕ} [NeZero N] {g₁ : Gal(Ω/E)}
    (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (h_gap : N + O.rankDiff < halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces E) (h_small : p ≤ halfGap ^ 2 ∨ h = 0)
    (hg₁_gen : (cyclotomicChar Ω p).IsGeneratorModKer g₁)
    (hg₁_dvd : ∀ a ∈ Set.Ioo 0 O.rankDiff, (cyclotomicChar Ω p g₁ ^ a).val - 1 ∣ p ^ h)
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < O.rankDiff, ∀ ν : ℕ,
      Module.length A (shaOdd p E A a ν) ≤ IsDiscreteValuationRing.addVal A oddBound)
    {𝓧 : Set (Isotypic (stdSpace E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice level ranks weights groupOrder O ψ Q sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace E),
      (∀ k : K, u k ∉ bad) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType level.placesAboveLevel O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace E), (∀ k : K, u k ∉ bad) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
        ((normalisedRep O x.galRep g).val - ψ g • 1) *
          ((normalisedRep O x.galRep g).val - 1) = 0)
    {localDefect : NNReal}
    (h_def : ∀ (K : Type) [Finite K] (u : K → FinPlace E), (∀ k, u k ∉ bad) →
      ∀ (x : B.Eigensystem u) {wt : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E r},
        IsConjSelfDualWithInertiaBounds level.placesAboveLevel level groupOrder ranks weights O.rankDiff wt R →
        ∀ ϵ : Sigma (SummandCoordIndex r (t := O.rankDiff)) ≃ n,
          HasLiftLocalDefectBound (fun y : B.Eigensystem u ↦ normalisedRep O y.val.galRep)
            R ϵ x localDefect)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace E) (s : B.Eigensystem L → PadicAlgCl p),
      -- (a)
      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := p) (groupOrder ^ 2 * s x) ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect (ribetError O.rankDiff levelPlaceCount (padicValNat p oddBound)
            (padicValNat p groupOrder) (halfGap * h) (halfGap ^ 22 * h))) ∧
      -- (b)
      ∀ l ∈ B.FormOfLevel ![], groupOrder • l ∈ BaseLevel.EllIntegralForm →
        ∀ y ∈ B.FormOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl p,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl p,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        groupOrder • groupOrder • B.diagOp s y ∈ BaseLevel.EllIntegralForm := by
  let _ : NeZero groupOrder := ⟨h_groupOrder.pos.ne'⟩
  -- Apply `exists_diagOp_mem_ellIntegralForm` to the functions `δ g x = det (1 - N x g)` and the
  -- product `δ₀ = ∏ k, (value k - δ (elt k))`, which vanishes at the base systems that are not weak
  -- lifts.
  let N (x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) : GalRep p E n :=
    normalisedRep O x.galRep
  have h_int {K : Type} [Finite K] {u : K → FinPlace E} (hu : ∀ k : K, u k ∉ bad)
      (x : B.Eigensystem u) (g : Gal(Ω/E)) (i : ℕ) : ‖(N x g).val.charpoly.coeff i‖ ≤ 1 :=
    norm_charpoly_coeff_le_one_of_continuous (h_isRepOfType K u hu x x.prop).continuous g i
  have h_int_base : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/E)) (i : ℕ),
      ‖(N x g).val.charpoly.coeff i‖ ≤ 1 := h_int (by simp)
  obtain ⟨K, _, elt, value, h_value_ne, h_factor⟩ :
      ∃ (K : Type) (_ : Fintype K) (elt : K → Gal(Ω/E)) (value : K → EllAdicIntegers),
        (∀ k : K, value k ≠ 0) ∧ ∀ x : B.Eigensystem ![], ¬IsWeakLift O x.val →
          ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl p) (value k) -
            (1 - (N x (elt k)).val).det) = 0 := by
    simpa only [IsWeakLift, not_forall] using
      exists_prod_sub_det_one_sub_eq_zero (fun (x : B.Eigensystem ![]) g ↦ (N x g).val) h_int_base
  -- A triangle of places of level `p ^ (ν + 1)`, a power that the constant `bound` divides.
  obtain ⟨τ₀, R₀, hR₀, h_trace₀, _⟩ := h_lift x₀ hx₀
  obtain ⟨J, _, _, exponent, h_places⟩ :=
    exists_taylorWilesPlaces_hasRootChain hψ.1 hψ.2.1 h_bad B h_int_base hR₀.continuous
      hR₀.exists_scalar_inertia h_trace₀ hE h_gap h_inf h_small hg₁_gen hg₁_dvd
  let bound : EllAdicIntegers := (2 * (card n).factorial : ℕ) *
    ((∏ k : K, value k) * groupOrder ^ 2) ^ (card J + 1)
  have h_bound_ne : bound.val ≠ 0 := by
    have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl p) a := rfl
    have h_prod : ∏ k : K, (value k).val ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ h_zero ↦ h_value_ne k (Subtype.ext h_zero)
    simpa [bound, NeZero.ne, coe_eq, map_ofNat] using h_prod
  let ν := primePowDivisibilityBound bound.val
  have h_dvd := primePowDivisibilityBound_spec h_bound_ne
  obtain ⟨Q, h_tri, h_good, h_offLevel, e, he, h_string⟩ := h_places (ν + 1) ν.succ_pos
  -- `N x` is the twist of `x.galRep` by `normalizingAvatar O`, which is continuous, so integral.
  let a : Gal(Ω/E) →* EllAdicIntegers :=
    ((coeHom (PadicAlgCl p)).comp (normalizingAvatar O)).codRestrict (intQpBar p)
      fun g ↦ (norm_eq_one_of_continuous (by fun_prop) g).le
  have h_twist : BaseLevel.IsGalRepTwist N a := fun _ _ ↦ rfl
  have h_tame (j : J) : a (Q.frobData j).isPlaceOver.tameGenerator = 1 := by
    obtain ⟨h_notMem, -⟩ := h_tri.isTameGeneratorFamily j
    exact Subtype.ext (normalizingAvatar_tameGenerator O (Q.frobData j).isPlaceOver h_notMem)
  have hx₀Q : x₀ ∈ B.Eigensystem Q.place := by
    obtain ⟨f, ⟨hf_sys, hf_level⟩, hf_ne⟩ := hx₀B
    exact ⟨f, ⟨hf_sys, B.formOfLevel_base_le Q.place hf_level⟩, hf_ne⟩
  let 𝓨 : Set (B.Eigensystem Q.place) := Subtype.val ⁻¹' 𝓧
  let x₁ : 𝓨 := ⟨⟨x₀, hx₀Q⟩, hx₀⟩
  -- A base system at which `δ₀` does not vanish is a weak lift.
  have h_string' (j : J) (x : B.Eigensystem Q.place) (hx : x.val ∈ B.Eigensystem ![])
      (h_ne : ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl p) (value k) -
        (1 - (N x (elt k)).val).det) ≠ 0)
      (h_cong : BaseLevel.IsCongruent N x.val x₀) :
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ O.rankDiff :=
    h_string j ⟨x, hx⟩ h_cong (not_not.1 (mt (h_factor ⟨x, hx⟩) h_ne))
  have h_rankDiff : O.rankDiff ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using O.rank_lt
  have h_ribet
      (S : Subalgebra EllAdicIntegers (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p)))
      (𝒥 : Submodule S (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p)))
      (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (N x.val g).val) (p ^ (ν + 1) : EllAdicIntegers)
        (fun j ↦ (Q.frobData j).isPlaceOver.tameGenerator) (fun j ↦ (Q.frobData j).frob)
        (fun j ↦ j) e) :
      ∃ d : PadicAlgCl p, IsCommonRibetElement 𝒥
          (fun (g : Gal(Ω/E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) x₁ d ∧
        ellVal (ℓ := p) (groupOrder ^ 2 * d) ≤ liftValuationBound (card r) O.rankDiff ram sel
          localDefect (ribetError O.rankDiff levelPlaceCount (padicValNat p oddBound)
            (padicValNat p groupOrder) (halfGap * h) (halfGap ^ 22 * h)) :=
    exists_isCommonRibetElement_ellVal_le hc h_norm h_choice h_groupOrder h_bad h_count hψ h_tri
      h_oddBound h_odd_length (𝓧 := 𝓧) (sys := fun x : B.Eigensystem Q.place ↦ x.val)
      (fun x ↦ h_isRepOfType J Q.place h_good x x.prop)
      (fun x ↦ h_quad J Q.place h_good x x.prop)
      x₁ h_lift (fun hR ϵ ↦ h_def J Q.place h_good x₁.val hR ϵ) h_sel_ne_top h𝒥 he
  refine (B.exists_diagOp_mem_ellIntegralForm Q h_offLevel h_twist h_tame
    (fun (g : Gal(Ω/E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) elt value 𝓨 x₁ e
    h_rankDiff (h_int h_good) h_string' h_dvd h_ribet).elim fun s ⟨h_val, h_op⟩ ↦ ?_
  refine ⟨J, inferInstance, Q.place, s, fun x hx ↦ ?_, fun l hl hl_int y hy h_supp h_agree ↦ ?_⟩
  · obtain rfl : x = x₁ := Subtype.ext hx
    exact h_val
  · refine h_op l hl groupOrder hl_int y hy h_supp fun s' hs' ↦ ?_
    exact h_agree s' fun x hx h_not_weak ↦ hs' x (h_factor ⟨x, hx⟩ h_not_weak)

/-- At a split place prime to `p` and outside the level places, the Hecke polynomial operator
at `O.liftHeckeRoot w` kills every nonzero form with the Hecke polynomial of a weak lift. -/
lemma heckePolyOnForms_eq_zero_of_isWeakLift {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair E r n} {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    (hw_not_above_p : (p : NumberField.RingOfIntegers E) ∉ w.asIdeal)
    {x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)} {v : O.FormV}
    (hx : v.toSmoothForm ∈ x.val) (hv₀ : v.toSmoothForm ≠ 0) (h_weak : IsWeakLift O x)
    (h_hecke : HasHeckePolyAt (toSmoothForm v :
      Gf E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw (x.heckePolyAt w)) :
    O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  -- The numbers `O.charW.frobValue r w * q ^ i`, `i < O.rankDiff`, are roots of the Hecke
  -- polynomial of `v` at `w`. The last of them is `(O.liftHeckeRoot w)⁻¹`, so the reversed
  -- polynomial, by which `O.heckePolyOnForms` acts, vanishes at `O.liftHeckeRoot w`.
  have h_root : (x.heckePolyAt w).IsRoot (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1)) :=
    isRoot_hecke_chain hx hv₀ h_weak hw_not_above_p h_hecke (by simp [O.rank_lt])
  obtain ⟨h_fix, t, h_poly, ht⟩ := h_hecke
  have h_root_ne : O.charW.frobValue r w * w.q ^ (O.rankDiff - 1) ≠ 0 := by
    simp [AutChar.frobValue]
  have h_eval : heckePolyEval n w t (O.liftHeckeRoot w) = 0 := by
    rw [h_poly, IsRoot.def, eval_heckePoly w t h_root_ne] at h_root
    rw [DescentPair.liftHeckeRoot]
    exact (mul_eq_zero.1 h_root).resolve_left (pow_ne_zero _ h_root_ne)
  rw [O.heckePolyOnForms_eq_smul hw hS (hasHeckePolynomial_of_heckeSplit h_fix ht), h_eval,
    zero_smul]

/-- There is a split place `w`, off the places of `O` and their conjugates, at which the Hecke
polynomial operator, evaluated at the number `O.liftHeckeRoot w` (the inverse of the largest root
`υ q ^ (O.rankDiff - 1)` of the chain that a theta lift has in its Hecke polynomial, with `q` the
norm of `w` and `υ` the Frobenius value of `O.charW`), kills every nonzero form `v` of base level
that lies in a system `x` which is a weak lift: at every Galois element the characteristic
polynomial of the normalised representation of `x` has the root `1`. -/
lemma exists_heckePolyOnForms_eq_zero {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p] {groupOrder : ℕ}
    [PadicIso p] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair E r n} (B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp)
      groupOrder) :
    ∃ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
      ∀ (x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) (v : O.FormV),
      v.toSmoothForm ∈ x.val ⊓ B.FormOfLevel ![] →
      v.toSmoothForm ≠ 0 →
      IsWeakLift O x →
      O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  have h_split : ∃ᶠ w : FinPlace E in cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by
    classical
    exact frequently_prime_q.mp
      ((GaloisRep.eventually_notMem_star_notMem 1 O.places.toFinset).mono
        fun w h_off h_prime ↦ ⟨isSplit_of_q_prime h_prime, by grind⟩)
  obtain ⟨w, ⟨-, -, hℓ, h_eigen⟩, hw, hS⟩ :
      ∃ w : FinPlace E, B.IsOffLevel (ℓ := p) ![] w ∧ w.IsSplit ∧ w ∉ O.places.conjClosure :=
    ((B.eventually_isOffLevel (L := ![])).and_frequently h_split).exists
  refine ⟨w, hw, hS, fun x v hv hv₀ h_weak ↦ ?_⟩
  have h_hecke : HasHeckePolyAt (toSmoothForm v :
    Gf E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw
      (x.heckePolyAt w) :=
    hasHeckePolyAt_of_mem_eigenformAt (h_eigen x ⟨v.toSmoothForm, hv, hv₀⟩ hv) hw
  exact heckePolyOnForms_eq_zero_of_isWeakLift hw hS hℓ (mem_inf.1 hv).1 hv₀ h_weak h_hecke

end GoodTwists.Selmer
