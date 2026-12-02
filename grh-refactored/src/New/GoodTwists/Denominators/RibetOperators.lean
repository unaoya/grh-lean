module

public import New.GoodTwists.Denominators.TaylorWilesPlaces
public import New.GoodTwists.FirstOrder.AuxiliaryPrimeTie

/-!
# Ribet operators on the spaces of lifts

Bound the valuation of a common Ribet element and use it to make the relevant
form integral. The Hecke polynomial also gives an operator that kills the weak lifts.
-/

@[expose] public section

namespace New.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- The valuation budget is `sel + 2 * stringLength * ram + rank * localDefect + error`. -/
noncomputable def liftValuationBound (rank stringLength : ℕ)
    (ram sel localDefect error : ENNReal) : ENNReal :=
  sel + 2 * stringLength * ram + rank * localDefect + error

/-- A continuous representation of a compact group over `ℚ̄_ℓ` keeps a lattice, so its
characteristic polynomials have integral coefficients. -/
lemma norm_charpoly_coeff_le_one_of_continuous {ℓ : ℕ} [ThePrime ℓ] {G n : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n]
    {ρ : G →* GL n (PadicAlgCl ℓ)} (hρ : Continuous ρ) (g : G) (i : ℕ) :
    ‖(ρ g).val.charpoly.coeff i‖ ≤ 1 := by
  obtain ⟨O, u, hu⟩ : ∃ (O : CoeffRing ℓ) (u : G →* Matrix n n O), IsLatticeIn ρ u :=
    (eventually_exists_isLatticeIn hρ).exists
  simp [hu.charpoly_eq_map]

/-- If the characteristic polynomial has integral coefficients, `det (1 - M)` is integral. -/
lemma detOneSub_mem_intQpBar {ℓ : ℕ} [ThePrime ℓ] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl ℓ)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1) :
    (1 - M).det ∈ intQpBar ℓ := by
  have h_eval : (1 - M).det = M.charpoly.eval 1 := by rw [Matrix.eval_charpoly, map_one]
  rw [h_eval, Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (h_int i) (pow_mem (one_mem _) i)

/-- The integral value of `det (1 - M)`. -/
noncomputable def integralDetOneSub {ℓ : ℕ} [ThePrime ℓ] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl ℓ)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1) :
    EllAdicIntegers :=
  ⟨(1 - M).det, detOneSub_mem_intQpBar M h_int⟩

/-- The integral determinant is nonzero when `1` is outside the spectrum. -/
lemma integralDetOneSub_spec {ℓ : ℕ} [ThePrime ℓ] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PadicAlgCl ℓ)) (h_int : ∀ i : ℕ, ‖M.charpoly.coeff i‖ ≤ 1)
    (h_reg : ¬M.charpoly.IsRoot 1) :
    algebraMap EllAdicIntegers (PadicAlgCl ℓ) (integralDetOneSub M h_int) = (1 - M).det ∧
      integralDetOneSub M h_int ≠ 0 := by
  have h_value : algebraMap EllAdicIntegers (PadicAlgCl ℓ) (integralDetOneSub M h_int) =
      (1 - M).det := rfl
  refine ⟨h_value, fun h_zero ↦ h_reg ?_⟩
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, map_one, ← h_value, h_zero, map_zero]

/-- The constant in the factor for a supplied group element is its integral determinant. -/
lemma integralDetOneSub_product_spec {ℓ : ℕ} [ThePrime ℓ] {K Y G n : Type} [Fintype K]
    [Fintype n] [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1)
    (index : K → Y) (elt : K → G) (h_elt : ∀ k, ¬(u (index k) (elt k)).charpoly.IsRoot 1) :
    let value (k : K) := integralDetOneSub (u (index k) (elt k)) (h_int (index k) (elt k))
    (∀ k : K, value k ≠ 0) ∧ ∀ x ∈ Set.range index,
      ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) - (1 - u x (elt k)).det) = 0 := by
  have h_spec (k : K) := integralDetOneSub_spec (u (index k) (elt k)) (h_int (index k) (elt k)) (h_elt k)
  refine ⟨fun k ↦ (h_spec k).2, ?_⟩
  rintro x ⟨k, rfl⟩
  exact Finset.prod_eq_zero (i := k) (by simp) (sub_eq_zero.2 (h_spec k).1)

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, `x` in a finite
type. There are finitely many elements `elt k` and nonzero elements `value k` of the valuation ring
of `ℚ̄_ℓ` such that the product of the `value k - det (1 - u x (elt k))` vanishes at every `x` for
which some `u x g` does not have the eigenvalue `1`. -/
lemma exists_prod_sub_det_one_sub_eq_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Finite Y] [Fintype n]
    [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1) :
    ∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers),
      (∀ k : K, value k ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ k : K,
          (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) - (1 - u x (elt k)).det) = 0 := by
  -- One factor for each such `x`.
  let Reg : Type := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  have h_reg (x : Reg) : ∃ g : G, ¬(u x.val g).charpoly.IsRoot 1 := x.prop
  choose elt h_elt using h_reg
  let value (x : Reg) := integralDetOneSub (u x.val (elt x)) (h_int x.val (elt x))
  let : Fintype Reg := Fintype.ofFinite Reg
  have h_spec := integralDetOneSub_product_spec u h_int (fun x : Reg ↦ x.val) elt h_elt
  exact ⟨Reg, inferInstance, elt, value, h_spec.1, fun x hx ↦ h_spec.2 x ⟨⟨x, hx⟩, rfl⟩⟩

/-- A nonzero `ℓ`-adic integer divides the indicated positive power of `ℓ`. -/
lemma primePowDivisibilityBound_spec {ℓ : ℕ} [ThePrime ℓ] {b : EllAdicIntegers} (hb : b.val ≠ 0) :
    b ∣ (ℓ : EllAdicIntegers) ^ (primePowDivisibilityBound b.val + 1) := by
  have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
  exact dvd_iff_ellVal_le.mpr ((ellVal_le_primePowDivisibilityBound hb).trans (by simp [coe_eq]))

/-- The character `normalizingAvatar O` is unramified away from `ℓ`, so it is trivial at the tame
generator of a place `A` over `w ∤ ℓ`. -/
lemma normalizingAvatar_tameGenerator {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    {w : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : ↑ℓ ∉ w.asIdeal) :
    (normalizingAvatar O hA.tameGenerator : PadicAlgCl ℓ) = 1 := by
  rw [normalizingAvatar_eq_of_isFrob_inv hA hw 0 (inv_mem hA.tameGenerator.prop), pow_zero]

/-- There is a common Ribet element for a finite family `sys` of systems, with normalised Galois
representations `N x`. Assume the following. The types `c` form a lift setting for `O` and the twist
`ϑ`, whose ramification is at most `ram`. The places `w j`, with tame generators `tame j` and
Frobenius elements `φ j`, form a triangle (`IsPrimeTriangle`) with bounds `D.halfGap * h` and
`D.halfGap ^ 22 * h`, where `h` is at most the valuation of `D.chosenGroupOrder`, the product of the
orders of general linear groups over the chosen residue fields. Each `N x` has the weights `wt` and
the type made from `c` and `O.rankDiff` eigenvalues `1` (`IsRepOfType`), and
`(N x g - ϑ.invAvatar g) (N x g - 1) = 0` on inertia above `ϑ.Q` and its conjugate. Each system in
`𝓧` lifts a row with a twisted lattice, and for `sys x₀` the Selmer length of the twisted row is at
most the finite `sel` (`IsLiftWithTwistedLattice`). The module `𝒥` holds `ℓ ^ ν` times all traces of
the `N x`, and the traces of the relations, with polynomials `e j` of value `1` at `1`, that tie
`tame j` to `φ j` (`IsTraceIdeal`). Then one family `f` of polynomials in the `X j` multiplies every
family `x ↦ det (1 - N x g)` into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and has at
`x₀` a coefficient `d` of `∏ X j` with `D.chosenGroupOrder ^ 2 * d` of valuation at most
`liftValuationBound`. -/
lemma exists_isCommonRibetElement_ellVal_le {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : AdmissibleLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (admissibleBadPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν h : ℕ} {w : J → FinPlace D.E} {tame φ : J → AbsGal D}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : AbsGal D}
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent (D.halfGap * h) (D.halfGap ^ 22 * h))
    {Y : Type} [Fintype Y] {sys : Y → Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {wt : (D.E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType (placesAboveM D) O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ (Set.range w).conjClosure) (normalisedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O (sys x).galRep g).val - ϑ.invAvatar g • 1) *
        ((normalisedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel (sys x₀) x)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl ℓ))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (normalisedRep O (sys x).galRep g).val)
      (ℓ ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥
        (fun (g : AbsGal D) (x : Y) ↦ (1 - (normalisedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D ℓ) (denominatorError D ℓ) := by
  choose jumps R hR h_trace γ y h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc hϑ h_le h_tri h_isRepOfType h_quad hR h_trace h_lattice h𝒥 he
    x₀ (h_selmer x₀ rfl) h_sel_ne_top
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d)
      ≤ ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder := by
        rw [ellVal_pow, ellVal_natCast (NeZero.ne _), add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D ℓ) (denominatorError D ℓ) := hd_le

/-- The operator at a base system `x₀ ∈ 𝓧`. Let the types `c` form a lift setting for the pair `O`
and the twist `ϑ`, of ramification at most `ram`. Let each system in `𝓧` lift a row with a twisted
lattice, the Selmer length for `x₀` being at most the finite `sel`. Let `B` be base data. At every
level made of places outside `admissibleBadPlaces D ℓ`, let each system of `B` have as normalised
representation `N x` one of the weights `wt` and the type made from `c` (`IsRepOfType`), with
`(N x g - ϑ.invAvatar g) (N x g - 1)` zero on inertia above `ϑ.Q` and its conjugate. Then at some
level `L` there are eigenvalues `s` such that: (a) `D.chosenGroupOrder ^ 2 * s x₀` has valuation at
most `liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D ℓ) (denominatorError D ℓ) = sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`; (b) if `l` and `y` are forms of base level, `D.chosenGroupOrder • l` is
integral, `y` is supported on `𝓧` and `l`, `y` have the same components outside the base systems
that are not weak lifts (weak lift: all characteristic polynomials have the root `1`), then
`D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y` is integral. Here `B.diagOp s` scales each
system `x` by `s x`, and `D.chosenGroupOrder` is the product of the orders of general linear groups
over the chosen residue fields. -/
lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForm {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : AdmissibleLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (admissibleBadPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
      (∀ k : K, u k ∉ admissibleBadPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType (placesAboveM D) O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ admissibleBadPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
        ((normalisedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
          ((normalisedRep O x.galRep g).val - 1) = 0)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),
      -- (a)
      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D ℓ) (denominatorError D ℓ)) ∧
      -- (b)
      ∀ l ∈ B.FormOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.EllIntegralForm →
        ∀ y ∈ B.FormOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.EllIntegralForm := by
  -- Apply `exists_diagOp_mem_ellIntegralForm` to the functions `δ g x = det (1 - N x g)` and the
  -- product `δ₀ = ∏ k, (value k - δ (elt k))`, which vanishes at the base systems that are not weak
  -- lifts.
  let N (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : GalRep ℓ D.E n :=
    normalisedRep O x.galRep
  have h_int {K : Type} [Finite K] {u : K → FinPlace D.E} (hu : ∀ k : K, u k ∉ admissibleBadPlaces D ℓ)
      (x : B.Eigensystem u) (g : Gal(Ω/D.E)) (i : ℕ) : ‖(N x g).val.charpoly.coeff i‖ ≤ 1 :=
    norm_charpoly_coeff_le_one_of_continuous (h_isRepOfType K u hu x x.prop).continuous g i
  have h_int_base : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(N x g).val.charpoly.coeff i‖ ≤ 1 := h_int (by simp)
  obtain ⟨K, _, elt, value, h_value_ne, h_factor⟩ :
      ∃ (K : Type) (_ : Fintype K) (elt : K → Gal(Ω/D.E)) (value : K → EllAdicIntegers),
        (∀ k : K, value k ≠ 0) ∧ ∀ x : B.Eigensystem ![], ¬IsWeakLift O x.val →
          ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
            (1 - (N x (elt k)).val).det) = 0 := by
    simpa only [IsWeakLift, not_forall] using
      exists_prod_sub_det_one_sub_eq_zero (fun (x : B.Eigensystem ![]) g ↦ (N x g).val) h_int_base
  -- A triangle of places of level `ℓ ^ (ν + 1)`, a power that the constant `bound` divides.
  let h := cyclotomicLossExponent D ℓ
  obtain ⟨h_le, h_small⟩ := cyclotomicLossExponent_spec D ℓ
  obtain ⟨g₁, hg₁_gen, hg₁_dvd⟩ := exists_cyclotomicGenerator_pow_sub_one_dvd D ℓ
  obtain ⟨τ₀, R₀, hR₀, h_trace₀, _⟩ := h_lift x₀ hx₀
  obtain ⟨J, _, _, exponent, h_places⟩ :=
    exists_taylorWilesPlaces_hasRootChain hc hϑ B h_int_base hR₀ h_trace₀ h_small hg₁_gen hg₁_dvd
  let bound : EllAdicIntegers := (2 * (card n).factorial : ℕ) *
    ((∏ k : K, value k) * D.chosenGroupOrder ^ 2) ^ (card J + 1)
  have h_bound_ne : bound.val ≠ 0 := by
    have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
    have h_prod : ∏ k : K, (value k).val ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ h_zero ↦ h_value_ne k (Subtype.ext h_zero)
    simpa [bound, NeZero.ne, coe_eq, map_ofNat] using h_prod
  let ν := primePowDivisibilityBound bound.val
  have h_dvd := primePowDivisibilityBound_spec h_bound_ne
  obtain ⟨Q, h_tri, h_good, h_offLevel, e, he, h_string⟩ := h_places (ν + 1) ν.succ_pos
  -- `N x` is the twist of `x.galRep` by `normalizingAvatar O`, which is continuous, so integral.
  let a : AbsGal D →* EllAdicIntegers :=
    ((coeHom (PadicAlgCl ℓ)).comp (normalizingAvatar O)).codRestrict (intQpBar ℓ)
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
      (h_ne : ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
        (1 - (N x (elt k)).val).det) ≠ 0)
      (h_cong : BaseLevel.IsCongruent N x.val x₀) :
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ O.rankDiff :=
    h_string j ⟨x, hx⟩ h_cong (not_not.1 (mt (h_factor ⟨x, hx⟩) h_ne))
  have h_rankDiff : O.rankDiff ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using O.rank_lt
  have h_ribet
      (S : Subalgebra EllAdicIntegers (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (N x.val g).val) (ℓ ^ (ν + 1) : EllAdicIntegers)
        (fun j ↦ (Q.frobData j).isPlaceOver.tameGenerator) (fun j ↦ (Q.frobData j).frob)
        (fun j ↦ j) e) :
      ∃ d : PadicAlgCl ℓ, IsCommonRibetElement 𝒥
          (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) x₁ d ∧
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound (card r) O.rankDiff ram sel
          (localDefectBound D ℓ) (denominatorError D ℓ) :=
    exists_isCommonRibetElement_ellVal_le hc hϑ h_le h_tri (𝓧 := 𝓧)
      (sys := fun x : B.Eigensystem Q.place ↦ x.val)
      (fun x ↦ h_isRepOfType J Q.place h_good x x.prop) (fun x ↦ h_quad J Q.place h_good x x.prop)
      x₁ h_lift h_sel_ne_top h𝒥 he
  refine (B.exists_diagOp_mem_ellIntegralForm Q h_offLevel h_twist h_tame
    (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) elt value 𝓨 x₁ e
    h_rankDiff (h_int h_good) h_string' h_dvd h_ribet).elim fun s ⟨h_val, h_op⟩ ↦ ?_
  refine ⟨J, inferInstance, Q.place, s, fun x hx ↦ ?_, fun l hl hl_int y hy h_supp h_agree ↦ ?_⟩
  · obtain rfl : x = x₁ := Subtype.ext hx
    exact h_val
  · refine h_op l hl D.chosenGroupOrder hl_int y hy h_supp fun s' hs' ↦ ?_
    exact h_agree s' fun x hx h_not_weak ↦ hs' x (h_factor ⟨x, hx⟩ h_not_weak)

/-- There is a split place `w`, off the places of `O` and their conjugates, at which the Hecke
polynomial operator, evaluated at the number `O.liftHeckeRoot w` (the inverse of the largest root
`υ q ^ (O.rankDiff - 1)` of the chain that a theta lift has in its Hecke polynomial, with `q` the
norm of `w` and `υ` the Frobenius value of `O.charW`), kills every nonzero form `v` of base level
that lies in a system `x` which is a weak lift: at every Galois element the characteristic
polynomial of the normalised representation of `x` has the root `1`. -/
lemma exists_heckePolyOnForms_eq_zero {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
      D.chosenGroupOrder) :
    ∃ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
      ∀ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (v : O.FormV),
      v.toSmoothForm ∈ x.val ⊓ B.FormOfLevel ![] →
      v.toSmoothForm ≠ 0 →
      IsWeakLift O x →
      O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  obtain ⟨w, ⟨-, -, hℓ, h_eigen⟩, hw, hS⟩ :
      ∃ w : FinPlace D.E, B.IsOffLevel ![] w ∧ w.IsSplit ∧ w ∉ O.places.conjClosure :=
    ((B.eventually_isOffLevel (L := ![])).and_frequently
      (frequently_isSplit_notMem_places O)).exists
  refine ⟨w, hw, hS, fun x v hv hv₀ h_weak ↦ ?_⟩
  have h_hecke : HasHeckePolyAt (toSmoothForm v :
    Gf D.E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw
      (x.heckePolyAt w) :=
    hasHeckePolyAt_of_mem_eigenformAt (h_eigen x ⟨v.toSmoothForm, hv, hv₀⟩ hv) hw
  -- The numbers `O.charW.frobValue r w * q ^ i`, `i < O.rankDiff`, are roots of the Hecke
  -- polynomial of `v` at `w`. The last of them is `(O.liftHeckeRoot w)⁻¹`, so the reversed
  -- polynomial, by which `O.heckePolyOnForms` acts, vanishes at `O.liftHeckeRoot w`.
  have h_root : (x.heckePolyAt w).IsRoot (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1)) :=
    isRoot_hecke_chain (mem_inf.1 hv).1 hv₀ h_weak hℓ h_hecke (by simp [O.rank_lt])
  obtain ⟨h_fix, t, h_poly, ht⟩ := h_hecke
  have h_root_ne : O.charW.frobValue r w * w.q ^ (O.rankDiff - 1) ≠ 0 := by
    simp [AutChar.frobValue]
  have h_eval : heckePolyEval n w t (O.liftHeckeRoot w) = 0 := by
    rw [h_poly, IsRoot.def, eval_heckePoly w t h_root_ne] at h_root
    rw [DescentPair.liftHeckeRoot]
    exact (mul_eq_zero.1 h_root).resolve_left (pow_ne_zero _ h_root_ne)
  rw [O.heckePolyOnForms_eq_smul hw hS (hasHeckePolynomial_of_heckeSplit h_fix ht), h_eval,
    zero_smul]

end New.Selmer
